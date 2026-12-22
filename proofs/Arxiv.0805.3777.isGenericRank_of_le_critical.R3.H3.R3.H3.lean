import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R3

/- Augmented tangent induction for Friedland's strict record minima.
   Abo, Ottaviani and Peterson, Induction for secant varieties of Segre varieties,
   Theorem 3.5, https://arxiv.org/abs/math/0607191.
   Two points couple an initial split. Subsequent splits carry prescribed
   zeros through the induction to elementary matrix leaves.
   Ordinary Lean lemmas certify the split tree without trusting its generator. -/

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

private theorem common_pair {Z I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    (M₁ : Matrix I₁ J₁ (MvPolynomial Z ℂ)) (M₂ : Matrix I₂ J₂ (MvPolynomial Z ℂ))
    (h₁ : ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec)
    (h₂ : ∃ p : Z → ℂ, Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec) :
    ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec ∧
      Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec := by
  classical
  let I : Bool → Type := fun g => Bool.rec I₁ I₂ g
  let J : Bool → Type := fun g => Bool.rec J₁ J₂ g
  let fi (g : Bool) : Fintype (I g) := by cases g <;> dsimp only [I] <;> infer_instance
  let fj (g : Bool) : Fintype (J g) := by cases g <;> dsimp only [J] <;> infer_instance
  let M (g : Bool) : Matrix (I g) (J g) (MvPolynomial Z ℂ) := by cases g; exact M₁; exact M₂
  let good (g : Bool) (p : Z → ℂ) : Prop := by
    let _ := fj g
    exact Function.Injective ((M g).map (MvPolynomial.eval p)).mulVec
  have each (g : Bool) : ∃ p : Z → ℂ, good g p := by
    cases g
    · exact h₁
    · exact h₂
  obtain ⟨p,hp⟩ := @LastSliceBatch.common_injective Bool Z _ I J fi fj M each
  exact ⟨p,hp false,hp true⟩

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

namespace CriticalTensor

def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

end CriticalTensor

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

private theorem common_pair {Z I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    (M₁ : Matrix I₁ J₁ (MvPolynomial Z ℂ)) (M₂ : Matrix I₂ J₂ (MvPolynomial Z ℂ))
    (h₁ : ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec)
    (h₂ : ∃ p : Z → ℂ, Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec) :
    ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec ∧
      Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec := by
  classical
  let I : Bool → Type := fun g => Bool.rec I₁ I₂ g
  let J : Bool → Type := fun g => Bool.rec J₁ J₂ g
  let fi (g : Bool) : Fintype (I g) := by cases g <;> dsimp only [I] <;> infer_instance
  let fj (g : Bool) : Fintype (J g) := by cases g <;> dsimp only [J] <;> infer_instance
  let M (g : Bool) : Matrix (I g) (J g) (MvPolynomial Z ℂ) := by cases g; exact M₁; exact M₂
  let good (g : Bool) (p : Z → ℂ) : Prop := by
    let _ := fj g
    exact Function.Injective ((M g).map (MvPolynomial.eval p)).mulVec
  have each (g : Bool) : ∃ p : Z → ℂ, good g p := by
    cases g
    · exact h₁
    · exact h₂
  obtain ⟨p,hp⟩ := @LastSliceBatch.common_injective Bool Z _ I J fi fj M each
  exact ⟨p,hp false,hp true⟩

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

namespace AOPRecords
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

/-- Each line checks one split or one matrix leaf. A plain Aug node has
dimensions, point count and three partial counts. M adds a rectangular
mask restriction. I, J and K split the three axes of a restricted block. -/
lemma o1 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
lemma o2 : Aug 2 2 2 0 0 2 2 := X 0 0 0 o1 (V o1)
lemma o3 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
lemma o4 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
lemma o5 : Aug 2 2 4 0 2 4 1 := Y 4 0 0 (U o3) (U o4)
lemma o6 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
lemma o7 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
lemma o8 : Aug 2 2 2 1 0 1 1 := Y 1 0 1 (U o6) (U o7)
lemma o9 : Aug 2 2 2 0 1 1 2 := Z 2 0 0 (U (V (U o6))) (V (U o6))
lemma oa : Aug 2 2 4 1 1 2 1 := Z 1 0 1 o9 o8
lemma ob : Aug 2 2 3 1 1 1 1 := Z 1 0 1 (V (U o6)) (U o8)
lemma oc : Aug 1 2 3 0 0 0 2 := matrix_leaf (by decide)
lemma od : Aug 1 2 3 0 0 3 0 := matrix_leaf (by decide)
lemma oe : Aug 2 2 3 0 0 3 2 := X 0 0 0 oc od
lemma of : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
lemma og : Aug 2 3 3 0 3 2 2 := X 3 0 0 of (V of)
lemma oh : Aug 2 2 4 0 4 4 0 := X 4 0 0 o4 o4
lemma oi : Aug 2 4 4 0 6 1 4 := Z 4 0 0 (V o5) (V oh)
lemma oj : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
lemma ok : Aug 2 2 4 0 2 2 2 := Z 2 0 0 o9 o9
lemma ol : Aug 2 3 4 0 5 2 2 := Y 2 0 0 (U oj) ok
lemma om : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
lemma on : Aug 2 2 4 1 2 3 0 := Y 3 0 1 (U o4) (U om)
lemma oo : Aug 2 3 4 1 4 3 0 := Y 3 0 1 (U o4) on
lemma op : Aug 3 4 4 1 5 2 4 := Z 4 0 1 (V (U ol)) (V (U oo))
lemma oq : Aug 4 4 5 1 3 8 5 := Z 5 0 1 (V (U oi)) (V (U op))
lemma or : Aug 2 2 4 1 0 3 1 := Y 3 0 1 (U o3) (U om)
lemma os : Aug 2 3 4 1 2 3 1 := Y 3 0 1 (U o4) or
lemma ot : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (V (U o6)) o9
lemma ou : Aug 2 2 5 0 2 3 2 := Z 2 0 0 o9 ot
lemma ov : Aug 1 2 5 0 2 4 0 := matrix_leaf (by decide)
lemma ow : Aug 2 2 5 0 2 8 0 := X 2 0 0 ov ov
lemma ox : Aug 2 4 5 0 11 2 2 := Y 2 0 0 (U ou) (U ow)
lemma oy : Aug 2 2 4 2 0 2 0 := Y 2 1 1 (U om) (U om)
lemma oz : Aug 2 3 4 0 7 2 1 := Y 2 0 0 (U oj) (U o5)
lemma o10 : Aug 2 4 5 2 9 1 0 := Z 0 2 0 (V (U oy)) (V oz)
lemma o11 : Aug 4 4 5 2 3 9 2 := Y 9 0 2 (U ox) (U o10)
lemma o12 : Aug 1 2 5 0 4 3 0 := matrix_leaf (by decide)
lemma o13 : Aug 2 2 5 1 1 3 1 := Z 1 0 1 o2 ob
lemma o14 : Aug 2 3 5 1 4 3 1 := Y 3 0 1 (U o12) o13
lemma o15 : Aug 1 3 5 0 5 0 2 := matrix_leaf (by decide)
lemma o16 : Aug 3 3 5 1 3 4 3 := Y 4 0 1 (U o15) (U o14)
lemma o17 : Aug 3 5 5 2 6 3 4 := Y 3 1 1 (U o14) o16
lemma o18 : Aug 1 4 5 0 8 3 0 := matrix_leaf (by decide)
lemma o19 : Aug 2 4 5 0 8 6 0 := X 8 0 0 o18 o18
lemma o1a : Aug 1 3 4 0 6 2 0 := matrix_leaf (by decide)
lemma o1b : Aug 2 3 4 0 6 4 0 := X 6 0 0 o1a o1a
lemma o1c : Aug 2 3 4 1 5 1 1 := Y 1 0 1 (U oj) (U oa)
lemma o1d : Aug 3 3 4 1 3 5 1 := Y 5 0 1 (U o1a) (U o1c)
lemma o1e : Aug 3 4 5 1 7 1 5 := Z 5 0 1 (V (U o1b)) (V o1d)
lemma o1f : Aug 4 5 5 1 7 5 7 := Z 7 0 1 (V (U o19)) (V (U o1e))
lemma o1g : Aug 5 5 7 3 8 11 5 := Z 5 2 1 (V (U o17)) (V (U o1f))
lemma o1h : Aug 2 2 3 0 3 3 0 := two_two_three
lemma o1i : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V o1h) (V o1h)
lemma o1j : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V o1h) o1i
lemma o1k : Aug 1 4 8 0 4 7 0 := matrix_leaf (by decide)
lemma o1l : Aug 1 4 4 0 8 0 2 := matrix_leaf (by decide)
lemma o1m : Aug 2 4 4 0 8 2 2 := X 8 0 0 o1l (V o1l)
lemma o1n : Aug 2 3 4 0 4 4 1 := Y 4 0 0 (U o4) o5
lemma o1o : Aug 3 4 4 0 8 2 4 := Z 4 0 0 (V (U o1n)) (V (U o1n))
lemma o1p : Aug 4 4 5 0 4 6 8 := Z 8 0 0 (V (U o1m)) (V (U o1o))
lemma o1q : Aug 2 2 4 0 2 6 0 := X 2 0 0 oj oj
lemma o1r : Aug 2 4 4 0 10 1 2 := Z 2 0 0 (V (U o5)) (V (U o1q))
lemma o1s : Aug 1 4 4 1 9 0 0 := matrix_leaf (by decide)
lemma o1t : Aug 3 4 4 1 9 1 2 := X 9 1 0 o1s o1r
lemma o1u : Aug 4 4 5 1 3 3 9 := Z 9 0 1 (V (U o1r)) (U (V (U o1t)))
lemma o1v : Aug 4 5 8 1 9 17 3 := Z 3 0 1 (V (U o1p)) (V o1u)
lemma o1w : Aug 2 4 4 0 4 2 4 := Y 2 0 0 ok ok
lemma o1x : Aug 1 4 4 0 4 0 3 := matrix_leaf (by decide)
lemma o1y : Aug 2 4 4 0 4 3 3 := X 4 0 0 (V o1x) o1x
lemma o1z : Aug 3 4 4 0 4 3 6 := X 4 0 0 o1x o1y
lemma o20 : Aug 4 4 5 0 5 10 4 := Z 4 0 0 (V (U o1w)) (V (U o1z))
lemma o21 : Aug 4 5 8 0 20 8 5 := Z 5 0 0 (V (U o20)) (V (U o20))
lemma o22 : Aug 1 4 5 0 12 2 0 := matrix_leaf (by decide)
lemma o23 : Aug 2 4 5 0 12 4 0 := X 12 0 0 o22 o22
lemma o24 : Aug 2 2 5 0 4 6 0 := X 4 0 0 o12 o12
lemma o25 : Aug 2 4 5 1 7 3 1 := Y 3 0 1 (U o24) o13
lemma o26 : Aug 2 5 8 1 19 1 3 := Z 3 0 1 (V o23) (V o25)
lemma o27 : Aug 2 3 4 0 2 4 2 := Y 4 0 0 (U o3) o5
lemma o28 : Aug 2 3 3 0 3 0 4 := X 3 0 0 of of
lemma o29 : Aug 3 3 4 0 2 6 3 := Z 3 0 0 (V (U o28)) (V (U og))
lemma o2a : Aug 3 4 5 0 10 5 2 := Z 2 0 0 (V (U o27)) (V (U o29))
lemma o2b : Aug 3 5 8 0 20 4 5 := Z 5 0 0 (V o2a) (V o2a)
lemma o2c : Aug 5 5 8 1 5 19 8 := Y 19 1 0 (U o26) (U o2b)
lemma o2d : Aug 5 8 9 1 13 13 19 := Z 19 0 1 (V (U o21)) (V o2c)
lemma o2e : Aug 2 4 4 1 8 1 1 := Y 1 0 1 (U o1q) (U oa)
lemma o2f : Aug 4 4 4 2 2 2 7 := Z 7 1 1 (V (U o2e)) (V (U o2e))
lemma o2g : Aug 1 3 4 0 4 0 2 := matrix_leaf (by decide)
lemma o2h : Aug 2 3 4 0 4 0 4 := X 4 0 0 o2g o2g
lemma o2i : Aug 3 4 5 1 5 5 3 := Z 3 0 1 (V (U o2h)) (V (U o1d))
lemma o2j : Aug 2 4 4 0 6 2 3 := Y 2 0 0 ok (U o5)
lemma o2k : Aug 3 4 4 1 5 3 3 := Z 3 0 1 (V (U o2g)) (V (U o1d))
lemma o2l : Aug 4 4 5 1 5 6 5 := Z 5 0 1 (V (U o2j)) (V (U o2k))
lemma o2m : Aug 4 5 7 2 11 8 4 := Z 4 1 1 (V (U o2i)) (V (U o2l))
lemma o2n : Aug 1 3 5 0 9 2 0 := matrix_leaf (by decide)
lemma o2o : Aug 1 3 5 1 8 0 0 := matrix_leaf (by decide)
lemma o2p : Aug 2 3 5 1 8 2 0 := X 8 0 1 o2n o2o
lemma o2q : Aug 3 3 5 1 4 8 0 := Y 8 0 1 (U o2n) (U o2p)
lemma o2r : Aug 3 5 5 2 11 1 3 := Z 3 1 1 (V (U o14)) (V (U o2q))
lemma o2s : Aug 3 4 5 1 7 6 1 := X 7 0 1 o18 o25
lemma o2t : Aug 4 5 5 1 12 1 7 := Z 7 0 1 (V (U o19)) (V (U o2s))
lemma o2u : Aug 5 5 7 3 2 10 10 := Z 10 2 1 (V (U o2r)) (V (U o2t))
lemma o2v : Aug 5 7 9 5 10 14 8 := Z 8 2 3 (V (U o2m)) (V o2u)
lemma o2w : Aug 2 4 4 0 4 0 6 := X 4 0 0 o1x o1x
lemma o2x : Aug 4 4 4 0 3 4 9 := Y 4 0 0 (U o2w) (U o1y)
lemma o2y : Aug 2 4 4 0 8 0 4 := X 8 0 0 o1l o1l
lemma o2z : Aug 2 4 4 2 6 0 1 := Y 0 0 2 (U o5) (U oy)
lemma o30 : Aug 4 4 4 2 1 4 6 := Z 6 0 2 (V (U o2y)) (U (V (U o2z)))
lemma o31 : Aug 4 4 8 2 8 15 1 := Z 1 0 2 (V (U o2x)) (V (U o30))
lemma o32 : Aug 2 4 4 2 2 1 2 := Y 1 1 1 oa oa
lemma o33 : Aug 3 4 4 2 2 2 4 := X 2 0 2 o1x (V o32)
lemma o34 : Aug 4 4 5 2 4 8 2 := Z 2 0 2 (V (U o1w)) (V (U o33))
lemma o35 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
lemma o36 : Aug 2 2 3 2 0 1 0 := Y 1 1 1 (U o35) (U o35)
lemma o37 : Aug 2 3 4 2 3 0 1 := Z 1 0 2 (V o1h) (V o36)
lemma o38 : Aug 3 4 4 3 3 1 2 := Z 2 1 2 (V (U oo)) (V (U o37))
lemma o39 : Aug 4 4 5 3 3 5 3 := Z 3 0 3 (V (U oi)) (U (V (U o38)))
lemma o3a : Aug 4 5 8 5 13 5 1 := Z 1 2 3 (V (U o34)) (V (U o39))
lemma o3b : Aug 4 8 9 7 28 2 3 := Z 3 2 5 (V (U o31)) (V o3a)
lemma o3c : Aug 2 2 4 0 3 3 1 := Z 1 0 0 (U (V o9)) (V o9)
lemma o3d : Aug 2 2 4 0 3 5 0 := Z 0 0 0 (V (U o1)) o1h
lemma o3e : Aug 2 4 4 0 8 1 3 := Z 3 0 0 (V o3c) (V (U o3d))
lemma o3f : Aug 3 4 4 0 8 1 5 := X 8 0 0 o1l o3e
lemma o3g : Aug 4 4 5 0 1 9 8 := Z 8 0 0 (V (U o2y)) (V (U o3f))
lemma o3h : Aug 4 5 8 1 4 13 8 := Z 8 0 1 (V o3g) (V oq)
lemma o3i : Aug 2 2 5 0 1 4 2 := Z 2 0 0 o2 ot
lemma o3j : Aug 2 3 5 0 4 4 2 := Y 4 0 0 (U o12) o3i
lemma o3k : Aug 3 5 5 1 8 3 5 := Y 3 0 1 (U o3j) (U o16)
lemma o3l : Aug 1 5 5 0 15 0 2 := matrix_leaf (by decide)
lemma o3m : Aug 2 5 5 0 15 0 4 := X 15 0 0 o3l o3l
lemma o3n : Aug 1 2 2 0 4 0 0 := matrix_leaf (by decide)
lemma o3o : Aug 2 2 2 0 0 0 4 := Z 4 0 0 (V (U o3n)) (V (U o3n))
lemma o3p : Aug 2 2 5 0 3 7 0 := Z 0 0 0 (V o3o) o1h
lemma o3q : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
lemma o3r : Aug 2 3 3 0 6 1 1 := X 6 0 0 (V o3q) o3q
lemma o3s : Aug 2 3 5 0 8 3 1 := Z 1 0 0 (V (U ot)) o3r
lemma o3t : Aug 2 5 5 0 15 1 3 := Z 3 0 0 (V (U o3p)) (V o3s)
lemma o3u : Aug 3 5 5 0 15 1 5 := X 15 0 0 o3l o3t
lemma o3v : Aug 5 5 5 0 1 9 15 := Z 15 0 0 (V (U o3m)) (V (U o3u))
lemma o3w : Aug 5 5 8 1 4 20 8 := Z 8 1 0 (V (U o3k)) (V o3v)
lemma o3x : Aug 5 8 9 2 33 16 3 := Z 3 1 1 (V (U o3h)) (V (U o3w))
lemma o3y : Aug 8 9 9 9 18 6 26 := Z 26 7 2 (V (U o3b)) (V (U o3x))
lemma o3z : Aug 1 2 4 0 0 0 2 := matrix_leaf (by decide)
lemma o40 : Aug 1 2 4 0 0 4 0 := matrix_leaf (by decide)
lemma o41 : Aug 2 2 4 0 0 4 2 := X 0 0 0 o3z o40
lemma o42 : Aug 2 4 4 0 0 4 4 := Z 4 0 0 (V o41) (V o41)
lemma o43 : Aug 3 4 4 0 0 6 6 := Z 6 0 0 (V (U o1i)) (V (U o1i))
lemma o44 : Aug 4 4 5 0 10 10 0 := Z 0 0 0 (V (U o42)) (V (U o43))
lemma o45 : Aug 2 4 5 0 9 3 2 := Z 2 0 0 (V (U o5)) (V ol)
lemma o46 : Aug 3 4 5 1 8 4 2 := Y 4 0 1 (U o15) (U o2q)
lemma o47 : Aug 4 5 5 1 7 4 8 := Z 8 0 1 (V (U o45)) (V (U o46))
lemma o48 : Aug 5 5 7 3 7 12 5 := Z 5 2 1 (V (U o17)) (V (U o47))
lemma o49 : Aug 2 2 4 0 0 8 0 := Z 0 0 0 (V o3o) (V o3o)
lemma o4a : Aug 2 4 4 0 0 0 8 := Z 8 0 0 (V o49) (V o49)
lemma o4b : Aug 1 3 4 0 8 0 1 := matrix_leaf (by decide)
lemma o4c : Aug 2 3 4 0 8 0 2 := X 8 0 0 o4b o4b
lemma o4d : Aug 3 4 4 0 0 4 8 := Z 8 0 0 (V (U o4c)) (V (U o4c))
lemma o4e : Aug 4 4 5 0 4 16 0 := Z 0 0 0 (V (U o4a)) (V (U o4d))
lemma o4f : Aug 2 3 5 0 9 4 0 := X 9 0 0 o2n o2n
lemma o4g : Aug 2 5 7 0 21 0 4 := Z 4 0 0 (V o4f) (V o23)
lemma o4h : Aug 3 3 3 0 2 3 4 := Y 3 0 0 (U of) (U og)
lemma o4i : Aug 3 3 5 0 2 8 3 := Z 3 0 0 (V (U o28)) (V o4h)
lemma o4j : Aug 1 3 4 0 3 3 0 := matrix_leaf (by decide)
lemma o4k : Aug 2 3 4 0 3 6 0 := X 3 0 0 o4j o4j
lemma o4l : Aug 3 3 4 1 2 6 1 := X 2 0 1 o4j os
lemma o4m : Aug 3 4 5 1 12 1 2 := Z 2 0 1 (V (U o4k)) (V (U o4l))
lemma o4n : Aug 3 5 7 1 20 5 1 := Z 1 0 1 (V (U o4i)) (V o4m)
lemma o4o : Aug 5 5 7 1 5 20 5 := Y 20 0 1 (U o4g) (U o4n)
lemma o4p : Aug 2 2 4 0 1 3 2 := Z 2 0 0 o2 o9
lemma o4q : Aug 2 4 4 0 2 3 4 := Y 3 0 0 o4p o4p
lemma o4r : Aug 1 3 4 1 6 0 0 := matrix_leaf (by decide)
lemma o4s : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
lemma o4t : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U o4s)) (V o1h)
lemma o4u : Aug 3 3 4 0 1 7 3 := Z 3 0 0 (V (U o28)) (V (U o4t))
lemma o4v : Aug 3 4 4 1 1 3 6 := Z 6 1 0 (V (U o4r)) (V o4u)
lemma o4w : Aug 4 4 5 1 6 10 1 := Z 1 0 1 (V (U o4q)) (V (U o4v))
lemma o4x : Aug 4 4 5 4 3 6 0 := Z 0 2 2 (V (U o32)) (V (U o33))
lemma o4y : Aug 4 5 8 5 16 1 2 := Z 2 1 4 (V (U o4w)) (V (U o4x))
lemma o4z : Aug 2 3 3 1 3 0 2 := Z 2 1 0 (V (U o35)) (V o1h)
lemma o50 : Aug 2 3 5 1 6 0 2 := Z 2 0 1 (V o1h) o4z
lemma o51 : Aug 3 3 5 0 3 7 3 := Z 3 0 0 (V (U o4t)) (V o4h)
lemma o52 : Aug 3 5 5 1 3 5 6 := Z 6 1 0 (V (U o50)) (V o51)
lemma o53 : Aug 2 3 5 0 7 2 2 := Y 2 0 0 (U ov) (U ou)
lemma o54 : Aug 2 5 5 0 15 2 2 := Z 2 0 0 (V (U ow)) (V o53)
lemma o55 : Aug 3 5 5 0 15 2 4 := X 15 0 0 o3l o54
lemma o56 : Aug 5 5 5 0 4 6 15 := Z 15 0 0 (V (U o54)) (V (U o55))
lemma o57 : Aug 5 5 8 1 12 20 3 := Z 3 1 0 (U (V (U o52))) (V (U o56))
lemma o58 : Aug 5 8 9 6 13 5 15 := Z 15 5 1 (V (U o4y)) (V o57)
lemma o59 : Aug 2 4 4 1 4 2 2 := Y 2 0 1 o3c oa
lemma o5a : Aug 1 4 4 0 5 0 3 := matrix_leaf (by decide)
lemma o5b : Aug 3 4 4 1 4 2 5 := X 4 0 1 o5a o59
lemma o5c : Aug 4 4 5 2 4 7 3 := Z 3 1 1 (V (U o59)) (V (U o5b))
lemma o5d : Aug 4 5 8 3 13 8 3 := Z 3 1 2 (V (U o2l)) (V (U o5c))
lemma o5e : Aug 4 5 5 2 9 2 6 := Z 6 1 1 (V (U o25)) (V (U o2s))
lemma o5f : Aug 5 5 8 4 4 12 7 := Z 7 2 2 (V (U o5e)) (V (U o5e))
lemma o5g : Aug 5 8 9 7 12 10 9 := Z 9 3 4 (V (U o5d)) (V o5f)
lemma o5h : Aug 8 9 10 13 15 24 6 := Z 6 6 7 (V (U o58)) (V (U o5g))
lemma o5i : Aug 3 4 5 0 6 8 2 := Y 8 0 0 (U o3s) (U o3s)
lemma o5j : Aug 4 5 7 1 14 7 5 := Z 5 0 1 (V (U o5i)) (V (U o2l))
lemma o5k : Aug 1 5 7 0 15 4 0 := matrix_leaf (by decide)
lemma o5l : Aug 3 4 5 1 6 8 0 := Y 8 0 1 (U o4f) (U o2p)
lemma o5m : Aug 4 5 7 2 13 5 5 := Z 5 1 1 (V (U o5l)) (V o2l)
lemma o5n : Aug 5 5 7 2 9 13 5 := Y 13 0 2 (U o5k) (U o5m)
lemma o5o : Aug 5 7 9 3 16 10 12 := Z 12 1 2 (V (U o5j)) (V o5n)
lemma o5p : Aug 2 3 5 1 7 1 1 := Y 1 0 1 (U ov) (U o13)
lemma o5q : Aug 3 4 5 1 4 7 2 := Y 7 0 1 (U o3s) (U o5p)
lemma o5r : Aug 4 4 5 1 4 7 5 := Z 5 0 1 (V (U o2j)) (V (U op))
lemma o5s : Aug 4 5 7 2 14 7 3 := Z 3 1 1 (V (U o5q)) (V (U o5r))
lemma o5t : Aug 2 4 5 0 7 4 2 := Y 4 0 0 o3i (U o24)
lemma o5u : Aug 2 5 7 0 16 2 4 := Z 4 0 0 (V o4f) (V o5t)
lemma o5v : Aug 1 3 5 0 3 4 0 := matrix_leaf (by decide)
lemma o5w : Aug 1 2 6 0 4 4 0 := matrix_leaf (by decide)
lemma o5x : Aug 2 2 6 2 2 2 0 := Z 0 1 1 ob ob
lemma o5y : Aug 2 3 6 2 6 2 0 := Y 2 0 2 (U o5w) o5x
lemma o5z : Aug 3 3 3 0 1 2 6 := Z 6 0 0 (V (U o3q)) (V (U o3r))
lemma o60 : Aug 3 3 6 0 8 8 1 := Z 1 0 0 (V (U o5z)) (U (V (U o5z)))
lemma o61 : Aug 3 5 6 2 10 6 1 := Y 6 2 0 (U o5y) o60
lemma o62 : Aug 3 5 7 2 14 6 1 := Z 1 0 2 (V (U o5v)) o61
lemma o63 : Aug 5 5 7 2 8 14 5 := Y 14 0 2 (U o5u) (U o62)
lemma o64 : Aug 5 7 9 4 15 8 12 := Z 12 2 2 (V (U o5s)) (V o63)
lemma o65 : Aug 7 9 10 7 18 24 12 := Z 12 3 4 (V (U o5o)) (V (U o64))
lemma o66 : Aug 2 4 5 1 11 1 1 := Y 1 0 1 (U ow) (U o13)
lemma o67 : Aug 4 4 5 1 5 11 1 := Y 11 0 1 (U o23) (U o66)
lemma o68 : Aug 4 5 8 2 22 2 4 := Z 4 1 1 (V (U o67)) (V (U o67))
lemma o69 : Aug 2 3 5 2 7 0 0 := X 7 1 1 o2o o2o
lemma o6a : Aug 3 3 3 0 1 3 5 := Y 3 0 0 (U of) (U o4t)
lemma o6b : Aug 3 3 5 0 1 9 3 := Z 3 0 0 (V (U o28)) (V o6a)
lemma o6c : Aug 3 5 5 2 1 3 7 := Z 7 2 0 (V (U o69)) (V o6b)
lemma o6d : Aug 5 5 5 0 3 7 15 := Z 15 0 0 (V (U o3t)) (V (U o55))
lemma o6e : Aug 5 5 8 2 10 22 1 := Z 1 2 0 (V (U o6c)) (V (U o6d))
lemma o6f : Aug 5 8 9 4 12 5 20 := Z 20 2 2 (V (U o68)) (V o6e)
lemma o6g : Aug 4 4 5 1 7 9 1 := X 7 0 1 o19 o25
lemma o6h : Aug 4 4 5 2 6 6 2 := Z 2 0 2 (V (U o1w)) (U (V (U o33)))
lemma o6i : Aug 4 5 8 3 15 3 5 := Z 5 1 2 (V (U o6g)) (V o6h)
lemma o6j : Aug 5 5 8 2 8 16 6 := Z 6 1 1 (V (U o47)) (V (U o47))
lemma o6k : Aug 5 8 9 5 11 11 13 := Z 13 3 2 (V (U o6i)) (V o6j)
lemma o6l : Aug 8 9 10 9 16 33 7 := Z 7 4 5 (V (U o6f)) (V (U o6k))
lemma o6m : Aug 9 10 15 16 57 19 9 := Z 9 7 9 (V (U o65)) (V (U o6l))
lemma o6n : Aug 2 2 3 0 0 0 4 := Z 4 0 0 (V (U o3n)) o3o
lemma o6o : Aug 2 4 4 0 10 0 3 := Z 3 0 0 (V (U o3d)) (V (U o3d))
lemma o6p : Aug 4 4 5 1 1 5 9 := Z 9 0 1 (V (U o6o)) (V (U o1t))
lemma o6q : Aug 2 3 5 1 5 4 0 := Z 0 0 1 (V (U ot)) (V o4z)
lemma o6r : Aug 2 4 5 0 10 5 0 := Z 0 0 0 (V (U o41)) (V o1i)
lemma o6s : Aug 2 5 7 1 15 0 4 := Z 4 1 0 (V o6q) (V o6r)
lemma o6t : Aug 4 5 7 1 15 2 8 := X 15 0 1 o5u o6s
lemma o6u : Aug 3 5 7 1 15 8 1 := Z 1 0 1 (V (U o4i)) (V o1e)
lemma o6v : Aug 5 5 7 1 10 15 5 := Y 15 0 1 (U o5u) (U o6u)
lemma o6w : Aug 5 7 9 2 12 13 14 := Z 14 1 1 (V (U o6t)) (V o6v)
lemma o6x : Aug 4 4 4 0 4 4 8 := Z 8 0 0 (V (U o1m)) (V (U o1m))
lemma o6y : Aug 2 4 4 1 6 1 2 := Y 1 0 1 (U o5) (U oa)
lemma o6z : Aug 4 4 4 2 2 4 5 := Z 5 1 1 (V (U o6y)) (V (U o6y))
lemma o70 : Aug 4 4 8 2 8 13 2 := Z 2 0 2 (V o6x) (V (U o6z))
lemma o71 : Aug 4 5 8 3 14 7 3 := Z 3 1 2 (V (U o2l)) (V (U o34))
lemma o72 : Aug 4 8 9 5 27 5 5 := Z 5 2 3 (V (U o70)) (V o71)
lemma o73 : Aug 3 4 4 2 6 0 3 := X 6 0 2 o1l o2z
lemma o74 : Aug 4 4 5 2 3 4 6 := Z 6 0 2 (V (U o2y)) (U (V (U o73)))
lemma o75 : Aug 4 5 8 3 9 11 3 := Z 3 1 2 (V (U o2l)) (V o74)
lemma o76 : Aug 2 5 5 2 5 2 2 := Z 2 1 1 (V o13) (V o14)
lemma o77 : Aug 2 5 6 0 14 4 2 := Z 2 0 0 (V o53) (V o53)
lemma o78 : Aug 3 5 6 1 13 3 4 := Z 4 1 0 (V (U o14)) (V o2a)
lemma o79 : Aug 5 5 6 1 7 13 6 := Y 13 0 1 (U o77) (U o78)
lemma o7a : Aug 5 5 8 3 9 15 4 := Z 4 2 1 (V (U o76)) o79
lemma o7b : Aug 5 8 9 6 26 7 6 := Z 6 3 3 (V (U o75)) (V (U o7a))
lemma o7c : Aug 8 9 9 11 12 11 21 := Z 21 5 6 (V (U o72)) (V (U o7b))
lemma o7d : Aug 4 4 5 2 5 7 2 := Z 2 0 2 (V (U o1y)) (V (U o33))
lemma o7e : Aug 1 4 5 0 10 0 2 := matrix_leaf (by decide)
lemma o7f : Aug 2 4 5 0 10 0 4 := X 10 0 0 o7e o7e
lemma o7g : Aug 3 4 5 1 9 2 3 := Z 3 0 1 (V (U o1n)) (V (U o1d))
lemma o7h : Aug 4 5 5 1 2 7 9 := Z 9 0 1 (V (U o7f)) (V (U o7g))
lemma o7i : Aug 5 5 7 3 10 16 0 := Z 0 2 1 (V (U o6c)) (V (U o7h))
lemma o7j : Aug 2 3 4 3 0 1 0 := Y 1 1 2 (U om) oy
lemma o7k : Aug 3 4 4 3 7 0 0 := Z 0 0 3 (V (U o4k)) (V (U o7j))
lemma o7l : Aug 4 4 5 3 0 3 7 := Z 7 0 3 (V (U o6o)) (V (U o7k))
lemma o7m : Aug 4 5 5 1 12 2 6 := Z 6 0 1 (V (U o5t)) (V (U o5l))
lemma o7n : Aug 5 5 7 3 3 9 10 := Z 10 2 1 (V (U o2r)) (V (U o7m))
lemma o7o : Aug 4 5 8 2 10 10 5 := Z 5 1 1 (V o2l) (V o2l)
lemma o7p : Aug 5 8 9 4 32 6 8 := Z 8 2 2 (V (U o7o)) (V (U o6e))
lemma o7q : Aug 2 4 4 0 6 0 5 := Z 5 0 0 (V o3d) (V o3d)
lemma o7r : Aug 3 4 4 1 5 1 5 := Z 5 0 1 (V (U o1b)) (V (U o1c))
lemma o7s : Aug 4 4 5 1 1 10 5 := Z 5 0 1 (V (U o7q)) (V (U o7r))
lemma o7t : Aug 4 5 8 2 2 10 9 := Z 9 1 1 (V o7s) (V o7s)
lemma o7u : Aug 3 4 5 1 11 3 1 := X 11 0 1 o22 o66
lemma o7v : Aug 4 5 5 1 7 1 11 := Z 11 0 1 (V (U o23)) (V (U o7u))
lemma o7w : Aug 5 5 8 2 2 22 6 := Z 6 1 1 (V (U o7v)) (V (U o7v))
lemma o7x : Aug 5 8 9 4 32 15 0 := Z 0 2 2 (V (U o7t)) (V (U o7w))
lemma o7y : Aug 8 9 10 8 21 8 28 := Z 28 4 4 (V (U o7p)) (V (U o7x))
lemma o7z : Aug 1 5 5 0 10 0 3 := matrix_leaf (by decide)
lemma o80 : Aug 2 5 5 0 10 2 4 := Z 4 0 0 (V (U o24)) (V o3j)
lemma o81 : Aug 3 5 5 0 10 2 7 := X 10 0 0 o7z o80
lemma o82 : Aug 2 5 5 0 10 0 6 := X 10 0 0 o7z o7z
lemma o83 : Aug 4 5 5 0 10 2 10 := X 10 0 0 o82 o80
lemma o84 : Aug 5 5 7 0 4 17 10 := Z 10 0 0 (V (U o81)) (V (U o83))
lemma o85 : Aug 5 7 10 0 34 20 4 := Z 4 0 0 (V (U o84)) (V (U o84))
lemma o86 : Aug 1 5 5 0 5 0 4 := matrix_leaf (by decide)
lemma o87 : Aug 2 5 5 0 5 4 4 := X 5 0 0 o86 (V o86)
lemma o88 : Aug 3 5 5 0 5 4 8 := X 5 0 0 o86 o87
lemma o89 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
lemma o8a : Aug 1 2 5 1 4 0 0 := matrix_leaf (by decide)
lemma o8b : Aug 2 2 5 1 0 4 1 := Y 4 0 1 (U o89) (U o8a)
lemma o8c : Aug 2 4 5 1 8 0 3 := Y 0 0 1 (U o3i) (U o8b)
lemma o8d : Aug 2 3 3 3 0 0 0 := Y 0 1 2 (U o35) o36
lemma o8e : Aug 3 3 4 3 2 2 0 := Z 0 0 3 (V (U og)) (V (U o8d))
lemma o8f : Aug 3 4 5 4 5 0 1 := Z 1 1 3 (V (U oo)) (V o8e)
lemma o8g : Aug 4 5 5 5 0 4 4 := Z 4 1 4 (V (U o8c)) (V (U o8f))
lemma o8h : Aug 5 5 7 5 8 12 0 := Z 0 0 5 (V (U o88)) (V (U o8g))
lemma o8i : Aug 5 7 10 10 24 0 3 := Z 3 5 5 (V (U o8h)) (V (U o8h))
lemma o8j : Aug 7 10 10 10 20 7 24 := Z 24 0 10 (V (U o85)) (V (U o8i))
lemma o8k : Aug 3 4 4 0 4 4 5 := X 4 0 0 o1x (V o1w)
lemma o8l : Aug 4 4 5 0 6 9 4 := Z 4 0 0 (V (U o1w)) (V (U o8k))
lemma o8m : Aug 4 5 8 1 20 5 5 := Z 5 0 1 (V (U o8l)) (V (U o67))
lemma o8n : Aug 4 8 10 4 35 10 2 := Z 2 1 3 (V o8m) (V o6i)
lemma o8o : Aug 4 4 6 1 4 5 8 := Z 8 1 0 (V (U o2e)) o2x
lemma o8p : Aug 4 4 4 0 3 6 7 := Y 6 0 0 (U oi) (U o2j)
lemma o8q : Aug 4 4 6 1 5 7 6 := Z 6 1 0 (U (V (U o6y))) o8p
lemma o8r : Aug 4 6 8 2 11 14 4 := Z 4 1 1 (V o8o) (V (U o8q))
lemma o8s : Aug 3 4 6 1 11 4 2 := Z 2 0 1 (V (U o4k)) (V op)
lemma o8t : Aug 4 6 6 2 8 4 10 := Z 10 1 1 (V (U o8s)) (V (U o8s))
lemma o8u : Aug 2 4 6 1 10 3 1 := Z 1 0 1 (V ol) (V o1c)
lemma o8v : Aug 2 4 4 1 4 1 3 := Y 1 0 1 ok (U oa)
lemma o8w : Aug 4 4 4 0 4 5 7 := X 4 0 0 o1w o1y
lemma o8x : Aug 4 4 6 1 5 10 4 := Z 4 1 0 (V (U o8v)) (V o8w)
lemma o8y : Aug 4 6 6 2 8 5 9 := Z 9 1 1 (V (U o8u)) (V o8x)
lemma o8z : Aug 6 6 8 4 9 19 6 := Z 6 2 2 (V (U o8t)) (V (U o8y))
lemma o90 : Aug 6 8 10 6 33 10 7 := Z 7 2 4 (V (U o8r)) (V (U o8z))
lemma o91 : Aug 8 10 10 10 20 9 29 := Z 29 4 6 (V (U o8n)) (V (U o90))
lemma o92 : Aug 10 10 15 20 16 53 10 := Z 10 10 10 (V (U o8j)) (V (U o91))
lemma o93 : Aug 10 15 19 36 35 19 37 := Z 37 16 20 (V (U o6m)) (V o92)
lemma o94 : Aug 4 5 8 3 11 11 2 := Z 2 1 2 (V (U o5r)) (V (U o74))
lemma o95 : Aug 4 4 5 1 2 9 5 := Z 5 0 1 (V (U oi)) (V (U o7r))
lemma o96 : Aug 4 5 8 2 18 10 1 := Z 1 1 1 (V (U o95)) (V (U o95))
lemma o97 : Aug 2 3 5 0 5 0 4 := X 5 0 0 o15 o15
lemma o98 : Aug 3 3 3 3 0 0 2 := X 0 0 3 of o8d
lemma o99 : Aug 3 3 5 3 2 4 0 := Z 0 0 3 (V (U o28)) (U (V o98))
lemma o9a : Aug 3 5 5 3 4 2 4 := Y 2 0 3 (U o97) (U o99)
lemma o9b : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U o2)) o1h
lemma o9c : Aug 1 3 5 0 0 0 3 := matrix_leaf (by decide)
lemma o9d : Aug 1 3 5 0 0 5 0 := matrix_leaf (by decide)
lemma o9e : Aug 2 3 5 0 0 5 3 := X 0 0 0 o9c o9d
lemma o9f : Aug 2 5 5 0 5 3 5 := Z 5 0 0 (V o9b) (V o9e)
lemma o9g : Aug 5 5 5 0 5 7 13 := X 5 0 0 o9f o88
lemma o9h : Aug 5 5 8 3 7 17 4 := Z 4 3 0 (V (U o9a)) (V o9g)
lemma o9i : Aug 5 8 9 5 17 5 15 := Z 15 2 3 (V (U o96)) (V o9h)
lemma o9j : Aug 4 4 8 0 6 18 4 := Z 4 0 0 (V o2x) (V o2x)
lemma o9k : Aug 2 4 5 2 7 2 0 := Z 0 1 1 (V (U oa)) (V o1c)
lemma o9l : Aug 1 2 6 0 6 0 1 := matrix_leaf (by decide)
lemma o9m : Aug 1 2 6 0 6 3 0 := matrix_leaf (by decide)
lemma o9n : Aug 2 2 6 0 3 6 1 := Y 6 0 0 (U o9l) (U o9m)
lemma o9o : Aug 1 2 6 1 5 0 0 := matrix_leaf (by decide)
lemma o9p : Aug 2 2 6 1 0 5 1 := Y 5 0 1 (U o9l) (U o9o)
lemma o9q : Aug 2 4 6 1 3 5 2 := Y 5 0 1 o9n o9p
lemma o9r : Aug 1 3 6 0 6 0 2 := matrix_leaf (by decide)
lemma o9s : Aug 2 3 6 0 6 0 4 := X 6 0 0 o9r o9r
lemma o9t : Aug 1 3 6 0 6 4 0 := matrix_leaf (by decide)
lemma o9u : Aug 2 3 6 0 6 4 2 := X 6 0 0 o9r o9t
lemma o9v : Aug 3 4 6 0 4 6 6 := Y 6 0 0 (U o9s) (U o9u)
lemma o9w : Aug 4 5 6 1 11 3 8 := Y 3 1 0 (U o9q) (U o9v)
lemma o9x : Aug 4 5 8 3 13 3 6 := Z 6 2 1 (V (U o9k)) o9w
lemma o9y : Aug 4 8 9 3 31 10 3 := Z 3 0 3 (V (U o9j)) (V o9x)
lemma o9z : Aug 4 5 8 2 6 10 7 := Z 7 1 1 (V oq) (V oq)
lemma oa0 : Aug 5 5 8 3 5 19 4 := Z 4 3 0 (V (U o9a)) (V o6d)
lemma oa1 : Aug 5 8 9 5 29 11 3 := Z 3 2 3 (V (U o9z)) (V (U oa0))
lemma oa2 : Aug 8 9 9 8 21 6 26 := Z 26 3 5 (V (U o9y)) (V (U oa1))
lemma oa3 : Aug 4 5 8 2 18 2 6 := Z 6 1 1 (V (U o6g)) (V (U o6g))
lemma oa4 : Aug 5 8 8 4 12 7 16 := Z 16 2 2 (V (U oa3)) (V (U o96))
lemma oa5 : Aug 4 5 8 2 17 6 4 := Z 4 1 1 (V (U o2l)) (V (U o67))
lemma oa6 : Aug 5 8 8 4 12 8 15 := Z 15 2 2 (V (U oa5)) (V (U oa5))
lemma oa7 : Aug 8 8 10 8 15 31 8 := Z 8 4 4 (V (U oa4)) (V (U oa6))
lemma oa8 : Aug 4 5 6 1 6 7 8 := Z 8 0 1 (V (U o45)) (V oq)
lemma oa9 : Aug 2 2 6 0 3 3 2 := Z 2 0 0 (U ot) ot
lemma oaa : Aug 2 4 6 0 6 3 4 := Y 3 0 0 oa9 oa9
lemma oab : Aug 1 4 6 0 6 0 3 := matrix_leaf (by decide)
lemma oac : Aug 2 2 6 1 2 3 1 := Z 1 0 1 ot ob
lemma oad : Aug 2 4 6 2 4 2 2 := Y 2 1 1 oac oac
lemma oae : Aug 3 4 6 2 4 2 5 := X 4 0 2 oab oad
lemma oaf : Aug 4 5 6 2 5 4 9 := Y 4 0 2 (U oaa) (U oae)
lemma oag : Aug 5 6 8 3 11 17 4 := Z 4 1 2 (V (U oa8)) (V (U oaf))
lemma oah : Aug 4 5 6 2 6 2 10 := Z 10 1 1 (V (U o7u)) (V (U o7u))
lemma oai : Aug 2 4 5 1 6 1 3 := Z 3 0 1 (V oh) (V os)
lemma oaj : Aug 4 5 6 2 6 8 5 := Z 5 1 1 (V (U oai)) (V o2l)
lemma oak : Aug 5 6 8 4 10 15 4 := Z 4 2 2 (V (U oah)) (V (U oaj))
lemma oal : Aug 6 8 10 7 32 8 7 := Z 7 3 4 (V (U oag)) (V (U oak))
lemma oam : Aug 8 10 10 11 18 9 28 := Z 28 4 7 (V (U o8n)) (V (U oal))
lemma oan : Aug 8 10 18 19 33 17 20 := Z 20 8 11 (V oa7) oam
lemma oao : Aug 4 4 8 0 10 16 3 := Z 3 0 0 (V (U o2x)) (V (U o8p))
lemma oap : Aug 4 5 8 3 12 7 4 := Z 4 1 2 (V o2l) (V (U o7d))
lemma oaq : Aug 4 8 9 3 28 7 7 := Z 7 0 3 (V (U oao)) (V oap)
lemma oar : Aug 4 4 5 0 2 8 8 := Z 8 0 0 (V (U o2y)) (V (U o1o))
lemma oas : Aug 2 3 4 2 2 2 0 := Y 2 1 1 (U om) on
lemma oat : Aug 3 4 4 2 6 1 2 := Z 2 0 2 (V (U o1n)) (V (U oas))
lemma oau : Aug 4 4 5 2 1 6 6 := Z 6 0 2 (V (U o2y)) (V (U oat))
lemma oav : Aug 4 5 8 2 3 14 6 := Z 6 0 2 (V oar) (V oau)
lemma oaw : Aug 5 5 8 2 3 13 11 := Z 11 1 1 (V (U o2t)) (V (U o7m))
lemma oax : Aug 5 8 9 4 27 17 1 := Z 1 2 2 (V (U oav)) (V (U oaw))
lemma oay : Aug 8 9 9 7 24 8 24 := Z 24 3 4 (V (U oaq)) (V (U oax))
lemma oaz : Aug 4 5 8 2 19 6 3 := Z 3 0 2 (V (U o20)) (V (U o11))
lemma ob0 : Aug 2 2 3 1 0 2 1 := Y 2 0 1 (U o4s) (U o35)
lemma ob1 : Aug 2 3 4 1 0 3 2 := Z 2 0 1 (V oe) (V ob0)
lemma ob2 : Aug 3 4 5 1 10 5 0 := Z 0 1 0 (V (U ob1)) (V (U o4u))
lemma ob3 : Aug 4 5 5 1 7 2 10 := Z 10 0 1 (V (U ox)) (V (U ob2))
lemma ob4 : Aug 2 4 5 1 9 2 1 := Z 1 0 1 (V (U o5)) (V o1c)
lemma ob5 : Aug 4 5 5 1 7 3 9 := Z 9 1 0 (V (U ob4)) (V (U o2a))
lemma ob6 : Aug 5 5 8 2 5 19 6 := Z 6 1 1 (V (U ob3)) (V (U ob5))
lemma ob7 : Aug 5 8 9 4 11 9 17 := Z 17 2 2 (V (U oaz)) (V ob6)
lemma ob8 : Aug 8 9 10 8 18 34 7 := Z 7 4 4 (V (U ob7)) (V (U ob7))
lemma ob9 : Aug 8 9 19 15 42 58 0 := Z 0 7 8 (V oay) ob8
lemma oba : Aug 4 4 5 1 2 4 9 := Z 9 0 1 (V (U o1r)) (V (U o1t))
lemma obb : Aug 4 5 8 2 9 14 3 := Z 3 1 1 (V oba) (V (U o5r))
lemma obc : Aug 2 2 5 2 0 3 0 := Y 3 1 1 (U o8a) (U o8a)
lemma obd : Aug 2 3 5 3 0 2 0 := Y 2 1 2 (U o8a) obc
lemma obe : Aug 3 3 5 0 2 3 6 := Z 6 0 0 (V (U o3r)) o5z
lemma obf : Aug 3 5 5 3 4 0 6 := Y 0 3 0 (U obd) obe
lemma obg : Aug 2 5 5 0 10 3 3 := X 10 0 0 (V o7z) o7z
lemma obh : Aug 3 5 5 0 10 4 5 := Z 5 0 0 (V (U o15)) (V o2a)
lemma obi : Aug 5 5 5 0 7 8 10 := Z 10 0 0 (V (U obg)) (V (U obh))
lemma obj : Aug 5 5 8 3 8 16 4 := Z 4 3 0 (V (U obf)) (V (U obi))
lemma obk : Aug 5 8 9 5 30 7 6 := Z 6 2 3 (V (U obb)) (V (U obj))
lemma obl : Aug 8 9 10 10 14 12 25 := Z 25 5 5 (V (U obk)) (V (U obk))
lemma obm : Aug 5 8 10 6 32 8 5 := Z 5 3 3 (V (U obj)) (V (U obj))
lemma obn : Aug 8 10 10 12 16 10 26 := Z 26 6 6 (V (U obm)) (V (U obm))
lemma obo : Aug 8 10 19 22 30 51 0 := Z 0 10 12 (V obl) (V obn)
lemma obp : Aug 8 19 19 37 72 0 36 := Z 36 15 22 (V ob9) (V obo)
lemma m1 : M 1 2 2 0 0 0 0 1 0 0 0 := P (by decide)
lemma m2 : M 2 2 1 0 0 0 2 1 1 0 0 := R (by decide)
lemma m3 : M 2 2 1 0 0 0 2 1 1 0 1 := R (by decide)
lemma m4 : M 2 2 2 0 0 0 2 1 1 0 0 := K 2 0 0 m2 m3
lemma m5 : M 3 2 2 0 0 0 2 1 0 0 0 := I 0 0 0 m1 m4
lemma m6 : M 1 2 2 0 0 0 0 1 0 0 2 := P (by decide)
lemma m7 : M 3 2 2 0 0 2 2 1 0 0 2 := I 0 0 0 m6 (N 1 1 0 2 o2)
lemma m8 : M 3 2 4 0 0 2 2 1 0 0 0 := K 2 0 0 m5 m7
lemma m9 : M 1 2 4 0 4 0 0 1 0 2 0 := P (by decide)
lemma ma : M 3 2 4 0 4 2 1 1 0 2 0 := I 4 0 0 m9 (N 1 1 2 0 (U o5))
lemma mb : M 3 4 4 0 4 2 3 1 0 0 0 := J 2 0 0 m8 ma
lemma mc : M 2 2 1 0 0 0 2 1 3 0 0 := R (by decide)
lemma md : M 2 2 1 0 0 0 2 1 3 0 1 := R (by decide)
lemma me : M 2 2 2 0 0 0 2 1 3 0 0 := K 2 0 0 mc md
lemma mf : M 2 2 4 0 0 2 2 1 3 0 0 := K 2 0 0 me (N 1 3 0 2 o2)
lemma mg : M 2 4 4 0 4 2 3 1 3 0 0 := J 2 0 0 mf (N 1 3 2 0 (U o5))
lemma mh : M 2 2 1 0 0 0 2 1 5 0 0 := R (by decide)
lemma mi : M 2 2 1 0 0 0 2 1 5 0 1 := R (by decide)
lemma mj : M 2 2 2 0 0 0 2 1 5 0 0 := K 2 0 0 mh mi
lemma mk : M 2 2 4 1 0 1 1 1 5 0 0 := K 1 0 1 mj (N 1 5 0 2 o8)
lemma ml : M 2 4 4 2 2 0 2 1 5 0 0 := J 0 1 1 mk (N 1 5 2 0 (U oa))
lemma mm : M 4 4 4 2 2 2 5 1 3 0 0 := I 2 0 2 mg ml
lemma mn : M 7 4 4 2 2 4 8 1 0 0 0 := I 2 0 2 mb mm
lemma mo : M 1 2 2 0 0 0 0 1 0 0 4 := P (by decide)
lemma mp : M 3 2 2 0 0 2 2 1 0 0 4 := I 0 0 0 mo (N 1 1 0 4 o2)
lemma mq : M 3 4 2 1 1 1 3 1 0 0 4 := J 1 0 1 mp (N 1 0 2 4 (U (V ob)))
lemma mr : M 1 2 3 0 0 0 0 1 0 0 6 := P (by decide)
lemma ms : M 3 2 3 0 0 3 2 1 0 0 6 := I 0 0 0 mr (N 1 1 0 6 oe)
lemma mt : M 3 4 3 0 2 3 4 1 0 0 6 := J 3 0 0 ms (N 1 0 2 6 (U og))
lemma mu : M 3 4 5 1 3 4 3 1 0 0 4 := K 3 1 0 mq mt
lemma mv : M 7 4 5 2 2 12 8 1 0 0 4 := I 2 1 1 mu (N 1 3 0 4 oq)
lemma mw : M 7 4 9 4 4 16 6 1 0 0 0 := K 6 2 2 mn mv
lemma mx : M 1 2 4 0 2 1 0 1 0 4 0 := P (by decide)
lemma my : M 3 2 4 0 2 5 1 1 0 4 0 := I 2 0 0 mx (N 1 1 4 0 o5)
lemma mz : M 1 3 4 0 3 1 0 1 0 6 0 := P (by decide)
lemma m10 : M 3 3 4 1 2 4 1 1 0 6 0 := I 2 0 1 mz (N 1 1 6 0 os)
lemma m11 : M 3 5 4 1 4 4 2 1 0 4 0 := J 4 0 1 my m10
lemma m12 : M 7 5 4 3 2 6 11 1 0 4 0 := I 2 1 2 m11 (N 1 3 4 0 (V o11))
lemma m13 : M 7 5 9 6 7 14 8 1 0 4 0 := K 8 3 3 m12 (N 1 0 4 4 (U (V o1g)))
lemma m14 : M 7 9 9 10 11 10 14 1 0 0 0 := J 10 4 6 mw m13
lemma m15 : M 2 1 2 0 1 0 0 1 7 0 0 := Q (by decide)
lemma m16 : M 1 2 2 0 1 0 1 1 7 1 0 := P (by decide)
lemma m17 : M 1 2 2 0 1 0 1 1 8 1 0 := P (by decide)
lemma m18 : M 2 2 2 0 1 0 2 1 7 1 0 := I 1 0 0 m16 m17
lemma m19 : M 2 3 2 0 2 0 2 1 7 0 0 := J 0 0 0 m15 m18
lemma m1a : M 2 3 4 0 3 2 2 1 7 0 0 := K 2 0 0 m19 (N 1 7 0 2 (V ot))
lemma m1b : M 2 2 1 0 0 0 2 1 9 0 0 := R (by decide)
lemma m1c : M 2 2 1 0 0 0 2 1 9 0 1 := R (by decide)
lemma m1d : M 2 2 2 0 0 0 2 1 9 0 0 := K 2 0 0 m1b m1c
lemma m1e : M 2 3 2 0 0 0 4 1 9 0 0 := J 0 0 0 m1d (N 1 9 2 0 (U o1))
lemma m1f : M 2 2 1 0 0 0 2 1 11 0 0 := R (by decide)
lemma m1g : M 2 2 1 0 0 0 2 1 11 0 1 := R (by decide)
lemma m1h : M 2 2 2 0 0 0 2 1 11 0 0 := K 2 0 0 m1f m1g
lemma m1i : M 2 3 2 0 0 0 4 1 11 0 0 := J 0 0 0 m1h (N 1 11 2 0 (U o1))
lemma m1j : M 2 1 2 0 0 2 0 1 13 0 0 := Q (by decide)
lemma m1k : M 2 1 2 0 0 2 0 1 13 1 0 := Q (by decide)
lemma m1l : M 2 2 2 0 0 2 1 1 13 1 0 := J 2 0 0 m1k (N 1 13 2 0 (U o6))
lemma m1m : M 2 3 2 0 0 2 1 1 13 0 0 := J 2 0 0 m1j m1l
lemma m1n : M 4 3 2 0 0 2 5 1 11 0 0 := I 0 0 0 m1i m1m
lemma m1o : M 6 3 2 0 0 2 9 1 9 0 0 := I 0 0 0 m1e m1n
lemma m1p : M 6 3 4 0 3 2 9 1 9 0 0 := K 9 0 0 m1o (N 1 9 0 2 (U (V (U o1j))))
lemma m1q : M 8 3 4 0 3 4 11 1 7 0 0 := I 3 0 0 m1a m1p
lemma m1r : M 8 4 4 0 3 4 18 1 7 0 0 := J 4 0 0 m1q (N 1 7 3 0 (U (V o1k)))
lemma m1s : M 8 4 9 1 6 13 17 1 7 0 0 := K 17 0 1 m1r (N 1 7 0 4 (U (V o1v)))
lemma m1t : M 8 9 9 2 19 12 36 1 7 0 0 := J 12 1 1 m1s (N 1 7 4 0 (U o2d))
lemma m1u : M 15 9 9 12 9 22 50 1 0 0 0 := I 9 10 2 m14 m1t
lemma m1v : M 1 4 2 0 2 0 1 1 0 0 9 := P (by decide)
lemma m1w : M 3 4 2 0 2 1 5 1 0 0 9 := I 2 0 0 m1v (N 1 1 0 9 (V o5))
lemma m1x : M 1 4 2 0 2 0 1 1 0 0 11 := P (by decide)
lemma m1y : M 3 4 2 0 2 1 5 1 0 0 11 := I 2 0 0 m1x (N 1 1 0 11 (V o5))
lemma m1z : M 3 4 4 0 4 2 5 1 0 0 9 := K 5 0 0 m1w m1y
lemma m20 : M 7 4 4 2 2 4 12 1 0 0 9 := I 2 0 2 m1z (N 1 3 0 9 o2f)
lemma m21 : M 1 2 2 0 0 0 0 1 0 0 13 := P (by decide)
lemma m22 : M 3 2 2 0 0 2 2 1 0 0 13 := I 0 0 0 m21 (N 1 1 0 13 o2)
lemma m23 : M 3 4 2 1 1 1 3 1 0 0 13 := J 1 0 1 m22 (N 1 0 2 13 (U (V ob)))
lemma m24 : M 1 2 3 0 0 0 0 1 0 0 15 := P (by decide)
lemma m25 : M 3 2 3 0 0 3 2 1 0 0 15 := I 0 0 0 m24 (N 1 1 0 15 oe)
lemma m26 : M 3 4 3 0 2 3 4 1 0 0 15 := J 3 0 0 m25 (N 1 0 2 15 (U og))
lemma m27 : M 3 4 5 1 3 4 3 1 0 0 13 := K 3 1 0 m23 m26
lemma m28 : M 7 4 5 2 2 7 12 1 0 0 13 := I 2 1 1 m27 (N 1 3 0 13 o1u)
lemma m29 : M 7 4 9 4 4 11 10 1 0 0 9 := K 10 2 2 m20 m28
lemma m2a : M 7 9 9 9 18 6 18 1 0 0 9 := J 6 4 5 m29 (N 1 0 4 9 (U o2v))
lemma m2b : M 15 9 9 18 9 12 44 1 0 0 9 := I 9 9 9 m2a (N 1 7 0 9 o3y)
lemma m2c : M 15 9 18 30 18 34 32 1 0 0 0 := K 32 12 18 m1u m2b
lemma m2d : M 1 2 4 0 4 0 0 1 0 9 0 := P (by decide)
lemma m2e : M 3 2 4 0 4 0 2 1 0 9 0 := I 4 0 0 m2d (N 1 1 9 0 (U o41))
lemma m2f : M 1 3 4 0 6 0 0 1 0 11 0 := P (by decide)
lemma m2g : M 3 3 4 0 6 0 3 1 0 11 0 := I 6 0 0 m2f (N 1 1 11 0 o1i)
lemma m2h : M 3 5 4 0 10 0 5 1 0 9 0 := J 0 0 0 m2e m2g
lemma m2i : M 7 5 4 0 10 0 15 1 0 9 0 := I 10 0 0 m2h (N 1 3 9 0 (V o44))
lemma m2j : M 7 5 9 3 15 7 12 1 0 9 0 := K 12 0 3 m2i (N 1 0 9 4 (U (V o48)))
lemma m2k : M 1 2 2 0 0 0 0 1 0 14 0 := P (by decide)
lemma m2l : M 3 2 2 0 0 2 2 1 0 14 0 := I 0 0 0 m2k (N 1 1 14 0 o2)
lemma m2m : M 3 2 4 1 1 3 1 1 0 14 0 := K 1 0 1 m2l (N 1 0 14 2 (U (V ob)))
lemma m2n : M 1 3 2 0 0 0 0 1 0 16 0 := P (by decide)
lemma m2o : M 3 3 2 0 0 2 3 1 0 16 0 := I 0 0 0 m2n (N 1 1 16 0 (V oe))
lemma m2p : M 3 3 4 0 2 4 3 1 0 16 0 := K 3 0 0 m2o (N 1 0 16 2 (V (U og)))
lemma m2q : M 3 5 4 1 3 3 4 1 0 14 0 := J 3 1 0 m2m m2p
lemma m2r : M 7 5 4 1 3 3 20 1 0 14 0 := I 3 1 0 m2q (N 1 3 14 0 (V o4e))
lemma m2s : M 7 5 9 2 8 8 19 1 0 14 0 := K 19 1 1 m2r (N 1 0 14 4 (U (V o4o)))
lemma m2t : M 7 10 9 5 23 5 31 1 0 9 0 := J 5 3 2 m2j m2s
lemma m2u : M 15 10 9 18 10 11 55 1 0 9 0 := I 10 5 13 m2t (N 1 7 9 0 (V o5h))
lemma m2v : M 15 10 18 34 19 30 39 1 0 9 0 := K 39 18 16 m2u (N 1 0 9 9 (U (V (U o6m))))
lemma m2w : M 15 19 18 64 37 0 71 1 0 0 0 := J 0 30 34 m2c m2v
lemma m2x : M 1 2 2 0 0 0 0 1 0 0 18 := P (by decide)
lemma m2y : M 2 2 2 0 0 2 0 1 0 0 18 := I 0 0 0 m2x (N 1 1 0 18 (V o1))
lemma m2z : M 2 4 2 0 0 2 2 1 0 0 18 := J 2 0 0 m2y (N 1 0 2 18 o2)
lemma m30 : M 2 4 1 0 0 1 2 1 0 0 20 := R (by decide)
lemma m31 : M 2 4 1 0 2 0 2 1 0 0 21 := R (by decide)
lemma m32 : M 2 4 2 0 2 1 2 1 0 0 20 := K 2 0 0 m30 m31
lemma m33 : M 2 4 4 0 2 3 2 1 0 0 18 := K 2 0 0 m2z m32
lemma m34 : M 7 4 4 1 1 8 13 1 0 0 18 := I 1 0 1 m33 (N 1 2 0 18 (U (V o67)))
lemma m35 : M 1 2 2 0 0 0 0 1 0 0 22 := P (by decide)
lemma m36 : M 3 2 2 0 0 0 4 1 0 0 22 := I 0 0 0 m35 (N 1 1 0 22 o3o)
lemma m37 : M 3 4 2 0 4 0 4 1 0 0 22 := J 0 0 0 m36 (N 1 0 2 22 (U (V o6n)))
lemma m38 : M 1 2 3 0 0 0 0 1 0 0 24 := P (by decide)
lemma m39 : M 3 2 3 0 0 3 2 1 0 0 24 := I 0 0 0 m38 (N 1 1 0 24 oe)
lemma m3a : M 3 4 3 0 2 3 4 1 0 0 24 := J 3 0 0 m39 (N 1 0 2 24 (U og))
lemma m3b : M 3 4 5 0 6 3 4 1 0 0 22 := K 4 0 0 m37 m3a
lemma m3c : M 7 4 5 1 5 4 13 1 0 0 22 := I 5 0 1 m3b (N 1 3 0 22 (U o6p))
lemma m3d : M 7 4 9 2 6 12 12 1 0 0 18 := K 12 1 1 m34 m3c
lemma m3e : M 7 9 9 4 19 10 26 1 0 0 18 := J 10 2 2 m3d (N 1 0 4 18 (U o6w))
lemma m3f : M 15 9 9 15 8 21 47 1 0 0 18 := I 8 4 11 m3e (N 1 7 0 18 o7c)
lemma m3g : M 1 4 2 0 4 0 0 1 0 0 27 := P (by decide)
lemma m3h : M 3 4 2 1 3 0 2 1 0 0 27 := I 3 0 1 m3g (N 1 1 0 27 (V (U on)))
lemma m3i : M 1 2 3 0 0 0 0 1 0 0 29 := P (by decide)
lemma m3j : M 3 2 3 0 0 3 2 1 0 0 29 := I 0 0 0 m3i (N 1 1 0 29 oe)
lemma m3k : M 3 4 3 0 3 3 3 1 0 0 29 := J 3 0 0 m3j (N 1 0 2 29 (U (V o4t)))
lemma m3l : M 3 4 5 1 6 3 2 1 0 0 27 := K 2 1 0 m3h m3k
lemma m3m : M 7 4 5 3 4 10 4 1 0 0 27 := I 4 1 2 m3l (N 1 3 0 27 o7d)
lemma m3n : M 7 9 5 6 4 7 20 1 0 0 27 := J 7 3 3 m3m (N 1 0 4 27 (U (V o7i)))
lemma m3o : M 1 2 2 0 0 0 0 1 0 0 32 := P (by decide)
lemma m3p : M 3 2 2 0 0 0 4 1 0 0 32 := I 0 0 0 m3o (N 1 1 0 32 o3o)
lemma m3q : M 3 4 2 0 4 0 4 1 0 0 32 := J 0 0 0 m3p (N 1 0 2 32 (U (V o6n)))
lemma m3r : M 1 2 3 0 0 0 0 1 0 0 34 := P (by decide)
lemma m3s : M 3 2 3 0 0 3 2 1 0 0 34 := I 0 0 0 m3r (N 1 1 0 34 oe)
lemma m3t : M 3 4 3 0 2 3 4 1 0 0 34 := J 3 0 0 m3s (N 1 0 2 34 (U og))
lemma m3u : M 3 4 5 0 6 3 4 1 0 0 32 := K 4 0 0 m3q m3t
lemma m3v : M 7 4 5 3 3 3 11 1 0 0 32 := I 3 0 3 m3u (N 1 3 0 32 (U o7l))
lemma m3w : M 7 9 5 6 13 0 20 1 0 0 32 := J 0 3 3 m3v (N 1 0 4 32 (U (V o7n)))
lemma m3x : M 7 9 10 12 17 7 14 1 0 0 27 := K 14 6 6 m3n m3w
lemma m3y : M 15 9 10 20 9 15 42 1 0 0 27 := I 9 12 8 m3x (N 1 7 0 27 o7y)
lemma m3z : M 15 9 19 35 17 36 27 1 0 0 18 := K 27 15 20 m3f m3y
lemma m40 : M 15 19 19 71 36 0 64 1 0 0 18 := J 0 35 36 m3z (N 1 0 9 18 (U o93))
lemma m41 : M 15 19 37 135 73 0 0 1 0 0 0 := K 0 64 71 m2w m40
lemma m42 : M 2 1 2 0 0 1 0 0 0 0 0 := Q (by decide)
lemma m43 : M 2 1 2 0 0 1 0 0 0 1 0 := Q (by decide)
lemma m44 : M 2 2 2 0 0 1 0 0 0 0 0 := J 1 0 0 m42 m43
lemma m45 : M 2 2 4 0 2 3 0 0 0 0 0 := K 0 0 0 m44 (N 0 0 0 2 (V (U o2)))
lemma m46 : M 2 4 4 0 3 3 2 0 0 0 0 := J 3 0 0 m45 (N 0 0 2 0 o4p)
lemma m47 : M 2 2 1 0 0 0 2 0 2 0 0 := R (by decide)
lemma m48 : M 2 2 1 0 0 0 2 0 2 0 1 := R (by decide)
lemma m49 : M 2 2 2 0 0 0 2 0 2 0 0 := K 2 0 0 m47 m48
lemma m4a : M 2 2 4 1 0 1 1 0 2 0 0 := K 1 0 1 m49 (N 0 2 0 2 o8)
lemma m4b : M 2 4 4 1 2 1 3 0 2 0 0 := J 1 1 0 m4a (N 0 2 2 0 ok)
lemma m4c : M 4 4 4 1 2 4 5 0 0 0 0 := I 2 0 1 m46 m4b
lemma m4d : M 2 2 1 0 0 0 2 0 4 0 0 := R (by decide)
lemma m4e : M 2 2 1 0 0 0 2 0 4 0 1 := R (by decide)
lemma m4f : M 2 2 2 0 0 0 2 0 4 0 0 := K 2 0 0 m4d m4e
lemma m4g : M 2 4 2 0 2 0 4 0 4 0 0 := J 0 0 0 m4f (N 0 4 2 0 (U o2))
lemma m4h : M 2 2 1 0 0 0 2 0 6 0 0 := R (by decide)
lemma m4i : M 2 2 1 0 0 0 2 0 6 0 1 := R (by decide)
lemma m4j : M 2 2 2 0 0 0 2 0 6 0 0 := K 2 0 0 m4h m4i
lemma m4k : M 2 4 2 0 2 0 4 0 6 0 0 := J 0 0 0 m4j (N 0 6 2 0 (U o2))
lemma m4l : M 4 4 2 0 2 0 8 0 4 0 0 := I 2 0 0 m4g m4k
lemma m4m : M 4 4 4 0 3 3 8 0 4 0 0 := K 8 0 0 m4l (N 0 4 0 2 (V (U o3e)))
lemma m4n : M 8 4 4 1 2 7 13 0 0 0 0 := I 2 1 0 m4c m4m
lemma m4o : M 8 4 9 4 4 18 10 0 0 0 0 := K 10 1 3 m4n (N 0 0 0 4 (U (V o94)))
lemma m4p : M 8 9 9 9 9 13 25 0 0 0 0 := J 13 4 5 m4o (N 0 0 4 0 (U o9i))
lemma m4q : M 8 9 18 17 30 19 17 0 0 0 0 := K 17 9 8 m4p (N 0 0 0 9 oa2)
lemma m4r : M 8 19 18 36 63 0 37 0 0 0 0 := J 0 17 19 m4q (N 0 0 9 0 oan)
lemma m4s : M 8 19 37 73 135 0 0 0 0 0 0 := K 0 36 37 m4r (N 0 0 0 18 obp)
lemma leaf77 : Aug 19 23 37 210 0 0 0 := (U (combine (by decide) m41 m4s))
lemma obq : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V oe) (V o1h)
lemma obr : Aug 4 4 4 0 3 3 10 := Z 10 0 0 (U (V (U o1r))) (V (U o1r))
lemma obs : Aug 4 4 6 2 5 7 4 := Z 4 1 1 (V (U op)) (V (U o2k))
lemma obt : Aug 3 4 6 0 12 3 4 := Z 4 0 0 (V (U o1n)) o1o
lemma obu : Aug 3 4 6 2 10 2 2 := Z 2 1 1 (V (U o1d)) (V (U o1d))
lemma obv : Aug 4 6 6 2 5 6 10 := Z 10 0 2 (V (U obt)) (V (U obu))
lemma obw : Aug 3 4 5 0 6 3 6 := Y 3 0 0 (U o5v) obe
lemma obx : Aug 4 5 7 2 6 12 4 := Z 4 0 2 (V (U obw)) (V o74)
lemma oby : Aug 3 4 5 1 3 4 5 := Y 4 0 1 (U o97) (U o14)
lemma obz : Aug 1 4 4 0 12 0 1 := matrix_leaf (by decide)
lemma oc0 : Aug 2 4 4 0 12 0 2 := X 12 0 0 obz obz
lemma oc1 : Aug 2 4 4 0 12 1 1 := X 12 0 0 (V obz) obz
lemma oc2 : Aug 3 4 4 0 12 1 2 := X 12 0 0 obz oc1
lemma oc3 : Aug 4 4 5 0 1 4 12 := Z 12 0 0 (V (U oc0)) (V (U oc2))
lemma oc4 : Aug 4 5 7 1 5 17 3 := Z 3 1 0 (V (U oby)) (V oc3)
lemma oc5 : Aug 4 5 7 2 4 8 8 := Z 8 1 1 (V (U o7g)) (V o95)
lemma oc6 : Aug 5 7 8 3 25 11 3 := Z 3 1 2 (V (U oc4)) (V (U oc5))
lemma oc7 : Aug 1 4 5 0 5 0 3 := matrix_leaf (by decide)
lemma oc8 : Aug 2 2 5 1 2 2 1 := Z 1 0 1 o9 ob
lemma oc9 : Aug 2 4 5 1 4 2 3 := Y 2 0 1 ou oc8
lemma oca : Aug 3 4 5 1 4 2 6 := X 4 0 1 oc7 oc9
lemma ocb : Aug 3 3 4 0 4 4 3 := X 4 0 0 o2g o1n
lemma occ : Aug 3 4 5 0 8 4 4 := Z 4 0 0 (V (U o1n)) (V ocb)
lemma ocd : Aug 4 5 6 1 5 9 7 := Z 7 0 1 (V (U occ)) (V (U o1e))
lemma oce : Aug 1 4 5 0 4 4 0 := matrix_leaf (by decide)
lemma ocf : Aug 2 4 5 0 4 3 4 := Y 3 0 0 ou ou
lemma ocg : Aug 3 4 5 0 4 7 4 := X 4 0 0 oce ocf
lemma och : Aug 4 5 7 1 10 13 3 := Z 3 0 1 (V (U ocg)) (V o1u)
lemma oci : Aug 4 5 7 2 9 11 3 := Z 3 1 1 (V (U oca)) (V (U o5r))
lemma ocj : Aug 5 7 8 3 24 6 8 := Z 8 1 2 (V (U och)) (V (U oci))
lemma ock : Aug 4 5 7 1 3 13 7 := Z 7 1 0 (V (U o1e)) (V oar)
lemma ocl : Aug 1 2 3 0 2 2 0 := matrix_leaf (by decide)
lemma ocm : Aug 2 3 3 2 3 0 0 := Z 0 0 2 (V (U ocl)) (V (U o36))
lemma ocn : Aug 3 3 5 2 1 3 3 := Z 3 2 0 (V (U ocm)) o6a
lemma oco : Aug 3 4 5 2 7 1 3 := Y 1 0 2 (U o5v) (U ocn)
lemma ocp : Aug 4 5 7 2 2 11 7 := Z 7 2 0 (V (U oco)) (V o3g)
lemma ocq : Aug 5 7 8 3 24 14 1 := Z 1 1 2 (V (U ock)) (V (U ocp))
lemma ocr : Aug 7 8 10 6 20 9 21 := Z 21 3 3 (V (U ocj)) (V (U ocq))
lemma ocs : Aug 2 2 3 0 0 6 0 := X 0 0 0 od od
lemma oct : Aug 2 3 4 0 9 2 0 := Z 0 0 0 (V (U oe)) (V (U ocs))
lemma ocu : Aug 3 3 4 0 3 9 0 := X 3 0 0 o4j o4k
lemma ocv : Aug 3 4 5 0 5 0 9 := Z 9 0 0 (V (U oct)) (V ocu)
lemma ocw : Aug 4 5 6 1 7 11 4 := Z 4 0 1 (V (U ocv)) (V (U o5q))
lemma ocx : Aug 1 4 6 0 12 0 2 := matrix_leaf (by decide)
lemma ocy : Aug 2 4 6 0 12 0 4 := X 12 0 0 ocx ocx
lemma ocz : Aug 4 5 6 1 4 11 6 := Y 11 0 1 (U ocy) (U o8s)
lemma od0 : Aug 4 5 6 2 3 8 7 := Z 7 1 1 (V (U o8c)) (V oq)
lemma od1 : Aug 5 6 8 3 19 13 2 := Z 2 1 2 (V (U ocz)) (V (U od0))
lemma od2 : Aug 1 2 4 0 3 1 1 := matrix_leaf (by decide)
lemma od3 : Aug 2 3 4 0 2 3 3 := Y 3 0 0 (U od2) o4p
lemma od4 : Aug 3 4 4 0 7 2 5 := Y 2 0 0 (U od3) (U o27)
lemma od5 : Aug 4 4 5 1 3 7 6 := Z 6 1 0 (V (U o6y)) (V (U od4))
lemma od6 : Aug 4 5 7 2 4 11 6 := Z 6 1 1 (V (U o1e)) (V od5)
lemma od7 : Aug 4 5 7 1 8 9 7 := Z 7 0 1 (V (U occ)) (V o5r)
lemma od8 : Aug 4 5 7 2 7 14 2 := Z 2 1 1 (V (U oby)) (V o1u)
lemma od9 : Aug 5 7 8 3 23 9 6 := Z 6 1 2 (V (U od7)) (V (U od8))
lemma oda : Aug 5 6 8 3 19 9 5 := Z 5 1 2 (V (U ocw)) (V (U oaj))
lemma odb : Aug 6 8 10 6 18 10 16 := Z 16 3 3 (V (U oda)) (V (U oda))
lemma odc : Aug 7 8 10 6 18 12 20 := Z 20 3 3 (V (U od9)) (V (U od9))
lemma odd : Aug 8 10 13 12 22 36 12 := Z 12 6 6 (V (U odb)) (V (U odc))
lemma ode : Aug 2 2 3 0 2 4 0 := X 2 0 0 ocl ocl
lemma odf : Aug 4 4 6 1 6 9 4 := Z 4 1 0 (V (U o59)) (V o8w)
lemma odg : Aug 4 5 6 2 4 12 3 := Z 3 1 1 (V (U oca)) (V (U oca))
lemma odh : Aug 4 4 7 1 5 11 5 := Z 5 1 0 (V (U op)) (V o8p)
lemma odi : Aug 3 4 4 0 4 2 7 := X 4 0 0 o1x o1w
lemma odj : Aug 4 4 7 2 4 14 2 := Z 2 0 2 (V (U odi)) (V o2f)
lemma odk : Aug 4 7 8 3 25 7 3 := Z 3 1 2 (V (U odh)) (V (U odj))
lemma odl : Aug 7 8 9 6 18 6 22 := Z 22 3 3 (V (U odk)) (V (U oc6))
lemma odm : Aug 2 3 4 2 5 0 0 := Z 0 0 2 (V (U ode)) (V (U o36))
lemma odn : Aug 3 4 5 2 1 3 5 := Z 5 2 0 (V (U odm)) (V o4u)
lemma odo : Aug 4 5 6 1 8 9 5 := Z 5 0 1 (V (U obw)) (V (U o2i))
lemma odp : Aug 1 3 3 0 4 0 2 := matrix_leaf (by decide)
lemma odq : Aug 3 3 4 0 2 5 4 := Z 4 0 0 (V (U odp)) o4h
lemma odr : Aug 3 4 5 0 4 6 5 := Z 5 0 0 (V (U ol)) (V odq)
lemma ods : Aug 4 5 7 1 9 14 3 := Z 3 0 1 (V (U odr)) (V o1u)
lemma odt : Aug 1 3 5 0 6 3 0 := matrix_leaf (by decide)
lemma odu : Aug 3 3 5 0 4 6 3 := Z 3 0 0 (V (U og)) (V o4h)
lemma odv : Aug 3 4 5 0 7 6 3 := Y 6 0 0 (U odt) odu
lemma odw : Aug 4 4 5 2 2 5 6 := Z 6 0 2 (V (U o2y)) (U (V (U oat)))
lemma odx : Aug 4 5 7 2 8 9 5 := Z 5 0 2 (V (U odv)) (V odw)
lemma ody : Aug 5 7 8 3 23 8 7 := Z 7 1 2 (V (U ods)) (V (U odx))
lemma odz : Aug 7 8 10 6 17 13 20 := Z 20 3 3 (V (U ody)) (V (U od9))
lemma oe0 : Aug 4 6 8 2 18 8 5 := Z 5 1 1 (V (U odf)) (V (U odf))
lemma oe1 : Aug 3 4 5 2 4 2 4 := Z 4 1 1 (V (U o1c)) (V o1d)
lemma oe2 : Aug 4 5 6 2 5 10 4 := Z 4 0 2 (V (U obw)) (V (U oe1))
lemma oe3 : Aug 5 6 8 3 17 12 4 := Z 4 1 2 (V (U oa8)) (V (U oe2))
lemma oe4 : Aug 6 8 9 5 20 9 15 := Z 15 2 3 (V (U oe0)) (V (U oe3))
lemma oe5 : Aug 4 4 7 3 3 10 3 := Z 3 1 2 (V (U o7r)) (V o6z)
lemma oe6 : Aug 4 7 8 5 24 5 1 := Z 1 2 3 (V (U odj)) (V (U oe5))
lemma oe7 : Aug 2 3 3 0 6 0 2 := X 6 0 0 o3q o3q
lemma oe8 : Aug 3 3 5 0 1 4 6 := Z 6 0 0 (V (U oe7)) o5z
lemma oe9 : Aug 3 4 5 0 3 4 7 := Z 7 0 0 (V (U oz)) (V o4u)
lemma oea : Aug 3 5 7 0 4 13 4 := Z 4 0 0 (V oe8) (V oe9)
lemma oeb : Aug 1 3 7 0 3 6 0 := matrix_leaf (by decide)
lemma oec : Aug 2 3 7 0 3 12 0 := X 3 0 0 oeb oeb
lemma oed : Aug 3 3 4 0 2 2 6 := Z 6 0 0 (V (U o3r)) (V (U o3r))
lemma oee : Aug 3 3 7 0 3 4 6 := Z 6 0 0 o5z oed
lemma oef : Aug 3 5 7 0 16 3 6 := Y 3 0 0 (U oec) (U oee)
lemma oeg : Aug 5 5 7 1 3 15 10 := Y 15 1 0 (U o6s) (U oef)
lemma oeh : Aug 5 7 8 1 28 14 3 := Z 3 0 1 (V (U oea)) (V (U oeg))
lemma oei : Aug 7 8 9 6 19 4 23 := Z 23 5 1 (V (U oe6)) (V (U oeh))
lemma oej : Aug 8 9 13 11 13 38 14 := Z 14 5 6 (V (U oe4)) (V (U oei))
lemma oek : Aug 2 4 5 1 2 3 3 := Z 3 0 1 (V o41) (V os)
lemma oel : Aug 4 5 6 2 7 12 1 := Z 1 1 1 (V (U oek)) (V (U oba))
lemma oem : Aug 5 6 8 3 21 6 6 := Z 6 1 2 (V (U odo)) (V (U oel))
lemma oen : Aug 5 6 8 3 21 10 3 := Z 3 1 2 (V (U ocd)) (V (U odg))
lemma oeo : Aug 6 8 10 6 16 9 18 := Z 18 3 3 (V (U oem)) (V (U oen))
lemma oep : Aug 4 5 5 0 10 3 9 := X 10 0 0 o82 obg
lemma oeq : Aug 4 5 7 1 13 12 2 := Z 2 1 0 (V (U oek)) (V oep)
lemma oer : Aug 4 5 7 2 12 10 2 := Z 2 1 1 (V (U oby)) (V (U oq))
lemma oes : Aug 5 7 8 3 22 4 11 := Z 11 1 2 (V (U oeq)) (V (U oer))
lemma oet : Aug 2 4 4 1 6 0 3 := Z 3 0 1 (V oh) (V on)
lemma oeu : Aug 2 4 7 1 12 0 3 := Z 3 0 1 (V o1b) oet
lemma oev : Aug 3 4 7 0 13 6 3 := Z 3 0 0 (V (U ocu)) (V o1z)
lemma oew : Aug 4 5 7 1 6 12 6 := Y 12 1 0 (U oeu) (U oev)
lemma oex : Aug 4 5 7 2 5 10 6 := Z 6 1 1 (V (U o1e)) (V o5r)
lemma oey : Aug 5 7 8 3 22 12 4 := Z 4 1 2 (V (U oew)) (V (U oex))
lemma oez : Aug 7 8 10 6 16 15 19 := Z 19 3 3 (V (U oes)) (V (U oey))
lemma of0 : Aug 8 10 13 12 24 37 10 := Z 10 6 6 (V (U oeo)) (V (U oez))
lemma of1 : Aug 8 13 19 23 37 24 26 := Z 26 11 12 (V oej) (V of0)
lemma of2 : Aug 2 5 5 1 5 3 3 := Z 3 0 1 (V o3i) (V o14)
lemma of3 : Aug 4 5 5 2 4 5 7 := Z 7 1 1 (V (U o8c)) (V (U o46))
lemma of4 : Aug 5 5 6 3 8 10 3 := Z 3 1 2 (V (U of2)) (V (U of3))
lemma of5 : Aug 2 3 6 1 6 3 1 := Y 3 0 1 (U o5w) oac
lemma of6 : Aug 3 3 6 0 7 7 2 := Z 2 0 0 (U (V (U o4h))) (V (U o4h))
lemma of7 : Aug 3 5 6 1 10 6 3 := Y 6 1 0 (U of5) of6
lemma of8 : Aug 2 2 6 1 3 5 0 := Y 5 0 1 (U o9m) (U o9o)
lemma of9 : Aug 2 3 6 2 3 4 0 := Y 4 1 1 (U o9o) of8
lemma ofa : Aug 3 3 6 0 5 5 4 := Z 4 0 0 (U o4h) o4h
lemma ofb : Aug 3 5 6 2 9 3 4 := Y 3 2 0 (U of9) ofa
lemma ofc : Aug 5 6 6 3 9 7 8 := Z 8 1 2 (V (U of7)) (V (U ofb))
lemma ofd : Aug 3 3 4 0 1 3 6 := Z 6 0 0 (V (U oe7)) (V (U o3r))
lemma ofe : Aug 3 4 5 0 3 9 3 := Z 3 0 0 (V (U obq)) (V ofd)
lemma off : Aug 3 4 4 2 2 1 5 := X 2 0 2 o1x o32
lemma ofg : Aug 4 4 5 2 1 11 2 := Z 2 0 2 (V (U o2w)) (V (U off))
lemma ofh : Aug 4 5 7 2 20 5 1 := Z 1 0 2 (V (U ofe)) (V (U ofg))
lemma ofi : Aug 2 4 5 0 14 3 0 := Z 0 0 0 (V (U o49)) (V o1i)
lemma ofj : Aug 2 5 7 0 22 1 3 := Z 3 0 0 (V o3s) (V ofi)
lemma ofk : Aug 3 4 4 1 9 0 3 := X 9 1 0 o1s o6o
lemma ofl : Aug 3 4 7 2 14 1 2 := Z 2 1 1 (V (U o1d)) ofk
lemma ofm : Aug 3 5 7 2 20 1 2 := Y 1 0 2 (U oeb) ofl
lemma ofn : Aug 5 5 7 2 2 20 5 := Y 20 0 2 (U ofj) (U ofm)
lemma ofo : Aug 5 7 9 4 7 6 18 := Z 18 2 2 (V (U ofh)) (V ofn)
lemma ofp : Aug 2 2 6 0 4 5 1 := Z 1 0 0 (V o9) o3c
lemma ofq : Aug 2 3 6 0 9 4 1 := Y 4 0 0 (U o5w) (U ofp)
lemma ofr : Aug 1 3 6 0 9 3 0 := matrix_leaf (by decide)
lemma ofs : Aug 2 3 6 0 9 6 0 := X 9 0 0 ofr ofr
lemma oft : Aug 3 4 6 0 10 9 1 := Y 9 0 0 (U ofq) (U ofs)
lemma ofu : Aug 4 4 4 2 0 5 6 := Z 6 0 2 (V (U o2y)) (V (U o2z))
lemma ofv : Aug 4 4 6 2 8 10 0 := Z 0 0 2 (V (U o4q)) (V (U ofu))
lemma ofw : Aug 4 6 7 2 19 1 8 := Z 8 0 2 (V (U oft)) (V (U ofv))
lemma ofx : Aug 3 3 5 0 0 5 6 := X 0 0 0 o9c o9e
lemma ofy : Aug 3 5 6 1 8 6 4 := Z 4 0 1 (V ofx) (V (U o2q))
lemma ofz : Aug 5 6 7 3 18 5 6 := Z 6 1 2 (V (U ofy)) (V (U oel))
lemma og0 : Aug 6 7 9 5 6 14 16 := Z 16 2 3 (V (U ofw)) (V (U ofz))
lemma og1 : Aug 7 9 11 9 20 34 2 := Z 2 4 5 (V (U ofo)) (V (U og0))
lemma og2 : Aug 3 5 5 1 8 2 6 := Y 2 0 1 (U o5v) oca
lemma og3 : Aug 5 5 6 2 5 11 7 := Z 7 1 1 (V (U og2)) (V (U o3k))
lemma og4 : Aug 5 6 10 4 10 14 9 := Z 9 2 2 (V og3) (V og3)
lemma og5 : Aug 1 4 6 0 8 4 0 := matrix_leaf (by decide)
lemma og6 : Aug 2 4 6 0 8 5 2 := Y 5 0 0 ofp ofp
lemma og7 : Aug 3 4 6 0 8 9 2 := X 8 0 0 og5 og6
lemma og8 : Aug 2 4 6 1 7 3 2 := Y 3 0 1 (U ofp) oac
lemma og9 : Aug 3 4 6 1 7 7 2 := X 7 0 1 og5 og8
lemma oga : Aug 4 6 6 1 16 4 7 := Z 7 0 1 (V (U og7)) (V (U og9))
lemma ogb : Aug 2 3 6 1 9 3 0 := Y 3 0 1 (U o5w) (U of8)
lemma ogc : Aug 2 6 6 2 15 1 2 := Z 2 1 1 (V of5) (V ogb)
lemma ogd : Aug 6 6 6 3 6 8 14 := Z 14 2 1 (U (V (U ogc))) (V (U oga))
lemma oge : Aug 6 6 10 4 10 15 13 := Z 13 1 3 (V (U oga)) ogd
lemma ogf : Aug 6 10 11 8 29 22 6 := Z 6 4 4 (V (U og4)) (V (U oge))
lemma ogg : Aug 1 5 7 0 20 3 0 := matrix_leaf (by decide)
lemma ogh : Aug 4 5 7 1 19 3 5 := Z 5 0 1 (V (U o5i)) (V (U o67))
lemma ogi : Aug 5 5 7 1 6 19 5 := Y 19 0 1 (U ogg) (U ogh)
lemma ogj : Aug 2 3 5 2 0 3 1 := Y 3 1 1 (U o8a) o8b
lemma ogk : Aug 2 5 5 2 5 1 3 := Z 3 0 2 (V o9b) (V ogj)
lemma ogl : Aug 5 5 7 2 4 18 5 := Z 5 2 0 (V (U ogk)) (V o6d)
lemma ogm : Aug 5 7 10 3 10 10 17 := Z 17 1 2 (V ogi) (V ogl)
lemma ogn : Aug 2 4 6 0 9 6 1 := Z 1 0 0 (V (U o4p)) (V oi)
lemma ogo : Aug 2 6 7 0 18 1 6 := Z 6 0 0 (V ofs) (V ogn)
lemma ogp : Aug 3 4 6 1 9 7 1 := Z 1 0 1 (V (U o27)) (V o7r)
lemma ogq : Aug 3 6 7 1 17 2 7 := Z 7 0 1 (V o60) (V ogp)
lemma ogr : Aug 5 6 7 1 17 3 13 := X 17 0 1 ogo ogq
lemma ogs : Aug 2 3 6 0 6 6 1 := Y 6 0 0 (U o9m) o9n
lemma ogt : Aug 3 3 6 0 6 10 1 := X 6 0 0 o9t ogs
lemma ogu : Aug 3 5 6 1 9 9 1 := Y 9 1 0 (U ogb) ogt
lemma ogv : Aug 4 5 6 1 9 7 6 := Z 6 0 1 (V (U o5t)) (V o2l)
lemma ogw : Aug 5 6 7 2 16 7 8 := Z 8 1 1 (V (U ogu)) (V (U ogv))
lemma ogx : Aug 6 7 10 3 10 21 15 := Z 15 1 2 (V (U ogr)) (V (U ogw))
lemma ogy : Aug 7 10 11 6 31 32 7 := Z 7 3 3 (V (U ogm)) (V (U ogx))
lemma ogz : Aug 10 11 13 14 54 13 23 := Z 23 8 6 (V (U ogf)) (V (U ogy))
lemma oh0 : Aug 1 2 2 0 1 0 2 := matrix_leaf (by decide)
lemma oh1 : Aug 2 2 3 1 1 3 0 := Z 0 0 1 (V (U oh0)) (V (U o8))
lemma oh2 : Aug 2 3 3 1 5 0 1 := Z 1 0 1 (V (U ocl)) (V (U oh1))
lemma oh3 : Aug 3 3 4 1 1 2 5 := Z 5 0 1 (V (U o3r)) (V (U oh2))
lemma oh4 : Aug 3 4 5 1 6 7 1 := Z 1 0 1 (V (U o27)) (V (U oh3))
lemma oh5 : Aug 4 5 6 1 13 4 6 := Z 6 0 1 (V (U odv)) (V (U oh4))
lemma oh6 : Aug 5 5 6 2 4 12 7 := Z 7 1 1 (V (U og2)) (V (U og2))
lemma oh7 : Aug 5 6 9 3 8 13 11 := Z 11 1 2 (V (U oh5)) (V oh6)
lemma oh8 : Aug 4 6 6 0 18 4 8 := Z 8 0 0 (V (U og7)) (V (U og7))
lemma oh9 : Aug 1 2 6 0 2 5 0 := matrix_leaf (by decide)
lemma oha : Aug 2 2 6 0 2 4 2 := Z 2 0 0 ot ot
lemma ohb : Aug 2 3 6 0 9 2 2 := Y 2 0 0 (U oh9) (U oha)
lemma ohc : Aug 3 3 6 0 5 9 2 := Y 9 0 0 (U ofr) (U ohb)
lemma ohd : Aug 3 5 6 0 9 9 3 := Y 9 0 0 (U ofq) ohc
lemma ohe : Aug 1 3 3 0 0 0 3 := matrix_leaf (by decide)
lemma ohf : Aug 2 3 3 0 0 3 3 := X 0 0 0 (V ohe) ohe
lemma ohg : Aug 3 3 3 0 0 3 6 := X 0 0 0 ohe ohf
lemma ohh : Aug 3 3 6 3 2 6 0 := Z 0 0 3 (V ohg) (U (V o98))
lemma ohi : Aug 3 5 6 3 6 6 1 := Y 6 0 3 (U ofq) ohh
lemma ohj : Aug 5 6 6 3 15 4 6 := Z 6 0 3 (V (U ohd)) (V (U ohi))
lemma ohk : Aug 6 6 9 3 8 14 15 := Z 15 0 3 (V (U oh8)) (V (U ohj))
lemma ohl : Aug 6 9 11 6 27 26 5 := Z 5 3 3 (V (U oh7)) (V (U ohk))
lemma ohm : Aug 4 5 7 2 16 4 4 := Z 4 1 1 (V (U o2i)) (V (U o67))
lemma ohn : Aug 2 5 7 1 17 2 2 := Z 2 0 1 (V o3s) (V ob4)
lemma oho : Aug 3 5 7 1 17 4 3 := Z 3 0 1 (V (U odu)) (V o7u)
lemma ohp : Aug 5 5 7 2 6 16 5 := Y 16 1 1 (U ohn) (U oho)
lemma ohq : Aug 5 7 9 4 10 9 14 := Z 14 2 2 (V (U ohm)) (V ohp)
lemma ohr : Aug 2 4 4 1 2 2 3 := Y 2 0 1 o4p oa
lemma ohs : Aug 4 4 6 1 9 9 2 := Z 2 1 0 (U (V (U ohr))) (V (U o8p))
lemma oht : Aug 4 6 7 2 16 3 8 := Z 8 1 1 (V (U ogp)) (V ohs)
lemma ohu : Aug 6 7 9 4 10 16 14 := Z 14 2 2 (V (U oht)) (V (U ogw))
lemma ohv : Aug 7 9 11 8 25 28 6 := Z 6 4 4 (V (U ohq)) (V (U ohu))
lemma ohw : Aug 9 11 13 14 54 11 19 := Z 19 6 8 (V (U ohl)) (V (U ohv))
lemma ohx : Aug 2 2 5 2 1 2 0 := Z 0 1 1 o8 ob
lemma ohy : Aug 2 3 5 2 4 2 0 := Y 2 0 2 (U o12) ohx
lemma ohz : Aug 3 3 5 2 4 5 0 := X 4 0 2 odt ohy
lemma oi0 : Aug 3 5 5 2 6 2 5 := Z 5 0 2 (V (U o53)) (V ohz)
lemma oi1 : Aug 5 5 6 4 5 9 4 := Z 4 2 2 (V (U oi0)) (V (U o17))
lemma oi2 : Aug 5 6 10 7 13 7 6 := Z 6 3 4 (V of4) (V oi1)
lemma oi3 : Aug 5 6 6 2 12 6 9 := Z 9 1 1 (V (U of7)) (V (U of7))
lemma oi4 : Aug 3 3 6 0 7 9 1 := Y 9 0 0 (U ofr) (U ofq)
lemma oi5 : Aug 3 5 6 0 11 9 2 := Y 9 0 0 (U ofq) oi4
lemma oi6 : Aug 3 5 6 5 6 0 2 := Z 2 2 3 (V ohz) (V o99)
lemma oi7 : Aug 5 6 6 5 9 4 6 := Z 6 0 5 (V (U oi5)) (V (U oi6))
lemma oi8 : Aug 6 6 10 7 12 13 7 := Z 7 2 5 (V (U oi3)) (U (V (U oi7)))
lemma oi9 : Aug 6 10 11 14 19 13 6 := Z 6 7 7 (V (U oi2)) (V oi8)
lemma oia : Aug 3 5 6 0 13 9 1 := Y 9 0 0 (U ofs) oi4
lemma oib : Aug 2 4 5 0 2 4 4 := Z 4 0 0 (V o41) (V o27)
lemma oic : Aug 4 4 5 2 0 7 6 := Z 6 0 2 (V (U o2y)) (V (U o73))
lemma oid : Aug 4 5 6 2 11 10 0 := Z 0 0 2 (V (U oib)) (V (U oic))
lemma oie : Aug 5 6 7 2 19 1 11 := Z 11 0 2 (V (U oia)) (V (U oid))
lemma oif : Aug 3 5 6 0 7 9 4 := Y 9 0 0 (U ohb) ohc
lemma oig : Aug 5 6 7 2 19 8 5 := Z 5 0 2 (V (U oif)) (V (U oe2))
lemma oih : Aug 6 7 10 4 9 16 17 := Z 17 2 2 (V (U oie)) (V (U oig))
lemma oii : Aug 7 10 11 7 26 34 6 := Z 6 3 4 (V (U ogm)) (V (U oih))
lemma oij : Aug 10 11 13 21 47 12 12 := Z 12 14 7 (V (U oi9)) (V (U oii))
lemma oik : Aug 11 13 19 35 23 31 33 := Z 33 14 21 (V (U ohw)) (V (U oij))
lemma oil : Aug 11 13 20 35 25 35 33 := Z 33 14 21 (V (U ogz)) (V (U oij))
lemma oim : Aug 11 20 26 70 50 66 0 := Z 0 35 35 (V oil) (V oil)
lemma m4t : M 2 2 1 0 0 0 1 1 0 0 0 := R (by decide)
lemma m4u : M 2 2 1 0 0 0 1 1 0 0 1 := R (by decide)
lemma m4v : M 2 2 2 0 0 0 1 1 0 0 0 := K 1 0 0 m4t m4u
lemma m4w : M 2 1 2 0 0 0 1 1 0 2 0 := Q (by decide)
lemma m4x : M 2 3 2 0 0 0 2 1 0 0 0 := J 0 0 0 m4v m4w
lemma m4y : M 2 1 2 0 0 0 1 1 0 0 2 := Q (by decide)
lemma m4z : M 1 2 2 0 2 0 0 1 0 1 2 := P (by decide)
lemma m50 : M 2 2 2 0 2 0 1 1 0 1 2 := I 2 0 0 m4z (N 1 1 1 2 o6)
lemma m51 : M 2 3 2 0 2 0 2 1 0 0 2 := J 0 0 0 m4y m50
lemma m52 : M 2 3 4 0 2 0 2 1 0 0 0 := K 2 0 0 m4x m51
lemma m53 : M 2 1 2 0 0 2 0 1 2 0 0 := Q (by decide)
lemma m54 : M 2 1 2 0 0 2 0 1 2 1 0 := Q (by decide)
lemma m55 : M 2 2 2 0 0 2 1 1 2 1 0 := J 2 0 0 m54 (N 1 2 2 0 (U o6))
lemma m56 : M 2 3 2 0 0 2 1 1 2 0 0 := J 2 0 0 m53 m55
lemma m57 : M 2 3 4 0 2 4 1 1 2 0 0 := K 1 0 0 m56 (N 1 2 0 2 (V (U ot)))
lemma m58 : M 4 3 4 0 2 4 3 1 0 0 0 := I 2 0 0 m52 m57
lemma m59 : M 2 1 4 0 2 2 0 1 0 3 0 := Q (by decide)
lemma m5a : M 1 2 2 0 0 0 0 1 0 4 0 := P (by decide)
lemma m5b : M 2 2 2 0 0 0 2 1 0 4 0 := I 0 0 0 m5a (N 1 1 4 0 o1)
lemma m5c : M 2 2 4 1 0 1 1 1 0 4 0 := K 1 0 1 m5b (N 1 0 4 2 o8)
lemma m5d : M 2 3 4 1 2 1 1 1 0 3 0 := J 1 0 1 m59 m5c
lemma m5e : M 4 3 4 1 2 3 4 1 0 3 0 := I 2 1 0 m5d (N 1 2 3 0 obq)
lemma m5f : M 4 6 4 1 4 3 7 1 0 0 0 := J 3 0 1 m58 m5e
lemma m5g : M 1 2 4 0 2 2 0 1 4 0 0 := P (by decide)
lemma m5h : M 3 2 1 0 0 0 3 1 5 0 0 := R (by decide)
lemma m5i : M 3 2 1 0 0 0 3 1 5 0 1 := R (by decide)
lemma m5j : M 3 2 2 0 0 0 3 1 5 0 0 := K 3 0 0 m5h m5i
lemma m5k : M 3 2 4 1 1 0 2 1 5 0 0 := K 2 0 1 m5j (N 1 5 0 2 (U (V ob0)))
lemma m5l : M 4 2 4 1 1 2 2 1 4 0 0 := I 1 0 1 m5g m5k
lemma m5m : M 4 6 4 1 4 2 12 1 4 0 0 := J 2 1 0 m5l (N 1 4 2 0 obr)
lemma m5n : M 8 6 4 2 3 5 19 1 0 0 0 := I 3 1 1 m5f m5m
lemma m5o : M 4 2 2 0 0 3 3 1 0 0 4 := I 0 0 0 mo (N 1 1 0 4 (U (V o1h)))
lemma m5p : M 1 2 4 0 0 0 0 1 0 0 6 := P (by decide)
lemma m5q : M 4 2 4 0 0 6 3 1 0 0 6 := I 0 0 0 m5p (N 1 1 0 6 (U o1i))
lemma m5r : M 4 2 6 0 0 9 3 1 0 0 4 := K 3 0 0 m5o m5q
lemma m5s : M 4 6 6 2 5 7 7 1 0 0 4 := J 7 0 2 m5r (N 1 0 2 4 obs)
lemma m5t : M 8 6 6 4 3 13 17 1 0 0 4 := I 3 2 2 m5s (N 1 4 0 4 obv)
lemma m5u : M 8 6 10 6 6 18 15 1 0 0 0 := K 15 2 4 m5n m5t
lemma m5v : M 2 1 2 0 0 0 1 1 0 6 0 := Q (by decide)
lemma m5w : M 1 2 2 0 0 0 0 1 0 7 0 := P (by decide)
lemma m5x : M 2 2 2 0 0 0 2 1 0 7 0 := I 0 0 0 m5w (N 1 1 7 0 o1)
lemma m5y : M 2 3 2 0 0 0 3 1 0 6 0 := J 0 0 0 m5v m5x
lemma m5z : M 4 3 2 0 0 2 6 1 0 6 0 := I 0 0 0 m5y (N 1 2 6 0 (V oe))
lemma m60 : M 4 3 5 0 3 4 6 1 0 6 0 := K 6 0 0 m5z (N 1 0 6 2 (U (V o29)))
lemma m61 : M 1 2 2 0 0 0 0 1 0 9 0 := P (by decide)
lemma m62 : M 2 2 2 0 0 0 2 1 0 9 0 := I 0 0 0 m61 (N 1 1 9 0 o1)
lemma m63 : M 1 2 2 0 0 0 0 1 0 11 0 := P (by decide)
lemma m64 : M 2 2 2 0 0 0 2 1 0 11 0 := I 0 0 0 m63 (N 1 1 11 0 o1)
lemma m65 : M 2 4 2 0 0 0 4 1 0 9 0 := J 0 0 0 m62 m64
lemma m66 : M 4 4 2 0 0 2 8 1 0 9 0 := I 0 0 0 m65 (N 1 2 9 0 (V o41))
lemma m67 : M 4 4 5 2 3 2 6 1 0 9 0 := K 6 0 2 m66 (N 1 0 9 2 (U (V (U o73))))
lemma m68 : M 4 7 5 2 6 2 12 1 0 6 0 := J 2 0 2 m60 m67
lemma m69 : M 8 7 5 4 4 6 24 1 0 6 0 := I 4 2 2 m68 (N 1 4 6 0 (V obx))
lemma m6a : M 8 7 10 7 7 17 21 1 0 6 0 := K 21 4 3 m69 (N 1 0 6 5 (U (V (U oc6))))
lemma m6b : M 8 13 10 13 13 11 36 1 0 0 0 := J 11 6 7 m5u m6a
lemma m6c : M 4 1 2 0 0 2 2 1 0 0 10 := Q (by decide)
lemma m6d : M 2 2 1 0 1 0 1 1 0 1 10 := R (by decide)
lemma m6e : M 2 2 1 0 0 1 1 1 0 1 11 := R (by decide)
lemma m6f : M 2 2 2 0 1 1 1 1 0 1 10 := K 1 0 0 m6d m6e
lemma m6g : M 4 2 2 0 1 2 3 1 0 1 10 := I 1 0 0 m6f (N 1 2 1 10 o9)
lemma m6h : M 4 3 2 0 1 2 5 1 0 0 10 := J 2 0 0 m6c m6g
lemma m6i : M 4 1 3 0 0 3 2 1 0 0 12 := Q (by decide)
lemma m6j : M 2 2 1 0 0 1 1 1 0 1 12 := R (by decide)
lemma m6k : M 1 2 2 0 2 0 0 1 0 1 13 := P (by decide)
lemma m6l : M 2 2 2 1 1 0 0 1 0 1 13 := I 1 0 1 m6k (N 1 1 1 13 o7)
lemma m6m : M 2 2 3 1 1 1 0 1 0 1 12 := K 0 0 1 m6j m6l
lemma m6n : M 4 2 3 1 1 2 2 1 0 1 12 := I 1 1 0 m6m (N 1 2 1 12 (U ot))
lemma m6o : M 4 3 3 1 1 2 4 1 0 0 12 := J 2 0 1 m6i m6n
lemma m6p : M 4 3 5 1 2 4 4 1 0 0 10 := K 4 0 1 m6h m6o
lemma m6q : M 4 6 5 2 4 3 10 1 0 0 10 := J 3 1 1 m6p (N 1 0 3 10 (U oca))
lemma m6r : M 8 6 5 3 3 10 19 1 0 0 10 := I 3 2 1 m6q (N 1 4 0 10 (V ocd))
lemma m6s : M 4 1 2 0 0 2 2 1 0 0 15 := Q (by decide)
lemma m6t : M 2 2 1 0 1 0 1 1 0 1 15 := R (by decide)
lemma m6u : M 2 2 1 0 0 1 1 1 0 1 16 := R (by decide)
lemma m6v : M 2 2 2 0 1 1 1 1 0 1 15 := K 1 0 0 m6t m6u
lemma m6w : M 4 2 2 0 1 2 3 1 0 1 15 := I 1 0 0 m6v (N 1 2 1 15 o9)
lemma m6x : M 4 3 2 0 1 2 5 1 0 0 15 := J 2 0 0 m6s m6w
lemma m6y : M 4 1 3 0 0 3 2 1 0 0 17 := Q (by decide)
lemma m6z : M 2 2 1 0 0 1 1 1 0 1 17 := R (by decide)
lemma m70 : M 1 2 2 0 2 0 0 1 0 1 18 := P (by decide)
lemma m71 : M 2 2 2 1 1 0 0 1 0 1 18 := I 1 0 1 m70 (N 1 1 1 18 o7)
lemma m72 : M 2 2 3 1 1 1 0 1 0 1 17 := K 0 0 1 m6z m71
lemma m73 : M 4 2 3 1 1 2 2 1 0 1 17 := I 1 1 0 m72 (N 1 2 1 17 (U ot))
lemma m74 : M 4 3 3 1 1 2 4 1 0 0 17 := J 2 0 1 m6y m73
lemma m75 : M 4 3 5 1 2 4 4 1 0 0 15 := K 4 0 1 m6x m74
lemma m76 : M 4 6 5 2 4 3 10 1 0 0 15 := J 3 1 1 m75 (N 1 0 3 15 (U oca))
lemma m77 : M 8 6 5 3 3 10 19 1 0 0 15 := I 3 2 1 m76 (N 1 4 0 15 (V ocd))
lemma m78 : M 8 6 10 6 6 20 16 1 0 0 10 := K 16 3 3 m6r m77
lemma m79 : M 8 13 10 12 15 14 37 1 0 0 10 := J 14 6 6 m78 (N 1 0 6 10 (U ocr))
lemma m7a : M 8 13 20 25 28 25 24 1 0 0 0 := K 24 13 12 m6b m79
lemma m7b : M 1 3 3 0 3 0 0 1 0 13 0 := P (by decide)
lemma m7c : M 2 3 3 0 3 0 2 1 0 13 0 := I 3 0 0 m7b (N 1 1 13 0 of)
lemma m7d : M 4 3 3 0 3 1 5 1 0 13 0 := I 3 0 0 m7c (N 1 2 13 0 o4t)
lemma m7e : M 4 3 5 1 3 4 4 1 0 13 0 := K 4 0 1 m7d (N 1 0 13 3 (U (V (U oo))))
lemma m7f : M 1 3 3 0 3 0 0 1 0 16 0 := P (by decide)
lemma m7g : M 2 3 3 0 3 0 2 1 0 16 0 := I 3 0 0 m7f (N 1 1 16 0 of)
lemma m7h : M 4 3 3 0 3 1 5 1 0 16 0 := I 3 0 0 m7g (N 1 2 16 0 o4t)
lemma m7i : M 4 3 5 1 3 4 4 1 0 16 0 := K 4 0 1 m7h (N 1 0 16 3 (U (V (U oo))))
lemma m7j : M 4 6 5 2 6 3 8 1 0 13 0 := J 3 1 1 m7e m7i
lemma m7k : M 8 6 5 3 5 7 19 1 0 13 0 := I 5 2 1 m7j (N 1 4 13 0 (V ocw))
lemma m7l : M 8 6 10 6 7 20 16 1 0 13 0 := K 16 3 3 m7k (N 1 0 13 5 (U (V (U od1))))
lemma m7m : M 2 1 2 0 0 0 1 1 0 19 0 := Q (by decide)
lemma m7n : M 1 2 2 0 0 0 0 1 0 20 0 := P (by decide)
lemma m7o : M 2 2 2 0 0 0 2 1 0 20 0 := I 0 0 0 m7n (N 1 1 20 0 o1)
lemma m7p : M 2 3 2 0 0 0 3 1 0 19 0 := J 0 0 0 m7m m7o
lemma m7q : M 4 3 2 0 0 2 6 1 0 19 0 := I 0 0 0 m7p (N 1 2 19 0 (V oe))
lemma m7r : M 4 3 5 1 1 5 5 1 0 19 0 := K 5 0 1 m7q (N 1 0 19 2 (U (V o1d)))
lemma m7s : M 4 4 1 1 0 0 6 1 0 22 0 := R (by decide)
lemma m7t : M 1 2 2 0 0 1 0 1 0 22 1 := P (by decide)
lemma m7u : M 2 2 2 0 0 1 2 1 0 22 1 := I 0 0 0 m7t (N 1 1 22 1 o1)
lemma m7v : M 2 2 4 0 2 1 2 1 0 22 1 := K 2 0 0 m7u (N 1 0 22 3 (U o2))
lemma m7w : M 4 2 4 0 2 5 3 1 0 22 1 := I 2 0 0 m7v (N 1 2 22 1 o5)
lemma m7x : M 2 2 1 0 0 0 2 1 0 24 1 := R (by decide)
lemma m7y : M 2 2 2 0 1 0 2 1 0 24 1 := K 2 0 0 m7x (N 1 0 24 2 (U (V (U o6))))
lemma m7z : M 2 2 4 0 1 2 2 1 0 24 1 := K 2 0 0 m7y (N 1 0 24 3 o2)
lemma m80 : M 4 2 4 0 1 5 4 1 0 24 1 := I 1 0 0 m7z (N 1 2 24 1 o4p)
lemma m81 : M 4 4 4 0 3 5 7 1 0 22 1 := J 5 0 0 m7w m80
lemma m82 : M 4 4 5 1 3 5 6 1 0 22 0 := K 6 1 0 m7s m81
lemma m83 : M 4 7 5 2 4 4 11 1 0 19 0 := J 4 1 1 m7r m82
lemma m84 : M 8 7 5 4 2 10 22 1 0 19 0 := I 2 2 2 m83 (N 1 4 19 0 (V od6))
lemma m85 : M 8 7 10 7 8 19 19 1 0 19 0 := K 19 4 3 m84 (N 1 0 19 5 (U (V (U od9))))
lemma m86 : M 8 13 10 13 15 13 35 1 0 13 0 := J 13 6 7 m7l m85
lemma m87 : M 8 13 20 25 37 25 23 1 0 13 0 := K 23 13 12 m86 (N 1 0 13 10 (V odd))
lemma m88 : M 8 26 20 50 65 0 47 1 0 0 0 := J 0 25 25 m7a m87
lemma m89 : M 3 3 1 0 1 0 4 1 0 0 20 := R (by decide)
lemma m8a : M 3 3 1 0 0 1 4 1 0 0 21 := R (by decide)
lemma m8b : M 3 3 2 0 1 1 4 1 0 0 20 := K 4 0 0 m89 m8a
lemma m8c : M 1 3 2 0 2 0 0 1 0 0 22 := P (by decide)
lemma m8d : M 3 3 2 0 2 0 4 1 0 0 22 := I 2 0 0 m8c (N 1 1 0 22 (V ode))
lemma m8e : M 3 3 4 0 3 1 4 1 0 0 20 := K 4 0 0 m8b m8d
lemma m8f : M 4 3 4 0 3 4 4 1 0 0 20 := I 3 0 0 m8e (N 1 3 0 20 o4j)
lemma m8g : M 4 6 4 2 5 2 8 1 0 0 20 := J 2 0 2 m8f (N 1 0 3 20 (U o33))
lemma m8h : M 8 6 4 3 4 6 17 1 0 0 20 := I 4 2 1 m8g (N 1 4 0 20 (V odf))
lemma m8i : M 2 1 2 0 0 2 0 1 0 0 24 := Q (by decide)
lemma m8j : M 2 1 2 0 0 2 0 1 0 1 24 := Q (by decide)
lemma m8k : M 2 2 2 0 1 2 0 1 0 1 24 := J 2 0 0 m8j (N 1 0 2 24 (U (V o6)))
lemma m8l : M 2 3 2 0 1 2 0 1 0 0 24 := J 2 0 0 m8i m8k
lemma m8m : M 4 3 2 0 1 4 2 1 0 0 24 := I 1 0 0 m8l (N 1 2 0 24 (V ot))
lemma m8n : M 4 1 3 0 0 6 1 1 0 0 26 := Q (by decide)
lemma m8o : M 2 2 1 0 0 1 1 1 0 1 26 := R (by decide)
lemma m8p : M 1 2 2 0 2 0 0 1 0 1 27 := P (by decide)
lemma m8q : M 2 2 2 1 1 0 0 1 0 1 27 := I 1 0 1 m8p (N 1 1 1 27 o7)
lemma m8r : M 2 2 3 1 1 1 0 1 0 1 26 := K 0 0 1 m8o m8q
lemma m8s : M 4 2 3 1 1 5 0 1 0 1 26 := I 1 1 0 m8r (N 1 2 1 26 ode)
lemma m8t : M 4 3 3 1 1 5 1 1 0 0 26 := J 5 0 1 m8n m8s
lemma m8u : M 4 3 5 1 2 9 1 1 0 0 24 := K 1 0 1 m8m m8t
lemma m8v : M 4 6 5 2 4 8 4 1 0 0 24 := J 8 1 1 m8u (N 1 0 3 24 (U o7g))
lemma m8w : M 8 6 5 4 2 11 16 1 0 0 24 := I 2 2 2 m8v (N 1 4 0 24 (V odg))
lemma m8x : M 8 6 9 7 6 17 13 1 0 0 20 := K 13 3 4 m8h m8w
lemma m8y : M 8 13 9 13 12 11 35 1 0 0 20 := J 11 7 6 m8x (N 1 0 6 20 (U odl))
lemma m8z : M 4 1 2 0 0 2 2 1 0 0 29 := Q (by decide)
lemma m90 : M 2 2 1 0 1 0 1 1 0 1 29 := R (by decide)
lemma m91 : M 2 2 1 0 0 1 1 1 0 1 30 := R (by decide)
lemma m92 : M 2 2 2 0 1 1 1 1 0 1 29 := K 1 0 0 m90 m91
lemma m93 : M 4 2 2 0 1 2 3 1 0 1 29 := I 1 0 0 m92 (N 1 2 1 29 o9)
lemma m94 : M 4 3 2 0 1 2 5 1 0 0 29 := J 2 0 0 m8z m93
lemma m95 : M 2 1 3 0 0 0 1 1 0 0 31 := Q (by decide)
lemma m96 : M 2 2 1 0 1 0 1 1 0 1 31 := R (by decide)
lemma m97 : M 1 2 2 0 2 0 0 1 0 1 32 := P (by decide)
lemma m98 : M 2 2 2 0 2 0 1 1 0 1 32 := I 2 0 0 m97 (N 1 1 1 32 o6)
lemma m99 : M 2 2 3 0 3 0 1 1 0 1 31 := K 1 0 0 m96 m98
lemma m9a : M 2 3 3 0 3 0 2 1 0 0 31 := J 0 0 0 m95 m99
lemma m9b : M 4 3 3 0 3 1 5 1 0 0 31 := I 3 0 0 m9a (N 1 2 0 31 o4t)
lemma m9c : M 4 3 5 0 4 3 5 1 0 0 29 := K 5 0 0 m94 m9b
lemma m9d : M 4 6 5 2 7 1 10 1 0 0 29 := J 1 0 2 m9c (N 1 0 3 29 (U odn))
lemma m9e : M 8 6 5 3 6 6 19 1 0 0 29 := I 6 2 1 m9d (N 1 4 0 29 (V odo))
lemma m9f : M 1 4 2 0 0 0 2 1 0 0 34 := P (by decide)
lemma m9g : M 4 4 2 0 0 3 8 1 0 0 34 := I 0 0 0 m9f (N 1 1 0 34 (V (U o1i)))
lemma m9h : M 4 4 1 1 0 0 7 1 0 0 36 := R (by decide)
lemma m9i : M 1 4 2 0 0 0 2 1 0 0 37 := P (by decide)
lemma m9j : M 4 4 2 0 0 3 8 1 0 0 37 := I 0 0 0 m9i (N 1 1 0 37 (V (U o1i)))
lemma m9k : M 4 4 3 1 0 3 7 1 0 0 36 := K 7 1 0 m9h m9j
lemma m9l : M 4 4 5 1 0 6 7 1 0 0 34 := K 7 0 1 m9g m9k
lemma m9m : M 4 6 5 1 4 6 9 1 0 0 34 := J 6 1 0 m9l (N 1 0 4 34 (U o5t))
lemma m9n : M 8 6 5 2 3 12 20 1 0 0 34 := I 3 1 1 m9m (N 1 4 0 34 (V ocz))
lemma m9o : M 8 6 10 5 9 18 17 1 0 0 29 := K 17 3 2 m9e m9n
lemma m9p : M 8 13 10 11 22 12 37 1 0 0 29 := J 12 5 6 m9o (N 1 0 6 29 (U odz))
lemma m9q : M 8 13 19 24 34 23 24 1 0 0 20 := K 24 13 11 m8y m9p
lemma m9r : M 8 26 19 47 71 0 50 1 0 0 20 := J 0 24 23 m9q (N 1 0 13 20 of1)
lemma m9s : M 8 26 39 97 136 0 0 1 0 0 0 := K 0 50 47 m88 m9r
lemma m9t : M 1 3 4 1 2 0 0 0 0 0 0 := P (by decide)
lemma m9u : M 2 1 2 0 1 0 0 0 1 0 0 := Q (by decide)
lemma m9v : M 1 2 2 0 1 0 1 0 1 1 0 := P (by decide)
lemma m9w : M 1 2 2 0 1 0 1 0 2 1 0 := P (by decide)
lemma m9x : M 2 2 2 0 1 0 2 0 1 1 0 := I 1 0 0 m9v m9w
lemma m9y : M 2 3 2 0 2 0 2 0 1 0 0 := J 0 0 0 m9u m9x
lemma m9z : M 2 3 4 0 3 2 2 0 1 0 0 := K 2 0 0 m9y (N 0 1 0 2 (V ot))
lemma ma0 : M 2 1 2 0 1 0 0 0 3 0 0 := Q (by decide)
lemma ma1 : M 1 2 2 0 1 0 1 0 3 1 0 := P (by decide)
lemma ma2 : M 1 2 2 0 1 0 1 0 4 1 0 := P (by decide)
lemma ma3 : M 2 2 2 0 1 0 2 0 3 1 0 := I 1 0 0 ma1 ma2
lemma ma4 : M 2 3 2 0 2 0 2 0 3 0 0 := J 0 0 0 ma0 ma3
lemma ma5 : M 2 3 4 0 3 2 2 0 3 0 0 := K 2 0 0 ma4 (N 0 3 0 2 (V ot))
lemma ma6 : M 4 3 4 0 3 4 4 0 1 0 0 := I 3 0 0 m9z ma5
lemma ma7 : M 5 3 4 1 2 4 4 0 0 0 0 := I 2 1 0 m9t ma6
lemma ma8 : M 5 6 4 2 4 3 11 0 0 0 0 := J 3 1 1 ma7 (N 0 0 3 0 (U (V o5q)))
lemma ma9 : M 5 6 9 5 12 6 8 0 0 0 0 := K 8 2 3 ma8 (N 0 0 0 4 (V of4))
lemma maa : M 1 3 2 0 2 0 1 0 5 0 0 := P (by decide)
lemma mab : M 2 1 2 0 1 0 0 0 6 0 0 := Q (by decide)
lemma mac : M 1 2 2 0 1 0 1 0 6 1 0 := P (by decide)
lemma mad : M 1 2 2 0 1 0 1 0 7 1 0 := P (by decide)
lemma mae : M 2 2 2 0 1 0 2 0 6 1 0 := I 1 0 0 mac mad
lemma maf : M 2 3 2 0 2 0 2 0 6 0 0 := J 0 0 0 mab mae
lemma mag : M 3 3 2 0 2 0 3 0 5 0 0 := I 2 0 0 maa maf
lemma mah : M 3 3 4 0 2 4 3 0 5 0 0 := K 3 0 0 mag (N 0 5 0 2 (V (U o28)))
lemma mai : M 3 6 4 0 6 4 6 0 5 0 0 := J 4 0 0 mah (N 0 5 3 0 ocb)
lemma maj : M 1 3 2 0 2 0 1 0 8 0 0 := P (by decide)
lemma mak : M 2 1 2 0 1 0 0 0 9 0 0 := Q (by decide)
lemma mal : M 1 2 2 0 1 0 1 0 9 1 0 := P (by decide)
lemma mam : M 1 2 2 0 1 0 1 0 10 1 0 := P (by decide)
lemma man : M 2 2 2 0 1 0 2 0 9 1 0 := I 1 0 0 mal mam
lemma mao : M 2 3 2 0 2 0 2 0 9 0 0 := J 0 0 0 mak man
lemma map : M 3 3 2 0 2 0 3 0 8 0 0 := I 2 0 0 maj mao
lemma maq : M 3 3 4 0 2 4 3 0 8 0 0 := K 3 0 0 map (N 0 8 0 2 (V (U o28)))
lemma mar : M 3 6 4 0 6 4 6 0 8 0 0 := J 4 0 0 maq (N 0 8 3 0 ocb)
lemma mas : M 6 6 4 0 6 8 12 0 5 0 0 := I 6 0 0 mai mar
lemma mat : M 6 6 9 3 14 15 9 0 5 0 0 := K 9 0 3 mas (N 0 5 0 4 (U (V (U ofc))))
lemma mau : M 11 6 9 8 9 21 17 0 0 0 0 := I 9 5 3 ma9 mat
lemma mav : M 11 13 9 17 11 12 51 0 0 0 0 := J 12 8 9 mau (N 0 0 6 0 (U (V og1)))
lemma maw : M 11 13 19 31 24 35 37 0 0 0 0 := K 37 17 14 mav (N 0 0 0 9 (V (U ogz)))
lemma max : M 11 26 19 66 47 0 70 0 0 0 0 := J 0 31 35 maw (N 0 0 13 0 oik)
lemma may : M 11 26 39 136 97 0 0 0 0 0 0 := K 0 66 70 max (N 0 0 0 19 (V oim))
lemma leaf82 : Aug 19 26 39 235 0 0 0 := (combine (by decide) m9s may)
lemma oin : Aug 1 3 4 0 0 0 3 := matrix_leaf (by decide)
lemma oio : Aug 2 3 4 0 0 0 6 := X 0 0 0 oin oin
lemma oip : Aug 4 5 8 2 8 10 6 := Z 6 1 1 (V o5r) (V o5r)
lemma oiq : Aug 5 8 9 5 27 10 5 := Z 5 2 3 (V (U oip)) (V (U o9h))
lemma oir : Aug 4 5 7 1 17 6 4 := Z 4 1 0 (V (U o5q)) (V (U o20))
lemma ois : Aug 4 4 4 0 3 5 8 := Z 8 0 0 (V (U o3e)) (V (U o1m))
lemma oit : Aug 4 4 8 0 6 16 5 := Z 5 0 0 (V ois) (V ois)
lemma oiu : Aug 4 8 9 3 29 11 3 := Z 3 0 3 (V (U oit)) (V o9x)
lemma oiv : Aug 5 5 8 2 6 18 6 := Z 6 1 1 (V (U ob5)) (V (U ob5))
lemma oiw : Aug 5 8 9 4 28 13 4 := Z 4 2 2 (V (U o9z)) (V (U oiv))
lemma oix : Aug 8 9 9 7 24 7 25 := Z 25 3 4 (V (U oiu)) (V (U oiw))
lemma oiy : Aug 2 4 4 2 4 0 2 := Z 2 1 1 (V on) (V on)
lemma oiz : Aug 4 4 5 3 4 4 3 := Z 3 2 1 (U (V (U oiy))) (V (U op))
lemma oj0 : Aug 3 5 5 0 10 3 6 := X 10 0 0 o7z obg
lemma oj1 : Aug 3 4 5 4 4 2 0 := Y 2 2 2 (U ohy) (U ohy)
lemma oj2 : Aug 4 5 5 5 5 1 3 := Z 3 1 4 (V (U o25)) (V (U oj1))
lemma oj3 : Aug 5 5 7 5 6 7 5 := Z 5 0 5 (V (U oj0)) (U (V (U oj2)))
lemma oj4 : Aug 1 3 3 1 4 0 0 := matrix_leaf (by decide)
lemma oj5 : Aug 3 3 4 1 1 3 4 := Z 4 1 0 (V (U oj4)) o6a
lemma oj6 : Aug 3 4 5 1 1 8 3 := Z 3 0 1 (V (U o2h)) (V oj5)
lemma oj7 : Aug 2 5 7 0 17 3 3 := Z 3 0 0 (V o3s) (V o45)
lemma oj8 : Aug 2 3 5 0 3 8 0 := X 3 0 0 o5v o5v
lemma oj9 : Aug 3 3 5 0 3 12 0 := X 3 0 0 o5v oj8
lemma oja : Aug 3 5 7 1 16 6 2 := Z 2 0 1 (V (U oj9)) (V oca)
lemma ojb : Aug 5 5 7 1 9 16 5 := Y 16 0 1 (U oj7) (U oja)
lemma ojc : Aug 4 4 5 0 7 8 4 := Z 4 0 0 (V (U o1y)) (V (U o8k))
lemma ojd : Aug 4 5 7 0 14 7 7 := Z 7 0 0 (V (U odv)) (V (U ojc))
lemma oje : Aug 2 5 5 1 10 1 3 := Z 3 0 1 (V (U o24)) (V o14)
lemma ojf : Aug 5 5 5 0 4 10 11 := Y 10 0 0 (U o80) (U o81)
lemma ojg : Aug 5 5 7 1 5 13 10 := Z 10 1 0 (V (U oje)) ojf
lemma ojh : Aug 5 7 9 1 12 17 13 := Z 13 0 1 (V (U ojd)) (V ojg)
lemma oji : Aug 2 5 5 1 10 0 4 := Z 4 0 1 (V o9b) (V o6q)
lemma ojj : Aug 5 5 7 1 4 14 10 := Z 10 1 0 (V (U oji)) ojf
lemma ojk : Aug 5 7 9 2 11 15 13 := Z 13 1 1 (V (U o5j)) (V ojj)
lemma ojl : Aug 7 9 10 3 32 26 10 := Z 10 1 2 (V (U ojh)) (V (U ojk))
lemma ojm : Aug 4 4 5 0 6 14 0 := Z 0 0 0 (V (U o4a)) (V (U o43))
lemma ojn : Aug 4 5 8 0 23 4 6 := Z 6 0 0 (V (U o8l)) (V (U ojm))
lemma ojo : Aug 2 3 3 1 0 2 2 := Y 2 0 1 (U o4s) ob0
lemma ojp : Aug 3 3 5 1 5 7 0 := Z 0 1 0 (V (U ojo)) (V (U o6a))
lemma ojq : Aug 3 5 5 1 8 1 7 := Z 7 0 1 (V (U o3s)) (V ojp)
lemma ojr : Aug 5 5 8 1 2 22 8 := Z 8 1 0 (V (U ojq)) (V o3v)
lemma ojs : Aug 5 8 9 1 6 14 22 := Z 22 0 1 (V (U ojn)) (V ojr)
lemma ojt : Aug 3 5 8 1 18 4 4 := Z 4 0 1 (V o2a) (V o46)
lemma oju : Aug 4 5 6 0 15 0 10 := Z 10 0 0 (V (U o6r)) (V o44)
lemma ojv : Aug 2 4 6 2 0 4 2 := Z 2 1 1 (V ob1) (V ob1)
lemma ojw : Aug 3 4 6 0 2 9 5 := Y 9 0 0 (U o1j) (U ohb)
lemma ojx : Aug 4 5 6 2 13 0 7 := Y 0 2 0 (U ojv) (U ojw)
lemma ojy : Aug 5 6 8 2 0 17 13 := Z 13 0 2 (V (U oju)) (V (U ojx))
lemma ojz : Aug 5 8 9 3 4 17 16 := Z 16 1 2 (V (U ojt)) (V ojy)
lemma ok0 : Aug 8 9 10 4 31 38 3 := Z 3 1 3 (V (U ojs)) (V (U ojz))
lemma ok1 : Aug 9 10 15 7 64 13 28 := Z 28 3 4 (V (U ojl)) (V (U ok0))
lemma ok2 : Aug 4 4 4 2 2 3 6 := Z 6 0 2 (V (U o1m)) (V (U o2z))
lemma ok3 : Aug 4 5 7 2 15 2 6 := Z 6 1 1 (V (U o2s)) (V (U o6g))
lemma ok4 : Aug 2 4 4 2 4 1 1 := Y 1 1 1 oa (U on)
lemma ok5 : Aug 4 4 4 2 3 4 4 := Z 4 0 2 (V (U o2j)) (V (U ok4))
lemma ok6 : Aug 4 4 8 4 8 8 1 := Z 1 2 2 (V (U ok5)) (V (U ok5))
lemma ok7 : Aug 4 5 8 4 13 8 1 := Z 1 2 2 (V (U o74)) (V (U o11))
lemma ok8 : Aug 4 8 9 8 21 2 4 := Z 4 4 4 (V ok6) (V ok7)
lemma ok9 : Aug 4 5 8 2 7 14 4 := Z 4 1 1 (V o6p) (V (U o2l))
lemma oka : Aug 2 5 5 2 10 0 2 := Z 2 0 2 (V (U o24)) (V ohy)
lemma okb : Aug 2 5 6 0 11 4 3 := Z 3 0 0 (V ou) (V o45)
lemma okc : Aug 2 3 6 1 0 5 2 := Y 5 0 1 (U o9l) o9p
lemma okd : Aug 3 3 6 0 1 5 6 := Z 6 0 0 ohg o5z
lemma oke : Aug 3 5 6 1 10 0 8 := Y 0 1 0 (U okc) (U okd)
lemma okf : Aug 5 5 6 1 4 10 11 := Y 10 0 1 (U okb) (U oke)
lemma okg : Aug 5 5 8 3 6 10 9 := Z 9 2 1 (U (V (U oka))) okf
lemma okh : Aug 5 8 9 5 24 13 4 := Z 4 2 3 (V (U ok9)) (V (U okg))
lemma oki : Aug 8 9 9 13 15 8 16 := Z 16 8 5 (V (U ok8)) (V (U okh))
lemma okj : Aug 5 7 9 3 12 9 15 := Z 15 1 2 (V (U oir)) (V ohp)
lemma okk : Aug 4 4 5 2 2 10 2 := Z 2 0 2 (V (U o2w)) (V (U o33))
lemma okl : Aug 4 5 7 2 17 6 2 := Z 2 0 2 (V (U ocg)) (V (U okk))
lemma okm : Aug 2 3 5 0 12 2 0 := Z 0 0 0 (V (U ocs)) (V oe7)
lemma okn : Aug 2 5 7 1 18 3 1 := Z 1 0 1 (V okm) (V oai)
lemma oko : Aug 3 5 7 1 18 2 4 := Z 4 1 0 (V (U o2q)) (V o2a)
lemma okp : Aug 5 5 7 2 5 17 5 := Y 17 1 1 (U okn) (U oko)
lemma okq : Aug 5 7 9 4 11 7 15 := Z 15 2 2 (V (U okl)) (V okp)
lemma okr : Aug 7 9 10 7 16 30 8 := Z 8 3 4 (V (U okj)) (V (U okq))
lemma oks : Aug 2 4 8 0 12 10 0 := Z 0 0 0 (V o7q) (V o7q)
lemma okt : Aug 1 4 8 0 12 5 0 := matrix_leaf (by decide)
lemma oku : Aug 2 4 8 0 12 8 1 := Z 1 0 0 (V oi) (V oi)
lemma okv : Aug 3 4 8 0 12 13 1 := X 12 0 0 okt oku
lemma okw : Aug 4 5 8 0 23 12 1 := Y 12 0 0 (U oks) (U okv)
lemma okx : Aug 4 5 5 2 4 2 10 := Z 10 1 1 (V (U o66)) (V (U o7u))
lemma oky : Aug 4 5 5 2 4 3 9 := Y 3 1 1 (U oc9) (U oca)
lemma okz : Aug 5 5 8 4 5 19 2 := Z 2 2 2 (V (U okx)) (V (U oky))
lemma ol0 : Aug 5 8 9 4 17 3 19 := Z 19 0 4 (V (U okw)) (V okz)
lemma ol1 : Aug 4 5 8 2 13 6 6 := Z 6 1 1 (V o5r) (V (U o6g))
lemma ol2 : Aug 4 5 5 1 7 6 6 := Z 6 1 0 (V (U oai)) (V (U odv))
lemma ol3 : Aug 5 5 8 2 11 13 6 := Z 6 1 1 (V (U o1f)) (V (U ol2))
lemma ol4 : Aug 5 8 9 4 17 12 11 := Z 11 2 2 (V (U ol1)) (V ol3)
lemma ol5 : Aug 8 9 10 8 15 30 13 := Z 13 4 4 (V (U ol0)) (V (U ol4))
lemma ol6 : Aug 9 10 15 15 60 21 8 := Z 8 7 8 (V (U okr)) (V (U ol5))
lemma ol7 : Aug 3 4 4 0 8 0 6 := X 8 0 0 o1l o2y
lemma ol8 : Aug 3 4 5 0 8 9 0 := X 8 0 0 o18 o19
lemma ol9 : Aug 4 5 7 1 18 1 7 := Z 7 0 1 (V (U ol8)) (V (U o6g))
lemma ola : Aug 5 7 7 2 3 11 17 := Z 17 1 1 (V (U oko)) (V (U ol9))
lemma olb : Aug 5 8 9 4 26 12 6 := Z 6 2 2 (V (U oip)) (V (U o6j))
lemma olc : Aug 8 9 10 8 24 12 22 := Z 22 4 4 (V (U olb)) (V (U olb))
lemma old : Aug 5 7 10 3 30 10 7 := Z 7 1 2 (V (U ojb)) (V (U o63))
lemma ole : Aug 3 4 5 0 10 0 6 := X 10 0 0 o7e o7f
lemma olf : Aug 4 5 7 1 2 11 9 := Z 9 0 1 (V (U ole)) (V o95)
lemma olg : Aug 5 7 10 3 30 20 0 := Z 0 1 2 (V (U olf)) (V oie)
lemma olh : Aug 7 10 10 6 30 7 27 := Z 27 3 3 (V (U old)) (V (U olg))
lemma oli : Aug 5 5 8 2 4 12 11 := Z 11 1 1 (V (U o7m)) (V (U o7m))
lemma olj : Aug 5 5 8 2 4 20 6 := Z 6 1 1 (V (U ob3)) (V (U ob3))
lemma olk : Aug 5 8 10 4 32 17 2 := Z 2 2 2 (V (U oli)) (V (U olj))
lemma oll : Aug 5 5 8 2 9 15 6 := Z 6 1 1 (V (U o47)) (V (U o1f))
lemma olm : Aug 5 8 10 5 31 10 6 := Z 6 2 3 (V (U oll)) (V (U obj))
lemma oln : Aug 8 10 10 9 27 8 27 := Z 27 4 5 (V (U olk)) (V (U olm))
lemma olo : Aug 10 10 15 15 15 54 21 := Z 21 6 9 (V (U olh)) (V (U oln))
lemma olp : Aug 5 7 9 4 26 13 2 := Z 2 2 2 (V (U oc5)) (V (U ogl))
lemma olq : Aug 4 5 8 2 20 2 5 := Z 5 1 1 (V (U o4w)) (V (U o4w))
lemma olr : Aug 4 5 8 1 5 17 5 := Z 5 0 1 (V o1p) (V o6p)
lemma ols : Aug 5 8 9 2 36 13 4 := Z 4 1 1 (V (U olr)) (V (U o2c))
lemma olt : Aug 4 7 9 3 27 9 3 := Z 3 1 2 (V (U odh)) (V ohm)
lemma olu : Aug 4 5 7 1 11 15 1 := Z 1 0 1 (V (U oib)) (V o7v)
lemma olv : Aug 5 5 7 2 10 12 5 := Z 5 2 0 (V (U o76)) (V (U obi))
lemma olw : Aug 5 7 9 3 27 6 9 := Z 9 1 2 (V (U olu)) (V (U olv))
lemma olx : Aug 7 9 9 6 15 12 24 := Z 24 3 3 (V (U olt)) (V (U olw))
lemma oly : Aug 4 4 4 0 2 4 10 := Z 10 0 0 (V (U o1r)) (V (U o1r))
lemma olz : Aug 4 4 4 0 2 6 8 := Z 8 0 0 (V (U o2y)) (V (U o1m))
lemma om0 : Aug 4 4 8 0 10 18 2 := Z 2 0 0 (V (U oly)) (V (U olz))
lemma om1 : Aug 2 4 5 0 4 8 0 := X 4 0 0 oce oce
lemma om2 : Aug 4 4 5 0 4 11 4 := X 4 0 0 ocf om1
lemma om3 : Aug 4 5 8 1 19 9 3 := Z 3 0 1 (V (U om2)) (V (U oq))
lemma om4 : Aug 4 8 9 1 37 5 9 := Z 9 0 1 (V (U om0)) (V om3)
lemma om5 : Aug 8 9 9 3 18 13 35 := Z 35 1 2 (V (U om4)) (V (U ols))
lemma om6 : Aug 9 9 15 9 25 59 12 := Z 12 6 3 (V (U olx)) (V (U om5))
lemma om7 : Aug 4 5 7 0 15 2 10 := Z 10 0 0 (V (U o2a)) (V o44)
lemma om8 : Aug 5 7 9 3 9 15 12 := Z 12 0 3 (V (U om7)) (V o48)
lemma om9 : Aug 2 3 5 0 6 6 0 := X 6 0 0 odt odt
lemma oma : Aug 3 4 5 2 8 4 0 := Y 4 0 2 (U om9) (U ohy)
lemma omb : Aug 4 5 7 2 14 0 8 := Z 8 2 0 (V (U oma)) (V o44)
lemma omc : Aug 5 7 9 4 8 13 12 := Z 12 2 2 (V (U omb)) (V o63)
lemma omd : Aug 7 9 10 7 28 24 5 := Z 5 3 4 (V (U om8)) (V (U omc))
lemma ome : Aug 4 5 5 0 15 3 5 := X 15 0 0 o3t o54
lemma omf : Aug 4 5 8 1 22 5 4 := Z 4 1 0 (V (U o5q)) ome
lemma omg : Aug 5 5 8 2 3 21 6 := Z 6 1 1 (V (U o7v)) (V (U ob3))
lemma omh : Aug 5 8 9 3 8 10 20 := Z 20 1 2 (V (U omf)) (V omg)
lemma omi : Aug 4 5 8 1 14 5 8 := Z 8 1 0 (V (U o46)) oep
lemma omj : Aug 5 8 9 3 8 19 12 := Z 12 1 2 (V (U omi)) (V oaw)
lemma omk : Aug 8 9 10 6 29 32 5 := Z 5 3 3 (V (U omh)) (V (U omj))
lemma oml : Aug 9 10 15 13 56 10 22 := Z 22 7 6 (V (U omd)) (V (U omk))
lemma omm : Aug 4 5 7 2 18 8 0 := Z 0 1 1 (V (U oj6)) (V (U o7s))
lemma omn : Aug 1 5 7 0 5 6 0 := matrix_leaf (by decide)
lemma omo : Aug 4 5 7 3 2 11 5 := Z 5 1 2 (V (U o1e)) (V oau)
lemma omp : Aug 5 5 7 3 2 17 5 := X 2 0 3 omn omo
lemma omq : Aug 5 7 9 5 10 5 15 := Z 15 2 3 (V (U omm)) (V omp)
lemma omr : Aug 7 9 10 10 19 23 5 := Z 5 5 5 (V (U omq)) (V (U o2v))
lemma oms : Aug 4 5 5 2 9 3 5 := Z 5 1 1 (V (U oai)) (V (U o5l))
lemma omt : Aug 5 5 8 4 5 11 7 := Z 7 2 2 (V (U o5e)) (V (U oms))
lemma omu : Aug 5 8 9 7 12 11 8 := Z 8 3 4 (V (U oap)) (V omt)
lemma omv : Aug 8 9 10 13 16 23 6 := Z 6 6 7 (V (U o58)) (V (U omu))
lemma omw : Aug 9 10 15 23 46 11 6 := Z 6 10 13 (V (U omr)) (V (U omv))
lemma omx : Aug 10 15 18 36 21 28 33 := Z 33 13 23 (V (U oml)) (V (U omw))
lemma omy : Aug 1 4 7 0 8 5 0 := matrix_leaf (by decide)
lemma omz : Aug 3 4 7 1 7 11 1 := Z 1 0 1 (V oed) (V o7r)
lemma on0 : Aug 4 4 7 1 7 16 1 := X 7 0 1 omy omz
lemma on1 : Aug 4 5 7 2 10 6 6 := Z 6 1 1 (V (U o2s)) (V o5r)
lemma on2 : Aug 4 7 9 3 26 7 5 := Z 5 1 2 (V (U on0)) (V on1)
lemma on3 : Aug 4 4 5 0 2 13 4 := Z 4 0 0 (V (U o2w)) (V (U odi))
lemma on4 : Aug 4 5 7 1 3 6 12 := Z 12 1 0 (V (U o4m)) (V on3)
lemma on5 : Aug 5 7 9 3 26 17 1 := Z 1 1 2 (V (U on4)) (V (U ofn))
lemma on6 : Aug 7 9 9 6 24 6 23 := Z 23 3 3 (V (U on2)) (V (U on5))
lemma on7 : Aug 4 5 8 1 18 5 6 := Z 6 0 1 (V (U odv)) o7m
lemma on8 : Aug 4 8 9 1 36 10 5 := Z 5 0 1 (V (U o9j)) (V on7)
lemma on9 : Aug 4 4 5 0 0 10 8 := Z 8 0 0 (V (U o2y)) (V (U ol7))
lemma ona : Aug 4 5 8 1 2 13 9 := Z 9 0 1 (V on9) (V o95)
lemma onb : Aug 5 8 9 2 35 17 1 := Z 1 1 1 (V (U ona)) (V (U ojr))
lemma onc : Aug 8 9 9 3 27 6 34 := Z 34 1 2 (V (U on8)) (V (U onb))
lemma ond : Aug 9 9 15 9 12 57 21 := Z 21 6 3 (V (U on6)) (V (U onc))
lemma one : Aug 5 7 9 3 7 10 17 := Z 17 1 2 (V (U ogh)) (V ogl)
lemma onf : Aug 4 5 7 1 12 3 9 := Z 9 0 1 (V (U o2a)) (V o6g)
lemma ong : Aug 2 5 5 2 10 1 1 := Z 1 2 0 (V (U ohx)) (V o3s)
lemma onh : Aug 5 5 5 0 3 10 12 := Y 10 0 0 (U o82) (U oj0)
lemma oni : Aug 5 5 7 2 4 11 10 := Z 10 2 0 (V (U ong)) onh
lemma onj : Aug 5 7 9 3 7 19 10 := Z 10 1 2 (V (U onf)) (V oni)
lemma onk : Aug 7 9 10 6 29 27 4 := Z 4 3 3 (V (U one)) (V (U onj))
lemma onl : Aug 9 10 15 12 59 9 23 := Z 23 6 6 (V (U onk)) (V (U omk))
lemma onm : Aug 9 15 19 21 116 44 0 := Z 0 9 12 (V (U ond)) (V onl)
lemma onn : Aug 2 4 7 2 13 2 0 := Z 0 1 1 (V o1c) o2e
lemma ono : Aug 3 4 7 0 15 8 1 := Z 1 0 0 (V (U ofd)) (V oc2)
lemma onp : Aug 4 5 7 2 10 13 1 := Y 13 2 0 (U onn) (U ono)
lemma onq : Aug 5 5 7 3 9 10 5 := Z 5 2 1 (U (V (U o17))) (V (U o1f))
lemma onr : Aug 5 7 9 5 23 6 7 := Z 7 2 3 (V (U onp)) (V (U onq))
lemma ons : Aug 3 3 4 0 3 5 3 := Z 3 0 0 (V (U o4t)) (V (U og))
lemma ont : Aug 3 4 5 1 6 3 4 := Z 4 1 0 (V (U oo)) (V ons)
lemma onu : Aug 4 4 5 1 0 6 9 := Z 9 0 1 (V (U o6o)) (V (U ofk))
lemma onv : Aug 4 5 7 2 3 13 5 := Z 5 1 1 (V (U ont)) (V onu)
lemma onw : Aug 5 7 9 5 23 15 0 := Z 0 2 3 (V (U onv)) (V (U o2u))
lemma onx : Aug 7 9 10 10 21 7 18 := Z 18 5 5 (V (U onr)) (V (U onw))
lemma ony : Aug 4 5 8 0 5 12 10 := Z 10 0 0 (V on9) (V o20)
lemma onz : Aug 5 8 9 1 32 18 4 := Z 4 0 1 (V (U ony)) (V (U o3w))
lemma oo0 : Aug 4 5 8 5 8 9 1 := Z 1 2 3 (V o74) (V (U o39))
lemma oo1 : Aug 4 5 5 2 4 4 8 := Z 8 1 1 (V (U ob4)) (V (U o7g))
lemma oo2 : Aug 5 5 8 4 9 15 2 := Z 2 2 2 (V (U oo1)) (V (U of3))
lemma oo3 : Aug 5 8 9 9 24 3 4 := Z 4 5 4 (V (U oo0)) (V (U oo2))
lemma oo4 : Aug 8 9 10 10 21 8 23 := Z 23 1 9 (V (U onz)) (V (U oo3))
lemma oo5 : Aug 9 10 15 20 15 41 11 := Z 11 10 10 (V (U onx)) (V (U oo4))
lemma oo6 : Aug 2 3 5 0 10 0 2 := Z 2 0 0 (V (U ode)) oe7
lemma oo7 : Aug 2 4 5 0 5 0 6 := Z 6 0 0 (V o1q) (V o4k)
lemma oo8 : Aug 2 5 7 0 15 8 0 := Z 0 0 0 (V oo6) (V oo7)
lemma oo9 : Aug 3 3 5 0 6 9 0 := X 6 0 0 odt om9
lemma ooa : Aug 3 5 7 1 14 3 5 := Z 5 0 1 (V (U oo9)) (V o2i)
lemma oob : Aug 5 5 7 1 11 14 5 := Y 14 0 1 (U oo8) (U ooa)
lemma ooc : Aug 2 5 5 3 0 2 2 := Z 2 1 2 (V o8b) (V ogj)
lemma ood : Aug 5 5 7 3 9 17 0 := Z 0 3 0 (V (U ooc)) (V (U o6d))
lemma ooe : Aug 5 7 10 4 31 5 8 := Z 8 1 3 (V (U oob)) (V (U ood))
lemma oof : Aug 5 5 7 2 3 12 10 := Z 10 2 0 (V (U oka)) onh
lemma oog : Aug 3 5 7 2 19 3 1 := Z 1 0 2 (V (U oj8)) (V o2r)
lemma ooh : Aug 5 5 7 2 3 19 5 := Y 19 0 2 (U o4g) (U oog)
lemma ooi : Aug 5 7 10 4 31 15 1 := Z 1 2 2 (V (U oof)) (V (U ooh))
lemma ooj : Aug 7 10 10 8 20 9 27 := Z 27 4 4 (V (U ooe)) (V (U ooi))
lemma ook : Aug 4 4 8 0 5 19 4 := Z 4 0 0 (V oly) (V o2x)
lemma ool : Aug 2 4 4 1 0 3 3 := Z 3 0 1 (V o41) (V or)
lemma oom : Aug 4 4 4 0 1 6 9 := Y 6 0 0 (U o7q) (U oi)
lemma oon : Aug 4 4 6 1 9 12 0 := Z 0 1 0 (V (U ool)) (V (U oom))
lemma ooo : Aug 4 4 6 2 7 8 2 := Z 2 0 2 (V (U o1z)) (U (V (U o33)))
lemma oop : Aug 4 6 8 3 19 2 7 := Z 7 1 2 (V (U oon)) (V ooo)
lemma ooq : Aug 4 8 10 3 38 11 2 := Z 2 0 3 (V (U ook)) (V oop)
lemma oor : Aug 2 4 6 1 12 2 1 := Z 1 0 1 (V oz) (V o1c)
lemma oos : Aug 4 4 6 0 5 13 4 := Z 4 0 0 (V (U odi)) (V (U o1z))
lemma oot : Aug 4 6 6 1 7 5 12 := Z 12 1 0 (V (U oor)) (V oos)
lemma oou : Aug 4 6 6 1 7 6 11 := Z 11 0 1 (V (U obt)) (V (U o8s))
lemma oov : Aug 6 6 8 2 11 23 6 := Z 6 1 1 (V (U oot)) (V (U oou))
lemma oow : Aug 6 8 10 4 37 10 9 := Z 9 2 2 (V (U o8r)) (V (U oov))
lemma oox : Aug 8 10 10 7 21 11 34 := Z 34 3 4 (V (U ooq)) (V (U oow))
lemma ooy : Aug 10 10 15 15 20 61 13 := Z 13 8 7 (V (U ooj)) (V (U oox))
lemma ooz : Aug 10 15 19 35 102 24 0 := Z 0 20 15 (V (U oo5)) (V (U ooy))
lemma op0 : Aug 15 19 19 56 68 0 81 := Z 81 21 35 (V (U onm)) (V (U ooz))
lemma op1 : Aug 4 4 5 1 4 6 6 := Z 6 1 0 (U (V (U o6y))) (V (U od4))
lemma op2 : Aug 5 5 8 2 7 17 6 := Z 6 1 1 (V (U ob5)) (V (U o47))
lemma op3 : Aug 5 8 9 4 31 10 5 := Z 5 2 2 (V (U ok9)) (V (U op2))
lemma op4 : Aug 5 7 10 3 31 15 3 := Z 3 1 2 (V (U ojg)) (V (U ogl))
lemma op5 : Aug 2 4 5 0 6 2 4 := Z 4 0 0 (V o5) (V o1n)
lemma op6 : Aug 3 4 5 2 4 7 0 := Y 7 1 1 (U o2p) (U o2p)
lemma op7 : Aug 4 5 5 2 9 4 4 := Z 4 0 2 (V (U op5)) (V (U op6))
lemma op8 : Aug 5 5 8 4 7 9 7 := Z 7 2 2 (V (U oms)) (V (U op7))
lemma op9 : Aug 5 8 10 7 25 11 4 := Z 4 3 4 (V (U obj)) (V (U op8))
lemma opa : Aug 5 10 15 10 56 7 8 := Z 8 3 7 (V op4) (V op9)
lemma opb : Aug 5 7 9 2 31 11 5 := Z 5 1 1 (V (U oew)) (V (U ogi))
lemma opc : Aug 3 4 4 0 8 3 3 := Z 3 0 0 (V (U obq)) (V (U o4k))
lemma opd : Aug 4 4 5 0 5 5 8 := Z 8 0 0 (V (U o1m)) (V (U opc))
lemma ope : Aug 4 5 8 1 7 17 4 := Z 4 0 1 (V opd) (V oba)
lemma opf : Aug 5 8 9 3 35 10 5 := Z 5 1 2 (V (U ope)) (V (U oiv))
lemma opg : Aug 5 9 15 5 66 10 8 := Z 8 2 3 (V opb) (V opf)
lemma oph : Aug 5 7 10 4 29 15 2 := Z 2 2 2 (V (U oni)) (V (U ogl))
lemma opi : Aug 3 3 5 3 1 5 0 := Z 0 3 0 (V (U o8d)) (V o6a)
lemma opj : Aug 3 5 5 3 4 1 5 := Z 5 0 3 (V (U o3s)) (V opi)
lemma opk : Aug 5 5 8 3 6 18 4 := Z 4 3 0 (V (U opj)) (V o9g)
lemma opl : Aug 5 8 10 6 28 13 3 := Z 3 3 3 (V (U okg)) (V (U opk))
lemma opm : Aug 5 10 15 10 57 5 9 := Z 9 4 6 (V oph) (V opl)
lemma opn : Aug 5 15 19 15 123 17 0 := Z 0 5 10 (V opg) (V opm)
lemma maz : M 1 4 4 0 4 0 0 1 0 0 0 := P (by decide)
lemma mb0 : M 3 1 2 0 0 3 0 1 1 0 0 := Q (by decide)
lemma mb1 : M 3 1 2 0 0 3 0 1 1 1 0 := Q (by decide)
lemma mb2 : M 3 2 2 0 0 3 0 1 1 0 0 := J 3 0 0 mb0 mb1
lemma mb3 : M 3 2 4 0 2 6 0 1 1 0 0 := K 0 0 0 mb2 (N 1 1 0 2 (U (V (U oe))))
lemma mb4 : M 3 4 4 1 3 5 1 1 1 0 0 := J 5 0 1 mb3 (N 1 1 2 0 (U o1c))
lemma mb5 : M 4 4 4 1 3 5 1 1 0 0 0 := I 3 0 1 maz mb4
lemma mb6 : M 2 2 1 0 0 0 2 1 0 0 4 := R (by decide)
lemma mb7 : M 1 2 2 0 0 0 0 1 0 0 5 := P (by decide)
lemma mb8 : M 2 2 2 0 0 0 2 1 0 0 5 := I 0 0 0 mb7 (N 1 1 0 5 o1)
lemma mb9 : M 2 2 3 0 0 0 2 1 0 0 4 := K 2 0 0 mb6 mb8
lemma mba : M 2 4 3 0 6 0 2 1 0 0 4 := J 0 0 0 mb9 (N 1 0 2 4 (U ocs))
lemma mbb : M 4 4 3 0 6 3 2 1 0 0 4 := I 6 0 0 mba (N 1 2 0 4 (V o1i))
lemma mbc : M 4 4 7 1 9 8 1 1 0 0 0 := K 1 1 0 mb5 mbb
lemma mbd : M 4 2 1 0 0 2 2 1 0 4 0 := R (by decide)
lemma mbe : M 2 1 2 0 1 1 0 1 0 4 1 := Q (by decide)
lemma mbf : M 2 1 2 0 0 1 1 1 0 5 1 := Q (by decide)
lemma mbg : M 2 2 2 0 1 1 1 1 0 4 1 := J 1 0 0 mbe mbf
lemma mbh : M 4 2 2 0 1 3 2 1 0 4 1 := I 1 0 0 mbg (N 1 2 4 1 (V o9))
lemma mbi : M 4 2 3 0 1 5 2 1 0 4 0 := K 2 0 0 mbd mbh
lemma mbj : M 2 1 3 0 1 2 0 1 0 6 0 := Q (by decide)
lemma mbk : M 2 2 1 0 0 1 0 1 0 7 0 := R (by decide)
lemma mbl : M 1 2 2 0 2 0 0 1 0 7 1 := P (by decide)
lemma mbm : M 2 2 2 0 2 1 0 1 0 7 1 := I 2 0 0 mbl (N 1 1 7 1 (V o6))
lemma mbn : M 2 2 3 0 2 2 0 1 0 7 0 := K 0 0 0 mbk mbm
lemma mbo : M 2 3 3 0 3 2 0 1 0 6 0 := J 2 0 0 mbj mbn
lemma mbp : M 4 3 3 0 3 5 1 1 0 6 0 := I 3 0 0 mbo (N 1 2 6 0 (V o4t))
lemma mbq : M 4 5 3 0 4 5 3 1 0 4 0 := J 5 0 0 mbi mbp
lemma mbr : M 4 5 7 2 15 7 1 1 0 4 0 := K 1 0 2 mbq (N 1 0 4 3 (V (U ofg)))
lemma mbs : M 4 9 7 3 24 6 2 1 0 0 0 := J 6 1 2 mbc mbr
lemma mbt : M 2 2 1 0 0 0 2 1 4 0 0 := R (by decide)
lemma mbu : M 2 2 1 0 0 0 2 1 4 0 1 := R (by decide)
lemma mbv : M 2 2 2 0 0 0 2 1 4 0 0 := K 2 0 0 mbt mbu
lemma mbw : M 2 2 4 0 0 2 2 1 4 0 0 := K 2 0 0 mbv (N 1 4 0 2 o2)
lemma mbx : M 2 4 4 0 2 2 4 1 4 0 0 := J 2 0 0 mbw (N 1 4 2 0 ok)
lemma mby : M 3 2 1 0 0 0 3 1 6 0 0 := R (by decide)
lemma mbz : M 3 2 1 0 0 0 3 1 6 0 1 := R (by decide)
lemma mc0 : M 3 2 2 0 0 0 3 1 6 0 0 := K 3 0 0 mby mbz
lemma mc1 : M 3 2 4 0 2 0 3 1 6 0 0 := K 3 0 0 mc0 (N 1 6 0 2 (U (V oe)))
lemma mc2 : M 3 4 4 0 2 0 9 1 6 0 0 := J 0 0 0 mc1 (N 1 6 2 0 (U oio))
lemma mc3 : M 5 4 4 0 2 2 13 1 4 0 0 := I 2 0 0 mbx mc2
lemma mc4 : M 5 4 7 1 4 3 12 1 4 0 0 := K 12 0 1 mc3 (N 1 4 0 4 (U (V (U o4m))))
lemma mc5 : M 5 9 7 3 24 1 17 1 4 0 0 := J 1 1 2 mc4 (N 1 4 4 0 (U ofn))
lemma mc6 : M 9 9 7 6 21 7 19 1 0 0 0 := I 21 3 3 mbs mc5
lemma mc7 : M 2 4 1 0 0 1 2 1 0 0 7 := R (by decide)
lemma mc8 : M 2 4 1 0 2 0 2 1 0 0 8 := R (by decide)
lemma mc9 : M 2 4 2 0 2 1 2 1 0 0 7 := K 2 0 0 mc7 mc8
lemma mca : M 1 2 2 0 0 0 0 1 0 0 9 := P (by decide)
lemma mcb : M 2 2 2 0 0 0 2 1 0 0 9 := I 0 0 0 mca (N 1 1 0 9 o1)
lemma mcc : M 2 4 2 0 4 0 2 1 0 0 9 := J 0 0 0 mcb (N 1 0 2 9 (U (V o3o)))
lemma mcd : M 2 4 4 0 6 1 2 1 0 0 7 := K 2 0 0 mc9 mcc
lemma mce : M 4 4 4 0 6 3 5 1 0 0 7 := I 6 0 0 mcd (N 1 2 0 7 o2j)
lemma mcf : M 1 4 2 0 4 0 0 1 0 0 11 := P (by decide)
lemma mcg : M 2 4 2 1 3 0 0 1 0 0 11 := I 3 0 1 mcf (N 1 1 0 11 (V om))
lemma mch : M 2 2 2 0 0 2 0 1 0 0 13 := I 0 0 0 m21 (N 1 1 0 13 (V o1))
lemma mci : M 2 4 2 0 1 2 1 1 0 0 13 := J 2 0 0 mch (N 1 0 2 13 (V o9))
lemma mcj : M 2 4 4 1 4 2 0 1 0 0 11 := K 0 1 0 mcg mci
lemma mck : M 4 4 4 2 3 3 3 1 0 0 11 := I 3 1 1 mcj (N 1 2 0 11 o8v)
lemma mcl : M 4 4 8 2 9 6 3 1 0 0 7 := K 3 0 2 mce mck
lemma mcm : M 4 9 8 4 28 4 6 1 0 0 7 := J 4 2 2 mcl (N 1 0 4 7 oaz)
lemma mcn : M 9 9 8 9 23 9 16 1 0 0 7 := I 23 4 5 mcm (N 1 4 0 7 (V oiq))
lemma mco : M 9 9 15 15 44 16 10 1 0 0 0 := K 10 6 9 mc6 mcn
lemma mcp : M 4 1 3 0 1 4 0 1 9 0 0 := Q (by decide)
lemma mcq : M 2 1 2 0 0 2 0 1 9 1 1 := Q (by decide)
lemma mcr : M 2 3 2 1 0 1 1 1 9 1 1 := J 1 0 1 mcq (N 1 9 2 1 o8)
lemma mcs : M 2 1 2 0 1 0 0 1 11 1 1 := Q (by decide)
lemma mct : M 2 3 2 0 1 0 4 1 11 1 1 := J 0 0 0 mcs (N 1 11 2 1 o3o)
lemma mcu : M 4 3 2 1 0 1 5 1 9 1 1 := I 0 1 0 mcr mct
lemma mcv : M 4 3 3 1 0 3 5 1 9 1 0 := K 5 0 1 (N 1 9 1 0 (U (V (U o1a)))) mcu
lemma mcw : M 4 4 3 1 1 3 5 1 9 0 0 := J 3 0 1 mcp mcv
lemma mcx : M 4 4 7 1 8 6 5 1 9 0 0 := K 5 1 0 mcw (N 1 9 0 3 (U (V o8p)))
lemma mcy : M 4 9 7 2 25 5 9 1 9 0 0 := J 5 1 1 mcx (N 1 9 4 0 oir)
lemma mcz : M 2 2 1 0 0 0 2 1 13 0 0 := R (by decide)
lemma md0 : M 2 2 1 0 0 0 2 1 13 0 1 := R (by decide)
lemma md1 : M 2 2 2 0 0 0 2 1 13 0 0 := K 2 0 0 mcz md0
lemma md2 : M 2 2 4 0 0 2 2 1 13 0 0 := K 2 0 0 md1 (N 1 13 0 2 o2)
lemma md3 : M 2 4 4 0 2 2 4 1 13 0 0 := J 2 0 0 md2 (N 1 13 2 0 ok)
lemma md4 : M 3 2 1 0 0 0 3 1 15 0 0 := R (by decide)
lemma md5 : M 3 2 1 0 0 0 3 1 15 0 1 := R (by decide)
lemma md6 : M 3 2 2 0 0 0 3 1 15 0 0 := K 3 0 0 md4 md5
lemma md7 : M 3 2 4 0 2 0 3 1 15 0 0 := K 3 0 0 md6 (N 1 15 0 2 (U (V oe)))
lemma md8 : M 3 4 4 0 2 0 9 1 15 0 0 := J 0 0 0 md7 (N 1 15 2 0 (U oio))
lemma md9 : M 5 4 4 0 2 2 13 1 13 0 0 := I 2 0 0 md3 md8
lemma mda : M 5 4 7 1 4 3 12 1 13 0 0 := K 12 0 1 md9 (N 1 13 0 4 (U (V (U o4m))))
lemma mdb : M 5 9 7 3 24 1 17 1 13 0 0 := J 1 1 2 mda (N 1 13 4 0 (U ofn))
lemma mdc : M 9 9 7 5 22 6 26 1 9 0 0 := I 22 2 3 mcy mdb
lemma mdd : M 9 9 15 12 47 13 19 1 9 0 0 := K 19 5 7 mdc (N 1 9 0 7 (U (V (U oix))))
lemma mde : M 18 9 15 27 32 29 29 1 0 0 0 := I 32 15 12 mco mdd
lemma mdf : M 2 2 1 0 0 1 0 1 0 9 0 := R (by decide)
lemma mdg : M 1 2 2 0 2 0 0 1 0 9 1 := P (by decide)
lemma mdh : M 2 2 2 0 2 1 0 1 0 9 1 := I 2 0 0 mdg (N 1 1 9 1 (V o6))
lemma mdi : M 2 2 3 0 2 2 0 1 0 9 0 := K 0 0 0 mdf mdh
lemma mdj : M 4 2 3 0 2 3 2 1 0 9 0 := I 2 0 0 mdi (N 1 2 9 0 (U ot))
lemma mdk : M 1 3 3 0 3 0 0 1 0 11 0 := P (by decide)
lemma mdl : M 2 3 3 0 3 0 2 1 0 11 0 := I 3 0 0 mdk (N 1 1 11 0 of)
lemma mdm : M 4 3 3 3 0 0 2 1 0 11 0 := I 0 0 3 mdl (N 1 2 11 0 o8d)
lemma mdn : M 4 5 3 3 2 0 4 1 0 9 0 := J 0 0 3 mdj mdm
lemma mdo : M 4 5 7 6 6 3 1 1 0 9 0 := K 1 3 3 mdn (N 1 0 9 3 (V oiz))
lemma mdp : M 9 5 7 11 1 9 6 1 0 9 0 := I 1 6 5 mdo (N 1 4 9 0 (U oj3))
lemma mdq : M 2 2 2 0 0 2 0 1 0 14 0 := I 0 0 0 m2k (N 1 1 14 0 (V o1))
lemma mdr : M 2 2 4 0 4 2 0 1 0 14 0 := K 0 0 0 mdq (N 1 0 14 2 (U (V o3o)))
lemma mds : M 4 2 4 0 4 6 0 1 0 14 0 := I 4 0 0 mdr (N 1 2 14 0 oh)
lemma mdt : M 2 1 4 0 2 2 0 1 0 16 0 := Q (by decide)
lemma mdu : M 2 1 4 0 0 2 1 1 0 17 0 := Q (by decide)
lemma mdv : M 2 1 4 0 2 2 0 1 0 18 0 := Q (by decide)
lemma mdw : M 2 2 4 0 2 2 1 1 0 17 0 := J 2 0 0 mdu mdv
lemma mdx : M 2 3 4 0 4 2 1 1 0 16 0 := J 2 0 0 mdt mdw
lemma mdy : M 4 3 4 0 4 6 2 1 0 16 0 := I 4 0 0 mdx (N 1 2 16 0 o1n)
lemma mdz : M 4 5 4 0 8 6 2 1 0 14 0 := J 6 0 0 mds mdy
lemma me0 : M 4 5 7 1 16 9 1 1 0 14 0 := K 1 0 1 mdz (N 1 0 14 4 (V (U oj6)))
lemma me1 : M 9 5 7 2 15 18 6 1 0 14 0 := I 15 1 1 me0 (N 1 4 14 0 (U ojb))
lemma me2 : M 9 10 7 13 16 7 12 1 0 9 0 := J 7 11 2 mdp me1
lemma me3 : M 9 10 15 22 49 14 3 1 0 9 0 := K 3 13 9 me2 (N 1 0 9 7 (V (U o6l)))
lemma me4 : M 18 10 15 29 42 27 31 1 0 9 0 := I 42 22 7 me3 (N 1 9 9 0 ok1)
lemma me5 : M 18 19 15 56 74 0 60 1 0 0 0 := J 0 27 29 mde me4
lemma me6 : M 2 2 1 0 0 0 2 1 18 0 0 := R (by decide)
lemma me7 : M 2 1 2 0 1 0 0 1 18 1 1 := Q (by decide)
lemma me8 : M 2 2 2 0 1 0 2 1 18 0 1 := J 0 0 0 (N 1 18 0 1 (U o1)) me7
lemma me9 : M 2 2 3 0 1 0 2 1 18 0 0 := K 2 0 0 me6 me8
lemma mea : M 2 4 3 0 4 0 4 1 18 0 0 := J 0 0 0 me9 (N 1 18 2 0 (U oe))
lemma meb : M 2 2 1 0 0 0 2 1 20 0 0 := R (by decide)
lemma mec : M 2 1 2 0 1 0 0 1 20 1 1 := Q (by decide)
lemma med : M 2 2 2 0 1 0 2 1 20 0 1 := J 0 0 0 (N 1 20 0 1 (U o1)) mec
lemma mee : M 2 2 3 0 1 0 2 1 20 0 0 := K 2 0 0 meb med
lemma mef : M 2 4 3 0 4 0 4 1 20 0 0 := J 0 0 0 mee (N 1 20 2 0 (U oe))
lemma meg : M 4 4 3 0 4 0 8 1 18 0 0 := I 4 0 0 mea mef
lemma meh : M 4 4 7 2 7 2 6 1 18 0 0 := K 6 0 2 meg (N 1 18 0 3 (U ok2))
lemma mei : M 4 9 7 4 22 0 12 1 18 0 0 := J 0 2 2 meh (N 1 18 4 0 ok3)
lemma mej : M 2 4 1 0 2 0 2 1 22 0 0 := R (by decide)
lemma mek : M 1 4 2 0 3 1 0 1 22 0 1 := P (by decide)
lemma mel : M 1 4 2 0 3 0 2 1 23 0 1 := P (by decide)
lemma mem : M 2 4 2 0 3 1 2 1 22 0 1 := I 3 0 0 mek mel
lemma men : M 2 4 3 0 5 1 2 1 22 0 0 := K 2 0 0 mej mem
lemma meo : M 1 4 3 1 4 0 0 1 24 0 0 := P (by decide)
lemma mep : M 2 4 1 0 2 0 2 1 25 0 0 := R (by decide)
lemma meq : M 1 4 2 0 3 1 0 1 25 0 1 := P (by decide)
lemma mer : M 1 4 2 0 3 0 2 1 26 0 1 := P (by decide)
lemma mes : M 2 4 2 0 3 1 2 1 25 0 1 := I 3 0 0 meq mer
lemma met : M 2 4 3 0 5 1 2 1 25 0 0 := K 2 0 0 mep mes
lemma meu : M 3 4 3 1 4 1 2 1 24 0 0 := I 4 1 0 meo met
lemma mev : M 5 4 3 1 4 2 4 1 22 0 0 := I 4 0 1 men meu
lemma mew : M 5 4 7 2 9 9 3 1 22 0 0 := K 3 1 1 mev (N 1 22 0 3 (U (V (U o5r))))
lemma mex : M 5 9 7 4 22 7 8 1 22 0 0 := J 7 2 2 mew (N 1 22 4 0 (U o5n))
lemma mey : M 9 9 7 8 18 7 20 1 18 0 0 := I 18 4 4 mei mex
lemma mez : M 9 9 15 21 34 15 7 1 18 0 0 := K 7 8 13 mey (N 1 18 0 7 (U (V (U oki))))
lemma mf0 : M 9 19 15 36 94 0 15 1 18 0 0 := J 0 21 15 mez (N 1 18 9 0 ol6)
lemma mf1 : M 1 2 3 0 2 1 0 1 27 0 0 := P (by decide)
lemma mf2 : M 2 2 1 0 1 0 0 1 28 0 0 := R (by decide)
lemma mf3 : M 1 2 2 0 1 1 0 1 28 0 1 := P (by decide)
lemma mf4 : M 1 2 2 0 1 1 0 1 29 0 1 := P (by decide)
lemma mf5 : M 2 2 2 0 1 2 0 1 28 0 1 := I 1 0 0 mf3 mf4
lemma mf6 : M 2 2 3 0 2 2 0 1 28 0 0 := K 0 0 0 mf2 mf5
lemma mf7 : M 3 2 3 0 2 3 0 1 27 0 0 := I 2 0 0 mf1 mf6
lemma mf8 : M 3 4 3 0 3 3 3 1 27 0 0 := J 3 0 0 mf7 (N 1 27 2 0 (U o4t))
lemma mf9 : M 3 4 7 1 12 4 2 1 27 0 0 := K 2 0 1 mf8 (N 1 27 0 3 o1t)
lemma mfa : M 3 9 7 2 29 3 5 1 27 0 0 := J 3 1 1 mf9 (N 1 27 4 0 oho)
lemma mfb : M 3 2 1 0 0 0 3 1 30 0 0 := R (by decide)
lemma mfc : M 3 1 2 0 1 0 0 1 30 1 1 := Q (by decide)
lemma mfd : M 3 2 2 0 1 0 3 1 30 0 1 := J 0 0 0 (N 1 30 0 1 (U (V od))) mfc
lemma mfe : M 3 2 3 0 1 0 3 1 30 0 0 := K 3 0 0 mfb mfd
lemma mff : M 3 4 3 0 4 0 6 1 30 0 0 := J 0 0 0 mfe (N 1 30 2 0 (U ohf))
lemma mfg : M 3 4 7 0 12 0 6 1 30 0 0 := K 6 0 0 mff (N 1 30 0 3 ol7)
lemma mfh : M 2 2 1 0 1 0 0 1 33 0 0 := R (by decide)
lemma mfi : M 1 2 2 0 1 1 0 1 33 0 1 := P (by decide)
lemma mfj : M 1 2 2 0 1 1 0 1 34 0 1 := P (by decide)
lemma mfk : M 2 2 2 0 1 2 0 1 33 0 1 := I 1 0 0 mfi mfj
lemma mfl : M 2 2 3 0 2 2 0 1 33 0 0 := K 0 0 0 mfh mfk
lemma mfm : M 2 4 3 1 3 1 1 1 33 0 0 := J 1 0 1 mfl (N 1 33 2 0 ob)
lemma mfn : M 2 2 1 0 0 0 2 1 35 0 0 := R (by decide)
lemma mfo : M 2 1 2 0 1 0 0 1 35 1 1 := Q (by decide)
lemma mfp : M 2 2 2 0 1 0 2 1 35 0 1 := J 0 0 0 (N 1 35 0 1 (U o1)) mfo
lemma mfq : M 2 2 3 0 1 0 2 1 35 0 0 := K 2 0 0 mfn mfp
lemma mfr : M 2 4 3 0 4 0 4 1 35 0 0 := J 0 0 0 mfq (N 1 35 2 0 (U oe))
lemma mfs : M 4 4 3 1 3 1 5 1 33 0 0 := I 3 1 0 mfm mfr
lemma mft : M 4 4 7 3 9 2 3 1 33 0 0 := K 3 1 2 mfs (N 1 33 0 3 (U (V o30)))
lemma mfu : M 7 4 7 3 9 2 9 1 30 0 0 := I 9 0 3 mfg mft
lemma mfv : M 7 9 7 5 26 0 20 1 30 0 0 := J 0 3 2 mfu (N 1 30 4 0 (U (V ola)))
lemma mfw : M 10 9 7 7 24 3 25 1 27 0 0 := I 24 2 5 mfa mfv
lemma mfx : M 10 9 15 15 46 15 17 1 27 0 0 := K 17 7 8 mfw (N 1 27 0 7 (U (V (U olc))))
lemma mfy : M 10 19 15 30 100 0 38 1 27 0 0 := J 0 15 15 mfx (N 1 27 9 0 (U olo))
lemma mfz : M 19 19 15 66 64 0 53 1 18 0 0 := I 64 36 30 mf0 mfy
lemma mg0 : M 37 19 15 122 8 0 113 1 0 0 0 := I 8 56 66 me5 mfz
lemma mg1 : M 2 4 1 0 2 0 2 1 0 0 15 := R (by decide)
lemma mg2 : M 2 4 1 0 0 1 2 1 0 0 16 := R (by decide)
lemma mg3 : M 2 4 1 0 2 0 2 1 0 0 17 := R (by decide)
lemma mg4 : M 2 4 2 0 2 1 2 1 0 0 16 := K 2 0 0 mg2 mg3
lemma mg5 : M 2 4 3 0 4 1 2 1 0 0 15 := K 2 0 0 mg1 mg4
lemma mg6 : M 4 4 3 0 4 2 6 1 0 0 15 := I 4 0 0 mg5 (N 1 2 0 15 (V o1n))
lemma mg7 : M 2 4 1 0 0 1 2 1 0 0 18 := R (by decide)
lemma mg8 : M 2 4 1 0 2 0 2 1 0 0 19 := R (by decide)
lemma mg9 : M 2 4 2 0 2 1 2 1 0 0 18 := K 2 0 0 mg7 mg8
lemma mga : M 2 4 4 0 4 2 2 1 0 0 18 := K 2 0 0 mg9 m32
lemma mgb : M 4 4 4 2 2 3 4 1 0 0 18 := I 2 0 2 mga (N 1 2 0 18 o32)
lemma mgc : M 4 4 7 2 6 5 4 1 0 0 15 := K 4 0 2 mg6 mgb
lemma mgd : M 4 9 7 4 26 3 5 1 0 0 15 := J 3 2 2 mgc (N 1 0 4 15 ofh)
lemma mge : M 9 9 7 8 22 5 18 1 0 0 15 := I 22 4 4 mgd (N 1 4 0 15 (V olp))
lemma mgf : M 2 2 2 0 0 0 2 1 0 0 22 := I 0 0 0 m35 (N 1 1 0 22 o1)
lemma mgg : M 1 2 2 0 0 0 0 1 0 0 24 := P (by decide)
lemma mgh : M 2 2 2 0 0 0 2 1 0 0 24 := I 0 0 0 mgg (N 1 1 0 24 o1)
lemma mgi : M 2 2 4 0 0 0 2 1 0 0 22 := K 2 0 0 mgf mgh
lemma mgj : M 2 4 4 0 8 0 2 1 0 0 22 := J 0 0 0 mgi (N 1 0 2 22 (U o49))
lemma mgk : M 4 4 4 0 8 2 4 1 0 0 22 := I 8 0 0 mgj (N 1 2 0 22 o1m)
lemma mgl : M 1 2 2 0 0 0 0 1 0 0 26 := P (by decide)
lemma mgm : M 2 2 2 0 0 0 2 1 0 0 26 := I 0 0 0 mgl (N 1 1 0 26 o1)
lemma mgn : M 1 2 2 0 0 0 0 1 0 0 28 := P (by decide)
lemma mgo : M 2 2 2 0 0 0 2 1 0 0 28 := I 0 0 0 mgn (N 1 1 0 28 o1)
lemma mgp : M 2 2 4 0 0 0 2 1 0 0 26 := K 2 0 0 mgm mgo
lemma mgq : M 2 4 4 0 8 0 2 1 0 0 26 := J 0 0 0 mgp (N 1 0 2 26 (U o49))
lemma mgr : M 4 4 4 0 8 2 4 1 0 0 26 := I 8 0 0 mgq (N 1 2 0 26 o1m)
lemma mgs : M 4 4 8 0 16 4 4 1 0 0 22 := K 4 0 0 mgk mgr
lemma mgt : M 4 9 8 2 36 2 9 1 0 0 22 := J 2 0 2 mgs (N 1 0 4 22 olq)
lemma mgu : M 9 9 8 4 34 6 22 1 0 0 22 := I 34 2 2 mgt (N 1 4 0 22 (V ols))
lemma mgv : M 9 9 15 12 56 11 14 1 0 0 15 := K 14 8 4 mge mgu
lemma mgw : M 18 9 15 21 47 36 26 1 0 0 15 := I 47 12 9 mgv (N 1 9 0 15 (U om6))
lemma mgx : M 18 19 15 57 80 0 54 1 0 0 15 := J 0 21 36 mgw (N 1 0 9 15 (U (V omx)))
lemma mgy : M 37 19 15 113 24 0 122 1 0 0 15 := I 24 57 56 mgx (N 1 18 0 15 (U (V (U op0))))
lemma mgz : M 37 19 30 235 32 0 0 1 0 0 0 := K 0 122 113 mg0 mgy
lemma mh0 : M 3 4 1 0 1 0 5 0 0 0 0 := R (by decide)
lemma mh1 : M 1 4 2 0 2 0 2 0 0 0 1 := P (by decide)
lemma mh2 : M 2 2 1 0 0 0 2 0 1 0 1 := R (by decide)
lemma mh3 : M 2 2 2 0 0 1 2 0 1 0 1 := K 2 0 0 mh2 (N 0 1 0 2 (V (U o6)))
lemma mh4 : M 2 4 2 0 2 1 3 0 1 0 1 := J 1 0 0 mh3 (N 0 1 2 1 (U (V o9)))
lemma mh5 : M 3 4 2 0 2 1 5 0 0 0 1 := I 2 0 0 mh1 mh4
lemma mh6 : M 3 4 3 0 3 1 5 0 0 0 0 := K 5 0 0 mh0 mh5
lemma mh7 : M 2 2 1 0 1 0 0 0 3 0 0 := R (by decide)
lemma mh8 : M 1 2 2 0 1 1 0 0 3 0 1 := P (by decide)
lemma mh9 : M 1 2 2 0 1 1 0 0 4 0 1 := P (by decide)
lemma mha : M 2 2 2 0 1 2 0 0 3 0 1 := I 1 0 0 mh8 mh9
lemma mhb : M 2 2 3 0 2 2 0 0 3 0 0 := K 0 0 0 mh7 mha
lemma mhc : M 2 4 3 0 3 2 2 0 3 0 0 := J 2 0 0 mhb (N 0 3 2 0 ot)
lemma mhd : M 5 4 3 0 3 3 7 0 0 0 0 := I 3 0 0 mh6 mhc
lemma mhe : M 5 4 7 1 9 7 6 0 0 0 0 := K 6 0 1 mhd (N 0 0 0 3 (U (V op1)))
lemma mhf : M 5 9 7 3 25 5 11 0 0 0 0 := J 5 1 2 mhe (N 0 0 4 0 (U ohp))
lemma mhg : M 5 9 15 7 56 10 7 0 0 0 0 := K 7 3 4 mhf (N 0 0 0 7 (V op3))
lemma mhh : M 5 19 15 17 112 0 15 0 0 0 0 := J 0 7 10 mhg (N 0 0 9 0 opa)
lemma mhi : M 5 19 30 32 235 0 0 0 0 0 0 := K 0 17 15 mhh (N 0 0 0 15 (V opn))
lemma leaf84 : Aug 19 30 42 269 0 0 0 := (V (U (combine (by decide) mgz mhi)))
lemma opo : Aug 3 4 5 0 5 5 5 := Z 5 0 0 (V (U ol)) (V ons)
lemma opp : Aug 4 4 6 0 7 14 2 := Z 2 0 0 (V (U o4q)) (V (U oly))
lemma opq : Aug 4 4 6 1 8 10 2 := Z 2 1 0 (V (U ohr)) (V (U o8p))
lemma opr : Aug 4 6 6 1 16 3 8 := Z 8 0 1 (V (U ogn)) (V (U opq))
lemma ops : Aug 6 6 6 3 4 10 14 := Z 14 2 1 (V (U ogc)) (V (U opr))
lemma opt : Aug 1 3 4 0 0 4 0 := matrix_leaf (by decide)
lemma opu : Aug 2 3 4 0 0 4 3 := X 0 0 0 oin opt
lemma opv : Aug 3 4 5 1 2 6 4 := Y 6 0 1 (U o53) (U o50)
lemma opw : Aug 3 3 4 2 0 4 2 := Z 2 1 1 (V (U o4z)) (V (U o4z))
lemma opx : Aug 3 4 5 2 0 5 4 := Z 4 0 2 (V (U o1i)) (V opw)
lemma opy : Aug 3 5 8 3 2 8 4 := Z 4 1 2 (V opv) (V opx)
lemma opz : Aug 5 5 8 3 10 14 4 := Z 4 3 0 (U (V (U opj))) (V o9g)
lemma oq0 : Aug 5 8 10 6 12 8 15 := Z 15 3 3 (V opk) (V opk)
lemma oq1 : Aug 5 5 5 0 2 8 15 := Z 15 0 0 (V (U o3m)) (V (U o55))
lemma oq2 : Aug 2 5 7 1 12 4 2 := Z 2 0 1 (V o3s) (V oc9)
lemma oq3 : Aug 3 5 7 1 12 7 3 := Z 3 0 1 (V oe8) (V o7u)
lemma oq4 : Aug 5 5 7 2 11 11 5 := Y 11 1 1 (U oq2) (U oq3)
lemma oq5 : Aug 5 7 10 4 15 15 9 := Z 9 2 2 (V oni) (V oq4)
lemma oq6 : Aug 1 2 3 0 4 1 0 := matrix_leaf (by decide)
lemma oq7 : Aug 2 2 3 0 1 4 1 := Z 1 0 0 (V (U oh0)) (V o9)
lemma oq8 : Aug 2 3 3 0 2 1 4 := Z 4 0 0 (V (U oq6)) (V oq7)
lemma oq9 : Aug 3 3 5 0 4 8 2 := Z 2 0 0 (V (U oq8)) (V (U o4h))
lemma oqa : Aug 3 5 5 0 7 3 8 := Z 8 0 0 (V (U o3s)) (V oq9)
lemma oqb : Aug 1 3 4 1 3 0 1 := matrix_leaf (by decide)
lemma oqc : Aug 3 3 4 1 3 4 2 := X 3 1 0 oqb o1n
lemma oqd : Aug 3 4 5 1 8 3 3 := Z 3 0 1 (V (U o1n)) (V (U oqc))
lemma oqe : Aug 4 5 5 1 6 5 8 := Z 8 0 1 (V (U o45)) (V (U oqd))
lemma oqf : Aug 5 5 7 1 8 16 6 := Z 6 0 1 (V (U oqa)) (V (U oqe))
lemma oqg : Aug 2 5 7 1 16 1 3 := Z 3 0 1 (V o4f) (V o25)
lemma oqh : Aug 5 5 7 2 7 15 5 := Y 15 1 1 (U oqg) (U oja)
lemma oqi : Aug 5 7 10 3 31 11 6 := Z 6 1 2 (V (U oqf)) (V (U oqh))
lemma oqj : Aug 5 7 10 4 30 10 5 := Z 5 2 2 (V (U oqh)) (V (U oqh))
lemma oqk : Aug 7 10 10 7 21 11 27 := Z 27 3 4 (V (U oqi)) (V (U oqj))
lemma oql : Aug 3 5 5 2 6 0 7 := Y 0 2 0 (U ogj) (U obe)
lemma oqm : Aug 2 3 3 2 0 1 1 := Z 1 1 1 (V (U o35)) (V ob0)
lemma oqn : Aug 3 5 7 1 21 3 2 := Z 2 0 1 (V (U oj9)) (V o7g)
lemma oqo : Aug 5 5 7 1 4 21 5 := Y 21 0 1 (U ofj) (U oqn)
lemma oqp : Aug 5 7 10 2 35 15 3 := Z 3 1 1 (V (U ojj)) (V (U oqo))
lemma oqq : Aug 5 5 7 3 4 15 5 := Z 5 2 1 (V (U o17)) (V (U o7v))
lemma oqr : Aug 5 7 10 5 32 10 2 := Z 2 2 3 (V (U okp)) (V (U oqq))
lemma oqs : Aug 7 10 10 7 25 5 30 := Z 30 2 5 (V (U oqp)) (V (U oqr))
lemma oqt : Aug 4 4 6 1 4 11 4 := Y 11 0 1 (U ocx) (U o8s)
lemma oqu : Aug 4 6 10 2 27 11 3 := Z 3 1 1 (V (U oqt)) (V oga)
lemma oqv : Aug 3 4 6 0 12 6 2 := Z 2 0 0 (V (U o29)) (V (U o29))
lemma oqw : Aug 4 6 6 1 10 4 11 := Z 11 0 1 (V (U oqv)) (V (U o8s))
lemma oqx : Aug 6 6 10 4 10 25 7 := Z 7 1 3 (V (U oqw)) (V ogd)
lemma oqy : Aug 6 10 10 6 21 10 23 := Z 23 2 4 (V (U oqu)) (V oqx)
lemma oqz : Aug 4 4 8 0 9 17 3 := Z 3 0 0 (V obr) (V (U o8p))
lemma or0 : Aug 4 4 6 1 6 12 2 := Z 2 1 0 (V (U ohr)) (V (U o2x))
lemma or1 : Aug 4 6 8 3 19 6 4 := Z 4 1 2 (V (U or0)) (V (U obs))
lemma or2 : Aug 4 8 10 3 36 7 6 := Z 6 0 3 (V (U oqz)) (V or1)
lemma or3 : Aug 4 5 6 1 7 5 9 := Z 9 0 1 (V (U o2a)) (V (U o7g))
lemma or4 : Aug 5 6 8 2 10 18 6 := Z 6 1 1 (V (U or3)) (V (U or3))
lemma or5 : Aug 4 5 6 0 9 6 9 := Z 9 0 0 (V (U o45)) (V o8l)
lemma or6 : Aug 4 5 6 3 6 3 7 := Z 7 1 2 (V (U o7g)) (V (U oma))
lemma or7 : Aug 5 6 8 3 9 16 6 := Z 6 0 3 (V (U or5)) (V (U or6))
lemma or8 : Aug 6 8 10 5 34 12 7 := Z 7 2 3 (V (U or4)) (V (U or7))
lemma or9 : Aug 8 10 10 8 19 13 31 := Z 31 3 5 (V (U or2)) (V (U or8))
lemma ora : Aug 10 10 14 14 23 54 13 := Z 13 6 8 (V (U oqy)) (V (U or9))
lemma orb : Aug 3 5 5 1 3 4 7 := Y 4 0 1 (U o97) o16
lemma orc : Aug 5 8 10 4 36 12 4 := Z 4 2 2 (V (U oiv)) (V (U oiv))
lemma ord : Aug 5 8 10 5 35 10 4 := Z 4 2 3 (V (U op2)) (V (U opk))
lemma ore : Aug 8 10 10 9 22 8 31 := Z 31 4 5 (V (U orc)) (V (U ord))
lemma orf : Aug 3 4 6 0 6 3 7 := X 6 0 0 oab oaa
lemma org : Aug 2 4 6 0 7 4 3 := Y 4 0 0 oha (U ofp)
lemma orh : Aug 4 6 6 1 16 5 6 := Z 6 0 1 (V (U org)) (V (U or0))
lemma ori : Aug 6 6 6 3 7 7 14 := Z 14 2 1 (U (V (U ogc))) (V (U orh))
lemma orj : Aug 6 6 10 4 11 14 13 := Z 13 1 3 (V (U oga)) ori
lemma ork : Aug 1 5 6 0 15 3 0 := matrix_leaf (by decide)
lemma orl : Aug 4 5 6 1 14 3 6 := Z 6 0 1 (V (U odv)) (V (U o5l))
lemma orm : Aug 5 5 6 1 6 14 6 := Y 14 0 1 (U ork) (U orl)
lemma orn : Aug 5 6 10 3 25 13 4 := Z 4 1 2 (V (U orm)) (V (U og3))
lemma oro : Aug 5 5 6 2 6 10 7 := Z 7 1 1 (V (U o3k)) (V (U o3k))
lemma orp : Aug 5 5 6 3 5 13 3 := Z 3 1 2 (V (U of2)) (V (U okx))
lemma orq : Aug 5 6 10 5 23 10 3 := Z 3 2 3 (V (U oro)) (V (U orp))
lemma orr : Aug 6 10 10 8 23 7 20 := Z 20 3 5 (V (U orn)) (V (U orq))
lemma ors : Aug 5 8 10 4 34 12 5 := Z 5 2 2 (V (U op2)) (V (U op2))
lemma ort : Aug 5 8 10 5 33 10 5 := Z 5 2 3 (V (U o6j)) (V (U o9h))
lemma oru : Aug 8 10 10 9 22 10 29 := Z 29 4 5 (V (U ors)) (V (U ort))
lemma orv : Aug 10 10 14 17 17 49 14 := Z 14 8 9 (V (U orr)) (V (U oru))
lemma orw : Aug 4 5 5 0 5 6 10 := Z 10 0 0 (V (U o7f)) (V (U o2a))
lemma orx : Aug 5 5 5 0 5 6 14 := X 5 0 0 o86 orw
lemma ory : Aug 5 5 7 1 8 17 5 := Z 5 1 0 (V (U of2)) (V orx)
lemma orz : Aug 5 7 10 3 32 10 6 := Z 6 1 2 (V (U ory)) (V (U oqh))
lemma os0 : Aug 7 10 10 7 25 7 28 := Z 28 3 4 (V (U orz)) (V (U ooi))
lemma os1 : Aug 5 5 7 0 5 16 10 := Z 10 0 0 (V (U o81)) (V (U oep))
lemma os2 : Aug 5 7 10 1 30 20 4 := Z 4 0 1 (V (U os1)) (V (U ojj))
lemma os3 : Aug 2 5 6 2 14 2 0 := Z 0 1 1 (V o5p) (V o5p)
lemma os4 : Aug 3 4 6 3 9 3 0 := Z 0 1 2 (V (U os)) (V oat)
lemma os5 : Aug 3 5 6 3 13 3 0 := Y 3 0 3 (U o9t) os4
lemma os6 : Aug 5 5 6 5 5 11 0 := Y 11 2 3 (U os3) (U os5)
lemma os7 : Aug 5 5 7 5 9 11 0 := Z 0 0 5 (U (V (U o86))) os6
lemma os8 : Aug 3 5 5 4 2 2 3 := Z 3 1 3 (V (U o50)) (V o99)
lemma os9 : Aug 5 5 7 6 8 9 0 := Z 0 4 2 (U (V (U os8))) (V (U of3))
lemma osa : Aug 5 7 10 11 20 0 3 := Z 3 5 6 (V (U os7)) (V (U os9))
lemma osb : Aug 7 10 10 12 20 7 19 := Z 19 1 11 (V (U os2)) (V (U osa))
lemma osc : Aug 10 10 14 19 14 47 13 := Z 13 7 12 (V (U os0)) (V (U osb))
lemma osd : Aug 10 14 20 36 31 27 30 := Z 30 17 19 (V orv) (V osc)
lemma ose : Aug 3 3 3 0 3 3 3 := Z 3 0 0 (V (U of)) (U (V (U o4t)))
lemma osf : Aug 3 3 5 0 5 5 3 := Z 3 0 0 (V (U og)) ose
lemma osg : Aug 3 5 5 0 5 5 7 := Z 7 0 0 (V (U o53)) (V o51)
lemma osh : Aug 5 5 5 0 5 9 11 := X 5 0 0 o87 osg
lemma osi : Aug 2 3 5 3 3 0 0 := Z 0 0 3 (V o1h) o8d
lemma osj : Aug 2 5 5 3 10 0 0 := Z 0 0 3 (V (U o3p)) (V osi)
lemma osk : Aug 3 3 5 2 2 7 0 := Y 7 1 1 (U o2o) (U o2p)
lemma osl : Aug 3 5 5 2 11 2 2 := Z 2 0 2 (V (U o3j)) (V (U osk))
lemma osm : Aug 5 5 5 5 2 2 8 := Z 8 3 2 (V (U osj)) (V (U osl))
lemma osn : Aug 5 5 10 5 7 9 8 := Z 8 0 5 o9g osm
lemma oso : Aug 3 5 6 0 12 6 4 := Z 4 0 0 (V (U odu)) (V (U odu))
lemma osp : Aug 5 6 6 2 12 5 10 := Z 10 0 2 (V (U oso)) (V (U o61))
lemma osq : Aug 6 6 10 4 11 19 10 := Z 10 2 2 (V (U osp)) (V (U oi3))
lemma osr : Aug 5 5 5 0 2 10 13 := Y 10 0 0 (U o82) (U o81)
lemma oss : Aug 5 5 10 0 23 23 2 := Z 2 0 0 (U (V (U osr))) (V (U osr))
lemma ost : Aug 5 5 5 0 5 8 12 := X 5 0 0 o87 o88
lemma osu : Aug 3 5 5 4 7 0 2 := Z 2 2 2 (V (U ohy)) (V (U ohz))
lemma osv : Aug 5 5 5 5 3 3 6 := Z 6 1 4 (V (U oje)) (U (V (U osu)))
lemma osw : Aug 5 5 10 5 8 18 3 := Z 3 0 5 (V ost) (V osv)
lemma osx : Aug 5 10 10 5 31 5 18 := Z 18 0 5 (V oss) (V osw)
lemma osy : Aug 2 4 6 1 6 5 1 := Y 5 0 1 o9n of8
lemma osz : Aug 4 6 6 2 14 5 5 := Z 5 1 1 (V (U osy)) (V (U odf))
lemma ot0 : Aug 4 6 10 4 21 9 3 := Z 3 2 2 (V (U obs)) osz
lemma ot1 : Aug 1 3 6 0 3 5 0 := matrix_leaf (by decide)
lemma ot2 : Aug 2 3 6 0 3 10 0 := X 3 0 0 ot1 ot1
lemma ot3 : Aug 3 3 6 0 3 3 6 := Z 6 0 0 (U o5z) o5z
lemma ot4 : Aug 3 5 6 0 13 3 6 := Y 3 0 0 (U ot2) ot3
lemma ot5 : Aug 3 5 6 2 11 3 3 := Z 3 1 1 (V o16) (V (U o2q))
lemma ot6 : Aug 5 6 6 2 6 9 11 := Z 11 0 2 (V (U ot4)) (V (U ot5))
lemma ot7 : Aug 1 5 6 0 12 0 3 := matrix_leaf (by decide)
lemma ot8 : Aug 2 5 6 1 11 3 2 := Y 3 0 1 (U ofp) of5
lemma ot9 : Aug 3 5 6 1 11 3 5 := X 11 0 1 ot7 ot8
lemma ota : Aug 5 6 6 2 6 10 10 := Z 10 1 1 (V (U ot9)) (V (U ot9))
lemma otb : Aug 6 6 10 4 19 21 4 := Z 4 2 2 (V (U ot6)) (V (U ota))
lemma otc : Aug 6 10 10 8 28 7 17 := Z 17 4 4 (V (U ot0)) (V otb)
lemma otd : Aug 10 10 11 13 12 35 23 := Z 23 5 8 (V (U osx)) (V (U otc))
lemma ote : Aug 5 5 10 0 17 27 3 := Z 3 0 0 (V (U o6d)) (V (U onh))
lemma otf : Aug 2 3 5 0 5 5 1 := Z 1 0 0 (V (U ot)) (V o4t)
lemma otg : Aug 3 5 5 3 9 1 2 := Z 2 0 3 (V (U otf)) (V (U o99))
lemma oth : Aug 5 5 5 5 2 3 7 := Z 7 2 3 (V (U ong)) (V (U otg))
lemma oti : Aug 5 5 10 5 4 22 3 := Z 3 0 5 (V oq1) (V oth)
lemma otj : Aug 5 10 10 5 21 6 22 := Z 22 0 5 (V ote) (V oti)
lemma otk : Aug 4 4 6 2 5 10 2 := Z 2 0 2 (V (U o1z)) (V (U o33))
lemma otl : Aug 4 6 6 2 17 3 5 := Z 5 1 1 (V (U osy)) (V (U or0))
lemma otm : Aug 4 6 10 4 27 5 3 := Z 3 2 2 (V (U otk)) otl
lemma otn : Aug 3 5 6 1 15 3 3 := Z 3 0 1 (V (U o3j)) (V o7u)
lemma oto : Aug 5 6 6 2 6 6 14 := Z 14 1 1 (V (U otn)) (V (U otn))
lemma otp : Aug 2 2 6 0 4 8 0 := X 4 0 0 o5w o5w
lemma otq : Aug 2 5 6 1 14 3 1 := Y 3 0 1 (U otp) of5
lemma otr : Aug 5 6 6 2 6 7 13 := Z 13 1 1 (V (U otq)) (V (U orl))
lemma ots : Aug 6 6 10 4 13 27 4 := Z 4 2 2 (V (U oto)) (V (U otr))
lemma ott : Aug 6 10 10 8 18 7 23 := Z 23 4 4 (V (U otm)) (V ots)
lemma otu : Aug 10 10 11 13 13 45 13 := Z 13 5 8 (V (U otj)) (V (U ott))
lemma otv : Aug 10 11 20 26 26 26 32 := Z 32 13 13 (V otu) (V otu)
lemma otw : Aug 5 5 10 0 19 25 3 := Z 3 0 0 (V (U o6d)) (U (V (U onh)))
lemma otx : Aug 2 4 5 3 4 0 1 := Z 1 1 2 (V on) (V oas)
lemma oty : Aug 3 4 5 2 5 5 1 := Z 1 0 2 (V (U o4j)) (V off)
lemma otz : Aug 4 5 5 5 5 2 2 := Z 2 3 2 (V (U otx)) (V (U oty))
lemma ou0 : Aug 5 5 5 5 2 5 5 := Z 5 0 5 (V (U o7z)) (V (U otz))
lemma ou1 : Aug 5 5 10 5 8 20 2 := Z 2 0 5 (V o6d) (V (U ou0))
lemma ou2 : Aug 5 10 10 5 27 5 20 := Z 20 0 5 (V otw) (V ou1)
lemma ou3 : Aug 5 6 6 2 6 8 12 := Z 12 1 1 (V (U o78)) (V (U o78))
lemma ou4 : Aug 6 6 10 4 15 25 4 := Z 4 2 2 (V (U otr)) (V (U ou3))
lemma ou5 : Aug 6 10 10 6 26 7 23 := Z 23 2 4 (V (U oqu)) (V ou4)
lemma ou6 : Aug 10 10 11 11 12 43 21 := Z 21 5 6 (V (U ou2)) (V (U ou5))
lemma ou7 : Aug 5 5 10 0 20 24 3 := Z 3 0 0 (V (U onh)) (V (U onh))
lemma ou8 : Aug 3 5 5 4 7 1 1 := Z 1 1 3 (V (U o14)) (V (U o99))
lemma ou9 : Aug 5 5 5 5 2 4 6 := Z 6 1 4 (V (U oje)) (V (U ou8))
lemma oua : Aug 5 5 10 5 9 19 2 := Z 2 0 5 (V o9g) (V (U ou9))
lemma oub : Aug 5 10 10 5 29 5 19 := Z 19 0 5 (V ou7) (V oua)
lemma ouc : Aug 2 5 6 1 16 1 2 := Z 2 0 1 (V o3s) (V o2p)
lemma oud : Aug 2 3 6 0 3 6 2 := Y 6 0 0 (U o9l) o9n
lemma oue : Aug 3 3 6 0 3 11 2 := X 3 0 0 ot1 oud
lemma ouf : Aug 3 5 6 0 17 3 4 := Y 3 0 0 (U oud) (U oue)
lemma oug : Aug 5 5 6 1 4 16 6 := Y 16 1 0 (U ouc) (U ouf)
lemma ouh : Aug 5 6 10 2 26 17 3 := Z 3 1 1 (V (U okf)) (V (U oug))
lemma oui : Aug 6 10 10 7 27 6 21 := Z 21 2 5 (V (U ouh)) (V (U orq))
lemma ouj : Aug 10 10 11 12 11 40 22 := Z 22 5 7 (V (U oub)) (V (U oui))
lemma ouk : Aug 10 11 20 23 83 43 0 := Z 0 11 12 (V (U ou6)) (V (U ouj))
lemma oul : Aug 5 5 10 0 14 26 5 := Z 5 0 0 (V (U o9g)) (V (U o9g))
lemma oum : Aug 4 5 5 3 6 1 7 := Z 7 1 2 (V (U ob4)) (V (U oma))
lemma oun : Aug 2 3 5 1 0 4 2 := Y 4 0 1 (U o89) o8b
lemma ouo : Aug 3 5 5 1 8 0 8 := Y 0 1 0 (U oun) (U oe8)
lemma oup : Aug 5 5 6 2 2 14 7 := Z 7 1 1 (V (U ouo)) (V (U og2))
lemma ouq : Aug 5 5 10 5 3 21 4 := Z 4 3 2 (V (U oum)) oup
lemma our : Aug 5 10 10 5 17 9 21 := Z 21 0 5 (V oul) (V ouq)
lemma ous : Aug 4 5 6 1 13 5 5 := Z 5 0 1 (V (U o5i)) (V (U o2i))
lemma out : Aug 3 3 4 0 0 4 6 := X 0 0 0 oin opu
lemma ouu : Aug 3 4 5 0 4 12 0 := Z 0 0 0 (V (U oio)) (V (U out))
lemma ouv : Aug 4 5 6 1 16 5 3 := Z 3 0 1 (V (U ouu)) (V (U oby))
lemma ouw : Aug 4 6 10 2 29 8 4 := Z 4 1 1 (V ous) (V ouv)
lemma oux : Aug 2 4 6 0 13 4 1 := Z 1 0 0 (V (U o4p)) (V o1r)
lemma ouy : Aug 4 6 6 1 10 3 12 := Z 12 0 1 (V (U oux)) (V or0)
lemma ouz : Aug 3 3 6 0 6 8 2 := X 6 0 0 o9t o9u
lemma ov0 : Aug 3 6 6 0 18 3 6 := Z 6 0 0 (V (U ouz)) (V (U ogt))
lemma ov1 : Aug 3 6 6 3 15 2 2 := Z 2 0 3 (V (U ohc)) (V (U ohh))
lemma ov2 : Aug 6 6 6 3 5 8 15 := Z 15 0 3 (V (U ov0)) (V (U ov1))
lemma ov3 : Aug 6 6 10 4 8 27 7 := Z 7 1 3 (V (U ouy)) (V ov2)
lemma ov4 : Aug 6 10 10 6 16 11 25 := Z 25 2 4 (V (U ouw)) (V ov3)
lemma ov5 : Aug 10 10 11 11 20 46 11 := Z 11 5 6 (V (U our)) (V (U ov4))
lemma ov6 : Aug 1 2 3 0 2 1 1 := matrix_leaf (by decide)
lemma ov7 : Aug 2 3 3 0 2 2 3 := Y 2 0 0 (U ov6) ot
lemma ov8 : Aug 3 3 5 0 6 6 2 := Z 2 0 0 (V (U ov7)) (U (V (U o4h)))
lemma ov9 : Aug 3 5 5 0 12 2 6 := Z 6 0 0 (V (U om9)) (V ov8)
lemma ova : Aug 5 5 5 2 3 7 10 := Z 10 2 0 (V (U ong)) (V (U ov9))
lemma ovb : Aug 5 5 10 2 15 22 3 := Z 3 0 2 (V (U ost)) (V (U ova))
lemma ovc : Aug 5 10 10 7 24 5 17 := Z 17 2 5 (V ovb) (V oua)
lemma ovd : Aug 3 4 5 3 4 2 2 := Y 2 0 3 (U o15) (U o99)
lemma ove : Aug 4 5 6 3 8 5 4 := Z 4 0 3 (V (U odv)) (V (U ovd))
lemma ovf : Aug 4 5 6 3 11 5 2 := Z 2 1 2 (V (U oc9)) (V (U o11))
lemma ovg : Aug 4 6 10 6 19 6 2 := Z 2 3 3 (V ove) (V ovf)
lemma ovh : Aug 2 2 6 1 4 4 0 := Z 0 0 1 (V o9) (U on)
lemma ovi : Aug 2 4 6 1 8 4 1 := Y 4 0 1 ofp ovh
lemma ovj : Aug 4 4 6 3 3 6 4 := Z 4 1 2 (V (U o6y)) o6z
lemma ovk : Aug 4 6 6 4 7 5 5 := Z 5 1 3 (V (U ovi)) (V ovj)
lemma ovl : Aug 3 6 6 0 16 4 6 := Z 6 0 0 (V (U ouz)) (V (U ouz))
lemma ovm : Aug 2 3 3 1 3 1 1 := Y 1 0 1 (U ocl) ob
lemma ovn : Aug 3 3 4 2 2 2 2 := X 2 0 2 o2g oas
lemma ovo : Aug 3 3 6 3 3 3 1 := Z 1 1 2 (V (U ovm)) ovn
lemma ovp : Aug 3 6 6 3 13 2 3 := Z 3 0 3 (V (U ogt)) (V ovo)
lemma ovq : Aug 6 6 6 3 7 8 13 := Z 13 0 3 (V (U ovl)) (U (V (U ovp)))
lemma ovr : Aug 6 6 10 7 12 18 4 := Z 4 4 3 (V (U ovk)) (V ovq)
lemma ovs : Aug 6 10 10 13 18 6 12 := Z 12 6 7 (V (U ovg)) (V ovr)
lemma ovt : Aug 10 10 11 20 11 29 11 := Z 11 7 13 (V (U ovc)) (V (U ovs))
lemma ovu : Aug 10 11 20 31 75 22 0 := Z 0 11 20 (V (U ov5)) (V (U ovt))
lemma ovv : Aug 11 20 20 54 65 0 52 := Z 52 23 31 (V (U ouk)) (V (U ovu))
lemma mhj : M 1 2 3 0 0 0 0 1 0 0 0 := P (by decide)
lemma mhk : M 2 2 2 0 0 1 2 1 1 0 1 := K 2 0 0 m3 (N 1 1 0 2 (V (U o6)))
lemma mhl : M 2 2 3 0 0 1 2 1 1 0 0 := K 2 0 0 m2 mhk
lemma mhm : M 3 2 3 0 0 1 2 1 0 0 0 := I 0 0 0 mhj mhl
lemma mhn : M 1 2 3 0 2 0 0 1 0 2 0 := P (by decide)
lemma mho : M 3 2 3 0 2 1 2 1 0 2 0 := I 2 0 0 mhn (N 1 1 2 0 (U ot))
lemma mhp : M 3 4 3 0 2 1 4 1 0 0 0 := J 1 0 0 mhm mho
lemma mhq : M 1 2 2 0 0 0 0 1 0 0 3 := P (by decide)
lemma mhr : M 3 2 2 0 0 0 4 1 0 0 3 := I 0 0 0 mhq (N 1 1 0 3 o3o)
lemma mhs : M 3 4 2 0 4 0 4 1 0 0 3 := J 0 0 0 mhr (N 1 0 2 3 (U (V o6n)))
lemma mht : M 3 4 5 0 6 1 4 1 0 0 0 := K 4 0 0 mhp mhs
lemma mhu : M 3 2 1 0 0 0 3 1 3 0 0 := R (by decide)
lemma mhv : M 3 2 1 0 0 0 3 1 3 0 1 := R (by decide)
lemma mhw : M 3 2 2 0 0 0 3 1 3 0 0 := K 3 0 0 mhu mhv
lemma mhx : M 3 4 2 0 2 0 6 1 3 0 0 := J 0 0 0 mhw (N 1 3 2 0 (U (V oe)))
lemma mhy : M 3 4 5 1 5 1 5 1 3 0 0 := K 5 0 1 mhx (N 1 3 0 2 (V o1d))
lemma mhz : M 6 4 5 1 5 2 9 1 0 0 0 := I 5 0 1 mht mhy
lemma mi0 : M 1 4 2 0 2 0 1 1 0 0 5 := P (by decide)
lemma mi1 : M 3 4 2 0 2 1 5 1 0 0 5 := I 2 0 0 mi0 (N 1 1 0 5 (V o5))
lemma mi2 : M 1 4 3 0 3 0 1 1 0 0 7 := P (by decide)
lemma mi3 : M 3 4 3 1 2 1 4 1 0 0 7 := I 2 0 1 mi2 (N 1 1 0 7 (V os))
lemma mi4 : M 3 4 5 1 4 2 4 1 0 0 5 := K 4 0 1 mi1 mi3
lemma mi5 : M 6 4 5 1 4 7 9 1 0 0 5 := I 4 1 0 mi4 (N 1 3 0 5 opo)
lemma mi6 : M 6 4 10 2 9 9 8 1 0 0 0 := K 8 1 1 mhz mi5
lemma mi7 : M 2 1 4 0 2 2 0 1 0 4 0 := Q (by decide)
lemma mi8 : M 1 2 2 0 0 0 0 1 0 5 0 := P (by decide)
lemma mi9 : M 2 2 2 0 0 0 2 1 0 5 0 := I 0 0 0 mi8 (N 1 1 5 0 o1)
lemma mia : M 2 2 4 1 0 1 1 1 0 5 0 := K 1 0 1 mi9 (N 1 0 5 2 o8)
lemma mib : M 2 3 4 1 2 1 1 1 0 4 0 := J 1 0 1 mi7 mia
lemma mic : M 2 1 4 0 2 2 0 1 0 7 0 := Q (by decide)
lemma mid : M 2 1 4 0 0 2 1 1 0 8 0 := Q (by decide)
lemma mie : M 2 1 4 0 2 2 0 1 0 9 0 := Q (by decide)
lemma mif : M 2 2 4 0 2 2 1 1 0 8 0 := J 2 0 0 mid mie
lemma mig : M 2 3 4 0 4 2 1 1 0 7 0 := J 2 0 0 mic mif
lemma mih : M 2 6 4 1 6 1 2 1 0 4 0 := J 1 1 0 mib mig
lemma mii : M 6 6 4 1 6 3 16 1 0 4 0 := I 6 1 0 mih (N 1 2 4 0 (V opp))
lemma mij : M 6 6 10 4 16 7 13 1 0 4 0 := K 13 1 3 mii (N 1 0 4 4 (U ops))
lemma mik : M 6 10 10 6 25 5 21 1 0 0 0 := J 5 2 4 mi6 mij
lemma mil : M 2 2 1 0 0 0 2 1 6 0 0 := R (by decide)
lemma mim : M 2 2 1 0 0 0 2 1 6 0 1 := R (by decide)
lemma min : M 2 2 2 0 0 0 2 1 6 0 0 := K 2 0 0 mil mim
lemma mio : M 2 1 2 0 0 2 0 1 8 0 0 := Q (by decide)
lemma mip : M 2 1 2 0 0 2 0 1 8 1 0 := Q (by decide)
lemma miq : M 2 2 2 0 0 2 0 1 8 0 0 := J 2 0 0 mio mip
lemma mir : M 4 2 2 0 0 2 2 1 6 0 0 := I 0 0 0 min miq
lemma mis : M 4 2 5 0 3 5 2 1 6 0 0 := K 2 0 0 mir (N 1 6 0 2 (U (V obq)))
lemma mit : M 2 2 1 0 0 0 2 1 10 0 0 := R (by decide)
lemma miu : M 2 2 1 0 0 0 2 1 10 0 1 := R (by decide)
lemma miv : M 2 2 2 0 0 0 2 1 10 0 0 := K 2 0 0 mit miu
lemma miw : M 2 2 1 0 0 0 2 1 12 0 0 := R (by decide)
lemma mix : M 2 2 1 0 0 0 2 1 12 0 1 := R (by decide)
lemma miy : M 2 2 2 0 0 0 2 1 12 0 0 := K 2 0 0 miw mix
lemma miz : M 4 2 2 0 0 0 4 1 10 0 0 := I 0 0 0 miv miy
lemma mj0 : M 4 2 5 0 3 0 4 1 10 0 0 := K 4 0 0 miz (N 1 10 0 2 (U (V opu)))
lemma mj1 : M 8 2 5 0 3 5 6 1 6 0 0 := I 3 0 0 mis mj0
lemma mj2 : M 8 5 5 3 7 2 14 1 6 0 0 := J 2 0 3 mj1 (N 1 6 2 0 (U (V opy)))
lemma mj3 : M 8 5 10 6 11 12 11 1 6 0 0 := K 11 3 3 mj2 (N 1 6 0 5 (U (V opz)))
lemma mj4 : M 8 10 10 12 19 6 26 1 6 0 0 := J 6 6 6 mj3 (N 1 6 5 0 (U oq0))
lemma mj5 : M 14 10 10 18 13 11 47 1 0 0 0 := I 13 6 12 mik mj4
lemma mj6 : M 1 2 2 0 0 0 0 1 0 0 10 := P (by decide)
lemma mj7 : M 2 2 2 0 0 0 2 1 0 0 10 := I 0 0 0 mj6 (N 1 1 0 10 o1)
lemma mj8 : M 2 5 2 0 3 0 5 1 0 0 10 := J 0 0 0 mj7 (N 1 0 2 10 (V o1h))
lemma mj9 : M 5 5 2 0 3 1 13 1 0 0 10 := I 3 0 0 mj8 (N 1 2 0 10 (V (U o3s)))
lemma mja : M 5 5 1 0 2 0 13 1 0 0 12 := R (by decide)
lemma mjb : M 2 2 2 0 0 0 2 1 0 0 13 := I 0 0 0 m21 (N 1 1 0 13 o1)
lemma mjc : M 2 5 2 0 2 0 6 1 0 0 13 := J 0 0 0 mjb (N 1 0 2 13 (V ode))
lemma mjd : M 5 5 2 0 2 2 13 1 0 0 13 := I 2 0 0 mjc (N 1 2 0 13 (V (U o53)))
lemma mje : M 5 5 3 0 4 2 13 1 0 0 12 := K 13 0 0 mja mjd
lemma mjf : M 5 5 5 0 7 3 13 1 0 0 10 := K 13 0 0 mj9 mje
lemma mjg : M 7 5 5 2 5 4 16 1 0 0 10 := I 5 0 2 mjf (N 1 5 0 10 ogk)
lemma mjh : M 1 2 2 0 0 0 0 1 0 0 15 := P (by decide)
lemma mji : M 2 2 2 0 0 2 0 1 0 0 15 := I 0 0 0 mjh (N 1 1 0 15 (V o1))
lemma mjj : M 2 2 1 0 0 1 0 1 0 0 17 := R (by decide)
lemma mjk : M 2 2 3 0 0 3 0 1 0 0 17 := K 0 0 0 mjj m2y
lemma mjl : M 2 2 5 0 0 5 0 1 0 0 15 := K 0 0 0 mji mjk
lemma mjm : M 2 5 5 2 0 3 1 1 0 0 15 := J 3 0 2 mjl (N 1 0 2 15 ogj)
lemma mjn : M 7 5 5 2 0 11 16 1 0 0 15 := I 0 2 0 mjm (N 1 2 0 15 oq1)
lemma mjo : M 7 5 10 4 5 15 14 1 0 0 10 := K 14 2 2 mjg mjn
lemma mjp : M 7 10 10 8 20 11 23 1 0 0 10 := J 11 4 4 mjo (N 1 0 5 10 (U oq5))
lemma mjq : M 14 10 10 15 13 22 50 1 0 0 10 := I 13 8 7 mjp (N 1 7 0 10 oqk)
lemma mjr : M 14 10 20 33 26 33 32 1 0 0 0 := K 32 18 15 mj5 mjq
lemma mjs : M 1 2 2 0 0 0 0 1 0 10 0 := P (by decide)
lemma mjt : M 2 2 2 0 0 0 2 1 0 10 0 := I 0 0 0 mjs (N 1 1 10 0 o1)
lemma mju : M 4 2 2 0 0 2 4 1 0 10 0 := I 0 0 0 mjt (N 1 2 10 0 o2)
lemma mjv : M 4 2 5 0 3 2 4 1 0 10 0 := K 4 0 0 mju (N 1 0 10 2 (U (V opu)))
lemma mjw : M 4 3 1 0 0 1 6 1 0 12 0 := R (by decide)
lemma mjx : M 2 1 2 0 0 1 1 1 0 12 1 := Q (by decide)
lemma mjy : M 1 2 2 0 2 0 0 1 0 13 1 := P (by decide)
lemma mjz : M 2 2 2 1 1 0 0 1 0 13 1 := I 1 0 1 mjy (N 1 1 13 1 o7)
lemma mk0 : M 2 3 2 1 1 0 1 1 0 12 1 := J 0 0 1 mjx mjz
lemma mk1 : M 4 3 2 1 1 0 5 1 0 12 1 := I 1 1 0 mk0 (N 1 2 12 1 (V ode))
lemma mk2 : M 4 3 4 1 4 0 5 1 0 12 1 := K 5 1 0 mk1 (N 1 0 12 3 (U (V (U o1i))))
lemma mk3 : M 4 3 5 1 4 1 5 1 0 12 0 := K 5 0 1 mjw mk2
lemma mk4 : M 4 5 5 1 7 1 9 1 0 10 0 := J 1 0 1 mjv mk3
lemma mk5 : M 7 5 5 3 5 1 16 1 0 10 0 := I 5 1 2 mk4 (N 1 4 10 0 oql)
lemma mk6 : M 7 5 10 6 5 11 13 1 0 10 0 := K 13 3 3 mk5 (N 1 0 10 5 (U (V o7i)))
lemma mk7 : M 1 2 2 0 0 0 0 1 0 15 0 := P (by decide)
lemma mk8 : M 3 2 2 0 0 2 2 1 0 15 0 := I 0 0 0 mk7 (N 1 1 15 0 o2)
lemma mk9 : M 3 2 5 0 2 5 2 1 0 15 0 := K 2 0 0 mk8 (N 1 0 15 2 (U og))
lemma mka : M 1 3 3 0 3 0 0 1 0 17 0 := P (by decide)
lemma mkb : M 3 3 3 0 3 2 2 1 0 17 0 := I 3 0 0 mka (N 1 1 17 0 og)
lemma mkc : M 3 3 5 2 4 3 0 1 0 17 0 := K 0 0 2 mkb (N 1 0 17 3 (V (U oqm)))
lemma mkd : M 3 5 5 2 6 3 2 1 0 15 0 := J 3 0 2 mk9 mkc
lemma mke : M 7 5 5 3 5 8 9 1 0 15 0 := I 5 2 1 mkd (N 1 3 15 0 o1f)
lemma mkf : M 7 5 10 6 15 11 6 1 0 15 0 := K 6 3 3 mke (N 1 0 15 5 (U (V o7n)))
lemma mkg : M 7 10 10 12 20 5 19 1 0 10 0 := J 5 6 6 mk6 mkf
lemma mkh : M 14 10 10 19 13 10 49 1 0 10 0 := I 13 12 7 mkg (N 1 7 10 0 oqs)
lemma mki : M 14 10 20 33 26 33 35 1 0 10 0 := K 35 19 14 mkh (N 1 0 10 10 (U (V ora)))
lemma mkj : M 14 20 20 66 52 0 67 1 0 0 0 := J 0 33 33 mjr mki
lemma mkk : M 3 5 2 0 3 1 6 1 0 0 20 := J 1 0 0 m8b (N 1 0 3 20 (U (V ot)))
lemma mkl : M 1 3 3 0 3 0 0 1 0 0 22 := P (by decide)
lemma mkm : M 3 3 3 0 3 1 3 1 0 0 22 := I 3 0 0 mkl (N 1 1 0 22 o4t)
lemma mkn : M 3 5 3 1 5 0 5 1 0 0 22 := J 0 0 1 mkm (N 1 0 3 22 (U ojo))
lemma mko : M 3 5 5 1 8 1 5 1 0 0 20 := K 5 0 1 mkk mkn
lemma mkp : M 6 5 5 2 7 2 12 1 0 0 20 := I 7 1 1 mko (N 1 3 0 20 ojq)
lemma mkq : M 1 2 2 0 0 0 0 1 0 0 25 := P (by decide)
lemma mkr : M 3 2 2 0 0 2 2 1 0 0 25 := I 0 0 0 mkq (N 1 1 0 25 o2)
lemma mks : M 1 2 3 0 0 0 0 1 0 0 27 := P (by decide)
lemma mkt : M 3 2 3 0 0 3 2 1 0 0 27 := I 0 0 0 mks (N 1 1 0 27 oe)
lemma mku : M 3 2 5 0 0 5 2 1 0 0 25 := K 2 0 0 mkr mkt
lemma mkv : M 3 5 5 1 3 4 5 1 0 0 25 := J 4 0 1 mku (N 1 0 2 25 o16)
lemma mkw : M 6 5 5 2 2 8 12 1 0 0 25 := I 2 1 1 mkv (N 1 3 0 25 orb)
lemma mkx : M 6 5 10 4 9 10 10 1 0 0 20 := K 10 2 2 mkp mkw
lemma mky : M 6 10 10 8 23 6 19 1 0 0 20 := J 6 4 4 mkx (N 1 0 5 20 (U og4))
lemma mkz : M 14 10 10 17 14 14 50 1 0 0 20 := I 14 8 9 mky (N 1 6 0 20 ore)
lemma ml0 : M 1 2 2 0 0 0 0 1 0 0 30 := P (by decide)
lemma ml1 : M 2 2 2 0 0 2 0 1 0 0 30 := I 0 0 0 ml0 (N 1 1 0 30 (V o1))
lemma ml2 : M 2 4 2 1 0 1 1 1 0 0 30 := J 1 0 1 ml1 (N 1 0 2 30 o8)
lemma ml3 : M 2 4 1 0 0 1 2 1 0 0 32 := R (by decide)
lemma ml4 : M 2 4 1 0 2 0 2 1 0 0 33 := R (by decide)
lemma ml5 : M 2 4 2 0 2 1 2 1 0 0 32 := K 2 0 0 ml3 ml4
lemma ml6 : M 2 4 4 1 2 2 1 1 0 0 30 := K 1 1 0 ml2 ml5
lemma ml7 : M 6 4 4 1 2 6 10 1 0 0 30 := I 2 1 0 ml6 (N 1 2 0 30 o2x)
lemma ml8 : M 3 4 1 0 2 0 4 1 0 0 34 := R (by decide)
lemma ml9 : M 1 2 2 0 0 0 0 1 0 0 35 := P (by decide)
lemma mla : M 3 2 2 0 0 2 2 1 0 0 35 := I 0 0 0 ml9 (N 1 1 0 35 o2)
lemma mlb : M 3 4 2 1 1 1 3 1 0 0 35 := J 1 0 1 mla (N 1 0 2 35 (U (V ob)))
lemma mlc : M 3 4 3 1 3 1 3 1 0 0 34 := K 3 0 1 ml8 mlb
lemma mld : M 1 2 3 0 0 0 0 1 0 0 37 := P (by decide)
lemma mle : M 3 2 3 0 0 3 2 1 0 0 37 := I 0 0 0 mld (N 1 1 0 37 oe)
lemma mlf : M 3 4 3 0 2 3 4 1 0 0 37 := J 3 0 0 mle (N 1 0 2 37 (U og))
lemma mlg : M 3 4 6 1 5 4 3 1 0 0 34 := K 3 1 0 mlc mlf
lemma mlh : M 6 4 6 1 5 7 10 1 0 0 34 := I 5 1 0 mlg (N 1 3 0 34 orf)
lemma mli : M 6 4 10 2 7 13 9 1 0 0 30 := K 9 1 1 ml7 mlh
lemma mlj : M 6 10 10 6 21 9 22 1 0 0 30 := J 9 2 4 mli (N 1 0 4 30 (U orj))
lemma mlk : M 14 10 10 14 13 22 53 1 0 0 30 := I 13 6 8 mlj (N 1 6 0 30 or9)
lemma mll : M 14 10 20 31 27 36 36 1 0 0 20 := K 36 17 14 mkz mlk
lemma mlm : M 14 20 20 67 54 0 66 1 0 0 20 := J 0 31 36 mll (N 1 0 10 20 (U osd))
lemma mln : M 14 20 40 133 106 0 0 1 0 0 0 := K 0 66 67 mkj mlm
lemma mlo : M 2 2 1 0 0 0 1 0 0 0 0 := R (by decide)
lemma mlp : M 2 2 1 0 0 0 1 0 0 0 1 := R (by decide)
lemma mlq : M 2 2 2 0 0 0 1 0 0 0 0 := K 1 0 0 mlo mlp
lemma mlr : M 2 5 2 0 3 0 4 0 0 0 0 := J 0 0 0 mlq (N 0 0 2 0 (V o1h))
lemma mls : M 2 5 5 0 7 2 4 0 0 0 0 := K 4 0 0 mlr (N 0 0 0 2 (V o3j))
lemma mlt : M 1 2 4 0 2 2 0 0 2 0 0 := P (by decide)
lemma mlu : M 2 2 1 0 0 0 2 0 3 0 0 := R (by decide)
lemma mlv : M 2 2 1 0 0 0 2 0 3 0 1 := R (by decide)
lemma mlw : M 2 2 2 0 0 0 2 0 3 0 0 := K 2 0 0 mlu mlv
lemma mlx : M 2 2 4 1 1 0 1 0 3 0 0 := K 1 0 1 mlw (N 0 3 0 2 (U o8))
lemma mly : M 3 2 4 1 1 2 1 0 2 0 0 := I 1 0 1 mlt mlx
lemma mlz : M 3 2 5 1 1 4 1 0 2 0 0 := K 1 1 0 mly (N 0 2 0 4 (U (V (U ocl))))
lemma mm0 : M 3 5 5 1 6 4 4 0 2 0 0 := J 4 1 0 mlz (N 0 2 2 0 osf)
lemma mm1 : M 5 5 5 1 6 6 8 0 0 0 0 := I 6 0 1 mls mm0
lemma mm2 : M 5 5 10 1 17 11 8 0 0 0 0 := K 8 1 0 mm1 (N 0 0 0 5 (U (V osh)))
lemma mm3 : M 5 10 10 6 26 6 16 0 0 0 0 := J 6 1 5 mm2 (N 0 0 5 0 (U osn))
lemma mm4 : M 3 2 1 0 0 0 3 0 5 0 0 := R (by decide)
lemma mm5 : M 3 2 1 0 0 0 3 0 5 0 1 := R (by decide)
lemma mm6 : M 3 2 2 0 0 0 3 0 5 0 0 := K 3 0 0 mm4 mm5
lemma mm7 : M 3 4 2 0 2 0 6 0 5 0 0 := J 0 0 0 mm6 (N 0 5 2 0 (U (V oe)))
lemma mm8 : M 3 4 5 0 4 3 6 0 5 0 0 := K 6 0 0 mm7 (N 0 5 0 2 (V o29))
lemma mm9 : M 3 2 1 0 0 0 3 0 8 0 0 := R (by decide)
lemma mma : M 3 2 1 0 0 0 3 0 8 0 1 := R (by decide)
lemma mmb : M 3 2 2 0 0 0 3 0 8 0 0 := K 3 0 0 mm9 mma
lemma mmc : M 3 4 2 0 2 0 6 0 8 0 0 := J 0 0 0 mmb (N 0 8 2 0 (U (V oe)))
lemma mmd : M 3 4 5 2 2 2 4 0 8 0 0 := K 4 0 2 mmc (N 0 8 0 2 (V opw))
lemma mme : M 6 4 5 2 2 5 10 0 5 0 0 := I 2 0 2 mm8 mmd
lemma mmf : M 6 4 10 3 6 12 9 0 5 0 0 := K 9 2 1 mme (N 0 5 0 5 (U (V ocw)))
lemma mmg : M 6 10 10 7 25 8 19 0 5 0 0 := J 8 3 4 mmf (N 0 5 4 0 (U osq))
lemma mmh : M 11 10 10 13 19 14 35 0 0 0 0 := I 19 6 7 mm3 mmg
lemma mmi : M 11 10 20 26 42 26 22 0 0 0 0 := K 22 13 13 mmh (N 0 0 0 10 (U (V otd)))
lemma mmj : M 11 20 20 52 68 0 54 0 0 0 0 := J 0 26 26 mmi (N 0 0 10 0 (U otv))
lemma mmk : M 11 20 40 106 133 0 0 0 0 0 0 := K 0 52 54 mmj (N 0 0 0 20 ovv)
lemma leaf86 : Aug 20 25 40 241 0 0 0 := (U (combine (by decide) mln mmk))
lemma ovw : Aug 3 5 5 0 5 3 9 := Z 9 0 0 (V (U o4f)) (V o6b)
lemma ovx : Aug 2 4 6 1 9 5 0 := Z 0 0 1 (V (U o4p)) (V oet)
lemma ovy : Aug 4 5 6 1 14 9 1 := Y 9 1 0 (U ovx) (U oft)
lemma ovz : Aug 5 6 9 2 15 7 13 := Z 13 1 1 (V (U ovy)) (V orm)
lemma ow0 : Aug 2 4 5 2 2 2 2 := Y 2 1 1 o13 o13
lemma ow1 : Aug 3 4 5 2 2 6 2 := X 2 0 2 oce ow0
lemma ow2 : Aug 5 5 10 0 9 25 8 := Z 8 0 0 (V oq1) (V obi)
lemma ow3 : Aug 5 6 10 4 24 14 2 := Z 2 2 2 (V (U oh6)) (V (U oh6))
lemma ow4 : Aug 6 10 10 8 28 4 20 := Z 20 4 4 (V (U ow3)) (V (U ow3))
lemma ow5 : Aug 1 2 5 0 5 3 0 := matrix_leaf (by decide)
lemma ow6 : Aug 2 2 5 0 3 5 1 := Y 5 0 0 (U o89) (U ow5)
lemma ow7 : Aug 2 5 5 0 13 2 3 := Z 3 0 0 (V (U ow6)) (V o3s)
lemma ow8 : Aug 5 5 5 2 4 5 11 := Z 11 0 2 (V (U ow7)) (V (U osl))
lemma ow9 : Aug 4 5 6 1 12 7 4 := Z 4 1 0 (V (U oc9)) (V (U o20))
lemma owa : Aug 2 5 6 0 13 2 4 := Z 4 0 0 (V o3j) (V o4f)
lemma owb : Aug 3 5 6 1 12 6 2 := Y 6 1 0 (U of5) (U oi4)
lemma owc : Aug 5 5 6 1 8 12 6 := Y 12 0 1 (U owa) (U owb)
lemma owd : Aug 5 6 9 2 15 10 11 := Z 11 1 1 (V (U ow9)) (V owc)
lemma owe : Aug 4 5 6 2 11 4 5 := Z 5 0 2 (V (U odv)) (V (U oty))
lemma owf : Aug 5 6 9 5 12 8 8 := Z 8 2 3 (V (U owe)) (V of4)
lemma owg : Aug 6 9 10 7 18 19 10 := Z 10 2 5 (V (U owd)) (V (U owf))
lemma owh : Aug 4 6 10 2 25 14 2 := Z 2 1 1 (V o9w) (V orl)
lemma owi : Aug 3 4 6 1 9 4 3 := Z 3 0 1 (V ocb) (V (U o1d))
lemma owj : Aug 3 4 6 2 8 2 3 := Z 3 1 1 (V (U oo)) op
lemma owk : Aug 4 6 6 3 6 6 7 := Z 7 1 2 (V (U owi)) (V (U owj))
lemma owl : Aug 6 6 10 6 14 21 3 := Z 3 3 3 (V (U owk)) (V (U ogd))
lemma owm : Aug 6 10 10 8 28 5 19 := Z 19 2 6 (V (U owh)) (V owl)
lemma own : Aug 10 10 11 13 10 37 23 := Z 23 5 8 (V (U osx)) (V (U owm))
lemma owo : Aug 2 4 5 0 5 5 2 := Z 2 0 0 (V ok) (V obq)
lemma owp : Aug 2 3 5 0 6 1 3 := Z 3 0 0 (V o1h) o4t
lemma owq : Aug 3 5 5 0 5 6 6 := Z 6 0 0 (V (U owp)) (V odu)
lemma owr : Aug 5 5 9 2 9 13 9 := Z 9 2 0 (V (U op7)) osh
lemma ows : Aug 3 4 5 3 2 6 0 := Y 6 1 2 (U o2p) (U o69)
lemma owt : Aug 4 5 5 3 11 2 2 := Z 2 0 3 (V (U owo)) (V (U ows))
lemma owu : Aug 5 5 9 3 7 8 11 := Z 11 3 0 (V (U owt)) orx
lemma owv : Aug 5 9 10 5 20 20 6 := Z 6 2 3 (V (U owr)) (V owu)
lemma oww : Aug 9 10 11 12 39 16 13 := Z 13 5 7 (V (U owv)) (V (U owg))
lemma owx : Aug 2 5 5 0 10 1 5 := Z 5 0 0 (V o9b) (V otf)
lemma owy : Aug 3 5 5 0 10 1 8 := X 10 0 0 o7z owx
lemma owz : Aug 5 5 5 0 1 10 14 := Y 10 0 0 (U o82) (U owy)
lemma ox0 : Aug 5 5 10 0 24 24 1 := Z 1 0 0 (V (U owz)) (U (V (U owz)))
lemma ox1 : Aug 5 5 10 5 7 19 3 := Z 3 0 5 (V ost) (V oth)
lemma ox2 : Aug 5 10 10 5 31 4 19 := Z 19 0 5 (V ox0) (V ox1)
lemma ox3 : Aug 10 10 11 13 9 38 23 := Z 23 5 8 (V (U ox2)) (V (U owm))
lemma ox4 : Aug 10 11 19 25 25 36 26 := Z 26 12 13 (V (U oww)) (V ox3)
lemma ox5 : Aug 3 3 4 2 1 3 2 := Z 2 1 1 (V (U o4z)) (V (U ovm))
lemma ox6 : Aug 3 4 4 1 1 4 5 := Z 5 0 1 (V (U o1i)) (V (U o1c))
lemma ox7 : Aug 4 5 7 3 12 3 5 := Z 5 1 2 (V (U o2s)) (V o6h)
lemma ox8 : Aug 5 7 9 6 10 10 9 := Z 9 3 3 (V (U ox7)) (V o48)
lemma ox9 : Aug 1 4 5 0 0 0 4 := matrix_leaf (by decide)
lemma oxa : Aug 1 4 5 0 0 5 0 := matrix_leaf (by decide)
lemma oxb : Aug 2 4 5 0 0 5 4 := X 0 0 0 ox9 oxa
lemma oxc : Aug 2 5 8 0 5 6 5 := Z 5 0 0 (V oxb) (V owo)
lemma oxd : Aug 5 5 8 3 2 14 9 := X 2 0 3 oxc opy
lemma oxe : Aug 5 5 5 0 6 9 10 := Z 10 0 0 (V (U o80)) (V (U obh))
lemma oxf : Aug 5 5 7 1 12 13 5 := Z 5 1 0 (V (U of2)) (V (U oxe))
lemma oxg : Aug 2 4 5 0 13 1 2 := Z 2 0 0 (V (U o1q)) (V oz)
lemma oxh : Aug 4 5 5 1 2 4 12 := Z 12 0 1 (V (U oxg)) (V (U o4m))
lemma oxi : Aug 5 5 7 3 11 15 0 := Z 0 2 1 (U (V (U o6c))) (V (U oxh))
lemma oxj : Aug 5 7 10 4 27 5 10 := Z 10 1 3 (V oxf) (V (U oxi))
lemma oxk : Aug 5 5 7 2 5 10 10 := Z 10 2 0 (V (U oka)) ost
lemma oxl : Aug 5 7 10 4 27 15 3 := Z 3 2 2 (V (U oxk)) (V (U okp))
lemma oxm : Aug 7 10 10 8 20 13 23 := Z 23 4 4 (V (U oxj)) (V (U oxl))
lemma oxn : Aug 2 5 8 0 18 4 3 := Z 3 0 0 (V o45) (V o45)
lemma oxo : Aug 3 4 5 0 12 6 0 := X 12 0 0 o22 o23
lemma oxp : Aug 3 5 8 1 17 3 5 := Z 5 0 1 (V oxo) (V o2i)
lemma oxq : Aug 5 5 8 1 7 17 8 := Y 17 0 1 (U oxn) (U oxp)
lemma oxr : Aug 5 8 10 3 35 14 5 := Z 5 1 2 (V (U oxq)) (V (U oiv))
lemma oxs : Aug 5 5 8 2 11 21 1 := Z 1 1 1 (V (U oxh)) (V (U o7h))
lemma oxt : Aug 5 8 10 4 34 7 9 := Z 9 2 2 (V (U ol3)) (V (U oxs))
lemma oxu : Aug 8 10 10 7 21 14 31 := Z 31 3 4 (V (U oxr)) (V (U oxt))
lemma oxv : Aug 10 10 15 15 27 54 13 := Z 13 8 7 (V (U oxm)) (V (U oxu))
lemma oxw : Aug 7 9 10 12 20 18 4 := Z 4 6 6 (V (U ox8)) (V (U ox8))
lemma oxx : Aug 5 8 9 4 8 12 16 := Z 16 2 2 (V (U oa3)) (V oiv)
lemma oxy : Aug 8 9 10 8 24 32 4 := Z 4 4 4 (V (U oxx)) (V (U oxx))
lemma oxz : Aug 9 10 15 20 50 8 12 := Z 12 12 8 (V (U oxw)) (V (U oxy))
lemma oy0 : Aug 5 7 10 4 28 10 6 := Z 6 2 2 (V (U o63)) (V (U o63))
lemma oy1 : Aug 7 10 10 8 20 12 24 := Z 24 4 4 (V (U oy0)) (V (U oy0))
lemma oy2 : Aug 10 10 15 15 26 55 13 := Z 13 8 7 (V (U oy1)) (V (U oxu))
lemma oy3 : Aug 10 15 19 35 34 25 35 := Z 35 20 15 (V (U oxz)) (V oy2)
lemma oy4 : Aug 4 5 7 1 18 8 2 := Z 2 0 1 (V (U ofe)) (V (U o95))
lemma oy5 : Aug 5 7 9 3 13 7 16 := Z 16 1 2 (V (U oy4)) (V okp)
lemma oy6 : Aug 1 3 4 0 6 1 1 := matrix_leaf (by decide)
lemma oy7 : Aug 3 4 4 0 3 4 6 := Z 6 0 0 (V (U oy6)) (V o29)
lemma oy8 : Aug 4 4 5 1 6 9 2 := Z 2 1 0 (V (U ohr)) (V (U oy7))
lemma oy9 : Aug 4 5 7 1 15 5 6 := Z 6 0 1 (V (U odv)) (V (U oy8))
lemma oya : Aug 5 7 9 3 13 11 13 := Z 13 1 2 (V (U oy9)) (V o63)
lemma oyb : Aug 7 9 10 6 18 29 10 := Z 10 3 3 (V (U oy5)) (V (U oya))
lemma oyc : Aug 5 8 9 3 15 9 17 := Z 17 1 2 (V (U om3)) (V oiv)
lemma oyd : Aug 8 9 10 6 18 34 12 := Z 12 3 3 (V (U oyc)) (V (U oyc))
lemma oye : Aug 9 10 15 12 63 22 12 := Z 12 6 6 (V (U oyb)) (V (U oyd))
lemma oyf : Aug 7 10 10 8 20 10 26 := Z 26 4 4 (V (U oqj)) (V (U oqj))
lemma oyg : Aug 10 10 15 15 21 60 13 := Z 13 8 7 (V (U oyf)) (V (U oox))
lemma oyh : Aug 10 15 19 27 43 25 48 := Z 48 12 15 (V (U oye)) (V oyg)
lemma oyi : Aug 5 7 9 4 9 11 13 := Z 13 2 2 (V (U ok3)) (V oqh)
lemma oyj : Aug 7 9 10 8 22 26 5 := Z 5 4 4 (V (U oyi)) (V (U oyi))
lemma oyk : Aug 5 5 8 3 12 12 4 := Z 4 3 0 (U (V (U o9a))) (V (U obi))
lemma oyl : Aug 5 8 9 5 18 10 10 := Z 10 2 3 (V (U ol1)) (V oyk)
lemma oym : Aug 8 9 10 10 20 20 13 := Z 13 5 5 (V (U oyl)) (V (U oyl))
lemma oyn : Aug 9 10 15 18 46 18 12 := Z 12 8 10 (V (U oyj)) (V (U oym))
lemma oyo : Aug 5 7 10 3 26 20 2 := Z 2 1 2 (V (U ojj)) (V (U oof))
lemma oyp : Aug 5 5 7 5 7 13 0 := Z 0 0 5 (V (U ovw)) (V (U o8g))
lemma oyq : Aug 5 7 10 10 19 5 2 := Z 2 5 5 (V oj3) (V (U oyp))
lemma oyr : Aug 7 10 10 13 25 4 16 := Z 16 3 10 (V (U oyo)) (V (U oyq))
lemma oys : Aug 4 4 8 2 5 12 4 := Z 4 0 2 (V o8p) (V o6z)
lemma oyt : Aug 4 6 8 3 18 4 6 := Z 6 1 2 (V (U opq)) (V (U ooo))
lemma oyu : Aug 4 8 10 5 30 10 2 := Z 2 2 3 (V (U oys)) (V oyt)
lemma oyv : Aug 4 5 6 1 10 5 7 := Z 7 0 1 (V (U occ)) (V (U o2s))
lemma oyw : Aug 4 5 6 2 9 2 8 := Z 8 0 2 (V (U o2a)) (V (U oma))
lemma oyx : Aug 5 6 8 3 7 15 8 := Z 8 1 2 (V (U oyv)) (V (U oyw))
lemma oyy : Aug 4 5 6 2 10 0 9 := Z 9 1 1 (V (U ob2)) (V (U ob2))
lemma oyz : Aug 4 5 6 2 10 6 4 := Z 4 1 1 (V (U o2i)) (V (U o2i))
lemma oz0 : Aug 5 6 8 4 6 13 8 := Z 8 2 2 (V (U oyy)) (V (U oyz))
lemma oz1 : Aug 6 8 10 7 28 16 3 := Z 3 3 4 (V (U oyx)) (V (U oz0))
lemma oz2 : Aug 8 10 10 12 26 5 23 := Z 23 5 7 (V (U oyu)) (V (U oz1))
lemma oz3 : Aug 10 10 15 25 9 39 13 := Z 13 13 12 (V (U oyr)) (V (U oz2))
lemma oz4 : Aug 10 15 19 43 27 25 21 := Z 21 18 25 (V (U oyn)) (V oz3)
lemma oz5 : Aug 15 19 20 70 50 69 0 := Z 0 27 43 (V (U oyh)) (V (U oz4))
lemma mml : M 1 5 2 0 0 0 0 1 0 0 0 := P (by decide)
lemma mmm : M 2 1 2 0 0 2 0 1 3 0 0 := Q (by decide)
lemma mmn : M 2 1 2 0 0 2 0 1 3 1 0 := Q (by decide)
lemma mmo : M 2 2 2 0 0 2 0 1 3 0 0 := J 2 0 0 mmm mmn
lemma mmp : M 4 2 2 0 0 2 2 1 1 0 0 := I 0 0 0 m4 mmo
lemma mmq : M 4 5 2 0 0 2 11 1 1 0 0 := J 2 0 0 mmp (N 1 1 2 0 (U (V (U oct))))
lemma mmr : M 5 5 2 0 0 2 11 1 0 0 0 := I 0 0 0 mml mmq
lemma mms : M 2 2 2 0 0 0 2 1 0 0 2 := I 0 0 0 m6 (N 1 1 0 2 o1)
lemma mmt : M 2 5 2 0 3 0 5 1 0 0 2 := J 0 0 0 mms (N 1 0 2 2 (V o1h))
lemma mmu : M 5 5 2 3 0 0 8 1 0 0 2 := I 0 0 3 mmt (N 1 2 0 2 (V (U osi)))
lemma mmv : M 5 5 4 3 0 2 8 1 0 0 0 := K 8 0 3 mmr mmu
lemma mmw : M 2 1 2 0 0 2 0 1 0 0 4 := Q (by decide)
lemma mmx : M 2 1 2 0 0 2 0 1 0 1 4 := Q (by decide)
lemma mmy : M 2 2 2 0 1 2 0 1 0 1 4 := J 2 0 0 mmx (N 1 0 2 4 (U (V o6)))
lemma mmz : M 2 3 2 0 1 2 0 1 0 0 4 := J 2 0 0 mmw mmy
lemma mn0 : M 1 3 3 0 3 0 0 1 0 0 6 := P (by decide)
lemma mn1 : M 2 3 3 0 3 2 0 1 0 0 6 := I 3 0 0 mn0 (N 1 1 0 6 (V of))
lemma mn2 : M 2 3 5 0 4 4 0 1 0 0 4 := K 0 0 0 mmz mn1
lemma mn3 : M 2 5 5 0 5 4 2 1 0 0 4 := J 4 0 0 mn2 (N 1 0 3 4 o3i)
lemma mn4 : M 5 5 5 0 5 7 11 1 0 0 4 := I 5 0 0 mn3 (N 1 2 0 4 ovw)
lemma mn5 : M 5 5 9 3 5 9 8 1 0 0 0 := K 8 3 0 mmv mn4
lemma mn6 : M 2 2 4 0 2 0 2 1 0 5 0 := K 2 0 0 mi9 (N 1 0 5 2 (U o2))
lemma mn7 : M 1 3 3 0 3 0 0 1 0 7 0 := P (by decide)
lemma mn8 : M 2 3 3 0 3 0 2 1 0 7 0 := I 3 0 0 mn7 (N 1 1 7 0 of)
lemma mn9 : M 2 3 4 0 5 0 2 1 0 7 0 := K 2 0 0 mn8 (N 1 0 7 3 (V (U ocl)))
lemma mna : M 2 5 4 0 7 0 4 1 0 5 0 := J 0 0 0 mn6 mn9
lemma mnb : M 5 5 4 2 5 1 9 1 0 5 0 := I 5 0 2 mna (N 1 2 5 0 (V oty))
lemma mnc : M 5 5 9 2 10 10 9 1 0 5 0 := K 9 2 0 mnb (N 1 0 5 4 osh)
lemma mnd : M 5 10 9 5 15 7 17 1 0 0 0 := J 7 3 2 mn5 mnc
lemma mne : M 3 5 4 1 4 0 8 1 5 0 0 := J 0 1 0 m5k (N 1 5 2 0 (U ofd))
lemma mnf : M 3 1 2 0 0 3 0 1 8 0 0 := Q (by decide)
lemma mng : M 3 1 2 0 0 3 0 1 8 1 0 := Q (by decide)
lemma mnh : M 3 2 2 0 0 3 0 1 8 0 0 := J 3 0 0 mnf mng
lemma mni : M 3 5 2 1 0 2 3 1 8 0 0 := J 2 0 1 mnh (N 1 8 2 0 (V (U o4z)))
lemma mnj : M 3 5 4 1 4 4 3 1 8 0 0 := K 3 1 0 mni (N 1 8 0 2 (V (U o3j)))
lemma mnk : M 6 5 4 2 3 4 11 1 5 0 0 := I 3 1 1 mne mnj
lemma mnl : M 6 5 9 5 6 12 8 1 5 0 0 := K 8 2 3 mnk (N 1 5 0 4 (U (V of4)))
lemma mnm : M 6 10 9 7 13 10 21 1 5 0 0 := J 10 5 2 mnl (N 1 5 5 0 (U ovz))
lemma mnn : M 11 10 9 12 8 17 38 1 0 0 0 := I 8 5 7 mnd mnm
lemma mno : M 1 2 2 0 0 0 0 1 0 0 11 := P (by decide)
lemma mnp : M 2 2 2 0 0 0 2 1 0 0 11 := I 0 0 0 mno (N 1 1 0 11 o1)
lemma mnq : M 2 2 4 0 0 0 2 1 0 0 9 := K 2 0 0 mcb mnp
lemma mnr : M 2 5 4 0 4 0 6 1 0 0 9 := J 0 0 0 mnq (N 1 0 2 9 o2h)
lemma mns : M 5 5 4 2 2 2 12 1 0 0 9 := I 2 0 2 mnr (N 1 2 0 9 (V ow1))
lemma mnt : M 5 5 2 1 1 1 13 1 0 0 13 := I 1 0 1 mjc (N 1 2 0 13 (V (U o5p)))
lemma mnu : M 2 2 2 0 0 0 2 1 0 0 15 := I 0 0 0 mjh (N 1 1 0 15 o1)
lemma mnv : M 2 5 2 0 2 0 6 1 0 0 15 := J 0 0 0 mnu (N 1 0 2 15 (V ode))
lemma mnw : M 5 5 2 1 1 1 13 1 0 0 15 := I 1 0 1 mnv (N 1 2 0 15 (V (U o5p)))
lemma mnx : M 1 2 2 0 0 0 0 1 0 0 17 := P (by decide)
lemma mny : M 2 2 2 0 0 0 2 1 0 0 17 := I 0 0 0 mnx (N 1 1 0 17 o1)
lemma mnz : M 2 5 2 0 3 0 5 1 0 0 17 := J 0 0 0 mny (N 1 0 2 17 (V o1h))
lemma mo0 : M 5 5 2 1 2 0 13 1 0 0 17 := I 2 0 1 mnz (N 1 2 0 17 (V (U o2p)))
lemma mo1 : M 5 5 4 2 3 1 12 1 0 0 15 := K 12 1 1 mnw mo0
lemma mo2 : M 5 5 6 3 4 2 11 1 0 0 13 := K 11 1 2 mnt mo1
lemma mo3 : M 5 5 10 5 6 4 9 1 0 0 9 := K 9 2 3 mns mo2
lemma mo4 : M 5 10 10 5 31 4 17 1 0 0 9 := J 4 5 0 mo3 (N 1 0 5 9 (U ow2))
lemma mo5 : M 11 10 10 13 23 8 37 1 0 0 9 := I 23 5 8 mo4 (N 1 5 0 9 ow4)
lemma mo6 : M 11 10 19 25 31 25 25 1 0 0 0 := K 25 12 13 mnn mo5
lemma mo7 : M 3 2 2 0 0 2 2 1 0 10 0 := I 0 0 0 mjs (N 1 1 10 0 o2)
lemma mo8 : M 3 2 4 1 1 3 1 1 0 10 0 := K 1 0 1 mo7 (N 1 0 10 2 (U (V ob)))
lemma mo9 : M 1 3 2 0 0 0 0 1 0 12 0 := P (by decide)
lemma moa : M 3 3 2 0 0 2 3 1 0 12 0 := I 0 0 0 mo9 (N 1 1 12 0 (V oe))
lemma mob : M 3 3 4 0 2 4 3 1 0 12 0 := K 3 0 0 moa (N 1 0 12 2 (V (U og)))
lemma moc : M 3 5 4 1 3 3 4 1 0 10 0 := J 3 1 0 mo8 mob
lemma mod : M 5 5 4 1 3 3 12 1 0 10 0 := I 3 1 0 moc (N 1 3 10 0 (V om1))
lemma moe : M 5 5 9 3 8 7 10 1 0 10 0 := K 10 1 2 mod (N 1 0 10 4 (U ow8))
lemma mof : M 2 1 4 0 0 2 1 1 0 15 0 := Q (by decide)
lemma mog : M 2 2 4 0 2 2 1 1 0 15 0 := J 2 0 0 mof mdt
lemma moh : M 2 1 4 0 0 2 1 1 0 18 0 := Q (by decide)
lemma moi : M 2 1 4 0 2 2 0 1 0 19 0 := Q (by decide)
lemma moj : M 2 2 4 0 2 2 1 1 0 18 0 := J 2 0 0 moh moi
lemma mok : M 2 3 4 0 2 2 2 1 0 17 0 := J 2 0 0 mdu moj
lemma mol : M 2 5 4 0 4 2 3 1 0 15 0 := J 2 0 0 mog mok
lemma mom : M 5 5 4 2 2 4 9 1 0 15 0 := I 2 0 2 mol (N 1 2 15 0 (V ow1))
lemma mon : M 5 5 9 2 12 8 9 1 0 15 0 := K 9 2 0 mom (N 1 0 15 4 (U ojf))
lemma moo : M 5 10 9 5 20 5 19 1 0 10 0 := J 5 3 2 moe mon
lemma mop : M 11 10 9 12 13 15 38 1 0 10 0 := I 13 5 7 moo (N 1 5 10 0 (V owg))
lemma moq : M 11 10 19 25 36 25 25 1 0 10 0 := K 25 12 13 mop (N 1 0 10 9 (U (V own)))
lemma mor : M 11 20 19 50 67 0 50 1 0 0 0 := J 0 25 25 mo6 moq
lemma mos : M 3 3 1 0 1 0 4 1 0 0 19 := R (by decide)
lemma mot : M 3 3 1 0 0 1 4 1 0 0 20 := R (by decide)
lemma mou : M 3 3 2 0 1 1 4 1 0 0 19 := K 4 0 0 mos mot
lemma mov : M 1 3 2 0 0 0 1 1 0 0 21 := P (by decide)
lemma mow : M 3 3 2 0 0 2 4 1 0 0 21 := I 0 0 0 mov (N 1 1 0 21 (V oe))
lemma mox : M 3 3 4 0 1 3 4 1 0 0 19 := K 4 0 0 mou mow
lemma moy : M 3 5 4 3 2 0 4 1 0 0 19 := J 0 0 3 mox (N 1 0 3 19 (U o7j))
lemma moz : M 5 5 4 3 2 2 9 1 0 0 19 := I 2 3 0 moy (N 1 3 0 19 (V owo))
lemma mp0 : M 1 2 2 0 0 0 0 1 0 0 23 := P (by decide)
lemma mp1 : M 2 2 2 0 0 0 2 1 0 0 23 := I 0 0 0 mp0 (N 1 1 0 23 o1)
lemma mp2 : M 2 2 1 0 0 0 2 1 0 0 25 := R (by decide)
lemma mp3 : M 2 2 3 0 0 0 2 1 0 0 25 := K 2 0 0 mp2 mgm
lemma mp4 : M 2 2 5 0 0 0 2 1 0 0 23 := K 2 0 0 mp1 mp3
lemma mp5 : M 2 5 5 0 5 0 6 1 0 0 23 := J 0 0 0 mp4 (N 1 0 2 23 o97)
lemma mp6 : M 5 5 5 0 5 6 12 1 0 0 23 := I 5 0 0 mp5 (N 1 2 0 23 owq)
lemma mp7 : M 5 5 9 3 7 8 9 1 0 0 19 := K 9 3 0 moz mp6
lemma mp8 : M 5 10 9 5 20 6 18 1 0 0 19 := J 6 3 2 mp7 (N 1 0 5 19 (U owr))
lemma mp9 : M 11 10 9 12 13 16 37 1 0 0 19 := I 13 5 7 mp8 (N 1 5 0 19 (V owg))
lemma mpa : M 2 2 2 0 0 0 2 1 0 0 30 := I 0 0 0 ml0 (N 1 1 0 30 o1)
lemma mpb : M 2 2 4 0 0 0 2 1 0 0 28 := K 2 0 0 mgo mpa
lemma mpc : M 2 5 4 0 4 0 6 1 0 0 28 := J 0 0 0 mpb (N 1 0 2 28 o2h)
lemma mpd : M 5 5 4 2 2 2 12 1 0 0 28 := I 2 0 2 mpc (N 1 2 0 28 (V ow1))
lemma mpe : M 2 2 2 0 0 0 2 1 0 0 32 := I 0 0 0 m3o (N 1 1 0 32 o1)
lemma mpf : M 2 5 2 0 2 0 6 1 0 0 32 := J 0 0 0 mpe (N 1 0 2 32 (V ode))
lemma mpg : M 5 5 2 1 1 1 13 1 0 0 32 := I 1 0 1 mpf (N 1 2 0 32 (V (U o5p)))
lemma mph : M 1 2 2 0 0 0 0 1 0 0 34 := P (by decide)
lemma mpi : M 2 2 2 0 0 0 2 1 0 0 34 := I 0 0 0 mph (N 1 1 0 34 o1)
lemma mpj : M 2 5 2 0 2 0 6 1 0 0 34 := J 0 0 0 mpi (N 1 0 2 34 (V ode))
lemma mpk : M 5 5 2 1 1 1 13 1 0 0 34 := I 1 0 1 mpj (N 1 2 0 34 (V (U o5p)))
lemma mpl : M 1 2 2 0 0 0 0 1 0 0 36 := P (by decide)
lemma mpm : M 2 2 2 0 0 0 2 1 0 0 36 := I 0 0 0 mpl (N 1 1 0 36 o1)
lemma mpn : M 2 5 2 0 3 0 5 1 0 0 36 := J 0 0 0 mpm (N 1 0 2 36 (V o1h))
lemma mpo : M 5 5 2 1 2 0 13 1 0 0 36 := I 2 0 1 mpn (N 1 2 0 36 (V (U o2p)))
lemma mpp : M 5 5 4 2 3 1 12 1 0 0 34 := K 12 1 1 mpk mpo
lemma mpq : M 5 5 6 3 4 2 11 1 0 0 32 := K 11 1 2 mpg mpp
lemma mpr : M 5 5 10 5 6 4 9 1 0 0 28 := K 9 2 3 mpd mpq
lemma mps : M 5 10 10 5 31 4 17 1 0 0 28 := J 4 5 0 mpr (N 1 0 5 28 (U ow2))
lemma mpt : M 11 10 10 13 23 9 36 1 0 0 28 := I 23 5 8 mps (N 1 5 0 28 owm)
lemma mpu : M 11 10 19 25 36 25 24 1 0 0 19 := K 24 12 13 mp9 mpt
lemma mpv : M 11 20 19 50 72 0 50 1 0 0 19 := J 0 25 25 mpu (N 1 0 10 19 (U ox4))
lemma mpw : M 11 20 38 100 139 0 0 1 0 0 0 := K 0 50 50 mor mpv
lemma mpx : M 2 2 4 0 2 1 1 0 0 0 0 := K 1 0 0 mlq (N 0 0 0 2 (U (V o9)))
lemma mpy : M 3 2 4 0 2 3 1 0 0 0 0 := I 2 0 0 mpx mlt
lemma mpz : M 3 5 4 2 5 1 3 0 0 0 0 := J 1 0 2 mpy (N 0 0 2 0 (U ox5))
lemma mq0 : M 1 2 4 0 2 2 0 0 3 0 0 := P (by decide)
lemma mq1 : M 3 2 1 0 0 0 3 0 4 0 0 := R (by decide)
lemma mq2 : M 3 2 1 0 0 0 3 0 4 0 1 := R (by decide)
lemma mq3 : M 3 2 2 0 0 0 3 0 4 0 0 := K 3 0 0 mq1 mq2
lemma mq4 : M 3 2 4 0 2 0 3 0 4 0 0 := K 3 0 0 mq3 (N 0 4 0 2 (U (V oe)))
lemma mq5 : M 4 2 4 0 2 2 3 0 3 0 0 := I 2 0 0 mq0 mq4
lemma mq6 : M 4 5 4 1 6 1 8 0 3 0 0 := J 1 0 1 mq5 (N 0 3 2 0 (U ox6))
lemma mq7 : M 7 5 4 3 4 2 11 0 0 0 0 := I 4 2 1 mpz mq6
lemma mq8 : M 7 5 9 6 9 10 8 0 0 0 0 := K 8 3 3 mq7 (N 0 0 0 4 (U (V o1g)))
lemma mq9 : M 7 10 9 12 19 4 17 0 0 0 0 := J 4 6 6 mq8 (N 0 0 5 0 (U ox8))
lemma mqa : M 1 2 4 0 2 2 0 0 7 0 0 := P (by decide)
lemma mqb : M 3 2 4 0 2 0 3 0 8 0 0 := K 3 0 0 mmb (N 0 8 0 2 (U (V oe)))
lemma mqc : M 4 2 4 0 2 2 3 0 7 0 0 := I 2 0 0 mqa mqb
lemma mqd : M 4 5 4 1 5 1 9 0 7 0 0 := J 1 0 1 mqc (N 0 7 2 0 (U o4v))
lemma mqe : M 2 1 2 0 0 2 0 0 11 0 0 := Q (by decide)
lemma mqf : M 2 1 2 0 0 2 0 0 11 1 0 := Q (by decide)
lemma mqg : M 2 2 2 0 0 2 0 0 11 0 0 := J 2 0 0 mqe mqf
lemma mqh : M 2 2 4 0 2 4 0 0 11 0 0 := K 0 0 0 mqg (N 0 11 0 2 (V (U o2)))
lemma mqi : M 2 2 1 0 0 0 2 0 13 0 0 := R (by decide)
lemma mqj : M 2 2 1 0 0 0 2 0 13 0 1 := R (by decide)
lemma mqk : M 2 2 2 0 0 0 2 0 13 0 0 := K 2 0 0 mqi mqj
lemma mql : M 2 2 4 0 2 0 2 0 13 0 0 := K 2 0 0 mqk (N 0 13 0 2 (U o2))
lemma mqm : M 4 2 4 0 2 4 2 0 11 0 0 := I 2 0 0 mqh mql
lemma mqn : M 4 5 4 0 6 4 7 0 11 0 0 := J 4 0 0 mqm (N 0 11 2 0 (U o8k))
lemma mqo : M 8 5 4 1 5 5 16 0 7 0 0 := I 5 1 0 mqd mqn
lemma mqp : M 8 5 9 4 14 7 13 0 7 0 0 := K 13 1 3 mqo (N 0 7 0 4 (U (V oxd)))
lemma mqq : M 8 10 9 7 24 4 33 0 7 0 0 := J 4 4 3 mqp (N 0 7 5 0 (U omh))
lemma mqr : M 15 10 9 19 12 8 50 0 0 0 0 := I 12 12 7 mq9 mqq
lemma mqs : M 15 10 19 34 25 35 35 0 0 0 0 := K 35 19 15 mqr (N 0 0 0 9 (U (V oxv)))
lemma mqt : M 15 20 19 69 50 0 70 0 0 0 0 := J 0 34 35 mqs (N 0 0 10 0 (U oy3))
lemma mqu : M 15 20 38 139 100 0 0 0 0 0 0 := K 0 69 70 mqt (N 0 0 0 19 (V oz5))
lemma leaf88 : Aug 20 26 38 241 0 0 0 := (U (combine (by decide) mpw mqu))
lemma oz6 : Aug 2 3 3 0 9 0 0 := Z 0 0 0 (V (U od)) (V (U ocs))
lemma oz7 : Aug 3 5 6 0 15 3 5 := Z 5 0 0 (V (U otf)) (V o2a)
lemma oz8 : Aug 4 5 6 1 11 9 3 := Z 3 0 1 (V (U ocg)) (V (U oby))
lemma oz9 : Aug 5 6 7 2 12 8 10 := Z 10 1 1 (V (U ot9)) (V (U oz8))
lemma oza : Aug 2 3 6 1 3 5 1 := Y 5 0 1 (U o9m) o9p
lemma ozb : Aug 3 3 6 0 2 4 6 := Z 6 0 0 o5z o5z
lemma ozc : Aug 3 5 6 1 7 3 7 := Y 3 1 0 (U oza) ozb
lemma ozd : Aug 5 6 7 3 11 12 5 := Z 5 1 2 (V (U ozc)) (V (U oaj))
lemma oze : Aug 6 7 10 5 20 15 9 := Z 9 2 3 (V (U oz9)) (V (U ozd))
lemma ozf : Aug 3 3 5 1 2 5 3 := Z 3 1 0 (V (U o4z)) o4h
lemma ozg : Aug 3 4 5 2 6 3 2 := Z 2 0 2 (V (U o1n)) (V ovn)
lemma ozh : Aug 3 5 6 3 9 3 2 := Z 2 1 2 (V (U o14)) (V ozg)
lemma ozi : Aug 5 6 6 4 6 7 8 := Z 8 1 3 (V (U ot9)) (V (U ozh))
lemma ozj : Aug 2 6 6 0 15 1 6 := Z 6 0 0 (V ogs) (V ofs)
lemma ozk : Aug 4 6 6 3 12 3 6 := Z 6 1 2 (V (U ovi)) (V (U ooo))
lemma ozl : Aug 6 6 6 3 7 9 12 := Z 12 0 3 (V (U ozj)) (U (V (U ozk)))
lemma ozm : Aug 6 6 11 7 16 20 3 := Z 3 4 3 (V (U ozi)) (V (U ozl))
lemma ozn : Aug 1 2 5 0 0 0 2 := matrix_leaf (by decide)
lemma ozo : Aug 1 2 5 0 0 5 0 := matrix_leaf (by decide)
lemma ozp : Aug 2 2 5 0 0 5 2 := X 0 0 0 ozn ozo
lemma ozq : Aug 2 4 5 1 0 4 3 := Y 4 0 1 ozp o8b
lemma ozr : Aug 4 5 6 1 8 15 0 := Z 0 1 0 (V (U ozq)) (V (U oc3))
lemma ozs : Aug 5 6 7 2 21 4 7 := Z 7 1 1 (V (U ofy)) (V (U ozr))
lemma ozt : Aug 5 7 11 3 34 17 3 := Z 3 1 2 (V (U ojg)) (V ozs)
lemma ozu : Aug 3 5 6 0 11 3 7 := Y 3 0 0 (U ot1) orf
lemma ozv : Aug 5 6 7 1 8 14 10 := Z 10 0 1 (V (U ozu)) (V (U oyv))
lemma ozw : Aug 3 3 6 0 4 10 2 := Z 2 0 0 (V o5z) (V (U o4h))
lemma ozx : Aug 3 6 6 0 10 3 10 := Z 10 0 0 (V ozw) (V ogt)
lemma ozy : Aug 6 6 7 2 7 20 8 := Z 8 0 2 (V (U ozx)) (V (U o8t))
lemma ozz : Aug 6 7 11 3 34 18 6 := Z 6 1 2 (V (U ozv)) (V (U ozy))
lemma o100 : Aug 7 11 11 6 35 9 31 := Z 31 3 3 (V (U ozt)) (V (U ozz))
lemma o101 : Aug 3 5 6 0 9 3 8 := Y 3 0 0 (U oud) ot3
lemma o102 : Aug 4 5 6 2 7 6 6 := Z 6 1 1 (V (U o1e)) (V (U o2s))
lemma o103 : Aug 5 6 7 2 9 14 7 := Z 7 0 2 (V (U o101)) (V (U o102))
lemma o104 : Aug 6 7 10 4 28 14 7 := Z 7 2 2 (V (U o103)) (V (U o103))
lemma o105 : Aug 1 5 6 0 6 0 4 := matrix_leaf (by decide)
lemma o106 : Aug 2 5 6 0 6 6 3 := Y 6 0 0 o9n oud
lemma o107 : Aug 3 5 6 0 6 6 7 := X 6 0 0 o105 o106
lemma o108 : Aug 4 5 6 2 4 6 8 := Z 8 1 1 (V (U o7g)) (V (U o7g))
lemma o109 : Aug 5 6 7 2 12 15 4 := Z 4 0 2 (V (U o107)) (V (U o108))
lemma o10a : Aug 6 7 10 5 27 9 9 := Z 9 2 3 (V (U o109)) (V (U ozd))
lemma o10b : Aug 7 10 12 9 23 16 23 := Z 23 4 5 (V (U o104)) (V (U o10a))
lemma o10c : Aug 2 6 6 1 12 3 3 := Z 3 0 1 (V o9u) (V of5)
lemma o10d : Aug 3 4 6 1 7 4 4 := Z 4 0 1 (V (U ol)) op
lemma o10e : Aug 4 6 6 2 11 6 6 := Z 6 1 1 (V (U o10d)) (V (U og9))
lemma o10f : Aug 6 6 6 3 9 9 10 := Z 10 1 2 (V (U o10c)) (V (U o10e))
lemma o10g : Aug 6 6 11 6 17 17 6 := Z 6 3 3 (U (V (U ofc))) (V o10f)
lemma o10h : Aug 5 6 6 3 9 6 9 := Z 9 1 2 (V (U ot9)) (V (U o61))
lemma o10i : Aug 3 6 6 3 11 3 3 := Z 3 0 3 (V (U ouz)) (V ovo)
lemma o10j : Aug 6 6 6 6 6 6 8 := Z 8 3 3 (V (U o10i)) (V (U o10i))
lemma o10k : Aug 6 6 11 9 14 15 3 := Z 3 3 6 (V (U o10h)) (U (V o10j))
lemma o10l : Aug 6 11 12 15 32 9 8 := Z 8 6 9 (V o10g) (V (U o10k))
lemma o10m : Aug 5 6 7 2 6 13 10 := Z 10 1 1 (V (U ot9)) (V (U o9w))
lemma o10n : Aug 3 6 6 0 16 3 7 := Y 3 0 0 (U ot2) orf
lemma o10o : Aug 4 6 6 2 14 3 7 := Z 7 1 1 (V (U ovi)) (V (U opq))
lemma o10p : Aug 6 6 7 2 6 14 14 := Z 14 0 2 (V (U o10n)) (V (U o10o))
lemma o10q : Aug 6 7 11 4 27 24 4 := Z 4 2 2 (V (U o10m)) (V (U o10p))
lemma o10r : Aug 4 5 6 2 9 8 3 := Z 3 1 1 (V (U oca)) (V (U o5q))
lemma o10s : Aug 5 6 7 7 8 5 4 := Z 4 5 2 (V (U oi6)) (V (U o10r))
lemma o10t : Aug 3 3 6 0 4 8 3 := Z 3 0 0 (V o4h) (V o4h)
lemma o10u : Aug 3 3 6 3 1 5 1 := Z 1 1 2 (V (U o4z)) ox5
lemma o10v : Aug 3 6 6 3 5 4 5 := Z 5 0 3 (V o10t) (V o10u)
lemma o10w : Aug 6 6 7 4 11 15 4 := Z 4 3 1 (U (V (U o10v))) (V (U oou))
lemma o10x : Aug 6 7 11 11 20 8 4 := Z 4 7 4 (V (U o10s)) (V (U o10w))
lemma o10y : Aug 7 11 12 15 32 8 16 := Z 16 4 11 (V (U o10q)) (V (U o10x))
lemma o10z : Aug 11 12 13 30 17 24 17 := Z 17 15 15 (V (U o10l)) (V (U o10y))
lemma o110 : Aug 4 4 6 1 4 8 6 := Z 6 1 0 (V (U o6y)) o8p
lemma o111 : Aug 4 6 6 1 10 7 8 := Z 8 0 1 (V (U ogn)) (V o110)
lemma o112 : Aug 4 4 4 0 5 5 6 := Z 6 0 0 (U (V (U o2j))) (V (U o2j))
lemma o113 : Aug 4 4 6 1 7 8 4 := Z 4 1 0 (V (U o59)) (V o112)
lemma o114 : Aug 4 6 6 2 11 5 7 := Z 7 1 1 (V (U ovi)) (V o113)
lemma o115 : Aug 6 6 6 3 8 10 10 := Z 10 1 2 (V (U o10c)) (V (U o114))
lemma o116 : Aug 6 6 10 4 17 18 7 := Z 7 1 3 (V (U o111)) (V (U o115))
lemma o117 : Aug 5 5 7 3 6 13 5 := Z 5 2 1 (V (U o17)) (V (U ob5))
lemma o118 : Aug 4 5 6 1 12 1 9 := Z 9 0 1 (V (U o6r)) (V o6g)
lemma o119 : Aug 5 6 7 1 4 15 12 := Z 12 0 1 (V (U ot4)) (V (U o118))
lemma o11a : Aug 6 7 10 2 30 24 3 := Z 3 1 1 (V (U o119)) (V (U o119))
lemma o11b : Aug 2 5 6 0 12 0 6 := X 12 0 0 ot7 ot7
lemma o11c : Aug 5 5 6 1 3 11 11 := Y 11 0 1 (U o11b) (U ot9)
lemma o11d : Aug 5 6 6 2 18 2 8 := Z 8 1 1 (V (U ogu)) (V (U ogu))
lemma o11e : Aug 5 6 11 3 29 19 1 := Z 1 1 2 (V (U o11c)) (V o11d)
lemma o11f : Aug 2 5 6 0 15 6 0 := Z 0 0 0 (V o97) (V oo6)
lemma o11g : Aug 5 6 6 1 9 6 14 := Z 14 0 1 (V (U o11f)) (V (U orl))
lemma o11h : Aug 6 6 11 4 13 28 6 := Z 6 1 3 (V (U o11g)) (V ori)
lemma o11i : Aug 6 11 11 7 32 7 25 := Z 25 3 4 (V (U o11e)) (V o11h)
lemma o11j : Aug 3 5 6 2 4 6 4 := Z 4 1 1 (V ozf) (V ozf)
lemma o11k : Aug 5 6 7 4 18 7 2 := Z 2 2 2 (V (U o11j)) (V (U odg))
lemma o11l : Aug 5 7 11 7 29 7 4 := Z 4 3 4 (V (U o1g)) (V o11k)
lemma o11m : Aug 3 4 5 0 11 3 3 := Z 3 0 0 (V (U o4k)) (V (U ons))
lemma o11n : Aug 4 5 6 1 8 3 10 := Z 10 0 1 (V (U o11m)) (V (U ob2))
lemma o11o : Aug 5 6 7 1 6 18 8 := Z 8 0 1 (V (U o101)) (V (U o11n))
lemma o11p : Aug 1 3 6 0 12 0 1 := matrix_leaf (by decide)
lemma o11q : Aug 1 3 6 0 12 2 0 := matrix_leaf (by decide)
lemma o11r : Aug 2 3 6 0 12 2 1 := X 12 0 0 o11p o11q
lemma o11s : Aug 3 3 6 0 2 12 2 := Y 12 0 0 (U o11p) (U o11r)
lemma o11t : Aug 3 6 6 0 16 2 8 := Y 2 0 0 (U ozb) (U o11s)
lemma o11u : Aug 6 6 7 2 5 15 14 := Z 14 0 2 (V (U o11t)) (V (U o10o))
lemma o11v : Aug 6 7 11 3 33 22 4 := Z 4 1 2 (V (U o11o)) (V (U o11u))
lemma o11w : Aug 7 11 11 10 29 8 26 := Z 26 7 3 (V (U o11l)) (V (U o11v))
lemma o11x : Aug 11 11 13 17 15 51 22 := Z 22 7 10 (V (U o11i)) (V (U o11w))
lemma o11y : Aug 4 4 6 0 7 11 4 := Z 4 0 0 (V (U o1z)) (V (U o8k))
lemma o11z : Aug 4 6 6 1 10 5 10 := Z 10 1 0 (V (U o8u)) (V o11y)
lemma o120 : Aug 2 6 6 0 15 3 4 := Z 4 0 0 (V o9u) (V ofq)
lemma o121 : Aug 2 4 6 2 6 1 2 := Y 1 1 1 (U oac) (U oac)
lemma o122 : Aug 3 4 6 2 6 5 2 := X 6 0 2 og5 o121
lemma o123 : Aug 4 6 6 3 12 4 5 := Z 5 1 2 (V (U og9)) (V (U o122))
lemma o124 : Aug 6 6 6 3 8 8 12 := Z 12 0 3 (V (U o120)) (U (V (U o123)))
lemma o125 : Aug 6 6 10 4 13 22 7 := Z 7 1 3 (V (U o11z)) (V o124)
lemma o126 : Aug 6 10 12 8 26 14 18 := Z 18 4 4 (V o125) (V o125)
lemma o127 : Aug 3 5 6 1 9 3 6 := Z 6 0 1 (V (U o53)) (V o2s)
lemma o128 : Aug 5 6 7 2 10 12 8 := Z 8 1 1 (V (U o127)) (V (U ogv))
lemma o129 : Aug 3 3 6 0 4 6 4 := Y 6 0 0 (U o9r) (U o9u)
lemma o12a : Aug 3 5 6 0 4 6 8 := Y 6 0 0 (U o9s) o129
lemma o12b : Aug 4 5 6 2 2 4 11 := Z 11 1 1 (V (U o4m)) (V (U o4m))
lemma o12c : Aug 5 6 7 2 10 19 2 := Z 2 0 2 (V (U o12a)) (V (U o12b))
lemma o12d : Aug 6 7 10 4 31 10 8 := Z 8 2 2 (V (U o128)) (V (U o12c))
lemma o12e : Aug 5 6 7 3 5 17 5 := Z 5 1 2 (V (U ozc)) (V (U oah))
lemma o12f : Aug 6 7 10 5 30 15 3 := Z 3 2 3 (V (U o10m)) (V (U o12e))
lemma o12g : Aug 7 10 12 9 25 11 26 := Z 26 4 5 (V (U o12d)) (V (U o12f))
lemma o12h : Aug 10 12 13 17 25 44 17 := Z 17 8 9 (V (U o126)) (V (U o12g))
lemma o12i : Aug 3 6 6 0 14 4 7 := Y 4 0 0 (U o129) (U o10t)
lemma o12j : Aug 3 6 6 3 11 2 4 := Y 2 0 3 ofa (U ohh)
lemma o12k : Aug 6 6 6 3 8 9 11 := Z 11 0 3 (V (U o12i)) (U (V (U o12j)))
lemma o12l : Aug 6 6 11 6 14 20 6 := Z 6 3 3 (V (U o10h)) (V o12k)
lemma o12m : Aug 6 6 11 7 17 19 3 := Z 3 4 3 (U (V (U ozi))) (V (U ozl))
lemma o12n : Aug 6 11 12 13 31 9 13 := Z 13 6 7 (V o12l) (V o12m)
lemma o12o : Aug 4 5 6 2 8 4 7 := Z 7 1 1 (V (U o46)) (V (U o46))
lemma o12p : Aug 5 6 7 3 7 13 7 := Z 7 1 2 (V (U o127)) (V (U o12o))
lemma o12q : Aug 1 6 6 0 12 0 4 := matrix_leaf (by decide)
lemma o12r : Aug 2 4 6 0 9 3 3 := Y 3 0 0 oa9 (U o9n)
lemma o12s : Aug 2 6 6 0 12 3 5 := Y 3 0 0 oa9 o12r
lemma o12t : Aug 3 6 6 0 12 3 9 := X 12 0 0 o12q o12s
lemma o12u : Aug 4 6 6 3 9 4 7 := Z 7 1 2 (V (U ogp)) (V (U owj))
lemma o12v : Aug 6 6 7 3 7 16 9 := Z 9 0 3 (V (U o12t)) (V (U o12u))
lemma o12w : Aug 6 7 11 6 29 16 4 := Z 4 3 3 (V (U o12p)) (V (U o12v))
lemma o12x : Aug 7 11 12 12 32 8 23 := Z 23 6 6 (V (U o12w)) (V (U o12w))
lemma o12y : Aug 11 12 13 25 17 36 19 := Z 19 13 12 (V (U o12n)) (V (U o12x))
lemma o12z : Aug 12 13 21 42 80 36 0 := Z 0 17 25 (V (U o12h)) (V (U o12y))
lemma o130 : Aug 5 5 7 2 7 8 10 := Z 10 2 0 (U (V (U oka))) ost
lemma o131 : Aug 5 7 10 5 19 15 5 := Z 5 2 3 (V o130) (V (U o48))
lemma o132 : Aug 5 6 7 2 14 11 6 := Z 6 1 1 (V (U ozc)) (V (U ocw))
lemma o133 : Aug 5 6 7 3 13 8 7 := Z 7 1 2 (V (U ogu)) (V (U o12o))
lemma o134 : Aug 6 7 10 5 19 13 11 := Z 11 2 3 (V (U o132)) (V (U o133))
lemma o135 : Aug 7 10 11 10 28 16 14 := Z 14 5 5 (V (U o131)) (V (U o134))
lemma o136 : Aug 1 3 3 0 4 1 1 := matrix_leaf (by decide)
lemma o137 : Aug 3 3 3 1 2 2 3 := Z 3 0 1 (V (U o136)) (V (U ovm))
lemma o138 : Aug 3 3 5 1 3 6 2 := Z 2 0 1 (V (U o28)) (U (V o137))
lemma o139 : Aug 3 5 5 2 3 4 5 := Z 5 1 1 (V (U o50)) (V o138)
lemma o13a : Aug 5 5 6 2 8 13 3 := Z 3 0 2 (V (U o88)) (V (U o139))
lemma o13b : Aug 5 6 6 2 12 7 8 := Z 8 1 1 (V (U o127)) (V (U ogu))
lemma o13c : Aug 5 6 11 4 25 10 6 := Z 6 2 2 (V (U o13a)) o13b
lemma o13d : Aug 6 6 6 3 5 10 13 := Z 13 0 3 (V (U o10n)) (V (U ovp))
lemma o13e : Aug 6 6 11 5 19 24 3 := Z 3 2 3 (V (U ot6)) (V (U o13d))
lemma o13f : Aug 6 11 11 9 29 9 20 := Z 20 4 5 (V (U o13c)) (V o13e)
lemma o13g : Aug 2 5 5 1 10 2 2 := Z 2 0 1 (V ou) (V o2p)
lemma o13h : Aug 5 5 7 1 6 12 10 := Z 10 1 0 (V (U o13g)) ojf
lemma o13i : Aug 3 5 6 0 10 6 5 := Z 5 0 0 (V (U o97)) (V o2a)
lemma o13j : Aug 2 4 6 1 13 3 0 := Z 0 1 0 (V (U or)) (V o1r)
lemma o13k : Aug 2 3 6 0 6 8 0 := X 6 0 0 o9t o9t
lemma o13l : Aug 3 4 6 0 14 6 1 := Y 6 0 0 (U ogs) (U o13k)
lemma o13m : Aug 4 5 6 1 9 13 1 := Y 13 1 0 (U o13j) (U o13l)
lemma o13n : Aug 5 6 7 1 19 6 9 := Z 9 0 1 (V (U o13i)) (V (U o13m))
lemma o13o : Aug 5 7 11 2 31 19 5 := Z 5 1 1 (V (U o13h)) (V o13n)
lemma o13p : Aug 5 6 7 6 9 8 3 := Z 3 3 3 (V (U ohi)) (V (U or6))
lemma o13q : Aug 6 7 11 10 23 7 5 := Z 5 6 4 (V (U o13p)) (V (U o10w))
lemma o13r : Aug 7 11 11 12 26 10 21 := Z 21 2 10 (V (U o13o)) (V (U o13q))
lemma o13s : Aug 11 11 13 21 19 41 17 := Z 17 9 12 (V (U o13f)) (V (U o13r))
lemma o13t : Aug 3 5 5 1 8 4 4 := Z 4 0 1 (V (U o97)) (V (U o2q))
lemma o13u : Aug 5 5 6 2 8 8 7 := Z 7 1 1 (V (U o13t)) (V (U o13t))
lemma o13v : Aug 5 5 6 2 8 14 2 := Z 2 1 1 (V (U orb)) (V (U orb))
lemma o13w : Aug 5 6 10 4 22 9 6 := Z 6 2 2 (V o13u) (V (U o13v))
lemma o13x : Aug 6 6 10 4 18 22 4 := Z 4 2 2 (V (U ot6)) (V (U ot6))
lemma o13y : Aug 6 10 11 8 27 10 18 := Z 18 4 4 (V (U o13w)) (V o13x)
lemma o13z : Aug 4 5 6 3 3 3 9 := Z 9 1 2 (V (U o66)) (V okk)
lemma o140 : Aug 5 6 7 3 9 16 3 := Z 3 0 3 (V (U o107)) (V (U o13z))
lemma o141 : Aug 6 7 10 5 28 11 7 := Z 7 2 3 (V (U o128)) (V (U o140))
lemma o142 : Aug 7 10 11 9 26 9 24 := Z 24 4 5 (V (U oph)) (V (U o141))
lemma o143 : Aug 10 11 13 17 19 42 18 := Z 18 8 9 (V (U o13y)) (V (U o142))
lemma o144 : Aug 5 6 11 6 19 10 5 := Z 5 3 3 (V (U of4)) ofc
lemma o145 : Aug 6 6 6 3 7 10 11 := Z 11 0 3 (V (U o12i)) (V (U o10i))
lemma o146 : Aug 6 6 11 7 18 18 3 := Z 3 4 3 (U (V (U ozi))) (V (U o145))
lemma o147 : Aug 6 11 11 13 28 8 12 := Z 12 6 7 (V (U o144)) (V o146)
lemma o148 : Aug 11 11 13 19 17 43 22 := Z 22 13 6 (V (U o147)) (V (U o100))
lemma o149 : Aug 11 13 21 36 85 40 0 := Z 0 17 19 (V (U o143)) (V (U o148))
lemma mqv : M 2 1 2 0 0 2 0 1 1 0 0 := Q (by decide)
lemma mqw : M 2 1 2 0 0 2 0 1 1 1 0 := Q (by decide)
lemma mqx : M 2 2 2 0 0 2 0 1 1 0 0 := J 2 0 0 mqv mqw
lemma mqy : M 2 2 3 0 0 4 0 1 1 0 0 := K 0 0 0 mqx (N 1 1 0 2 (V (U o1)))
lemma mqz : M 2 2 2 0 0 1 2 1 3 0 1 := K 2 0 0 md (N 1 3 0 2 (V (U o6)))
lemma mr0 : M 2 2 3 0 0 1 2 1 3 0 0 := K 2 0 0 mc mqz
lemma mr1 : M 4 2 3 0 0 5 2 1 1 0 0 := I 0 0 0 mqy mr0
lemma mr2 : M 5 2 3 0 0 5 2 1 0 0 0 := I 0 0 0 mhj mr1
lemma mr3 : M 3 3 1 0 0 1 3 1 0 2 0 := R (by decide)
lemma mr4 : M 2 1 2 0 1 1 0 1 0 2 1 := Q (by decide)
lemma mr5 : M 2 1 2 0 1 1 0 1 0 3 1 := Q (by decide)
lemma mr6 : M 2 1 2 0 0 1 1 1 0 4 1 := Q (by decide)
lemma mr7 : M 2 2 2 0 1 1 1 1 0 3 1 := J 1 0 0 mr5 mr6
lemma mr8 : M 2 3 2 0 2 1 1 1 0 2 1 := J 1 0 0 mr4 mr7
lemma mr9 : M 3 3 2 0 2 1 3 1 0 2 1 := I 2 0 0 mr8 (N 1 2 2 1 (V ocl))
lemma mra : M 3 3 3 0 2 2 3 1 0 2 0 := K 3 0 0 mr3 mr9
lemma mrb : M 5 3 3 2 0 3 4 1 0 2 0 := I 0 0 2 mra (N 1 3 2 0 oqm)
lemma mrc : M 5 5 3 2 0 3 6 1 0 0 0 := J 3 0 2 mr2 mrb
lemma mrd : M 2 2 1 0 0 0 2 1 0 0 3 := R (by decide)
lemma mre : M 2 2 2 0 0 0 2 1 0 0 4 := I 0 0 0 mo (N 1 1 0 4 o1)
lemma mrf : M 2 2 3 0 0 0 2 1 0 0 3 := K 2 0 0 mrd mre
lemma mrg : M 2 5 3 0 9 0 2 1 0 0 3 := J 0 0 0 mrf (N 1 0 2 3 oz6)
lemma mrh : M 5 5 3 0 9 0 8 1 0 0 3 := I 9 0 0 mrg (N 1 2 0 3 (V (U oo9)))
lemma mri : M 5 5 6 2 9 3 6 1 0 0 0 := K 6 2 0 mrc mrh
lemma mrj : M 2 2 2 0 0 2 0 1 0 5 0 := I 0 0 0 mi8 (N 1 1 5 0 (V o1))
lemma mrk : M 2 2 4 0 4 2 0 1 0 5 0 := K 0 0 0 mrj (N 1 0 5 2 (U (V o3o)))
lemma mrl : M 1 2 2 0 0 0 0 1 0 8 0 := P (by decide)
lemma mrm : M 2 2 2 0 0 0 2 1 0 8 0 := I 0 0 0 mrl (N 1 1 8 0 o1)
lemma mrn : M 2 2 4 1 0 1 1 1 0 8 0 := K 1 0 1 mrm (N 1 0 8 2 o8)
lemma mro : M 2 3 4 1 2 1 1 1 0 7 0 := J 1 0 1 mic mrn
lemma mrp : M 2 5 4 1 6 1 1 1 0 5 0 := J 1 0 1 mrk mro
lemma mrq : M 2 5 6 1 14 1 1 1 0 5 0 := K 1 1 0 mrp (N 1 0 5 4 (V (U ow)))
lemma mrr : M 5 5 6 1 14 4 6 1 0 5 0 := I 14 1 0 mrq (N 1 2 5 0 oz7)
lemma mrs : M 5 10 6 3 23 2 12 1 0 0 0 := J 2 2 1 mri mrr
lemma mrt : M 2 2 1 0 1 0 0 1 5 0 0 := R (by decide)
lemma mru : M 1 2 2 0 1 1 0 1 5 0 1 := P (by decide)
lemma mrv : M 1 2 2 0 1 1 0 1 6 0 1 := P (by decide)
lemma mrw : M 2 2 2 0 1 2 0 1 5 0 1 := I 1 0 0 mru mrv
lemma mrx : M 2 2 3 0 2 2 0 1 5 0 0 := K 0 0 0 mrt mrw
lemma mry : M 2 4 3 1 3 1 1 1 5 0 0 := J 1 0 1 mrx (N 1 5 2 0 ob)
lemma mrz : M 2 4 6 1 8 3 1 1 5 0 0 := K 1 1 0 mry (N 1 5 0 3 (V ol))
lemma ms0 : M 1 2 4 0 2 2 0 1 7 0 0 := P (by decide)
lemma ms1 : M 3 2 1 0 0 0 3 1 8 0 0 := R (by decide)
lemma ms2 : M 3 2 1 0 0 0 3 1 8 0 1 := R (by decide)
lemma ms3 : M 3 2 2 0 0 0 3 1 8 0 0 := K 3 0 0 ms1 ms2
lemma ms4 : M 3 2 4 0 2 0 3 1 8 0 0 := K 3 0 0 ms3 (N 1 8 0 2 (U (V oe)))
lemma ms5 : M 4 2 4 0 2 2 3 1 7 0 0 := I 2 0 0 ms0 ms4
lemma ms6 : M 4 4 4 0 5 2 7 1 7 0 0 := J 2 0 0 ms5 (N 1 7 2 0 (U o4q))
lemma ms7 : M 4 4 6 1 8 2 6 1 7 0 0 := K 6 0 1 ms6 (N 1 7 0 4 (U (V (U oet))))
lemma ms8 : M 6 4 6 2 7 5 7 1 5 0 0 := I 7 1 1 mrz ms7
lemma ms9 : M 6 10 6 5 21 2 17 1 5 0 0 := J 2 2 3 ms8 (N 1 5 4 0 (U (V ops)))
lemma msa : M 11 10 6 8 18 4 29 1 0 0 0 := I 18 3 5 mrs ms9
lemma msb : M 1 2 2 0 0 0 0 1 0 0 6 := P (by decide)
lemma msc : M 2 2 2 0 0 0 2 1 0 0 6 := I 0 0 0 msb (N 1 1 0 6 o1)
lemma msd : M 2 5 2 0 4 0 4 1 0 0 6 := J 0 0 0 msc (N 1 0 2 6 (V (U ode)))
lemma mse : M 5 5 2 2 2 0 8 1 0 0 6 := I 2 0 2 msd (N 1 2 0 6 (V (U ohy)))
lemma msf : M 2 1 2 0 0 2 0 1 0 0 8 := Q (by decide)
lemma msg : M 2 1 2 0 0 2 0 1 0 1 8 := Q (by decide)
lemma msh : M 2 2 2 0 1 2 0 1 0 1 8 := J 2 0 0 msg (N 1 0 2 8 (U (V o6)))
lemma msi : M 2 3 2 0 1 2 0 1 0 0 8 := J 2 0 0 msf msh
lemma msj : M 1 3 3 0 3 0 0 1 0 0 10 := P (by decide)
lemma msk : M 2 3 3 0 3 2 0 1 0 0 10 := I 3 0 0 msj (N 1 1 0 10 (V of))
lemma msl : M 2 3 5 0 4 4 0 1 0 0 8 := K 0 0 0 msi msk
lemma msm : M 2 5 5 0 5 4 2 1 0 0 8 := J 4 0 0 msl (N 1 0 3 8 o3i)
lemma msn : M 5 5 5 0 5 8 10 1 0 0 8 := I 5 0 0 msm (N 1 2 0 8 o88)
lemma mso : M 5 5 7 2 7 8 8 1 0 0 6 := K 8 2 0 mse msn
lemma msp : M 5 10 7 4 21 6 13 1 0 0 6 := J 6 2 2 mso (N 1 0 5 6 (U o63))
lemma msq : M 11 10 7 9 16 15 28 1 0 0 6 := I 16 4 5 msp (N 1 5 0 6 (V oze))
lemma msr : M 11 10 13 17 34 19 20 1 0 0 0 := K 20 8 9 msa msq
lemma mss : M 2 2 2 0 0 2 0 1 0 10 0 := I 0 0 0 mjs (N 1 1 10 0 (V o1))
lemma mst : M 2 2 4 0 4 2 0 1 0 10 0 := K 0 0 0 mss (N 1 0 10 2 (U (V o3o)))
lemma msu : M 2 1 4 0 2 2 0 1 0 12 0 := Q (by decide)
lemma msv : M 1 2 2 0 0 0 0 1 0 13 0 := P (by decide)
lemma msw : M 2 2 2 0 0 0 2 1 0 13 0 := I 0 0 0 msv (N 1 1 13 0 o1)
lemma msx : M 2 2 4 1 0 1 1 1 0 13 0 := K 1 0 1 msw (N 1 0 13 2 o8)
lemma msy : M 2 3 4 1 2 1 1 1 0 12 0 := J 1 0 1 msu msx
lemma msz : M 2 5 4 1 6 1 1 1 0 10 0 := J 1 0 1 mst msy
lemma mt0 : M 5 5 4 2 5 5 4 1 0 10 0 := I 5 1 1 msz (N 1 2 10 0 (V ont))
lemma mt1 : M 5 5 6 3 8 8 3 1 0 10 0 := K 3 2 1 mt0 (N 1 0 10 4 (V (U of2)))
lemma mt2 : M 2 1 3 0 0 1 1 1 0 15 0 := Q (by decide)
lemma mt3 : M 2 2 1 0 0 0 2 1 0 16 0 := R (by decide)
lemma mt4 : M 2 1 2 1 0 0 0 1 0 16 1 := Q (by decide)
lemma mt5 : M 2 1 2 0 0 1 1 1 0 17 1 := Q (by decide)
lemma mt6 : M 2 2 2 1 0 0 1 1 0 16 1 := J 0 1 0 mt4 mt5
lemma mt7 : M 2 2 3 1 0 0 1 1 0 16 0 := K 1 0 1 mt3 mt6
lemma mt8 : M 2 3 3 1 0 0 2 1 0 15 0 := J 0 0 1 mt2 mt7
lemma mt9 : M 5 3 3 1 0 6 4 1 0 15 0 := I 0 1 0 mt8 (N 1 2 15 0 (V o5z))
lemma mta : M 5 3 6 2 3 9 3 1 0 15 0 := K 3 1 1 mt9 (N 1 0 15 3 (U (V o16)))
lemma mtb : M 2 1 3 0 1 2 0 1 0 18 0 := Q (by decide)
lemma mtc : M 2 2 1 0 0 1 0 1 0 19 0 := R (by decide)
lemma mtd : M 1 2 2 0 2 0 0 1 0 19 1 := P (by decide)
lemma mte : M 2 2 2 0 2 1 0 1 0 19 1 := I 2 0 0 mtd (N 1 1 19 1 (V o6))
lemma mtf : M 2 2 3 0 2 2 0 1 0 19 0 := K 0 0 0 mtc mte
lemma mtg : M 2 3 3 0 3 2 0 1 0 18 0 := J 2 0 0 mtb mtf
lemma mth : M 5 3 3 0 3 5 3 1 0 18 0 := I 3 0 0 mtg (N 1 2 18 0 ose)
lemma mti : M 5 3 6 1 6 10 2 1 0 18 0 := K 2 0 1 mth (N 1 0 18 3 (U (V (U ozf))))
lemma mtj : M 5 6 6 3 9 8 5 1 0 15 0 := J 8 2 1 mta mti
lemma mtk : M 5 11 6 6 17 5 8 1 0 10 0 := J 5 3 3 mt1 mtj
lemma mtl : M 11 11 6 13 10 8 28 1 0 10 0 := I 10 6 7 mtk (N 1 5 10 0 (V ozm))
lemma mtm : M 11 11 13 19 41 17 22 1 0 10 0 := K 22 13 6 mtl (N 1 0 10 6 (U (V (U o100))))
lemma mtn : M 11 21 13 36 75 0 42 1 0 0 0 := J 0 17 19 msr mtm
lemma mto : M 2 1 2 0 0 2 0 1 11 0 0 := Q (by decide)
lemma mtp : M 2 1 2 0 0 2 0 1 11 1 0 := Q (by decide)
lemma mtq : M 2 2 2 0 0 2 0 1 11 0 0 := J 2 0 0 mto mtp
lemma mtr : M 2 4 2 0 1 2 1 1 11 0 0 := J 2 0 0 mtq (N 1 11 2 0 (V o9))
lemma mts : M 2 4 6 0 9 5 1 1 11 0 0 := K 1 0 0 mtr (N 1 11 0 2 (V o3e))
lemma mtt : M 2 2 2 0 0 2 0 1 13 0 0 := J 2 0 0 m1j m1k
lemma mtu : M 2 4 2 1 1 1 0 1 13 0 0 := J 1 0 1 mtt (N 1 13 2 0 (V (U o8)))
lemma mtv : M 2 2 1 0 0 0 2 1 15 0 0 := R (by decide)
lemma mtw : M 2 2 1 0 0 0 2 1 15 0 1 := R (by decide)
lemma mtx : M 2 2 2 0 0 0 2 1 15 0 0 := K 2 0 0 mtv mtw
lemma mty : M 2 4 2 0 2 0 4 1 15 0 0 := J 0 0 0 mtx (N 1 15 2 0 (U o2))
lemma mtz : M 4 4 2 1 1 1 4 1 13 0 0 := I 1 1 0 mtu mty
lemma mu0 : M 4 4 6 1 8 5 4 1 13 0 0 := K 4 1 0 mtz (N 1 13 0 2 (U (V o8w)))
lemma mu1 : M 6 4 6 1 8 10 5 1 11 0 0 := I 8 0 1 mts mu0
lemma mu2 : M 6 10 6 4 21 7 12 1 11 0 0 := J 7 1 3 mu1 (N 1 11 4 0 (U (V (U ovq))))
lemma mu3 : M 2 1 2 0 0 2 0 1 17 0 0 := Q (by decide)
lemma mu4 : M 2 1 2 0 0 2 0 1 17 1 0 := Q (by decide)
lemma mu5 : M 2 2 2 0 0 2 0 1 17 0 0 := J 2 0 0 mu3 mu4
lemma mu6 : M 2 4 2 0 1 2 1 1 17 0 0 := J 2 0 0 mu5 (N 1 17 2 0 (V o9))
lemma mu7 : M 2 4 6 0 9 5 1 1 17 0 0 := K 1 0 0 mu6 (N 1 17 0 2 (V o3e))
lemma mu8 : M 2 1 2 0 0 2 0 1 19 0 0 := Q (by decide)
lemma mu9 : M 2 1 2 0 0 2 0 1 19 1 0 := Q (by decide)
lemma mua : M 2 2 2 0 0 2 0 1 19 0 0 := J 2 0 0 mu8 mu9
lemma mub : M 2 4 2 1 1 1 0 1 19 0 0 := J 1 0 1 mua (N 1 19 2 0 (V (U o8)))
lemma muc : M 2 2 1 0 0 0 2 1 21 0 0 := R (by decide)
lemma mud : M 2 2 1 0 0 0 2 1 21 0 1 := R (by decide)
lemma mue : M 2 2 2 0 0 0 2 1 21 0 0 := K 2 0 0 muc mud
lemma muf : M 2 4 2 0 2 0 4 1 21 0 0 := J 0 0 0 mue (N 1 21 2 0 (U o2))
lemma mug : M 4 4 2 1 1 1 4 1 19 0 0 := I 1 1 0 mub muf
lemma muh : M 4 4 6 1 8 5 4 1 19 0 0 := K 4 1 0 mug (N 1 19 0 2 (U (V o8w)))
lemma mui : M 6 4 6 1 8 10 5 1 17 0 0 := I 8 0 1 mu7 muh
lemma muj : M 6 10 6 4 21 7 12 1 17 0 0 := J 7 1 3 mui (N 1 17 4 0 (U (V (U ovq))))
lemma muk : M 12 10 6 8 17 14 24 1 11 0 0 := I 17 4 4 mu2 muj
lemma mul : M 12 10 13 17 40 30 15 1 11 0 0 := K 15 8 9 muk (N 1 11 0 6 (U (V (U o10b))))
lemma mum : M 12 21 13 47 64 0 32 1 11 0 0 := J 0 17 30 mul (N 1 11 10 0 (U o10z))
lemma mun : M 23 21 13 83 28 0 74 1 0 0 0 := I 28 36 47 mtn mum
lemma muo : M 2 2 1 0 0 0 2 1 0 0 13 := R (by decide)
lemma mup : M 1 2 2 0 0 0 0 1 0 0 14 := P (by decide)
lemma muq : M 2 2 2 0 0 0 2 1 0 0 14 := I 0 0 0 mup (N 1 1 0 14 o1)
lemma mur : M 2 2 3 0 0 0 2 1 0 0 13 := K 2 0 0 muo muq
lemma mus : M 5 2 3 0 0 3 6 1 0 0 13 := I 0 0 0 mur (N 1 2 0 13 (U o28))
lemma mUT : M 5 5 3 1 3 2 11 1 0 0 13 := J 2 0 1 mus (N 1 0 2 13 (U (V ozf)))
lemma muu : M 2 2 1 0 0 0 2 1 0 0 16 := R (by decide)
lemma muv : M 2 2 3 0 0 0 2 1 0 0 16 := K 2 0 0 muu mny
lemma muw : M 2 5 3 0 3 0 6 1 0 0 16 := J 0 0 0 muv (N 1 0 2 16 o28)
lemma mux : M 5 5 3 1 2 3 11 1 0 0 16 := I 2 0 1 muw (N 1 2 0 16 (V ozf))
lemma muy : M 5 5 6 2 5 5 10 1 0 0 13 := K 10 1 1 mUT mux
lemma muz : M 5 10 6 3 19 4 16 1 0 0 13 := J 4 2 1 muy (N 1 0 5 13 (U orm))
lemma mv0 : M 11 10 6 7 15 11 33 1 0 0 13 := I 15 3 4 muz (N 1 5 0 13 (V (U o116)))
lemma mv1 : M 1 3 3 0 3 0 0 1 0 0 19 := P (by decide)
lemma mv2 : M 2 3 3 0 3 2 0 1 0 0 19 := I 3 0 0 mv1 (N 1 1 0 19 (V of))
lemma mv3 : M 2 5 3 2 4 0 0 1 0 0 19 := J 0 0 2 mv2 (N 1 0 3 19 (U o36))
lemma mv4 : M 5 5 3 2 4 3 4 1 0 0 19 := I 4 2 0 mv3 (N 1 2 0 19 (V (U odu)))
lemma mv5 : M 4 1 2 0 0 2 2 1 0 0 22 := Q (by decide)
lemma mv6 : M 1 2 2 0 2 0 0 1 0 1 22 := P (by decide)
lemma mv7 : M 2 2 2 1 1 0 0 1 0 1 22 := I 1 0 1 mv6 (N 1 1 1 22 o7)
lemma mv8 : M 2 4 2 1 3 0 1 1 0 1 22 := J 0 1 0 mv7 (N 1 0 3 22 (U (V o9)))
lemma mv9 : M 4 4 2 1 3 1 3 1 0 1 22 := I 3 1 0 mv8 (N 1 2 1 22 (V (U o5)))
lemma mva : M 4 5 2 1 3 1 5 1 0 0 22 := J 1 0 1 mv5 mv9
lemma mvb : M 4 2 2 0 0 0 6 1 0 0 24 := I 0 0 0 mgh (N 1 2 0 24 o3o)
lemma mvc : M 4 5 2 0 6 0 6 1 0 0 24 := J 0 0 0 mvb (N 1 0 2 24 (U (V (U oio))))
lemma mvd : M 4 5 4 1 9 1 5 1 0 0 22 := K 5 1 0 mva mvc
lemma mve : M 5 5 4 1 9 3 5 1 0 0 22 := I 9 1 0 mvd (N 1 4 0 22 (V o7e))
lemma mvf : M 5 5 7 3 13 6 3 1 0 0 19 := K 3 2 1 mv4 mve
lemma mvg : M 5 10 7 6 26 3 8 1 0 0 19 := J 3 3 3 mvf (N 1 0 5 19 (U o117))
lemma mvh : M 11 10 7 8 24 6 32 1 0 0 19 := I 24 6 2 mvg (N 1 5 0 19 (V o11a))
lemma mvi : M 11 10 13 15 39 17 25 1 0 0 13 := K 25 7 8 mv0 mvh
lemma mvj : M 11 21 13 32 90 0 47 1 0 0 13 := J 0 15 17 mvi (N 1 0 10 13 (U o11x))
lemma mvk : M 23 21 13 74 48 0 83 1 0 0 13 := I 48 32 42 mvj (N 1 11 0 13 (V o12z))
lemma mvl : M 23 21 26 157 76 0 0 1 0 0 0 := K 0 83 74 mun mvk
lemma mvm : M 2 2 4 0 1 2 1 0 0 0 0 := K 1 0 0 mlq (N 0 0 0 2 (V o9))
lemma mvn : M 2 5 4 0 6 2 3 0 0 0 0 := J 2 0 0 mvm (N 0 0 2 0 ol)
lemma mvo : M 3 2 1 0 0 0 3 0 2 0 0 := R (by decide)
lemma mvp : M 3 2 1 0 0 0 3 0 2 0 1 := R (by decide)
lemma mvq : M 3 2 2 0 0 0 3 0 2 0 0 := K 3 0 0 mvo mvp
lemma mvr : M 3 2 4 0 2 0 3 0 2 0 0 := K 3 0 0 mvq (N 0 2 0 2 (U (V oe)))
lemma mvs : M 3 5 4 0 6 0 9 0 2 0 0 := J 0 0 0 mvr (N 0 2 2 0 (U out))
lemma mvt : M 5 5 4 0 6 2 12 0 0 0 0 := I 6 0 0 mvn mvs
lemma mvu : M 5 5 6 2 7 3 10 0 0 0 0 := K 10 0 2 mvt (N 0 0 0 4 (V (U ong)))
lemma mvv : M 5 10 6 3 23 2 16 0 0 0 0 := J 2 2 1 mvu (N 0 0 5 0 (U oug))
lemma mvw : M 2 2 1 0 1 0 0 0 5 0 0 := R (by decide)
lemma mvx : M 1 2 2 0 1 1 0 0 5 0 1 := P (by decide)
lemma mvy : M 1 2 2 0 1 1 0 0 6 0 1 := P (by decide)
lemma mvz : M 2 2 2 0 1 2 0 0 5 0 1 := I 1 0 0 mvx mvy
lemma mw0 : M 2 2 3 0 2 2 0 0 5 0 0 := K 0 0 0 mvw mvz
lemma mw1 : M 2 4 3 1 3 1 1 0 5 0 0 := J 1 0 1 mw0 (N 0 5 2 0 ob)
lemma mw2 : M 2 4 6 1 8 3 1 0 5 0 0 := K 1 1 0 mw1 (N 0 5 0 3 (V ol))
lemma mw3 : M 2 2 1 0 0 0 2 0 7 0 0 := R (by decide)
lemma mw4 : M 2 2 1 0 0 0 2 0 7 0 1 := R (by decide)
lemma mw5 : M 2 2 2 1 0 0 1 0 7 0 1 := K 1 0 1 mw4 (N 0 7 0 2 (V (U o7)))
lemma mw6 : M 2 2 3 1 0 0 1 0 7 0 0 := K 1 0 1 mw3 mw5
lemma mw7 : M 2 4 3 1 2 0 3 0 7 0 0 := J 0 1 0 mw6 (N 0 7 2 0 (U ot))
lemma mw8 : M 2 2 1 0 1 0 0 0 9 0 0 := R (by decide)
lemma mw9 : M 1 2 2 0 1 1 0 0 9 0 1 := P (by decide)
lemma mwa : M 1 2 2 0 1 1 0 0 10 0 1 := P (by decide)
lemma mwb : M 2 2 2 0 1 2 0 0 9 0 1 := I 1 0 0 mw9 mwa
lemma mwc : M 2 2 3 0 2 2 0 0 9 0 0 := K 0 0 0 mw8 mwb
lemma mwd : M 2 4 3 0 3 2 2 0 9 0 0 := J 2 0 0 mwc (N 0 9 2 0 ot)
lemma mwe : M 4 4 3 1 2 2 5 0 7 0 0 := I 2 1 0 mw7 mwd
lemma mwf : M 4 4 6 2 7 3 4 0 7 0 0 := K 4 1 1 mwe (N 0 7 0 3 (U (V (U o7r))))
lemma mwg : M 6 4 6 3 6 6 5 0 5 0 0 := I 6 1 2 mw2 mwf
lemma mwh : M 6 10 6 6 20 3 13 0 5 0 0 := J 3 3 3 mwg (N 0 5 4 0 (U (V ogd)))
lemma mwi : M 11 10 6 9 17 5 29 0 0 0 0 := I 17 3 6 mvv mwh
lemma mwj : M 11 10 13 19 31 21 19 0 0 0 0 := K 19 9 10 mwi (N 0 0 0 6 (U (V (U o135))))
lemma mwk : M 11 21 13 40 72 0 36 0 0 0 0 := J 0 19 21 mwj (N 0 0 10 0 (U o13s))
lemma mwl : M 11 21 26 76 157 0 0 0 0 0 0 := K 0 40 36 mwk (N 0 0 0 13 (V o149))
lemma leaf91 : Aug 21 26 34 235 0 0 0 := (V (U (combine (by decide) mvl mwl)))
lemma o14a : Aug 4 5 7 3 9 4 6 := Z 6 1 2 (V (U o46)) (V o7d)
lemma o14b : Aug 1 3 3 0 9 0 0 := matrix_leaf (by decide)
lemma o14c : Aug 3 3 3 0 0 0 9 := Z 9 0 0 (V (U o14b)) (V (U oz6))
lemma o14d : Aug 5 5 7 0 3 18 10 := Z 10 0 0 (V (U owy)) (V (U o83))
lemma o14e : Aug 5 7 7 1 5 12 17 := Z 17 1 0 (V (U ohn)) (V o14d)
lemma o14f : Aug 3 6 7 1 16 6 4 := Z 4 0 1 (V (U ohc)) (V o10d)
lemma o14g : Aug 4 6 7 2 15 6 6 := Z 6 1 1 (V (U og9)) (V (U o113))
lemma o14h : Aug 6 7 7 3 12 10 14 := Z 14 1 2 (V (U o14f)) (V (U o14g))
lemma o14i : Aug 3 4 7 1 11 8 1 := Z 1 0 1 (V (U o29)) (V o7r)
lemma o14j : Aug 4 7 7 2 13 6 10 := Z 10 1 1 (V (U o14i)) (V odh)
lemma o14k : Aug 7 7 10 5 16 24 10 := Z 10 2 3 (V (U o14j)) (V (U o14h))
lemma o14l : Aug 2 3 6 1 6 5 0 := Y 5 0 1 (U o9m) of8
lemma o14m : Aug 3 4 6 2 8 5 1 := Y 5 1 1 (U of5) (U o14l)
lemma o14n : Aug 4 6 7 2 13 5 8 := Z 8 1 1 (V (U ogp)) (V odf)
lemma o14o : Aug 1 5 7 0 14 0 3 := matrix_leaf (by decide)
lemma o14p : Aug 2 2 7 2 2 3 0 := Z 0 1 1 ob oa
lemma o14q : Aug 2 3 7 0 10 5 1 := Z 1 0 0 o3r o1n
lemma o14r : Aug 2 5 7 2 12 3 1 := Y 3 2 0 o14p o14q
lemma o14s : Aug 3 5 7 2 12 3 4 := X 12 0 2 o14o o14r
lemma o14t : Aug 4 5 7 2 12 6 5 := Z 5 1 1 (V (U oh4)) (V o2l)
lemma o14u : Aug 5 7 7 4 9 9 10 := Z 10 2 2 (V (U o14s)) (V (U o14t))
lemma o14v : Aug 3 6 7 2 15 3 5 := Z 5 0 2 (V (U oi4)) (V o122)
lemma o14w : Aug 6 7 7 4 9 11 13 := Z 13 2 2 (V (U o14v)) (V (U o14g))
lemma o14x : Aug 7 7 11 8 20 23 5 := Z 5 4 4 (V (U o14u)) (V (U o14w))
lemma o14y : Aug 3 4 7 1 14 4 2 := Z 2 0 1 (V (U ocu)) (V op)
lemma o14z : Aug 3 3 4 3 1 3 0 := Z 0 0 3 (V (U o4t)) (V (U o8d))
lemma o150 : Aug 3 4 4 3 3 0 3 := Z 3 0 3 (V (U o1a)) (V o14z)
lemma o151 : Aug 4 4 7 3 1 12 3 := Z 3 3 0 (V (U o150)) (V oom)
lemma o152 : Aug 4 7 7 4 5 5 11 := Z 11 1 3 (V (U o14y)) (V o151)
lemma o153 : Aug 3 3 7 0 3 11 3 := Z 3 0 0 (V o6a) o29
lemma o154 : Aug 3 4 7 0 11 11 1 := Z 1 0 0 (V (U ofd)) (V o3f)
lemma o155 : Aug 3 7 7 0 14 4 11 := Z 11 0 0 (V o153) (V o154)
lemma o156 : Aug 4 4 7 0 6 15 4 := Z 4 0 0 (V (U o1z)) (V o2x)
lemma o157 : Aug 4 7 7 0 14 5 15 := Z 15 0 0 (V (U ono)) (V o156)
lemma o158 : Aug 7 7 7 0 9 14 26 := Y 14 0 0 (U o155) (U o157)
lemma o159 : Aug 7 7 11 4 25 31 5 := Z 5 4 0 (U (V (U o152))) (V (U o158))
lemma o15a : Aug 1 3 7 0 7 0 2 := matrix_leaf (by decide)
lemma o15b : Aug 3 4 7 2 11 5 1 := Z 1 1 1 (V (U o4l)) (V op)
lemma o15c : Aug 3 5 7 2 11 5 3 := Y 5 0 2 (U o15a) o15b
lemma o15d : Aug 4 5 7 3 10 6 4 := Z 4 1 2 (V (U o5l)) (V odw)
lemma o15e : Aug 5 7 7 5 11 7 8 := Z 8 2 3 (V (U o15c)) (V (U o15d))
lemma o15f : Aug 2 2 6 2 0 4 0 := Y 4 1 1 (U o9o) (U o9o)
lemma o15g : Aug 2 4 6 3 3 3 0 := Y 3 1 2 of8 o15f
lemma o15h : Aug 3 4 6 3 3 3 3 := X 3 0 3 oab o15g
lemma o15i : Aug 3 6 7 3 13 4 3 := Z 3 0 3 (V (U ogt)) (V o15h)
lemma o15j : Aug 4 4 6 2 6 6 4 := Z 4 1 1 (V (U o2k)) (V (U o2k))
lemma o15k : Aug 4 6 7 3 13 6 5 := Z 5 1 2 (V (U og9)) (V o15j)
lemma o15l : Aug 6 7 7 6 10 8 10 := Z 10 3 3 (V (U o15i)) (V (U o15k))
lemma o15m : Aug 7 7 11 11 15 18 5 := Z 5 5 6 (V (U o15e)) (V (U o15l))
lemma o15n : Aug 7 11 14 15 46 10 14 := Z 14 4 11 (V (U o159)) (V o15m)
lemma o15o : Aug 5 7 7 3 8 9 13 := Z 13 1 2 (V (U o6u)) (V (U omb))
lemma o15p : Aug 7 7 10 6 18 26 5 := Z 5 3 3 (V (U o15o)) (V (U o15o))
lemma o15q : Aug 6 6 8 4 11 13 9 := Z 9 2 2 (V (U o114)) (V (U o10e))
lemma o15r : Aug 4 4 8 0 11 15 3 := Z 3 0 0 (V (U o2x)) (U (V (U o8p)))
lemma o15s : Aug 4 4 4 2 3 3 5 := Z 5 1 1 (U (V (U o6y))) (V (U o6y))
lemma o15t : Aug 4 4 8 2 6 13 3 := Z 3 0 2 (V ois) (V o15s)
lemma o15u : Aug 4 8 8 2 17 6 13 := Z 13 0 2 (V o15r) (V o15t)
lemma o15v : Aug 4 4 6 1 7 11 2 := Z 2 1 0 (U (V (U ohr))) (V (U o2x))
lemma o15w : Aug 4 6 8 3 17 6 5 := Z 5 1 2 (V (U o15v)) (V o15j)
lemma o15x : Aug 6 8 8 5 14 10 15 := Z 15 2 3 (V (U oe0)) (V (U o15w))
lemma o15y : Aug 8 8 10 7 16 28 12 := Z 12 2 5 (V (U o15u)) (V (U o15x))
lemma o15z : Aug 2 4 5 0 8 1 4 := Y 1 0 0 (U o3i) (U o3i)
lemma o160 : Aug 4 5 5 0 5 8 8 := Z 8 0 0 (V (U o15z)) (V (U occ))
lemma o161 : Aug 5 5 7 0 12 16 5 := Z 5 0 0 (V (U o88)) (V (U o160))
lemma o162 : Aug 5 7 7 0 14 9 16 := Z 16 0 0 (V (U o5u)) (V o161)
lemma o163 : Aug 3 3 6 0 9 9 0 := X 9 0 0 ofr ofs
lemma o164 : Aug 2 2 6 2 1 3 0 := Z 0 0 2 ot o36
lemma o165 : Aug 2 4 6 3 5 2 0 := Y 2 1 2 ovh o164
lemma o166 : Aug 3 4 6 3 5 6 0 := X 5 0 3 og5 o165
lemma o167 : Aug 3 6 7 3 14 0 6 := Z 6 0 3 (V o163) (V o166)
lemma o168 : Aug 2 2 6 1 1 4 1 := Z 1 0 1 ot ob0
lemma o169 : Aug 2 3 6 1 9 1 1 := Y 1 0 1 (U oh9) (U o168)
lemma o16a : Aug 3 4 6 2 4 8 1 := Y 8 1 1 (U o169) (U ogb)
lemma o16b : Aug 4 4 6 2 4 5 6 := Z 6 0 2 (V (U o1o)) (U (V (U oat)))
lemma o16c : Aug 4 6 7 4 13 7 2 := Z 2 2 2 (V (U o16a)) (V (U o16b))
lemma o16d : Aug 6 7 7 7 7 8 10 := Z 10 3 4 (V (U o167)) (V (U o16c))
lemma o16e : Aug 7 7 11 7 19 24 7 := Z 7 0 7 (V (U o162)) (U (V (U o16d)))
lemma o16f : Aug 1 2 7 0 4 5 0 := matrix_leaf (by decide)
lemma o16g : Aug 2 2 7 1 3 3 1 := Z 1 0 1 ot (U oa)
lemma o16h : Aug 2 3 7 1 8 3 1 := Y 3 0 1 (U o16f) o16g
lemma o16i : Aug 2 5 7 3 11 1 1 := Y 1 2 1 (U o14p) o16h
lemma o16j : Aug 3 5 7 3 11 1 4 := X 11 0 3 o14o o16i
lemma o16k : Aug 4 5 7 3 11 8 2 := Z 2 1 2 (V (U o5q)) (V (U o74))
lemma o16l : Aug 5 7 7 6 9 6 8 := Z 8 3 3 (V (U o16j)) (V (U o16k))
lemma o16m : Aug 1 6 7 0 18 4 0 := matrix_leaf (by decide)
lemma o16n : Aug 2 4 6 1 8 1 3 := Z 3 0 1 (V o1n) (V oo)
lemma o16o : Aug 2 6 7 1 17 5 1 := Z 1 0 1 (V ohb) (V o16n)
lemma o16p : Aug 3 6 7 1 17 9 1 := X 17 0 1 o16m o16o
lemma o16q : Aug 6 7 7 3 12 9 15 := Z 15 1 2 (V (U o16p)) (V (U oht))
lemma o16r : Aug 7 7 11 9 17 21 6 := Z 6 6 3 (U (V (U o16l))) (V (U o16q))
lemma o16s : Aug 7 11 14 16 45 13 10 := Z 10 7 9 (V (U o16e)) (V (U o16r))
lemma o16t : Aug 4 5 7 1 15 9 3 := Z 3 0 1 (V (U ocg)) (V (U oq))
lemma o16u : Aug 5 7 8 2 11 11 14 := Z 14 1 1 (V (U o6t)) (V (U o16t))
lemma o16v : Aug 4 6 7 1 18 3 9 := Z 9 0 1 (V (U oft)) (V ohs)
lemma o16w : Aug 3 4 6 1 5 7 3 := Z 3 0 1 (V out) (V (U o1d))
lemma o16x : Aug 4 6 7 2 17 7 4 := Z 4 1 1 (V (U o16w)) (V (U o8x))
lemma o16y : Aug 6 7 8 3 10 13 16 := Z 16 1 2 (V (U o16v)) (V (U o16x))
lemma o16z : Aug 7 8 11 5 24 30 8 := Z 8 2 3 (V (U o16u)) (V (U o16y))
lemma o170 : Aug 4 5 7 3 9 11 1 := Z 1 1 2 (V (U oby)) (V (U odw))
lemma o171 : Aug 5 7 8 6 15 7 6 := Z 6 3 3 (V (U o14a)) (V (U o170))
lemma o172 : Aug 4 4 6 2 4 8 4 := Z 4 1 1 (V (U op)) (V (U op))
lemma o173 : Aug 4 6 7 3 11 5 7 := Z 7 1 2 (V (U ogp)) (V o172)
lemma o174 : Aug 4 6 7 4 10 9 2 := Z 2 2 2 (V (U oae)) (V (U o172))
lemma o175 : Aug 6 7 8 7 14 9 7 := Z 7 3 4 (V (U o173)) (V (U o174))
lemma o176 : Aug 7 8 11 13 16 13 8 := Z 8 6 7 (V (U o171)) (V (U o175))
lemma o177 : Aug 8 11 14 18 43 16 11 := Z 11 5 13 (V (U o16z)) (V (U o176))
lemma o178 : Aug 11 14 15 34 29 21 27 := Z 27 16 18 (V (U o16s)) (V (U o177))
lemma o179 : Aug 2 5 6 0 16 2 3 := Z 3 0 0 (V o3s) (V o3s)
lemma o17a : Aug 4 5 6 0 16 4 6 := Z 6 0 0 (V (U o5i)) (V (U o5i))
lemma o17b : Aug 5 6 6 0 6 9 16 := Z 16 0 0 (V (U o179)) (V (U o17a))
lemma o17c : Aug 4 6 6 2 11 3 9 := Z 9 1 1 (V (U o8u)) (V opq)
lemma o17d : Aug 4 6 6 2 11 4 8 := Z 8 1 1 (V (U owi)) (V (U ogp))
lemma o17e : Aug 6 6 8 4 7 17 9 := Z 9 2 2 (V (U o17c)) (V (U o17d))
lemma o17f : Aug 4 5 6 0 13 4 8 := Z 8 0 0 (V (U occ)) (V (U ol8))
lemma o17g : Aug 5 6 8 2 8 13 11 := Z 11 0 2 (V (U o17f)) (V (U owe))
lemma o17h : Aug 4 5 6 2 12 2 6 := Z 6 1 1 (V (U o2s)) (V (U o2s))
lemma o17i : Aug 5 6 8 3 7 11 11 := Z 11 1 2 (V (U ous)) (V (U o17h))
lemma o17j : Aug 6 8 10 5 24 22 5 := Z 5 2 3 (V (U o17g)) (V (U o17i))
lemma o17k : Aug 4 4 8 0 8 14 5 := Z 5 0 0 (V o8w) (V o8w)
lemma o17l : Aug 4 8 8 2 13 9 12 := Z 12 0 2 (V o17k) (V oys)
lemma o17m : Aug 4 6 8 2 18 4 8 := Z 8 1 1 (V ohs) (V ohs)
lemma o17n : Aug 6 8 8 5 10 13 15 := Z 15 2 3 (V (U o17m)) (V (U o15w))
lemma o17o : Aug 8 8 10 7 22 27 8 := Z 8 2 5 (V (U o17l)) (V (U o17n))
lemma o17p : Aug 8 10 14 12 49 13 17 := Z 17 5 7 (V (U o17j)) (V (U o17o))
lemma o17q : Aug 3 4 7 1 13 3 3 := Z 3 1 0 (V (U o1d)) o1o
lemma o17r : Aug 4 4 7 3 2 11 3 := Z 3 1 2 (V (U o7r)) (V o30)
lemma o17s : Aug 4 7 7 4 5 6 10 := Z 10 1 3 (V (U o17q)) (V o17r)
lemma o17t : Aug 7 7 11 4 24 32 5 := Z 5 4 0 (U (V (U o17s))) (V (U o158))
lemma o17u : Aug 5 7 7 4 6 10 11 := Z 11 1 3 (V (U ooa)) (V (U ox7))
lemma o17v : Aug 3 4 6 1 11 7 0 := Z 0 1 0 (V (U ob1)) (V o3f)
lemma o17w : Aug 3 6 7 1 19 1 7 := Z 7 0 1 (V o60) (V o17v)
lemma o17x : Aug 3 4 6 0 6 9 3 := Y 9 0 0 (U ohb) (U ofq)
lemma o17y : Aug 4 6 7 1 19 7 5 := Z 5 0 1 (V (U o17x)) (V (U o8x))
lemma o17z : Aug 6 7 7 2 8 12 18 := Z 18 1 1 (V (U o17w)) (V (U o17y))
lemma o180 : Aug 7 7 11 6 22 29 4 := Z 4 4 2 (V (U o17u)) (V (U o17z))
lemma o181 : Aug 7 11 14 10 61 9 18 := Z 18 4 6 (V (U o17t)) (V (U o180))
lemma o182 : Aug 5 7 7 1 12 9 15 := Z 15 0 1 (V (U oef)) (V (U o16t))
lemma o183 : Aug 7 7 11 5 20 28 8 := Z 8 1 4 (V (U o182)) (V (U o14w))
lemma o184 : Aug 5 7 7 4 6 9 12 := Z 12 2 2 (V (U o62)) (V (U omb))
lemma o185 : Aug 3 3 6 0 2 10 3 := Z 3 0 0 (V ohg) (V o4h)
lemma o186 : Aug 3 4 6 1 11 1 4 := Z 4 1 0 (V (U oo)) o3f
lemma o187 : Aug 3 6 7 1 21 7 1 := Z 1 0 1 (V (U o185)) (V o186)
lemma o188 : Aug 4 6 7 1 21 1 9 := Z 9 0 1 (V (U oft)) (V (U oon))
lemma o189 : Aug 6 7 7 2 8 10 20 := Z 20 1 1 (V (U o187)) (V (U o188))
lemma o18a : Aug 7 7 11 6 19 32 4 := Z 4 4 2 (V (U o184)) (V (U o189))
lemma o18b : Aug 7 11 14 11 60 12 14 := Z 14 5 6 (V (U o183)) (V (U o18a))
lemma o18c : Aug 11 14 14 21 21 32 50 := Z 50 10 11 (V (U o181)) (V (U o18b))
lemma o18d : Aug 5 7 7 3 8 10 12 := Z 12 1 2 (V (U ooa)) (V (U o5m))
lemma o18e : Aug 7 7 10 6 19 25 5 := Z 5 3 3 (V (U o15o)) (V (U o18d))
lemma o18f : Aug 7 10 14 12 50 10 13 := Z 13 6 6 (V (U o18e)) (V (U o18e))
lemma o18g : Aug 4 4 4 0 1 5 10 := Z 10 0 0 (V (U o6o)) (V (U o1r))
lemma o18h : Aug 4 4 6 1 3 12 4 := Z 4 1 0 (V (U o59)) (V o18g)
lemma o18i : Aug 4 6 8 2 9 6 11 := Z 11 1 1 (V o18h) (V or0)
lemma o18j : Aug 4 6 6 2 14 4 6 := Z 6 1 1 (V (U og9)) (V (U og9))
lemma o18k : Aug 6 6 8 4 7 13 12 := Z 12 2 2 (V (U o10o)) (V (U o18j))
lemma o18l : Aug 6 8 10 6 19 23 5 := Z 5 2 4 (V (U o18i)) (V (U o18k))
lemma o18m : Aug 4 4 8 0 10 14 4 := Z 4 0 0 (V (U o8w)) (V (U o8w))
lemma o18n : Aug 4 4 8 2 7 12 3 := Z 3 0 2 (V o8w) (V o15s)
lemma o18o : Aug 4 8 8 2 17 7 12 := Z 12 0 2 (V o18m) (V o18n)
lemma o18p : Aug 4 6 8 2 17 6 7 := Z 7 1 1 (V o113) (V (U opq))
lemma o18q : Aug 4 6 8 3 16 8 4 := Z 4 1 2 (V (U odf)) (V (U obs))
lemma o18r : Aug 6 8 8 5 14 11 14 := Z 14 2 3 (V (U o18p)) (V (U o18q))
lemma o18s : Aug 8 8 10 7 18 26 12 := Z 12 2 5 (V (U o18o)) (V (U o18r))
lemma o18t : Aug 8 10 14 13 49 17 12 := Z 12 6 7 (V (U o18l)) (V (U o18s))
lemma o18u : Aug 10 14 15 25 27 25 37 := Z 37 12 13 (V (U o18f)) (V (U o18t))
lemma o18v : Aug 3 3 4 3 0 4 0 := X 0 0 3 o4j o7j
lemma o18w : Aug 3 4 5 3 10 0 0 := Z 0 0 3 (V (U o4k)) (V (U o18v))
lemma o18x : Aug 3 5 7 3 12 6 0 := Z 0 0 3 (V obe) (V o18w)
lemma o18y : Aug 5 7 7 6 9 5 9 := Z 9 3 3 (V (U o18x)) (V (U ox7))
lemma o18z : Aug 3 3 4 0 6 6 0 := X 6 0 0 o1a o1b
lemma o190 : Aug 3 4 6 1 9 1 5 := Z 5 0 1 (V o18z) (V o1d)
lemma o191 : Aug 3 6 7 1 19 8 1 := Z 1 0 1 (V (U o185)) (V o190)
lemma o192 : Aug 4 6 7 2 18 4 6 := Z 6 1 1 (V (U og9)) (V (U o15v))
lemma o193 : Aug 6 7 7 3 12 7 17 := Z 17 1 2 (V (U o191)) (V (U o192))
lemma o194 : Aug 7 7 11 9 12 26 6 := Z 6 6 3 (V (U o18y)) (V (U o193))
lemma o195 : Aug 7 11 14 18 52 12 3 := Z 3 9 9 (V (U o194)) (V (U o194))
lemma o196 : Aug 5 7 8 2 6 10 18 := Z 18 1 1 (V (U ogh)) (V (U ogh))
lemma o197 : Aug 6 7 8 2 6 18 17 := Z 17 1 1 (V (U o16v)) (V (U o16v))
lemma o198 : Aug 7 8 11 4 28 35 4 := Z 4 2 2 (V (U o196)) (V (U o197))
lemma o199 : Aug 4 5 7 1 10 6 8 := Z 8 1 0 (V (U o46)) (V o8l)
lemma o19a : Aug 5 7 8 2 12 16 9 := Z 9 1 1 (V (U o199)) (V (U o199))
lemma o19b : Aug 6 7 8 3 11 11 17 := Z 17 1 2 (V (U o17y)) (V (U o192))
lemma o19c : Aug 7 8 11 5 27 26 9 := Z 9 2 3 (V (U o19a)) (V (U o19b))
lemma o19d : Aug 8 11 14 9 61 13 23 := Z 23 4 5 (V (U o198)) (V (U o19c))
lemma o19e : Aug 11 14 15 27 25 26 43 := Z 43 18 9 (V (U o195)) (V (U o19d))
lemma o19f : Aug 14 15 21 52 51 80 0 := Z 0 25 27 (V (U o18u)) (V (U o19e))
lemma o19g : Aug 6 6 6 3 6 10 12 := Z 12 0 3 (V (U ozj)) (U (V (U o123)))
lemma o19h : Aug 5 6 8 3 9 12 9 := Z 9 1 2 (V (U o9w)) (V (U oyz))
lemma o19i : Aug 6 8 10 6 28 15 6 := Z 6 3 3 (V (U o19h)) (V (U or7))
lemma o19j : Aug 4 6 6 2 8 3 11 := Z 11 1 1 (V (U oor)) (V or0)
lemma o19k : Aug 6 6 7 2 6 21 8 := Z 8 0 2 (V (U ozx)) (V (U o19j))
lemma o19l : Aug 6 7 11 4 34 18 4 := Z 4 2 2 (V (U o10m)) (V (U o19k))
lemma o19m : Aug 3 4 5 1 7 5 2 := Z 2 0 1 (V (U o4k)) (V oh3)
lemma o19n : Aug 4 5 6 2 6 7 6 := Z 6 1 1 (V (U o1e)) (V (U o19m))
lemma o19o : Aug 5 6 7 3 10 13 5 := Z 5 1 2 (V (U ozc)) (V (U o19n))
lemma o19p : Aug 4 6 6 1 13 5 8 := Z 8 0 1 (V (U ogn)) (V o113)
lemma o19q : Aug 6 6 7 4 9 10 10 := Z 10 3 1 (U (V (U o12j))) (V (U o19p))
lemma o19r : Aug 6 7 11 7 23 15 6 := Z 6 3 4 (V (U o19o)) (V (U o19q))
lemma o19s : Aug 6 11 14 11 57 10 11 := Z 11 4 7 (V o19l) (V o19r)
lemma o19t : Aug 5 6 7 3 8 11 8 := Z 8 1 2 (V (U oke)) (V (U o10r))
lemma o19u : Aug 6 7 10 5 25 15 6 := Z 6 2 3 (V (U o103)) (V (U o19t))
lemma o19v : Aug 6 10 14 10 50 12 10 := Z 10 5 5 (V o19u) (V o19u)
lemma o19w : Aug 4 6 6 3 9 5 6 := Z 6 1 2 (V (U ovi)) (V obs)
lemma o19x : Aug 6 6 7 3 8 15 9 := Z 9 0 3 (V (U o12t)) (V (U o19w))
lemma o19y : Aug 6 7 11 6 26 17 5 := Z 5 3 3 (V (U o19t)) (V (U o19x))
lemma o19z : Aug 6 11 14 12 52 10 11 := Z 11 6 6 (V o19y) (V o19y)
lemma o1a0 : Aug 6 14 21 22 102 21 0 := Z 0 10 12 (V o19v) (V o19z)
lemma mwm : M 1 3 3 0 1 0 0 1 0 0 0 := P (by decide)
lemma mwn : M 2 1 3 0 1 2 0 1 1 0 0 := Q (by decide)
lemma mwo : M 2 2 1 0 0 0 2 1 1 1 1 := R (by decide)
lemma mwp : M 2 2 2 0 0 1 2 1 1 1 1 := K 2 0 0 mwo (N 1 1 1 2 (V (U o6)))
lemma mwq : M 2 2 3 0 0 2 2 1 1 1 0 := K 2 0 0 (N 1 1 1 0 (V (U o6))) mwp
lemma mwr : M 2 3 3 0 1 2 2 1 1 0 0 := J 2 0 0 mwn mwq
lemma mws : M 3 3 3 0 1 2 2 1 0 0 0 := I 1 0 0 mwm mwr
lemma mwt : M 1 2 3 0 2 0 0 1 0 3 0 := P (by decide)
lemma mwu : M 3 2 3 1 1 1 1 1 0 3 0 := I 1 0 1 mwt (N 1 1 3 0 ob)
lemma mwv : M 3 5 3 1 2 1 3 1 0 0 0 := J 1 0 1 mws mwu
lemma mww : M 3 3 1 0 1 0 4 1 0 0 3 := R (by decide)
lemma mwx : M 3 3 1 0 0 1 4 1 0 0 4 := R (by decide)
lemma mwy : M 3 3 2 0 1 1 4 1 0 0 3 := K 4 0 0 mww mwx
lemma mwz : M 1 3 2 0 0 0 1 1 0 0 5 := P (by decide)
lemma mx0 : M 3 3 2 0 0 2 4 1 0 0 5 := I 0 0 0 mwz (N 1 1 0 5 (V oe))
lemma mx1 : M 3 3 4 0 1 3 4 1 0 0 3 := K 4 0 0 mwy mx0
lemma mx2 : M 3 5 4 0 7 3 4 1 0 0 3 := J 3 0 0 mx1 (N 1 0 3 3 (U o4k))
lemma mx3 : M 3 5 7 1 9 4 3 1 0 0 0 := K 3 1 0 mwv mx2
lemma mx4 : M 2 2 2 0 0 1 2 1 5 0 1 := K 2 0 0 mi (N 1 5 0 2 (V (U o6)))
lemma mx5 : M 2 2 3 0 0 1 2 1 5 0 0 := K 2 0 0 mh mx4
lemma mx6 : M 4 2 3 0 0 2 4 1 3 0 0 := I 0 0 0 mr0 mx5
lemma mx7 : M 4 5 3 1 4 1 7 1 3 0 0 := J 1 0 1 mx6 (N 1 3 2 0 (U (V oj5)))
lemma mx8 : M 4 5 7 2 8 6 6 1 3 0 0 := K 6 1 1 mx7 (N 1 3 0 3 (V o5r))
lemma mx9 : M 7 5 7 3 7 10 9 1 0 0 0 := I 7 1 2 mx3 mx8
lemma mxa : M 1 2 3 0 2 0 0 1 0 5 0 := P (by decide)
lemma mxb : M 3 2 3 1 1 1 1 1 0 5 0 := I 1 0 1 mxa (N 1 1 5 0 ob)
lemma mxc : M 3 3 1 0 0 1 3 1 0 7 0 := R (by decide)
lemma mxd : M 2 1 2 0 1 1 0 1 0 7 1 := Q (by decide)
lemma mxe : M 2 1 2 0 1 1 0 1 0 8 1 := Q (by decide)
lemma mxf : M 2 1 2 0 0 1 1 1 0 9 1 := Q (by decide)
lemma mxg : M 2 2 2 0 1 1 1 1 0 8 1 := J 1 0 0 mxe mxf
lemma mxh : M 2 3 2 0 2 1 1 1 0 7 1 := J 1 0 0 mxd mxg
lemma mxi : M 3 3 2 0 2 1 3 1 0 7 1 := I 2 0 0 mxh (N 1 2 7 1 (V ocl))
lemma mxj : M 3 3 3 0 2 2 3 1 0 7 0 := K 3 0 0 mxc mxi
lemma mxk : M 3 5 3 1 3 1 4 1 0 5 0 := J 1 1 0 mxb mxj
lemma mxl : M 3 5 7 3 9 3 2 1 0 5 0 := K 2 1 2 mxk (N 1 0 5 3 (V ozg))
lemma mxm : M 7 5 7 6 6 7 8 1 0 5 0 := I 6 3 3 mxl (N 1 3 5 0 o14a)
lemma mxn : M 7 10 7 9 13 4 17 1 0 0 0 := J 4 3 6 mx9 mxm
lemma mxo : M 1 2 3 0 0 0 0 1 0 0 7 := P (by decide)
lemma mxp : M 3 2 3 0 0 0 4 1 0 0 7 := I 0 0 0 mxo (N 1 1 0 7 o6n)
lemma mxq : M 3 5 3 0 9 0 4 1 0 0 7 := J 0 0 0 mxp (N 1 0 2 7 (U (V o14c)))
lemma mxr : M 3 3 1 0 1 0 4 1 0 0 10 := R (by decide)
lemma mxs : M 3 3 1 0 0 1 4 1 0 0 11 := R (by decide)
lemma mxt : M 3 3 2 0 1 1 4 1 0 0 10 := K 4 0 0 mxr mxs
lemma mxu : M 1 3 2 0 0 0 1 1 0 0 12 := P (by decide)
lemma mxv : M 3 3 2 0 0 2 4 1 0 0 12 := I 0 0 0 mxu (N 1 1 0 12 (V oe))
lemma mxw : M 3 3 4 0 1 3 4 1 0 0 10 := K 4 0 0 mxt mxv
lemma mxx : M 3 5 4 0 7 3 4 1 0 0 10 := J 3 0 0 mxw (N 1 0 3 10 (U o4k))
lemma mxy : M 3 5 7 0 16 3 4 1 0 0 7 := K 4 0 0 mxq mxx
lemma mxz : M 7 5 7 1 15 5 12 1 0 0 7 := I 15 0 1 mxy (N 1 3 0 7 o6t)
lemma my0 : M 7 10 7 2 32 4 24 1 0 0 7 := J 4 1 1 mxz (N 1 0 5 7 (U (V o14e)))
lemma my1 : M 7 10 14 11 45 8 15 1 0 0 0 := K 15 9 2 mxn my0
lemma my2 : M 1 2 3 0 2 1 0 1 7 0 0 := P (by decide)
lemma my3 : M 2 2 1 0 1 0 0 1 8 0 0 := R (by decide)
lemma my4 : M 1 2 2 0 1 1 0 1 8 0 1 := P (by decide)
lemma my5 : M 1 2 2 0 1 1 0 1 9 0 1 := P (by decide)
lemma my6 : M 2 2 2 0 1 2 0 1 8 0 1 := I 1 0 0 my4 my5
lemma my7 : M 2 2 3 0 2 2 0 1 8 0 0 := K 0 0 0 my3 my6
lemma my8 : M 3 2 3 0 2 3 0 1 7 0 0 := I 2 0 0 my2 my7
lemma my9 : M 3 4 3 0 4 3 2 1 7 0 0 := J 3 0 0 my8 (N 1 7 2 0 (U og))
lemma mya : M 3 4 7 1 9 8 1 1 7 0 0 := K 1 0 1 my9 (N 1 7 0 3 (V o7r))
lemma myb : M 2 2 2 1 0 0 1 1 10 0 1 := K 1 0 1 miu (N 1 10 0 2 (V (U o7)))
lemma myc : M 2 2 3 1 0 0 1 1 10 0 0 := K 1 0 1 mit myb
lemma myd : M 2 4 3 1 2 0 3 1 10 0 0 := J 0 1 0 myc (N 1 10 2 0 (U ot))
lemma mye : M 2 2 1 0 1 0 0 1 12 0 0 := R (by decide)
lemma myf : M 1 2 2 0 1 1 0 1 12 0 1 := P (by decide)
lemma myg : M 1 2 2 0 1 1 0 1 13 0 1 := P (by decide)
lemma myh : M 2 2 2 0 1 2 0 1 12 0 1 := I 1 0 0 myf myg
lemma myi : M 2 2 3 0 2 2 0 1 12 0 0 := K 0 0 0 mye myh
lemma myj : M 2 4 3 0 3 2 2 1 12 0 0 := J 2 0 0 myi (N 1 12 2 0 ot)
lemma myk : M 4 4 3 1 2 2 5 1 10 0 0 := I 2 1 0 myd myj
lemma myl : M 4 4 7 1 9 5 5 1 10 0 0 := K 5 1 0 myk (N 1 10 0 3 (U (V o8p)))
lemma mym : M 7 4 7 2 8 13 6 1 7 0 0 := I 8 1 1 mya myl
lemma myn : M 7 10 7 5 22 10 16 1 7 0 0 := J 10 2 3 mym (N 1 7 4 0 (U (V o14h)))
lemma myo : M 7 10 14 10 46 20 11 1 7 0 0 := K 11 5 5 myn (N 1 7 0 7 (V (U o14k)))
lemma myp : M 14 10 14 21 35 28 26 1 0 0 0 := I 35 11 10 my1 myo
lemma myq : M 1 2 3 0 2 0 0 1 0 10 0 := P (by decide)
lemma myr : M 3 2 3 0 2 1 2 1 0 10 0 := I 2 0 0 myq (N 1 1 10 0 (U ot))
lemma mys : M 1 3 3 0 3 0 0 1 0 12 0 := P (by decide)
lemma myt : M 3 3 3 0 3 1 3 1 0 12 0 := I 3 0 0 mys (N 1 1 12 0 o4t)
lemma myu : M 3 5 3 0 5 1 5 1 0 10 0 := J 1 0 0 myr myt
lemma myv : M 3 5 7 0 15 3 5 1 0 10 0 := K 5 0 0 myu (N 1 0 10 3 (V o2a))
lemma myw : M 7 5 7 1 14 10 10 1 0 10 0 := I 14 0 1 myv (N 1 3 10 0 o5j)
lemma myx : M 1 3 3 0 3 0 0 1 0 15 0 := P (by decide)
lemma myy : M 3 3 3 0 3 1 3 1 0 15 0 := I 3 0 0 myx (N 1 1 15 0 o4t)
lemma myz : M 3 1 3 0 0 1 2 1 0 18 0 := Q (by decide)
lemma mz0 : M 1 2 3 0 2 0 0 1 0 19 0 := P (by decide)
lemma mz1 : M 3 2 3 0 2 1 2 1 0 19 0 := I 2 0 0 mz0 (N 1 1 19 0 (U ot))
lemma mz2 : M 3 3 3 0 2 1 4 1 0 18 0 := J 1 0 0 myz mz1
lemma mz3 : M 3 6 3 0 5 1 7 1 0 15 0 := J 1 0 0 myy mz2
lemma mz4 : M 3 6 7 2 13 2 5 1 0 15 0 := K 5 0 2 mz3 (N 1 0 15 3 (V o14m))
lemma mz5 : M 7 6 7 4 11 7 13 1 0 15 0 := I 11 2 2 mz4 (N 1 3 15 0 o14n)
lemma mz6 : M 7 11 7 5 25 6 23 1 0 10 0 := J 6 1 4 myw mz5
lemma mz7 : M 7 11 14 13 48 11 15 1 0 10 0 := K 15 5 8 mz6 (N 1 0 10 7 (V (U o14x)))
lemma mz8 : M 14 11 14 28 33 21 29 1 0 10 0 := I 33 13 15 mz7 (N 1 7 10 0 o15n)
lemma mz9 : M 14 21 14 49 68 0 55 1 0 0 0 := J 0 21 28 myp mz8
lemma mza : M 3 2 1 0 0 0 3 1 14 0 0 := R (by decide)
lemma mzb : M 3 2 1 0 0 0 3 1 14 0 1 := R (by decide)
lemma mzc : M 3 2 2 1 0 0 2 1 14 0 1 := K 2 0 1 mzb (N 1 14 0 2 (U (V (U o35))))
lemma mzd : M 3 2 3 1 0 0 2 1 14 0 0 := K 2 0 1 mza mzc
lemma mze : M 3 5 3 1 5 0 5 1 14 0 0 := J 0 1 0 mzd (N 1 14 2 0 (U (V o6a)))
lemma mzf : M 3 5 7 2 10 3 4 1 14 0 0 := K 4 1 1 mze (N 1 14 0 3 (V o2i))
lemma mzg : M 1 3 3 0 4 1 0 1 17 0 0 := P (by decide)
lemma mzh : M 1 3 3 0 4 0 1 1 18 0 0 := P (by decide)
lemma mzi : M 2 3 3 0 4 1 1 1 17 0 0 := I 4 0 0 mzg mzh
lemma mzj : M 2 1 3 0 1 2 0 1 19 0 0 := Q (by decide)
lemma mzk : M 1 2 2 0 1 1 0 1 19 1 1 := P (by decide)
lemma mzl : M 1 2 2 0 1 1 0 1 20 1 1 := P (by decide)
lemma mzm : M 2 2 2 0 1 2 0 1 19 1 1 := I 1 0 0 mzk mzl
lemma mzn : M 2 2 3 0 3 2 0 1 19 1 0 := K 0 0 0 (N 1 19 1 0 (U (V (U o1)))) mzm
lemma mzo : M 2 3 3 0 4 2 0 1 19 0 0 := J 2 0 0 mzj mzn
lemma mzp : M 4 3 3 0 4 3 1 1 17 0 0 := I 4 0 0 mzi mzo
lemma mzq : M 4 5 3 1 5 2 4 1 17 0 0 := J 2 0 1 mzp (N 1 17 3 0 (U (V os)))
lemma mzr : M 4 5 7 3 9 8 2 1 17 0 0 := K 2 1 2 mzq (N 1 17 0 3 (V (U o74)))
lemma mzs : M 7 5 7 5 7 11 6 1 14 0 0 := I 7 2 3 mzf mzr
lemma mzt : M 7 10 7 10 14 6 14 1 14 0 0 := J 6 5 5 mzs (N 1 14 5 0 (U o15e))
lemma mzu : M 7 10 14 16 40 11 8 1 14 0 0 := K 8 10 6 mzt (N 1 14 0 7 (V (U o15p)))
lemma mzv : M 1 4 2 0 2 0 2 1 21 0 0 := P (by decide)
lemma mzw : M 3 1 2 0 0 3 0 1 22 0 0 := Q (by decide)
lemma mzx : M 3 1 2 0 0 3 0 1 22 1 0 := Q (by decide)
lemma mzy : M 3 2 2 0 0 3 0 1 22 0 0 := J 3 0 0 mzw mzx
lemma mzz : M 3 4 2 1 1 2 0 1 22 0 0 := J 2 0 1 mzy (N 1 22 2 0 (U (V (U ob0))))
lemma m100 : M 4 4 2 1 1 2 2 1 21 0 0 := I 1 0 1 mzv mzz
lemma m101 : M 4 4 6 1 7 9 2 1 21 0 0 := K 2 1 0 m100 (N 1 21 0 2 (V (U o8p)))
lemma m102 : M 2 1 2 0 0 2 0 1 25 0 0 := Q (by decide)
lemma m103 : M 2 1 2 0 0 2 0 1 25 1 0 := Q (by decide)
lemma m104 : M 2 2 2 0 0 2 0 1 25 0 0 := J 2 0 0 m102 m103
lemma m105 : M 2 4 2 1 1 1 0 1 25 0 0 := J 1 0 1 m104 (N 1 25 2 0 (V (U o8)))
lemma m106 : M 2 2 1 0 0 0 2 1 27 0 0 := R (by decide)
lemma m107 : M 2 2 1 0 0 0 2 1 27 0 1 := R (by decide)
lemma m108 : M 2 2 2 0 0 0 2 1 27 0 0 := K 2 0 0 m106 m107
lemma m109 : M 2 4 2 0 2 0 4 1 27 0 0 := J 0 0 0 m108 (N 1 27 2 0 (U o2))
lemma m10a : M 4 4 2 1 1 1 4 1 25 0 0 := I 1 1 0 m105 m109
lemma m10b : M 4 4 6 1 7 6 4 1 25 0 0 := K 4 1 0 m10a (N 1 25 0 2 (U (V o112)))
lemma m10c : M 8 4 6 2 6 15 6 1 21 0 0 := I 6 1 1 m101 m10b
lemma m10d : M 8 10 6 6 15 11 17 1 21 0 0 := J 11 2 4 m10c (N 1 21 4 0 (U (V (U o15q))))
lemma m10e : M 8 10 14 13 43 23 10 1 21 0 0 := K 10 6 7 m10d (N 1 21 0 6 (V (U o15y)))
lemma m10f : M 15 10 14 29 27 34 18 1 14 0 0 := I 27 16 13 mzu m10e
lemma m10g : M 15 21 14 63 54 0 39 1 14 0 0 := J 0 29 34 m10f (N 1 14 10 0 (U (V o178)))
lemma m10h : M 29 21 14 112 5 0 94 1 0 0 0 := I 5 49 63 mz9 m10g
lemma m10i : M 1 3 3 0 3 0 0 1 0 0 14 := P (by decide)
lemma m10j : M 3 3 3 0 3 1 3 1 0 0 14 := I 3 0 0 m10i (N 1 1 0 14 o4t)
lemma m10k : M 3 5 3 1 5 0 5 1 0 0 14 := J 0 0 1 m10j (N 1 0 3 14 (U ojo))
lemma m10l : M 1 3 3 0 3 0 0 1 0 0 17 := P (by decide)
lemma m10m : M 3 3 3 0 3 1 3 1 0 0 17 := I 3 0 0 m10l (N 1 1 0 17 o4t)
lemma m10n : M 3 5 3 1 5 0 5 1 0 0 17 := J 0 0 1 m10m (N 1 0 3 17 (U ojo))
lemma m10o : M 3 5 6 2 10 0 4 1 0 0 14 := K 4 1 1 m10k m10n
lemma m10p : M 6 5 6 3 9 3 9 1 0 0 14 := I 9 2 1 m10o (N 1 3 0 14 ot9)
lemma m10q : M 6 10 6 3 25 3 18 1 0 0 14 := J 3 3 0 m10p (N 1 0 5 14 (U (V o17b)))
lemma m10r : M 1 4 2 0 4 0 0 1 0 0 20 := P (by decide)
lemma m10s : M 2 4 2 1 3 0 0 1 0 0 20 := I 3 0 1 m10r (N 1 1 0 20 (V om))
lemma m10t : M 2 2 2 0 0 2 0 1 0 0 22 := I 0 0 0 m35 (N 1 1 0 22 (V o1))
lemma m10u : M 2 4 2 0 1 2 1 1 0 0 22 := J 2 0 0 m10t (N 1 0 2 22 (V o9))
lemma m10v : M 2 4 4 1 4 2 0 1 0 0 20 := K 0 1 0 m10s m10u
lemma m10w : M 6 4 4 1 4 6 7 1 0 0 20 := I 4 1 0 m10v (N 1 2 0 20 (U o8w))
lemma m10x : M 2 4 1 1 0 0 1 1 0 0 24 := R (by decide)
lemma m10y : M 2 4 1 0 2 0 2 1 0 0 25 := R (by decide)
lemma m10z : M 2 4 2 1 2 0 1 1 0 0 24 := K 1 1 0 m10x m10y
lemma m110 : M 2 4 2 0 4 0 2 1 0 0 26 := J 0 0 0 mgm (N 1 0 2 26 (U (V o3o)))
lemma m111 : M 2 4 4 1 6 0 1 1 0 0 24 := K 1 1 0 m10z m110
lemma m112 : M 6 4 4 1 6 3 7 1 0 0 24 := I 6 1 0 m111 (N 1 2 0 24 (U (V o8p)))
lemma m113 : M 6 4 8 2 10 9 6 1 0 0 20 := K 6 1 1 m10w m112
lemma m114 : M 6 10 8 6 27 5 15 1 0 0 20 := J 5 2 4 m113 (N 1 0 4 20 (U o17e))
lemma m115 : M 6 10 14 9 52 8 12 1 0 0 14 := K 12 3 6 m10q m114
lemma m116 : M 14 10 14 21 40 21 29 1 0 0 14 := I 40 9 12 m115 (N 1 6 0 14 o17p)
lemma m117 : M 14 21 14 42 90 0 61 1 0 0 14 := J 0 21 21 m116 (N 1 0 10 14 (U (V o18c)))
lemma m118 : M 29 21 14 94 38 0 112 1 0 0 14 := I 38 42 52 m117 (N 1 14 0 14 (V (U o19f)))
lemma m119 : M 29 21 28 206 43 0 0 1 0 0 0 := K 0 112 94 m10h m118
lemma m11a : M 1 2 2 0 0 0 0 0 0 0 0 := P (by decide)
lemma m11b : M 2 2 1 0 0 0 2 0 1 0 0 := R (by decide)
lemma m11c : M 2 2 2 0 0 0 2 0 1 0 0 := K 2 0 0 m11b mh2
lemma m11d : M 3 2 2 0 0 0 2 0 0 0 0 := I 0 0 0 m11a m11c
lemma m11e : M 3 4 2 0 2 0 5 0 0 0 0 := J 0 0 0 m11d (N 0 0 2 0 (U (V oe)))
lemma m11f : M 3 4 6 1 7 2 4 0 0 0 0 := K 4 0 1 m11e (N 0 0 0 2 op)
lemma m11g : M 1 2 3 0 2 1 0 0 3 0 0 := P (by decide)
lemma m11h : M 2 2 1 0 1 0 0 0 4 0 0 := R (by decide)
lemma m11i : M 2 2 2 0 1 2 0 0 4 0 1 := I 1 0 0 mh9 mvx
lemma m11j : M 2 2 3 0 2 2 0 0 4 0 0 := K 0 0 0 m11h m11i
lemma m11k : M 3 2 3 0 2 3 0 0 3 0 0 := I 2 0 0 m11g m11j
lemma m11l : M 3 4 3 0 3 3 3 0 3 0 0 := J 3 0 0 m11k (N 0 3 2 0 (U o4t))
lemma m11m : M 3 4 6 0 8 6 3 0 3 0 0 := K 3 0 0 m11l (N 0 3 0 3 (V (U ons)))
lemma m11n : M 6 4 6 1 7 8 7 0 0 0 0 := I 7 1 0 m11f m11m
lemma m11o : M 6 10 6 4 19 5 17 0 0 0 0 := J 5 1 3 m11n (N 0 0 4 0 (U (V o19g)))
lemma m11p : M 6 10 14 10 47 11 11 0 0 0 0 := K 11 4 6 m11o (N 0 0 0 6 (V o19i))
lemma m11q : M 6 21 14 21 104 0 22 0 0 0 0 := J 0 10 11 m11p (N 0 0 10 0 o19s)
lemma m11r : M 6 21 28 43 206 0 0 0 0 0 0 := K 0 21 22 m11q (N 0 0 0 14 (V o1a0))
lemma leaf92 : Aug 21 28 35 251 0 0 0 := (V (U (combine (by decide) m119 m11r)))
lemma o1a1 : Aug 3 4 6 1 13 1 3 := Z 3 0 1 (V (U o1n)) ofk
lemma o1a2 : Aug 4 6 6 2 2 6 12 := Z 12 1 1 (V (U o1a1)) (V (U o1a1))
lemma o1a3 : Aug 4 6 11 4 6 9 10 := Z 10 2 2 (V odg) o1a2
lemma o1a4 : Aug 4 5 11 2 18 18 2 := Z 2 1 1 (V ob5) oz8
lemma o1a5 : Aug 4 6 11 3 18 17 3 := Z 3 1 2 (V oyv) (V o8t)
lemma o1a6 : Aug 4 11 11 5 36 5 15 := Z 15 2 3 (V o1a4) (V o1a5)
lemma o1a7 : Aug 4 6 10 3 14 5 10 := Z 10 1 2 (V or0) o19j
lemma o1a8 : Aug 4 6 6 2 5 5 11 := Z 11 1 1 (V (U oor)) (V o18h)
lemma o1a9 : Aug 4 6 10 3 8 9 10 := Z 10 1 2 (V o18h) o1a8
lemma o1aa : Aug 4 5 10 2 14 8 7 := Z 7 1 1 o47 o47
lemma o1ab : Aug 4 6 10 3 16 7 8 := Z 8 1 2 (V opq) o8y
lemma o1ac : Aug 4 10 11 5 30 15 5 := Z 5 2 3 (V o1aa) (V o1ab)
lemma o1ad : Aug 4 11 20 10 60 10 10 := Z 10 5 5 (V o1ac) (V o1ac)
lemma o1ae : Aug 5 5 9 2 10 21 4 := Z 4 2 0 (V (U of3)) (V orx)
lemma o1af : Aug 5 6 9 2 21 11 7 := Z 7 1 1 (V (U odo)) (V (U owc))
lemma o1ag : Aug 5 6 9 5 18 6 6 := Z 6 2 3 (V (U o10r)) (V (U of4))
lemma o1ah : Aug 6 9 10 7 17 13 16 := Z 16 2 5 (V (U o1af)) (V (U o1ag))
lemma o1ai : Aug 2 5 5 3 5 0 2 := Z 2 0 3 (V o9b) (V obd)
lemma o1aj : Aug 5 5 5 5 0 3 9 := Y 3 3 2 (U o1ai) (U oql)
lemma o1ak : Aug 4 6 10 3 26 7 4 := Z 4 1 2 (V (U or0)) osz
lemma o1al : Aug 3 5 6 3 11 3 1 := Z 1 1 2 (V (U o16)) (V (U osk))
lemma o1am : Aug 5 6 6 4 6 5 10 := Z 10 1 3 (V (U o78)) (V (U o1al))
lemma o1an : Aug 6 6 10 5 11 24 5 := Z 5 1 4 (V (U o11g)) (V (U o1am))
lemma o1ao : Aug 6 10 10 8 18 9 21 := Z 21 3 5 (V (U o1ak)) (V o1an)
lemma o1ap : Aug 5 5 9 3 6 18 6 := Z 6 3 0 (V (U oum)) (V osh)
lemma o1aq : Aug 3 4 5 3 7 1 1 := Z 1 2 1 (V (U oas)) (V (U o1d))
lemma o1ar : Aug 4 5 5 3 1 5 7 := Z 7 0 3 (V (U o7f)) (V (U o1aq))
lemma o1as : Aug 5 5 9 3 15 18 1 := Z 1 3 0 (V (U o1ar)) (V (U ojf))
lemma o1at : Aug 5 9 10 6 21 7 15 := Z 15 3 3 (V o1ap) (V o1as)
lemma o1au : Aug 5 6 9 4 18 12 4 := Z 4 2 2 (V (U oaj)) (V (U oro))
lemma o1av : Aug 4 5 6 5 7 3 2 := Z 2 2 3 (V (U oty)) (V (U ovd))
lemma o1aw : Aug 2 2 6 0 6 6 0 := X 6 0 0 o9m o9m
lemma o1ax : Aug 2 5 6 0 12 6 1 := Y 6 0 0 o1aw ogs
lemma o1ay : Aug 5 5 6 2 10 12 2 := X 10 0 2 o1ax o61
lemma o1az : Aug 5 6 9 7 15 4 5 := Z 5 5 2 (V (U o1av)) (V (U o1ay))
lemma o1b0 : Aug 6 9 10 11 16 9 11 := Z 11 4 7 (V (U o1au)) (V (U o1az))
lemma o1b1 : Aug 9 10 11 17 16 26 10 := Z 10 6 11 (V (U o1at)) (V (U o1b0))
lemma o1b2 : Aug 5 5 10 0 15 25 5 := Z 5 0 0 (V (U o9g)) (V (U ost))
lemma o1b3 : Aug 5 5 5 5 1 5 6 := Z 6 1 4 (V (U oje)) (V (U osu))
lemma o1b4 : Aug 5 5 10 5 2 20 5 := Z 5 0 5 (V owz) (V o1b3)
lemma o1b5 : Aug 5 10 10 5 17 10 20 := Z 20 0 5 (V o1b2) (V o1b4)
lemma o1b6 : Aug 2 5 6 0 17 4 1 := Y 4 0 0 (U otp) ofq
lemma o1b7 : Aug 3 5 6 2 15 3 1 := Z 1 0 2 (V (U o5v)) (V o2r)
lemma o1b8 : Aug 5 5 6 2 7 15 2 := Y 15 0 2 (U o1b6) (U o1b7)
lemma o1b9 : Aug 5 6 10 3 27 8 6 := Z 6 1 2 (V (U owc)) (V (U o1b8))
lemma o1ba : Aug 6 10 10 6 16 12 24 := Z 24 3 3 (V (U o1b9)) (V (U o1b9))
lemma o1bb : Aug 10 10 11 11 22 44 11 := Z 11 5 6 (V (U o1b5)) (V (U o1ba))
lemma o1bc : Aug 10 11 19 28 70 21 5 := Z 5 17 11 (V (U o1b1)) (V (U o1bb))
lemma o1bd : Aug 5 5 9 2 14 17 4 := Z 4 2 0 (V (U of3)) (V (U oxe))
lemma o1be : Aug 4 5 5 3 6 3 5 := Z 5 1 2 (V (U o25)) (V (U ozg))
lemma o1bf : Aug 5 5 9 3 8 16 6 := Z 6 3 0 (V (U o1be)) (V osh)
lemma o1bg : Aug 5 9 10 5 22 10 14 := Z 14 2 3 (V o1bd) (V o1bf)
lemma o1bh : Aug 4 5 6 0 4 10 9 := Z 9 0 0 (V (U o45)) (V o3g)
lemma o1bi : Aug 2 5 6 0 18 0 4 := Z 4 0 0 (V o4f) (V o4f)
lemma o1bj : Aug 3 5 6 1 17 3 2 := Z 2 0 1 (V (U oj8)) (V o7g)
lemma o1bk : Aug 5 5 6 1 3 17 6 := Y 17 0 1 (U o1bi) (U o1bj)
lemma o1bl : Aug 5 6 9 1 27 15 3 := Z 3 0 1 (V (U o1bh)) (V (U o1bk))
lemma o1bm : Aug 2 5 6 1 17 3 0 := Y 3 0 1 (U otp) ogb
lemma o1bn : Aug 5 5 6 2 6 16 2 := Y 16 1 1 (U o1bm) (U o1bj)
lemma o1bo : Aug 5 6 9 4 24 7 4 := Z 4 2 2 (V (U oaj)) (V (U o1bn))
lemma o1bp : Aug 6 9 10 5 22 7 23 := Z 23 1 4 (V (U o1bl)) (V (U o1bo))
lemma o1bq : Aug 9 10 11 10 17 37 17 := Z 17 5 5 (V (U o1bg)) (V (U o1bp))
lemma o1br : Aug 2 5 5 0 5 0 8 := Z 8 0 0 (V ow) (V oj8)
lemma o1bs : Aug 5 5 5 0 4 5 16 := Y 5 0 0 (U o1br) (U o88)
lemma o1bt : Aug 5 5 10 0 15 27 4 := Z 4 0 0 (V (U o1bs)) (V (U ojf))
lemma o1bu : Aug 5 10 10 5 19 7 22 := Z 22 0 5 (V o1bt) (V oti)
lemma o1bv : Aug 5 6 10 3 29 8 5 := Z 5 1 2 (V (U o79)) (V (U o1bn))
lemma o1bw : Aug 5 5 6 3 4 14 3 := Y 14 1 2 (U ouc) (U o1b7)
lemma o1bx : Aug 5 6 10 4 28 9 3 := Z 3 1 3 (V (U orm)) (V (U o1bw))
lemma o1by : Aug 6 10 10 7 17 8 25 := Z 25 3 4 (V (U o1bv)) (V (U o1bx))
lemma o1bz : Aug 10 10 11 12 15 47 12 := Z 12 5 7 (V (U o1bu)) (V (U o1by))
lemma o1c0 : Aug 10 11 19 22 84 29 5 := Z 5 10 12 (V (U o1bq)) (V (U o1bz))
lemma o1c1 : Aug 5 5 9 2 7 24 4 := Z 4 2 0 (V (U oky)) (V o56)
lemma o1c2 : Aug 5 5 9 3 10 23 1 := Z 1 3 0 (V (U o1ar)) (V (U o1bs))
lemma o1c3 : Aug 5 9 10 5 17 5 21 := Z 21 2 3 (V o1c1) (V o1c2)
lemma o1c4 : Aug 1 2 5 0 6 2 0 := matrix_leaf (by decide)
lemma o1c5 : Aug 1 2 5 1 5 0 0 := matrix_leaf (by decide)
lemma o1c6 : Aug 2 2 5 1 2 5 0 := Y 5 0 1 (U o1c4) (U o1c5)
lemma o1c7 : Aug 2 3 5 1 4 5 0 := Y 5 0 1 (U o1c4) o1c6
lemma o1c8 : Aug 3 4 5 1 5 4 4 := Y 4 0 1 (U o97) (U o1c7)
lemma o1c9 : Aug 4 5 6 1 7 10 5 := Z 5 0 1 (V (U obw)) (V (U o1c8))
lemma o1ca : Aug 5 6 9 2 23 11 6 := Z 6 1 1 (V (U o1c9)) (V (U o79))
lemma o1cb : Aug 3 5 6 1 14 6 1 := X 14 0 1 ork otq
lemma o1cc : Aug 5 5 6 2 9 13 2 := Y 13 1 1 (U otq) (U o1cb)
lemma o1cd : Aug 5 6 9 4 21 5 7 := Z 7 2 2 (V (U o10r)) (V (U o1cc))
lemma o1ce : Aug 6 9 10 6 16 13 19 := Z 19 2 4 (V (U o1ca)) (V (U o1cd))
lemma o1cf : Aug 9 10 11 11 18 40 11 := Z 11 5 6 (V (U o1c3)) (V (U o1ce))
lemma o1cg : Aug 5 5 10 0 16 26 4 := Z 4 0 0 (V (U o56)) (V (U ojf))
lemma o1ch : Aug 5 5 10 5 5 21 3 := Z 3 0 5 (V oq1) (V osv)
lemma o1ci : Aug 5 10 10 5 21 7 21 := Z 21 0 5 (V o1cg) (V o1ch)
lemma o1cj : Aug 10 10 11 13 16 42 13 := Z 13 5 8 (V (U o1ci)) (V (U o1ao))
lemma o1ck : Aug 10 11 19 24 82 24 5 := Z 5 11 13 (V (U o1cf)) (V (U o1cj))
lemma o1cl : Aug 11 19 20 46 53 10 60 := Z 60 22 24 (V (U o1c0)) (V (U o1ck))
lemma o1cm : Aug 5 5 9 3 11 22 1 := Z 1 3 0 (V (U o1ar)) (V (U o56))
lemma o1cn : Aug 5 6 9 3 21 11 5 := Z 5 1 2 (V (U ocw)) (V (U oro))
lemma o1co : Aug 5 9 11 6 43 6 8 := Z 8 3 3 (V (U o1cm)) (V o1cn)
lemma o1cp : Aug 2 5 6 1 8 3 3 := Z 3 0 1 (V o3j) (V o14)
lemma o1cq : Aug 5 5 6 1 6 8 11 := Y 8 1 0 (U o1cp) (U o101)
lemma o1cr : Aug 5 6 9 4 9 18 5 := Z 5 3 1 (V (U or6)) (V o1cq)
lemma o1cs : Aug 6 6 9 3 10 24 7 := Z 7 2 1 (V (U o8t)) (V (U o11g))
lemma o1ct : Aug 6 9 11 7 42 12 6 := Z 6 4 3 (V (U o1cr)) (V (U o1cs))
lemma o1cu : Aug 9 11 11 13 18 14 36 := Z 36 6 7 (V (U o1co)) (V (U o1ct))
lemma o1cv : Aug 5 5 5 0 3 5 17 := Y 5 0 0 (U o1br) (U ovw)
lemma o1cw : Aug 5 5 10 0 15 29 3 := Z 3 0 0 (V (U o1cv)) (V (U onh))
lemma o1cx : Aug 5 10 11 5 52 6 10 := Z 10 0 5 (V (U o1cw)) (V orq)
lemma o1cy : Aug 3 5 5 1 13 1 4 := Z 4 0 1 (V (U otf)) (V (U o2q))
lemma o1cz : Aug 3 5 5 1 13 2 3 := Y 2 0 1 (U o5v) o7g
lemma o1d0 : Aug 5 5 6 2 3 7 12 := Z 12 1 1 (V (U o1cy)) (V (U o1cz))
lemma o1d1 : Aug 5 6 10 3 9 23 6 := Z 6 1 2 (V o1cq) (V o1d0)
lemma o1d2 : Aug 6 10 11 7 50 13 5 := Z 5 3 4 (V (U o1d1)) (V (U ov3))
lemma o1d3 : Aug 10 11 11 12 19 15 45 := Z 45 5 7 (V (U o1cx)) (V (U o1d2))
lemma o1d4 : Aug 11 11 19 25 29 81 6 := Z 6 13 12 (V (U o1cu)) (V (U o1d3))
lemma o1d5 : Aug 11 19 21 47 58 11 59 := Z 59 22 25 (V (U o1c0)) (V o1d4)
lemma o1d6 : Aug 4 5 5 2 9 1 7 := Y 1 1 1 (U oek) (U opv)
lemma o1d7 : Aug 5 5 9 2 5 17 9 := Z 9 2 0 (V (U o1d6)) ojf
lemma o1d8 : Aug 2 5 6 0 20 4 0 := Z 0 0 0 (V oo6) (V oo6)
lemma o1d9 : Aug 1 5 6 0 20 2 0 := matrix_leaf (by decide)
lemma o1da : Aug 2 5 6 1 19 1 1 := Z 1 0 1 (V okm) (V o5p)
lemma o1db : Aug 3 5 6 1 19 3 1 := X 19 0 1 o1d9 o1da
lemma o1dc : Aug 5 5 6 1 7 19 1 := Y 19 0 1 (U o1d8) (U o1db)
lemma o1dd : Aug 5 6 9 2 30 5 6 := Z 6 1 1 (V (U ocw)) (V (U o1dc))
lemma o1de : Aug 5 9 11 4 47 15 3 := Z 3 2 2 (V (U o1d7)) (V o1dd)
lemma o1df : Aug 1 4 5 1 12 0 0 := matrix_leaf (by decide)
lemma o1dg : Aug 4 5 5 0 5 3 13 := X 5 0 0 o1br o9f
lemma o1dh : Aug 4 5 6 1 5 3 12 := Z 12 1 0 (V (U o1df)) o1dg
lemma o1di : Aug 1 5 6 0 10 4 0 := matrix_leaf (by decide)
lemma o1dj : Aug 4 5 6 1 9 1 11 := Z 11 0 1 (V (U oxo)) (V (U o7u))
lemma o1dk : Aug 5 5 6 1 5 9 11 := Y 9 0 1 (U o1di) (U o1dj)
lemma o1dl : Aug 5 6 9 2 12 23 4 := Z 4 1 1 (V (U o1dh)) (V (U o1dk))
lemma o1dm : Aug 6 6 9 3 11 23 7 := Z 7 2 1 (V (U o8y)) (V (U o11g))
lemma o1dn : Aug 6 9 11 5 46 11 9 := Z 9 2 3 (V (U o1dl)) (V (U o1dm))
lemma o1do : Aug 9 11 11 9 26 12 42 := Z 42 4 5 (V (U o1de)) (V (U o1dn))
lemma o1dp : Aug 5 5 10 5 14 14 2 := Z 2 0 5 (V (U obi)) (U (V (U ou9)))
lemma o1dq : Aug 5 10 11 7 40 5 12 := Z 12 5 2 (V o1dp) (V ouh)
lemma o1dr : Aug 5 5 6 3 5 7 8 := Z 8 1 2 (V (U o13g)) (V (U oms))
lemma o1ds : Aug 5 6 10 6 10 16 4 := Z 4 3 3 (V o1dr) (V o1dr)
lemma o1dt : Aug 6 6 6 6 5 7 8 := Z 8 3 3 (V (U o12j)) (V (U o10i))
lemma o1du : Aug 6 6 10 8 8 17 5 := Z 5 2 6 (V (U o17c)) (V o1dt)
lemma o1dv : Aug 6 10 11 14 33 9 2 := Z 2 6 8 (V (U o1ds)) (V (U o1du))
lemma o1dw : Aug 10 11 11 21 14 14 26 := Z 26 7 14 (V (U o1dq)) (V (U o1dv))
lemma o1dx : Aug 11 11 19 30 26 68 5 := Z 5 9 21 (V (U o1do)) (V (U o1dw))
lemma o1dy : Aug 11 19 21 58 47 10 40 := Z 40 28 30 (V (U o1bc)) (V o1dx)
lemma o1dz : Aug 19 21 22 105 21 99 0 := Z 0 47 58 (V (U o1d5)) (V (U o1dy))
lemma m11s : M 2 1 2 0 0 1 0 1 0 0 0 := Q (by decide)
lemma m11t : M 2 1 2 0 0 1 0 1 0 1 0 := Q (by decide)
lemma m11u : M 2 2 2 0 0 1 0 1 0 0 0 := J 1 0 0 m11s m11t
lemma m11v : M 2 2 1 0 0 1 0 1 0 0 2 := R (by decide)
lemma m11w : M 2 2 3 0 0 2 0 1 0 0 0 := K 0 0 0 m11u m11v
lemma m11x : M 2 2 1 0 0 0 2 1 2 0 0 := R (by decide)
lemma m11y : M 2 2 1 0 0 0 2 1 2 0 1 := R (by decide)
lemma m11z : M 2 2 2 0 0 1 2 1 2 0 1 := K 2 0 0 m11y (N 1 2 0 2 (V (U o6)))
lemma m120 : M 2 2 3 0 0 1 2 1 2 0 0 := K 2 0 0 m11x m11z
lemma m121 : M 4 2 3 0 0 3 2 1 0 0 0 := I 0 0 0 m11w m120
lemma m122 : M 2 2 1 0 0 0 2 1 0 2 0 := R (by decide)
lemma m123 : M 2 1 2 1 0 0 0 1 0 2 1 := Q (by decide)
lemma m124 : M 2 1 2 0 0 1 1 1 0 3 1 := Q (by decide)
lemma m125 : M 2 2 2 1 0 0 1 1 0 2 1 := J 0 1 0 m123 m124
lemma m126 : M 2 2 3 1 0 0 1 1 0 2 0 := K 1 0 1 m122 m125
lemma m127 : M 4 2 3 1 0 2 3 1 0 2 0 := I 0 1 0 m126 (N 1 2 2 0 ot)
lemma m128 : M 4 4 3 1 0 2 5 1 0 0 0 := J 2 0 1 m121 m127
lemma m129 : M 2 2 2 0 0 0 2 1 0 0 3 := I 0 0 0 mhq (N 1 1 0 3 o1)
lemma m12a : M 2 4 2 0 4 0 2 1 0 0 3 := J 0 0 0 m129 (N 1 0 2 3 (U (V o3o)))
lemma m12b : M 4 4 2 0 4 0 6 1 0 0 3 := I 4 0 0 m12a (N 1 2 0 3 (V oh))
lemma m12c : M 4 4 5 1 4 2 5 1 0 0 0 := K 5 1 0 m128 m12b
lemma m12d : M 4 1 5 0 0 3 3 1 0 4 0 := Q (by decide)
lemma m12e : M 4 5 5 1 4 2 8 1 0 0 0 := J 2 1 0 m12c m12d
lemma m12f : M 4 2 2 0 0 2 4 1 0 0 5 := I 0 0 0 mb8 (N 1 2 0 5 o2)
lemma m12g : M 2 2 1 0 0 1 0 1 0 0 7 := R (by decide)
lemma m12h : M 1 2 2 0 0 0 0 1 0 0 8 := P (by decide)
lemma m12i : M 2 2 2 0 0 2 0 1 0 0 8 := I 0 0 0 m12h (N 1 1 0 8 (V o1))
lemma m12j : M 2 2 3 0 0 3 0 1 0 0 7 := K 0 0 0 m12g m12i
lemma m12k : M 4 2 3 0 0 3 4 1 0 0 7 := I 0 0 0 m12j (N 1 2 0 7 o6n)
lemma m12l : M 4 2 5 0 0 5 4 1 0 0 5 := K 4 0 0 m12f m12k
lemma m12m : M 4 5 5 0 5 5 9 1 0 0 5 := J 5 0 0 m12l (N 1 0 2 5 (U opo))
lemma m12n : M 4 5 10 1 9 7 8 1 0 0 0 := K 8 1 0 m12e m12m
lemma m12o : M 4 1 4 0 0 2 3 1 0 5 0 := Q (by decide)
lemma m12p : M 1 2 2 0 0 0 0 1 0 6 0 := P (by decide)
lemma m12q : M 2 2 2 0 0 0 2 1 0 6 0 := I 0 0 0 m12p (N 1 1 6 0 o1)
lemma m12r : M 2 2 4 0 2 0 2 1 0 6 0 := K 2 0 0 m12q (N 1 0 6 2 (U o2))
lemma m12s : M 4 2 4 0 2 2 4 1 0 6 0 := I 2 0 0 m12r (N 1 2 6 0 ok)
lemma m12t : M 4 3 4 0 2 2 7 1 0 5 0 := J 2 0 0 m12o m12s
lemma m12u : M 4 3 5 1 2 2 6 1 0 5 0 := K 6 0 1 m12t (N 1 0 5 4 (U (V (U o4r))))
lemma m12v : M 1 3 3 0 3 0 0 1 0 8 0 := P (by decide)
lemma m12w : M 2 3 3 0 3 0 2 1 0 8 0 := I 3 0 0 m12v (N 1 1 8 0 of)
lemma m12x : M 4 3 3 0 3 1 5 1 0 8 0 := I 3 0 0 m12w (N 1 2 8 0 o4t)
lemma m12y : M 4 3 5 0 5 3 5 1 0 8 0 := K 5 0 0 m12x (N 1 0 8 3 (U (V (U ol))))
lemma m12z : M 4 6 5 1 7 2 11 1 0 5 0 := J 2 1 0 m12u m12y
lemma m130 : M 4 6 10 2 14 6 10 1 0 5 0 := K 10 1 1 m12z (N 1 0 5 5 (V ocw))
lemma m131 : M 4 11 10 3 23 5 18 1 0 0 0 := J 5 1 2 m12n m130
lemma m132 : M 2 1 2 0 0 2 0 1 0 0 10 := Q (by decide)
lemma m133 : M 2 1 2 0 0 2 0 1 0 1 10 := Q (by decide)
lemma m134 : M 2 2 2 1 0 1 0 1 0 1 10 := J 1 0 1 m133 (N 1 0 2 10 (U o7))
lemma m135 : M 2 3 2 1 0 1 0 1 0 0 10 := J 1 0 1 m132 m134
lemma m136 : M 4 3 2 1 0 3 2 1 0 0 10 := I 0 1 0 m135 (N 1 2 0 10 (V ot))
lemma m137 : M 1 3 3 0 3 0 0 1 0 0 12 := P (by decide)
lemma m138 : M 2 3 3 0 3 2 0 1 0 0 12 := I 3 0 0 m137 (N 1 1 0 12 (V of))
lemma m139 : M 4 3 3 0 3 3 3 1 0 0 12 := I 3 0 0 m138 (N 1 2 0 12 o4t)
lemma m13a : M 4 3 5 1 3 6 2 1 0 0 10 := K 2 1 0 m136 m139
lemma m13b : M 4 5 5 2 4 5 5 1 0 0 10 := J 5 1 1 m13a (N 1 0 3 10 (U oai))
lemma m13c : M 4 1 3 0 0 3 2 1 0 0 15 := Q (by decide)
lemma m13d : M 1 2 2 0 2 0 0 1 0 1 16 := P (by decide)
lemma m13e : M 2 2 2 1 1 0 0 1 0 1 16 := I 1 0 1 m13d (N 1 1 1 16 o7)
lemma m13f : M 2 2 3 1 2 0 0 1 0 1 15 := K 0 0 1 m6t m13e
lemma m13g : M 2 4 3 1 4 0 2 1 0 1 15 := J 0 1 0 m13f (N 1 0 3 15 (U ot))
lemma m13h : M 4 4 3 1 4 2 4 1 0 1 15 := I 4 1 0 m13g (N 1 2 1 15 (V ol))
lemma m13i : M 4 5 3 1 4 2 6 1 0 0 15 := J 2 0 1 m13c m13h
lemma m13j : M 4 1 3 0 0 3 2 1 0 0 18 := Q (by decide)
lemma m13k : M 2 2 1 0 1 0 1 1 0 1 18 := R (by decide)
lemma m13l : M 1 2 2 0 2 0 0 1 0 1 19 := P (by decide)
lemma m13m : M 2 2 2 1 1 0 0 1 0 1 19 := I 1 0 1 m13l (N 1 1 1 19 o7)
lemma m13n : M 2 2 3 1 2 0 0 1 0 1 18 := K 0 0 1 m13k m13m
lemma m13o : M 2 4 3 1 4 0 2 1 0 1 18 := J 0 1 0 m13n (N 1 0 3 18 (U ot))
lemma m13p : M 4 4 3 1 4 2 4 1 0 1 18 := I 4 1 0 m13o (N 1 2 1 18 (V ol))
lemma m13q : M 4 5 3 1 4 2 6 1 0 0 18 := J 2 0 1 m13j m13p
lemma m13r : M 4 5 6 2 8 4 5 1 0 0 15 := K 5 1 1 m13i m13q
lemma m13s : M 4 5 11 4 12 9 3 1 0 0 10 := K 3 2 2 m13b m13r
lemma m13t : M 4 11 11 8 18 5 13 1 0 0 10 := J 5 4 4 m13s (N 1 0 5 10 o1a3)
lemma m13u : M 4 11 21 11 41 10 10 1 0 0 0 := K 10 3 8 m131 m13t
lemma m13v : M 4 2 2 0 0 3 3 1 0 11 0 := I 0 0 0 m63 (N 1 1 11 0 (U (V o1h)))
lemma m13w : M 4 2 5 0 3 5 3 1 0 11 0 := K 3 0 0 m13v (N 1 0 11 2 (U (V od3)))
lemma m13x : M 4 5 5 1 6 4 7 1 0 11 0 := J 4 0 1 m13w m7e
lemma m13y : M 4 5 10 2 13 9 6 1 0 11 0 := K 6 1 1 m13x (N 1 0 11 5 o1f)
lemma m13z : M 2 1 2 0 0 0 1 1 0 16 0 := Q (by decide)
lemma m140 : M 1 2 2 0 0 0 0 1 0 17 0 := P (by decide)
lemma m141 : M 2 2 2 0 0 0 2 1 0 17 0 := I 0 0 0 m140 (N 1 1 17 0 o1)
lemma m142 : M 2 3 2 0 0 0 3 1 0 16 0 := J 0 0 0 m13z m141
lemma m143 : M 4 3 2 0 0 2 6 1 0 16 0 := I 0 0 0 m142 (N 1 2 16 0 (V oe))
lemma m144 : M 4 3 5 1 1 5 5 1 0 16 0 := K 5 0 1 m143 (N 1 0 16 2 (U (V o1d)))
lemma m145 : M 4 6 5 2 2 4 10 1 0 16 0 := J 4 1 1 m144 m7r
lemma m146 : M 4 6 10 3 9 8 9 1 0 16 0 := K 9 2 1 m145 (N 1 0 16 5 (V ocw))
lemma m147 : M 4 11 10 5 22 6 15 1 0 11 0 := J 6 2 3 m13y m146
lemma m148 : M 4 11 21 10 58 11 10 1 0 11 0 := K 10 5 5 m147 (N 1 0 11 10 o1a6)
lemma m149 : M 4 22 21 21 99 0 20 1 0 0 0 := J 0 11 10 m13u m148
lemma m14a : M 2 1 2 0 0 0 1 1 0 0 21 := Q (by decide)
lemma m14b : M 1 2 2 0 2 0 0 1 0 1 21 := P (by decide)
lemma m14c : M 2 2 2 0 2 0 1 1 0 1 21 := I 2 0 0 m14b (N 1 1 1 21 o6)
lemma m14d : M 2 3 2 0 2 0 2 1 0 0 21 := J 0 0 0 m14a m14c
lemma m14e : M 4 3 2 1 1 1 3 1 0 0 21 := I 1 0 1 m14d (N 1 2 0 21 (V ob))
lemma m14f : M 2 1 3 0 0 0 1 1 0 0 23 := Q (by decide)
lemma m14g : M 2 2 1 0 1 0 1 1 0 1 23 := R (by decide)
lemma m14h : M 1 2 2 0 2 0 0 1 0 1 24 := P (by decide)
lemma m14i : M 2 2 2 0 2 0 1 1 0 1 24 := I 2 0 0 m14h (N 1 1 1 24 o6)
lemma m14j : M 2 2 3 0 3 0 1 1 0 1 23 := K 1 0 0 m14g m14i
lemma m14k : M 2 3 3 0 3 0 2 1 0 0 23 := J 0 0 0 m14f m14j
lemma m14l : M 4 3 3 0 3 2 4 1 0 0 23 := I 3 0 0 m14k (N 1 2 0 23 og)
lemma m14m : M 4 3 5 1 4 3 3 1 0 0 21 := K 3 1 0 m14e m14l
lemma m14n : M 4 5 5 1 7 3 7 1 0 0 21 := J 3 1 0 m14m (N 1 0 3 21 (U ocf))
lemma m14o : M 2 1 2 0 0 0 1 1 0 0 26 := Q (by decide)
lemma m14p : M 1 2 2 0 2 0 0 1 0 1 26 := P (by decide)
lemma m14q : M 2 2 2 0 2 0 1 1 0 1 26 := I 2 0 0 m14p (N 1 1 1 26 o6)
lemma m14r : M 2 3 2 0 2 0 2 1 0 0 26 := J 0 0 0 m14o m14q
lemma m14s : M 4 3 2 1 1 1 3 1 0 0 26 := I 1 0 1 m14r (N 1 2 0 26 (V ob))
lemma m14t : M 2 1 3 0 0 0 1 1 0 0 28 := Q (by decide)
lemma m14u : M 2 2 1 0 1 0 1 1 0 1 28 := R (by decide)
lemma m14v : M 1 2 2 0 2 0 0 1 0 1 29 := P (by decide)
lemma m14w : M 2 2 2 0 2 0 1 1 0 1 29 := I 2 0 0 m14v (N 1 1 1 29 o6)
lemma m14x : M 2 2 3 0 3 0 1 1 0 1 28 := K 1 0 0 m14u m14w
lemma m14y : M 2 3 3 0 3 0 2 1 0 0 28 := J 0 0 0 m14t m14x
lemma m14z : M 4 3 3 0 3 2 4 1 0 0 28 := I 3 0 0 m14y (N 1 2 0 28 og)
lemma m150 : M 4 3 5 1 4 3 3 1 0 0 26 := K 3 1 0 m14s m14z
lemma m151 : M 4 5 5 1 7 3 7 1 0 0 26 := J 3 1 0 m150 (N 1 0 3 26 (U ocf))
lemma m152 : M 4 5 10 2 14 6 6 1 0 0 21 := K 6 1 1 m14n m151
lemma m153 : M 4 11 10 5 28 3 16 1 0 0 21 := J 3 2 3 m152 (N 1 0 5 21 o1a7)
lemma m154 : M 2 1 2 0 0 0 1 1 0 0 31 := Q (by decide)
lemma m155 : M 1 2 2 0 2 0 0 1 0 1 31 := P (by decide)
lemma m156 : M 2 2 2 0 2 0 1 1 0 1 31 := I 2 0 0 m155 (N 1 1 1 31 o6)
lemma m157 : M 2 3 2 0 2 0 2 1 0 0 31 := J 0 0 0 m154 m156
lemma m158 : M 4 3 2 1 1 1 3 1 0 0 31 := I 1 0 1 m157 (N 1 2 0 31 (V ob))
lemma m159 : M 2 1 3 0 0 0 1 1 0 0 33 := Q (by decide)
lemma m15a : M 2 2 1 0 1 0 1 1 0 1 33 := R (by decide)
lemma m15b : M 1 2 2 0 2 0 0 1 0 1 34 := P (by decide)
lemma m15c : M 2 2 2 0 2 0 1 1 0 1 34 := I 2 0 0 m15b (N 1 1 1 34 o6)
lemma m15d : M 2 2 3 0 3 0 1 1 0 1 33 := K 1 0 0 m15a m15c
lemma m15e : M 2 3 3 0 3 0 2 1 0 0 33 := J 0 0 0 m159 m15d
lemma m15f : M 4 3 3 0 3 2 4 1 0 0 33 := I 3 0 0 m15e (N 1 2 0 33 og)
lemma m15g : M 4 3 5 1 4 3 3 1 0 0 31 := K 3 1 0 m158 m15f
lemma m15h : M 4 5 5 1 7 3 7 1 0 0 31 := J 3 1 0 m15g (N 1 0 3 31 (U ocf))
lemma m15i : M 2 1 2 0 0 2 0 1 0 0 36 := Q (by decide)
lemma m15j : M 1 2 2 0 0 0 1 1 0 1 36 := P (by decide)
lemma m15k : M 2 2 2 0 0 2 1 1 0 1 36 := I 0 0 0 m15j (N 1 1 1 36 (V o1))
lemma m15l : M 2 3 2 0 0 2 1 1 0 0 36 := J 2 0 0 m15i m15k
lemma m15m : M 4 3 2 0 0 4 4 1 0 0 36 := I 0 0 0 m15l (N 1 2 0 36 (V oe))
lemma m15n : M 4 3 1 0 0 2 4 1 0 0 38 := R (by decide)
lemma m15o : M 2 1 2 0 0 0 1 1 0 0 39 := Q (by decide)
lemma m15p : M 1 2 2 0 2 0 0 1 0 1 39 := P (by decide)
lemma m15q : M 2 2 2 0 2 0 1 1 0 1 39 := I 2 0 0 m15p (N 1 1 1 39 o6)
lemma m15r : M 2 3 2 0 2 0 2 1 0 0 39 := J 0 0 0 m15o m15q
lemma m15s : M 4 3 2 1 1 1 3 1 0 0 39 := I 1 0 1 m15r (N 1 2 0 39 (V ob))
lemma m15t : M 4 3 3 1 1 3 3 1 0 0 38 := K 3 0 1 m15n m15s
lemma m15u : M 4 3 5 1 1 7 3 1 0 0 36 := K 3 0 1 m15m m15t
lemma m15v : M 4 5 5 1 2 7 7 1 0 0 36 := J 7 1 0 m15u (N 1 0 3 36 (U o15z))
lemma m15w : M 4 5 10 2 9 10 6 1 0 0 31 := K 6 1 1 m15h m15v
lemma m15x : M 4 11 10 5 17 7 16 1 0 0 31 := J 7 2 3 m15w (N 1 0 5 31 o1a9)
lemma m15y : M 4 11 20 10 45 10 11 1 0 0 21 := K 11 5 5 m153 m15x
lemma m15z : M 4 22 20 20 105 0 21 1 0 0 21 := J 0 10 10 m15y (N 1 0 11 21 o1ad)
lemma m160 : M 4 22 41 41 204 0 0 1 0 0 0 := K 0 21 20 m149 m15z
lemma m161 : M 2 3 1 0 0 0 3 0 0 0 0 := R (by decide)
lemma m162 : M 2 1 2 0 0 1 1 0 0 0 1 := Q (by decide)
lemma m163 : M 1 2 2 1 0 0 0 0 0 1 1 := P (by decide)
lemma m164 : M 1 2 2 0 1 0 1 0 1 1 1 := P (by decide)
lemma m165 : M 2 2 2 1 0 0 1 0 0 1 1 := I 0 1 0 m163 m164
lemma m166 : M 2 3 2 1 0 0 2 0 0 0 1 := J 0 0 1 m162 m165
lemma m167 : M 2 3 3 1 0 0 2 0 0 0 0 := K 2 0 1 m161 m166
lemma m168 : M 2 1 3 0 1 2 0 0 2 0 0 := Q (by decide)
lemma m169 : M 2 2 1 0 0 0 2 0 2 1 1 := R (by decide)
lemma m16a : M 2 2 2 0 0 1 2 0 2 1 1 := K 2 0 0 m169 (N 0 2 1 2 (V (U o6)))
lemma m16b : M 2 2 3 0 0 2 2 0 2 1 0 := K 2 0 0 (N 0 2 1 0 (V (U o6))) m16a
lemma m16c : M 2 3 3 0 1 2 2 0 2 0 0 := J 2 0 0 m168 m16b
lemma m16d : M 4 3 3 1 0 2 4 0 0 0 0 := I 0 1 0 m167 m16c
lemma m16e : M 4 3 5 2 0 5 3 0 0 0 0 := K 3 1 1 m16d (N 0 0 0 3 (U (V (U oo))))
lemma m16f : M 4 5 5 3 1 4 6 0 0 0 0 := J 4 2 1 m16e (N 0 0 3 0 (U oai))
lemma m16g : M 2 2 5 0 1 2 2 0 4 0 0 := K 2 0 0 m4f (N 0 4 0 2 ot)
lemma m16h : M 3 2 1 0 0 0 3 0 6 0 0 := R (by decide)
lemma m16i : M 3 2 1 0 0 0 3 0 6 0 1 := R (by decide)
lemma m16j : M 3 2 2 0 0 0 3 0 6 0 0 := K 3 0 0 m16h m16i
lemma m16k : M 3 2 5 0 1 3 3 0 6 0 0 := K 3 0 0 m16j (N 0 6 0 2 (U o4t))
lemma m16l : M 5 2 5 0 1 5 5 0 4 0 0 := I 1 0 0 m16g m16k
lemma m16m : M 5 5 5 0 4 5 14 0 4 0 0 := J 5 0 0 m16l (N 0 4 2 0 (U ovw))
lemma m16n : M 9 5 5 3 1 9 20 0 0 0 0 := I 1 3 0 m16f m16m
lemma m16o : M 9 5 10 5 5 19 18 0 0 0 0 := K 18 3 2 m16n (N 0 0 0 5 (U (V o1ae)))
lemma m16p : M 9 11 10 12 18 12 34 0 0 0 0 := J 12 5 7 m16o (N 0 0 5 0 (U o1ah))
lemma m16q : M 2 2 1 0 0 0 2 0 9 0 0 := R (by decide)
lemma m16r : M 2 2 1 0 0 0 2 0 9 0 1 := R (by decide)
lemma m16s : M 2 2 2 0 0 0 2 0 9 0 0 := K 2 0 0 m16q m16r
lemma m16t : M 2 2 5 0 3 0 2 0 9 0 0 := K 2 0 0 m16s (N 0 9 0 2 (U oe))
lemma m16u : M 2 5 5 0 8 0 6 0 9 0 0 := J 0 0 0 m16t (N 0 9 2 0 o97)
lemma m16v : M 1 5 5 0 8 0 3 0 11 0 0 := P (by decide)
lemma m16w : M 2 2 1 0 0 0 2 0 12 0 0 := R (by decide)
lemma m16x : M 2 2 1 0 0 0 2 0 12 0 1 := R (by decide)
lemma m16y : M 2 2 2 0 0 0 2 0 12 0 0 := K 2 0 0 m16w m16x
lemma m16z : M 2 2 5 0 2 1 2 0 12 0 0 := K 2 0 0 m16y (N 0 12 0 2 (U ot))
lemma m170 : M 2 5 5 0 8 1 5 0 12 0 0 := J 1 0 0 m16z (N 0 12 2 0 owp)
lemma m171 : M 3 5 5 0 8 1 8 0 11 0 0 := I 8 0 0 m16v m170
lemma m172 : M 5 5 5 0 8 1 14 0 9 0 0 := I 8 0 0 m16u m171
lemma m173 : M 5 5 10 5 8 4 9 0 9 0 0 := K 9 0 5 m172 (N 0 9 0 5 o1aj)
lemma m174 : M 2 2 1 0 0 0 2 0 14 0 0 := R (by decide)
lemma m175 : M 2 2 1 0 0 0 2 0 14 0 1 := R (by decide)
lemma m176 : M 2 2 2 0 0 0 2 0 14 0 0 := K 2 0 0 m174 m175
lemma m177 : M 2 2 5 0 1 2 2 0 14 0 0 := K 2 0 0 m176 (N 0 14 0 2 ot)
lemma m178 : M 2 5 5 0 8 2 4 0 14 0 0 := J 2 0 0 m177 (N 0 14 2 0 o53)
lemma m179 : M 1 2 4 0 2 2 0 0 16 0 0 := P (by decide)
lemma m17a : M 2 2 1 0 0 0 2 0 17 0 0 := R (by decide)
lemma m17b : M 2 2 1 0 0 0 2 0 17 0 1 := R (by decide)
lemma m17c : M 2 2 2 0 0 0 2 0 17 0 0 := K 2 0 0 m17a m17b
lemma m17d : M 2 2 4 0 2 0 2 0 17 0 0 := K 2 0 0 m17c (N 0 17 0 2 (U o2))
lemma m17e : M 3 2 4 0 2 2 2 0 16 0 0 := I 2 0 0 m179 m17d
lemma m17f : M 3 2 5 0 2 4 2 0 16 0 0 := K 2 0 0 m17e (N 0 16 0 4 (U (V (U ocl))))
lemma m17g : M 3 5 5 0 8 4 5 0 16 0 0 := J 4 0 0 m17f (N 0 16 2 0 (U odu))
lemma m17h : M 5 5 5 0 8 6 9 0 14 0 0 := I 8 0 0 m178 m17g
lemma m17i : M 5 5 10 0 13 17 9 0 14 0 0 := K 9 0 0 m17h (N 0 14 0 5 (V osh))
lemma m17j : M 10 5 10 5 8 21 18 0 9 0 0 := I 8 5 0 m173 m17i
lemma m17k : M 10 11 10 13 17 13 39 0 9 0 0 := J 13 5 8 m17j (N 0 9 5 0 (U o1ao))
lemma m17l : M 19 11 10 25 5 25 73 0 0 0 0 := I 5 12 13 m16p m17k
lemma m17m : M 19 11 20 53 10 46 45 0 0 0 0 := K 45 25 28 m17l (N 0 0 0 10 (U (V (U o1bc))))
lemma m17n : M 19 22 20 99 20 0 105 0 0 0 0 := J 0 53 46 m17m (N 0 0 11 0 (U o1cl))
lemma m17o : M 19 22 41 204 41 0 0 0 0 0 0 := K 0 99 105 m17n (N 0 0 0 20 (V o1dz))
lemma leaf95 : Aug 22 23 41 247 0 0 0 := (U (combine (by decide) m160 m17o))
lemma o1e0 : Aug 4 4 5 3 1 7 3 := Z 3 2 1 (V (U oiy)) (V (U o7r))
lemma o1e1 : Aug 4 6 7 1 17 6 7 := Z 7 0 1 (V (U og7)) (V (U o113))
lemma o1e2 : Aug 4 4 7 2 1 10 6 := Z 6 0 2 (V (U ol7)) o30
lemma o1e3 : Aug 4 6 7 4 12 3 6 := Z 6 2 2 (V (U o14m)) (V ooo)
lemma o1e4 : Aug 6 7 7 7 7 9 9 := Z 9 3 4 (V (U o15i)) (V (U o1e3))
lemma o1e5 : Aug 5 5 6 0 11 13 5 := Y 13 0 0 (U owa) (U oia)
lemma o1e6 : Aug 5 5 7 0 11 17 5 := Z 5 0 0 (V (U o86)) o1e5
lemma o1e7 : Aug 5 7 7 0 14 8 17 := Z 17 0 0 (V (U oj7)) (V o1e6)
lemma o1e8 : Aug 7 7 11 7 17 26 7 := Z 7 0 7 (V (U o1e7)) (V (U o1e4))
lemma o1e9 : Aug 3 4 6 1 15 4 0 := Z 0 1 0 (V (U ob1)) (V oc2)
lemma o1ea : Aug 4 6 7 1 20 4 7 := Z 7 0 1 (V (U og7)) (V (U o15v))
lemma o1eb : Aug 5 7 7 2 10 7 16 := Z 16 1 1 (V (U oho)) (V (U oir))
lemma o1ec : Aug 3 6 7 0 17 2 9 := Z 9 0 0 (V oi4) (V oft)
lemma o1ed : Aug 2 2 2 2 0 0 0 := X 0 1 1 o7 o7
lemma o1ee : Aug 2 2 4 2 1 1 0 := Z 0 0 2 o9 o1ed
lemma o1ef : Aug 2 4 4 3 4 0 0 := Y 0 1 2 (U on) o1ee
lemma o1eg : Aug 4 4 4 4 1 2 3 := Z 3 1 3 (V (U o6y)) (V (U o1ef))
lemma o1eh : Aug 4 4 6 5 3 3 2 := Z 2 1 4 (V (U o6y)) (U o1eg)
lemma o1ei : Aug 4 6 7 8 9 2 0 := Z 0 3 5 (V (U o166)) (V o1eh)
lemma o1ej : Aug 6 7 7 8 4 9 9 := Z 9 0 8 (V (U o1ec)) (V (U o1ei))
lemma o1ek : Aug 7 7 11 10 16 25 2 := Z 2 2 8 (V (U o1eb)) (V (U o1ej))
lemma o1el : Aug 3 4 7 2 8 2 4 := Z 4 1 1 (V o1d) o7r
lemma o1em : Aug 4 4 7 2 8 10 2 := Z 2 0 2 (V (U o1z)) (U (V (U o6z)))
lemma o1en : Aug 4 7 7 4 12 6 6 := Z 6 2 2 (V (U o1el)) (V (U o1em))
lemma o1eo : Aug 3 3 7 0 2 12 3 := Z 3 0 0 (V ohg) o29
lemma o1ep : Aug 3 4 7 0 5 12 3 := Z 3 0 0 (V ofd) (V o1z)
lemma o1eq : Aug 3 7 7 0 7 6 12 := Z 12 0 0 (V o1eo) (V o1ep)
lemma o1er : Aug 1 4 7 0 14 0 2 := matrix_leaf (by decide)
lemma o1es : Aug 2 4 7 0 14 0 4 := X 14 0 0 o1er o1er
lemma o1et : Aug 3 4 7 0 14 0 6 := X 14 0 0 o1er o1es
lemma o1eu : Aug 4 4 7 0 7 14 4 := Z 4 0 0 (V (U o1z)) (V o6x)
lemma o1ev : Aug 4 7 7 0 7 10 14 := Z 14 0 0 (V (U o1et)) (V o1eu)
lemma o1ew : Aug 7 7 7 0 7 16 26 := X 7 0 0 o1eq o1ev
lemma o1ex : Aug 7 7 11 4 13 32 12 := Z 12 4 0 (V (U o1en)) (V o1ew)
lemma o1ey : Aug 7 11 14 8 64 24 9 := Z 9 4 4 (V (U o1ex)) (V (U o1ex))
lemma o1ez : Aug 5 7 7 3 8 7 15 := Z 15 1 2 (V (U oho)) (V (U ohm))
lemma o1f0 : Aug 1 3 7 1 12 0 0 := matrix_leaf (by decide)
lemma o1f1 : Aug 2 3 7 0 13 3 1 := Z 1 0 0 o3r oz
lemma o1f2 : Aug 3 3 7 1 3 12 1 := Y 12 1 0 (U o1f0) (U o1f1)
lemma o1f3 : Aug 3 6 7 1 15 3 7 := Y 3 0 1 oee (U o1f2)
lemma o1f4 : Aug 4 6 7 2 14 9 4 := Z 4 1 1 (V (U o16w)) (V (U o8q))
lemma o1f5 : Aug 6 7 7 3 12 11 13 := Z 13 1 2 (V (U o1f3)) (V (U o1f4))
lemma o1f6 : Aug 4 4 7 1 2 14 5 := Z 5 1 0 (V (U o7r)) (V oom)
lemma o1f7 : Aug 4 7 7 2 6 7 13 := Z 13 1 1 (V (U o14y)) (V o1f6)
lemma o1f8 : Aug 3 6 7 0 22 3 6 := Z 6 0 0 (V (U ogt)) (V oqv)
lemma o1f9 : Aug 3 4 6 0 8 12 0 := Z 0 0 0 (V (U out)) (V (U out))
lemma o1fa : Aug 4 4 6 3 5 7 2 := Z 2 1 2 (V (U o59)) (V o15s)
lemma o1fb : Aug 4 6 7 3 19 2 5 := Z 5 0 3 (V (U o1f9)) (V (U o1fa))
lemma o1fc : Aug 6 7 7 3 5 11 19 := Z 19 0 3 (V (U o1f8)) (V (U o1fb))
lemma o1fd : Aug 7 7 10 5 18 32 3 := Z 3 2 3 (V (U o1f7)) (V (U o1fc))
lemma o1fe : Aug 3 6 7 1 18 5 4 := Z 4 0 1 (V (U ohc)) (V owi)
lemma o1ff : Aug 6 7 7 2 8 13 17 := Z 17 1 1 (V (U o1fe)) (V (U o16v))
lemma o1fg : Aug 7 7 12 4 25 35 6 := Z 6 2 2 (V (U o17z)) (V (U o1ff))
lemma o1fh : Aug 3 6 7 2 16 6 2 := Z 2 0 2 (V (U o10t)) (V owj)
lemma o1fi : Aug 6 7 7 4 9 10 14 := Z 14 2 2 (V (U o1fh)) (V (U oht))
lemma o1fj : Aug 7 7 12 8 21 27 5 := Z 5 4 4 (V (U o1fi)) (V (U o14w))
lemma o1fk : Aug 7 12 14 12 62 11 17 := Z 17 4 8 (V (U o1fg)) (V (U o1fj))
lemma o1fl : Aug 3 6 7 2 17 2 5 := Z 5 0 2 (V (U oi4)) (V o14m)
lemma o1fm : Aug 6 7 7 4 9 9 15 := Z 15 2 2 (V (U o1fl)) (V (U o16x))
lemma o1fn : Aug 7 7 12 8 19 29 5 := Z 5 4 4 (V (U o1fm)) (V (U o1fi))
lemma o1fo : Aug 7 12 14 16 58 10 11 := Z 11 8 8 (V (U o1fn)) (V (U o1fn))
lemma o1fp : Aug 12 14 14 28 21 28 46 := Z 46 12 16 (V (U o1fk)) (V (U o1fo))
lemma o1fq : Aug 3 5 6 0 14 6 3 := Z 3 0 0 (V obe) (V (U oj9))
lemma o1fr : Aug 5 6 6 0 12 6 14 := Z 14 0 0 (V (U o1fq)) (V (U o1fq))
lemma o1fs : Aug 6 6 10 3 12 23 9 := Z 9 0 3 (V (U o1fr)) (V (U o10h))
lemma o1ft : Aug 6 6 10 4 11 24 7 := Z 7 1 3 (V (U oqw)) (V ovq)
lemma o1fu : Aug 6 10 12 7 47 16 8 := Z 8 3 4 (V (U o1fs)) (V (U o1ft))
lemma o1fv : Aug 3 6 6 0 18 4 5 := Z 5 0 0 (V (U ohc)) (V (U ohc))
lemma o1fw : Aug 6 6 6 0 7 11 18 := Z 18 0 0 (V (U ov0)) (V (U o1fv))
lemma o1fx : Aug 6 6 6 3 4 11 13 := Z 13 0 3 (V (U o11t)) (V (U ovp))
lemma o1fy : Aug 6 6 12 3 22 31 4 := Z 4 0 3 (V (U o1fw)) (V (U o1fx))
lemma o1fz : Aug 6 6 12 6 19 23 4 := Z 4 3 3 (V (U ozl)) (V (U o145))
lemma o1g0 : Aug 6 12 12 9 54 8 16 := Z 16 3 6 (V (U o1fy)) (V (U o1fz))
lemma o1g1 : Aug 6 6 12 6 16 28 3 := Z 3 3 3 (V (U ogd)) (V (U ogd))
lemma o1g2 : Aug 6 6 12 9 13 20 3 := Z 3 3 6 (V ozl) (V o10j)
lemma o1g3 : Aug 6 12 12 15 48 6 7 := Z 7 6 9 (V (U o1g1)) (V (U o1g2))
lemma o1g4 : Aug 12 12 12 24 15 22 39 := Z 39 9 15 (V (U o1g0)) (U (V (U o1g3)))
lemma o1g5 : Aug 3 4 6 0 10 6 3 := Y 6 0 0 (U o9u) (U ogs)
lemma o1g6 : Aug 4 6 6 0 15 4 10 := Z 10 0 0 (V (U o1g5)) (V (U oft))
lemma o1g7 : Aug 6 6 8 3 8 15 12 := Z 12 0 3 (V (U o1g6)) (V (U o123))
lemma o1g8 : Aug 6 8 10 5 21 23 6 := Z 6 2 3 (V (U o18i)) (V (U o1g7))
lemma o1g9 : Aug 4 5 6 2 13 6 2 := Z 2 0 2 (V (U ocg)) (V (U ow1))
lemma o1ga : Aug 5 6 8 3 9 8 12 := Z 12 1 2 (V (U orl)) (V (U o1g9))
lemma o1gb : Aug 6 8 10 6 20 21 6 := Z 6 3 3 (V (U o1ga)) (V (U o19h))
lemma o1gc : Aug 8 10 12 11 44 12 15 := Z 15 5 6 (V (U o1g8)) (V (U o1gb))
lemma o1gd : Aug 4 5 6 2 12 8 1 := Z 1 1 1 (V (U oek)) (V (U o95))
lemma o1ge : Aug 5 6 8 3 13 6 11 := Z 11 1 2 (V (U ous)) (V (U o1gd))
lemma o1gf : Aug 5 6 8 3 13 10 8 := Z 8 1 2 (V (U oyv)) (V (U o10r))
lemma o1gg : Aug 6 8 10 6 16 19 10 := Z 10 3 3 (V (U o1ge)) (V (U o1gf))
lemma o1gh : Aug 6 8 10 6 16 24 6 := Z 6 3 3 (V (U o1ga)) (V (U o1ga))
lemma o1gi : Aug 8 10 12 12 43 16 10 := Z 10 6 6 (V (U o1gg)) (V (U o1gh))
lemma o1gj : Aug 10 12 16 23 28 25 32 := Z 32 11 12 (V (U o1gc)) (V (U o1gi))
lemma o1gk : Aug 6 6 8 2 8 14 15 := Z 15 1 1 (V (U oga)) (V (U oga))
lemma o1gl : Aug 4 6 6 1 13 4 9 := Z 9 0 1 (V (U oft)) (V (U owi))
lemma o1gm : Aug 6 6 8 2 8 18 12 := Z 12 1 1 (V (U o1gl)) (V (U o1gl))
lemma o1gn : Aug 6 8 12 4 32 27 6 := Z 6 2 2 (V (U o1gk)) (V (U o1gm))
lemma o1go : Aug 8 12 12 8 54 12 28 := Z 28 4 4 (V (U o1gn)) (V (U o1gn))
lemma o1gp : Aug 4 6 6 3 15 3 4 := Z 4 1 2 (V (U osy)) (V (U otk))
lemma o1gq : Aug 6 6 8 3 8 11 15 := Z 15 0 3 (V (U oh8)) (U (V (U o1gp)))
lemma o1gr : Aug 6 8 12 7 24 27 4 := Z 4 3 4 (V (U o1gq)) (V (U o18k))
lemma o1gs : Aug 6 6 8 6 8 10 9 := Z 9 3 3 (V (U o123)) (V (U o123))
lemma o1gt : Aug 2 4 6 2 7 2 1 := Y 2 1 1 oac (U of8)
lemma o1gu : Aug 4 4 6 3 6 6 2 := Z 2 1 2 (V (U o59)) (V (U ok5))
lemma o1gv : Aug 4 6 6 5 8 3 4 := Z 4 2 3 (V (U o1gt)) (V o1gu)
lemma o1gw : Aug 6 6 8 7 9 10 6 := Z 6 2 5 (V (U o114)) (U (V (U o1gv)))
lemma o1gx : Aug 6 8 12 13 18 15 3 := Z 3 6 7 (V o1gs) (V (U o1gw))
lemma o1gy : Aug 8 12 12 20 42 7 11 := Z 11 7 13 (V (U o1gr)) (V (U o1gx))
lemma o1gz : Aug 12 12 16 28 23 35 34 := Z 34 8 20 (V (U o1go)) (U (V (U o1gy)))
lemma o1h0 : Aug 12 16 22 51 60 66 0 := Z 0 23 28 (V (U o1gj)) (V (U o1gz))
lemma o1h1 : Aug 4 5 5 2 4 6 6 := Z 6 1 1 (V (U o25)) (V (U o1e))
lemma o1h2 : Aug 4 6 6 2 8 7 7 := Z 7 1 1 (V (U ovi)) (V o110)
lemma o1h3 : Aug 5 6 6 1 9 9 11 := Z 11 0 1 (V (U oso)) (V (U ot9))
lemma o1h4 : Aug 6 6 9 3 16 18 7 := Z 7 2 1 (V (U o1h2)) (V (U o1h3))
lemma o1h5 : Aug 4 5 6 3 10 7 1 := Z 1 1 2 (V (U oby)) (V (U ow1))
lemma o1h6 : Aug 5 6 7 3 16 2 10 := Z 10 0 3 (V (U oia)) (V (U o1h5))
lemma o1h7 : Aug 6 7 9 5 9 14 14 := Z 14 2 3 (V (U o16x)) (V (U o1h6))
lemma o1h8 : Aug 7 9 11 9 23 28 5 := Z 5 4 5 (V (U ohq)) (V (U o1h7))
lemma o1h9 : Aug 5 6 9 4 12 8 10 := Z 10 2 2 (V (U o17h)) (V o1ay)
lemma o1ha : Aug 4 6 6 1 13 6 7 := Z 7 0 1 (V (U og7)) (V (U o10d))
lemma o1hb : Aug 6 6 9 3 13 15 11 := Z 11 1 2 (V (U o1ha)) (V (U o13b))
lemma o1hc : Aug 6 9 11 7 23 21 9 := Z 9 4 3 (V (U o1h9)) (V (U o1hb))
lemma o1hd : Aug 4 5 7 2 12 3 7 := Z 7 2 0 (V (U o9k)) oep
lemma o1he : Aug 5 7 9 4 13 12 10 := Z 10 2 2 (V (U o1hd)) (V olv)
lemma o1hf : Aug 3 4 6 1 4 8 3 := Z 3 0 1 (V out) (V (U oqc))
lemma o1hg : Aug 4 6 7 2 19 7 3 := Z 3 1 1 (V (U o1hf)) (V (U oqt))
lemma o1hh : Aug 6 7 9 5 12 9 16 := Z 16 2 3 (V (U o1hg)) (V (U ofz))
lemma o1hi : Aug 7 9 11 9 21 26 8 := Z 8 4 5 (V (U o1he)) (V (U o1hh))
lemma o1hj : Aug 9 11 13 16 47 17 14 := Z 14 7 9 (V (U o1hc)) (V (U o1hi))
lemma o1hk : Aug 5 6 9 3 12 11 10 := Z 10 1 2 (V (U ow9)) (V og3)
lemma o1hl : Aug 6 6 9 3 12 16 11 := Z 11 1 2 (V (U o19p)) (V (U o13b))
lemma o1hm : Aug 6 9 11 6 27 21 9 := Z 9 3 3 (V (U o1hk)) (V (U o1hl))
lemma o1hn : Aug 9 11 13 14 49 15 19 := Z 19 6 8 (V (U o1hm)) (V (U ohv))
lemma o1ho : Aug 4 5 6 2 14 4 3 := Z 3 1 1 (V (U o5q)) (V (U o5q))
lemma o1hp : Aug 5 6 9 4 6 10 12 := Z 12 2 2 (V (U o1ho)) (V oup)
lemma o1hq : Aug 4 4 4 0 1 3 12 := Z 12 0 0 (V (U oc0)) (V (U oc1))
lemma o1hr : Aug 4 4 6 1 6 15 0 := Z 0 1 0 (V (U ool)) (V (U o1hq))
lemma o1hs : Aug 4 6 6 1 19 3 6 := Z 6 0 1 (V (U org)) (V (U o1hr))
lemma o1ht : Aug 3 5 6 1 7 9 2 := Y 9 1 0 (U o169) ogt
lemma o1hu : Aug 5 6 6 2 18 4 6 := Z 6 1 1 (V (U o1ht)) (V (U o1ht))
lemma o1hv : Aug 6 6 9 3 7 12 17 := Z 17 1 2 (V (U o1hs)) (V (U o1hu))
lemma o1hw : Aug 6 9 11 7 22 29 3 := Z 3 4 3 (V (U o1hp)) (V (U o1hv))
lemma o1hx : Aug 5 6 7 2 15 9 7 := Z 7 1 1 (V (U ofy)) (V (U odo))
lemma o1hy : Aug 6 7 9 4 15 13 13 := Z 13 2 2 (V (U o14g)) (V (U o1hx))
lemma o1hz : Aug 7 9 11 8 21 25 11 := Z 11 4 4 (V (U o64)) (V (U o1hy))
lemma o1i0 : Aug 9 11 13 15 54 14 14 := Z 14 7 8 (V (U o1hw)) (V (U o1hz))
lemma o1i1 : Aug 9 13 22 29 103 33 0 := Z 0 14 15 (V o1hn) (V o1i0)
lemma m17p : M 3 3 1 0 0 2 1 1 0 0 3 := R (by decide)
lemma m17q : M 1 3 3 0 3 0 0 1 0 0 4 := P (by decide)
lemma m17r : M 3 3 3 0 3 3 1 1 0 0 4 := I 3 0 0 m17q (N 1 1 0 4 (V o4t))
lemma m17s : M 3 3 4 0 3 5 1 1 0 0 3 := K 1 0 0 m17p m17r
lemma m17t : M 3 5 4 2 3 3 2 1 0 0 3 := J 3 0 2 m17s (N 1 0 3 3 (U o37))
lemma m17u : M 3 5 7 3 5 4 1 1 0 0 0 := K 1 1 2 mwv m17t
lemma m17v : M 4 5 3 2 2 0 8 1 3 0 0 := J 0 0 2 mx6 (N 1 3 2 0 (U (V opw)))
lemma m17w : M 4 5 7 5 3 3 5 1 3 0 0 := K 5 2 3 m17v (N 1 3 0 3 (V o1e0))
lemma m17x : M 7 5 7 8 0 7 6 1 0 0 0 := I 0 3 5 m17u m17w
lemma m17y : M 1 3 3 0 3 0 0 1 0 5 0 := P (by decide)
lemma m17z : M 3 3 3 0 3 3 1 1 0 5 0 := I 3 0 0 m17y (N 1 1 5 0 (V o4t))
lemma m180 : M 3 3 3 0 3 3 1 1 0 8 0 := I 3 0 0 m12v (N 1 1 8 0 (V o4t))
lemma m181 : M 3 6 3 0 6 3 2 1 0 5 0 := J 3 0 0 m17z m180
lemma m182 : M 3 6 7 1 17 7 1 1 0 5 0 := K 1 0 1 m181 (N 1 0 5 3 (V o186))
lemma m183 : M 7 6 7 2 16 13 8 1 0 5 0 := I 16 1 1 m182 (N 1 3 5 0 o1e1)
lemma m184 : M 7 11 7 10 16 5 14 1 0 0 0 := J 5 8 2 m17x m183
lemma m185 : M 1 4 3 0 6 0 0 1 0 0 7 := P (by decide)
lemma m186 : M 3 4 3 1 5 1 1 1 0 0 7 := I 5 0 1 m185 (N 1 1 0 7 (V o1c))
lemma m187 : M 3 1 4 0 0 4 1 1 0 0 10 := Q (by decide)
lemma m188 : M 2 3 2 1 1 1 0 1 0 1 10 := J 1 0 1 m133 (N 1 0 2 10 (V (U o8)))
lemma m189 : M 2 1 2 0 0 0 1 1 0 1 12 := Q (by decide)
lemma m18a : M 2 3 2 0 4 0 1 1 0 1 12 := J 0 0 0 m189 (N 1 0 2 12 (U (V o3o)))
lemma m18b : M 2 3 4 1 5 1 0 1 0 1 10 := K 0 1 0 m188 m18a
lemma m18c : M 3 3 4 1 5 3 0 1 0 1 10 := I 5 1 0 m18b (N 1 2 1 10 o1a)
lemma m18d : M 3 4 4 1 5 3 1 1 0 0 10 := J 3 0 1 m187 m18c
lemma m18e : M 3 4 7 2 10 4 0 1 0 0 7 := K 0 1 1 m186 m18d
lemma m18f : M 7 4 7 4 8 5 6 1 0 0 7 := I 8 2 2 m18e (N 1 3 0 7 (U o1e2))
lemma m18g : M 7 11 7 4 34 5 20 1 0 0 7 := J 5 4 0 m18f (N 1 0 4 7 (U (V o158)))
lemma m18h : M 7 11 14 14 50 10 10 1 0 0 0 := K 10 10 4 m184 m18g
lemma m18i : M 2 2 1 0 0 0 2 1 7 0 0 := R (by decide)
lemma m18j : M 2 2 1 0 0 0 2 1 7 0 1 := R (by decide)
lemma m18k : M 2 2 2 0 0 1 2 1 7 0 1 := K 2 0 0 m18j (N 1 7 0 2 (V (U o6)))
lemma m18l : M 2 2 3 0 0 1 2 1 7 0 0 := K 2 0 0 m18i m18k
lemma m18m : M 2 5 3 0 6 1 3 1 7 0 0 := J 1 0 0 m18l (N 1 7 2 0 o3r)
lemma m18n : M 2 5 7 0 15 3 3 1 7 0 0 := K 3 0 0 m18m (N 1 7 0 3 (V o45))
lemma m18o : M 2 2 1 0 1 0 0 1 9 0 0 := R (by decide)
lemma m18p : M 1 2 2 0 1 1 0 1 10 0 1 := P (by decide)
lemma m18q : M 2 2 2 0 1 2 0 1 9 0 1 := I 1 0 0 my5 m18p
lemma m18r : M 2 2 3 0 2 2 0 1 9 0 0 := K 0 0 0 m18o m18q
lemma m18s : M 2 5 3 0 5 2 2 1 9 0 0 := J 2 0 0 m18r (N 1 9 2 0 og)
lemma m18t : M 1 2 3 0 2 1 0 1 11 0 0 := P (by decide)
lemma m18u : M 3 2 3 0 2 3 0 1 11 0 0 := I 2 0 0 m18t myi
lemma m18v : M 3 5 3 0 5 3 3 1 11 0 0 := J 3 0 0 m18u (N 1 11 2 0 ose)
lemma m18w : M 5 5 3 0 5 5 5 1 9 0 0 := I 5 0 0 m18s m18v
lemma m18x : M 5 5 7 0 15 11 5 1 9 0 0 := K 5 0 0 m18w (N 1 9 0 3 (U (V (U orw))))
lemma m18y : M 7 5 7 0 15 14 8 1 7 0 0 := I 15 0 0 m18n m18x
lemma m18z : M 7 11 7 7 24 7 17 1 7 0 0 := J 7 0 7 m18y (N 1 7 5 0 (U o1e4))
lemma m190 : M 7 11 14 14 50 14 10 1 7 0 0 := K 10 7 7 m18z (N 1 7 0 7 (V (U o1e8)))
lemma m191 : M 14 11 14 28 36 24 20 1 0 0 0 := I 36 14 14 m18h m190
lemma m192 : M 1 2 3 0 2 0 0 1 0 11 0 := P (by decide)
lemma m193 : M 3 2 3 2 0 1 0 1 0 11 0 := I 0 0 2 m192 (N 1 1 11 0 o36)
lemma m194 : M 3 3 3 0 3 3 1 1 0 13 0 := I 3 0 0 m7b (N 1 1 13 0 (V o4t))
lemma m195 : M 3 5 3 2 3 1 1 1 0 11 0 := J 1 2 0 m193 m194
lemma m196 : M 3 5 7 2 14 4 1 1 0 11 0 := K 1 2 0 m195 (N 1 0 11 3 (V o11m))
lemma m197 : M 7 5 7 4 12 4 9 1 0 11 0 := I 12 2 2 m196 (N 1 3 11 0 omb)
lemma m198 : M 3 3 3 0 3 2 2 1 0 16 0 := I 3 0 0 m7f (N 1 1 16 0 og)
lemma m199 : M 3 3 1 0 0 1 3 1 0 19 0 := R (by decide)
lemma m19a : M 2 1 2 0 1 1 0 1 0 19 1 := Q (by decide)
lemma m19b : M 2 1 2 0 1 1 0 1 0 20 1 := Q (by decide)
lemma m19c : M 2 1 2 0 0 1 1 1 0 21 1 := Q (by decide)
lemma m19d : M 2 2 2 0 1 1 1 1 0 20 1 := J 1 0 0 m19b m19c
lemma m19e : M 2 3 2 0 2 1 1 1 0 19 1 := J 1 0 0 m19a m19d
lemma m19f : M 3 3 2 0 2 1 3 1 0 19 1 := I 2 0 0 m19e (N 1 2 19 1 (V ocl))
lemma m19g : M 3 3 3 0 2 2 3 1 0 19 0 := K 3 0 0 m199 m19f
lemma m19h : M 3 6 3 0 5 2 5 1 0 16 0 := J 2 0 0 m198 m19g
lemma m19i : M 3 6 7 1 20 2 4 1 0 16 0 := K 4 0 1 m19h (N 1 0 16 3 (V o1e9))
lemma m19j : M 7 6 7 2 19 6 11 1 0 16 0 := I 19 1 1 m19i (N 1 3 16 0 o1ea)
lemma m19k : M 7 11 7 6 31 2 20 1 0 11 0 := J 2 4 2 m197 m19j
lemma m19l : M 7 11 14 16 56 4 10 1 0 11 0 := K 10 6 10 m19k (N 1 0 11 7 (V (U o1ek)))
lemma m19m : M 14 11 14 24 48 28 19 1 0 11 0 := I 48 16 8 m19l (N 1 7 11 0 o1ey)
lemma m19n : M 14 22 14 52 84 0 39 1 0 0 0 := J 0 28 24 m191 m19m
lemma m19o : M 1 2 3 0 2 1 0 1 14 0 0 := P (by decide)
lemma m19p : M 2 2 1 0 1 0 0 1 15 0 0 := R (by decide)
lemma m19q : M 1 2 2 0 1 1 0 1 15 0 1 := P (by decide)
lemma m19r : M 1 2 2 0 1 1 0 1 16 0 1 := P (by decide)
lemma m19s : M 2 2 2 0 1 2 0 1 15 0 1 := I 1 0 0 m19q m19r
lemma m19t : M 2 2 3 0 2 2 0 1 15 0 0 := K 0 0 0 m19p m19s
lemma m19u : M 3 2 3 0 2 3 0 1 14 0 0 := I 2 0 0 m19o m19t
lemma m19v : M 3 5 3 0 5 3 3 1 14 0 0 := J 3 0 0 m19u (N 1 14 2 0 ose)
lemma m19w : M 3 5 7 1 14 6 2 1 14 0 0 := K 2 0 1 m19v (N 1 14 0 3 (V o7g))
lemma m19x : M 2 2 1 0 0 0 2 1 17 0 0 := R (by decide)
lemma m19y : M 2 2 1 0 0 0 2 1 17 0 1 := R (by decide)
lemma m19z : M 2 2 2 0 0 1 2 1 17 0 1 := K 2 0 0 m19y (N 1 17 0 2 (V (U o6)))
lemma m1a0 : M 2 2 3 0 0 1 2 1 17 0 0 := K 2 0 0 m19x m19z
lemma m1a1 : M 2 2 1 0 0 0 2 1 19 0 0 := R (by decide)
lemma m1a2 : M 2 2 1 0 0 0 2 1 19 0 1 := R (by decide)
lemma m1a3 : M 2 2 2 0 0 1 2 1 19 0 1 := K 2 0 0 m1a2 (N 1 19 0 2 (V (U o6)))
lemma m1a4 : M 2 2 3 0 0 1 2 1 19 0 0 := K 2 0 0 m1a1 m1a3
lemma m1a5 : M 4 2 3 0 0 2 4 1 17 0 0 := I 0 0 0 m1a0 m1a4
lemma m1a6 : M 4 5 3 1 4 1 7 1 17 0 0 := J 1 0 1 m1a5 (N 1 17 2 0 (U (V oj5)))
lemma m1a7 : M 4 5 7 2 13 2 6 1 17 0 0 := K 6 1 1 m1a6 (N 1 17 0 3 (V (U o6g)))
lemma m1a8 : M 7 5 7 3 12 8 8 1 14 0 0 := I 12 1 2 m19w m1a7
lemma m1a9 : M 7 10 7 6 27 5 15 1 14 0 0 := J 5 3 3 m1a8 (N 1 14 5 0 (U (V o1ez)))
lemma m1aa : M 7 10 14 11 51 15 10 1 14 0 0 := K 10 6 5 m1a9 (N 1 14 0 7 (V (U o14k)))
lemma m1ab : M 1 2 3 0 2 1 0 1 21 0 0 := P (by decide)
lemma m1ac : M 2 2 1 0 1 0 0 1 22 0 0 := R (by decide)
lemma m1ad : M 1 2 2 0 1 1 0 1 22 0 1 := P (by decide)
lemma m1ae : M 1 2 2 0 1 1 0 1 23 0 1 := P (by decide)
lemma m1af : M 2 2 2 0 1 2 0 1 22 0 1 := I 1 0 0 m1ad m1ae
lemma m1ag : M 2 2 3 0 2 2 0 1 22 0 0 := K 0 0 0 m1ac m1af
lemma m1ah : M 3 2 3 0 2 3 0 1 21 0 0 := I 2 0 0 m1ab m1ag
lemma m1ai : M 3 4 3 0 3 3 3 1 21 0 0 := J 3 0 0 m1ah (N 1 21 2 0 (U o4t))
lemma m1aj : M 3 4 7 1 8 7 2 1 21 0 0 := K 2 0 1 m1ai (N 1 21 0 3 (V op))
lemma m1ak : M 4 1 3 0 1 4 0 1 24 0 0 := Q (by decide)
lemma m1al : M 2 1 2 0 0 2 0 1 24 1 1 := Q (by decide)
lemma m1am : M 2 3 2 1 0 1 1 1 24 1 1 := J 1 0 1 m1al (N 1 24 2 1 o8)
lemma m1an : M 2 1 2 0 1 0 0 1 26 1 1 := Q (by decide)
lemma m1ao : M 2 3 2 0 1 0 4 1 26 1 1 := J 0 0 0 m1an (N 1 26 2 1 o3o)
lemma m1ap : M 4 3 2 1 0 1 5 1 24 1 1 := I 0 1 0 m1am m1ao
lemma m1aq : M 4 3 3 1 0 3 5 1 24 1 0 := K 5 0 1 (N 1 24 1 0 (U (V (U o1a)))) m1ap
lemma m1ar : M 4 4 3 1 1 3 5 1 24 0 0 := J 3 0 1 m1ak m1aq
lemma m1as : M 4 4 7 1 8 6 5 1 24 0 0 := K 5 1 0 m1ar (N 1 24 0 3 (U (V o8p)))
lemma m1at : M 7 4 7 2 7 13 7 1 21 0 0 := I 7 1 1 m1aj m1as
lemma m1au : M 7 10 7 5 20 10 18 1 21 0 0 := J 10 2 3 m1at (N 1 21 4 0 (U (V o1f5)))
lemma m1av : M 7 10 14 10 52 13 13 1 21 0 0 := K 13 5 5 m1au (N 1 21 0 7 (V (U o1fd)))
lemma m1aw : M 14 10 14 21 41 28 23 1 14 0 0 := I 41 11 10 m1aa m1av
lemma m1ax : M 14 22 14 49 87 0 51 1 14 0 0 := J 0 21 28 m1aw (N 1 14 10 0 (U (V o1fp)))
lemma m1ay : M 28 22 14 101 35 0 90 1 0 0 0 := I 35 52 49 m19n m1ax
lemma m1az : M 3 3 1 0 0 2 1 1 0 0 14 := R (by decide)
lemma m1b0 : M 1 3 2 0 2 0 0 1 0 0 15 := P (by decide)
lemma m1b1 : M 3 3 2 0 2 2 1 1 0 0 15 := I 2 0 0 m1b0 (N 1 1 0 15 (V (U ot)))
lemma m1b2 : M 3 3 3 0 2 4 1 1 0 0 14 := K 1 0 0 m1az m1b1
lemma m1b3 : M 3 5 3 1 2 3 3 1 0 0 14 := J 3 0 1 m1b2 (N 1 0 3 14 (U o4z))
lemma m1b4 : M 1 2 3 0 0 0 0 1 0 0 17 := P (by decide)
lemma m1b5 : M 3 2 3 0 0 0 4 1 0 0 17 := I 0 0 0 m1b4 (N 1 1 0 17 o6n)
lemma m1b6 : M 3 5 3 0 9 0 4 1 0 0 17 := J 0 0 0 m1b5 (N 1 0 2 17 (U (V o14c)))
lemma m1b7 : M 3 5 6 1 11 3 3 1 0 0 14 := K 3 1 0 m1b3 m1b6
lemma m1b8 : M 6 5 6 2 10 6 8 1 0 0 14 := I 10 1 1 m1b7 (N 1 3 0 14 ot9)
lemma m1b9 : M 6 10 6 4 23 4 15 1 0 0 14 := J 4 2 2 m1b8 (N 1 0 5 14 (U (V otr)))
lemma m1ba : M 3 3 1 0 0 2 1 1 0 0 20 := R (by decide)
lemma m1bb : M 1 3 2 0 2 0 0 1 0 0 21 := P (by decide)
lemma m1bc : M 3 3 2 0 2 2 1 1 0 0 21 := I 2 0 0 m1bb (N 1 1 0 21 (V (U ot)))
lemma m1bd : M 3 3 3 0 2 4 1 1 0 0 20 := K 1 0 0 m1ba m1bc
lemma m1be : M 3 5 3 1 2 3 3 1 0 0 20 := J 3 0 1 m1bd (N 1 0 3 20 (U o4z))
lemma m1bf : M 1 2 3 0 0 0 0 1 0 0 23 := P (by decide)
lemma m1bg : M 3 2 3 0 0 0 4 1 0 0 23 := I 0 0 0 m1bf (N 1 1 0 23 o6n)
lemma m1bh : M 3 5 3 0 9 0 4 1 0 0 23 := J 0 0 0 m1bg (N 1 0 2 23 (U (V o14c)))
lemma m1bi : M 3 5 6 1 11 3 3 1 0 0 20 := K 3 1 0 m1be m1bh
lemma m1bj : M 6 5 6 2 10 6 8 1 0 0 20 := I 10 1 1 m1bi (N 1 3 0 20 ot9)
lemma m1bk : M 6 10 6 4 23 4 15 1 0 0 20 := J 4 2 2 m1bj (N 1 0 5 20 (U (V otr)))
lemma m1bl : M 6 10 12 8 46 8 11 1 0 0 14 := K 11 4 4 m1b9 m1bk
lemma m1bm : M 12 10 12 15 39 24 19 1 0 0 14 := I 39 8 7 m1bl (N 1 6 0 14 o1fu)
lemma m1bn : M 12 22 12 39 78 0 41 1 0 0 14 := J 0 15 24 m1bm (N 1 0 10 14 (U (V o1g4)))
lemma m1bo : M 28 22 12 90 27 0 101 1 0 0 14 := I 27 39 51 m1bn (N 1 12 0 14 (V (U o1h0)))
lemma m1bp : M 28 22 26 191 62 0 0 1 0 0 0 := K 0 101 90 m1ay m1bo
lemma m1bq : M 2 1 3 0 0 3 0 0 0 0 0 := Q (by decide)
lemma m1br : M 2 2 1 0 0 1 1 0 0 1 0 := R (by decide)
lemma m1bs : M 1 2 2 0 1 1 0 0 1 1 1 := P (by decide)
lemma m1bt : M 2 2 2 1 0 1 0 0 0 1 1 := I 0 1 0 m163 m1bs
lemma m1bu : M 2 2 3 1 0 2 0 0 0 1 0 := K 0 0 1 m1br m1bt
lemma m1bv : M 2 3 3 1 0 2 0 0 0 0 0 := J 2 0 1 m1bq m1bu
lemma m1bw : M 4 3 3 1 0 4 2 0 0 0 0 := I 0 1 0 m1bv m16c
lemma m1bx : M 4 5 3 1 2 4 4 0 0 0 0 := J 4 1 0 m1bw (N 0 0 3 0 (U (V ol)))
lemma m1by : M 4 5 6 2 9 6 3 0 0 0 0 := K 3 1 1 m1bx (N 0 0 0 3 (V (U o5q)))
lemma m1bz : M 2 5 2 0 3 0 5 0 4 0 0 := J 0 0 0 m4f (N 0 4 2 0 (V o1h))
lemma m1c0 : M 3 1 2 0 0 3 0 0 6 0 0 := Q (by decide)
lemma m1c1 : M 3 1 2 0 0 3 0 0 6 1 0 := Q (by decide)
lemma m1c2 : M 3 2 2 0 0 3 0 0 6 0 0 := J 3 0 0 m1c0 m1c1
lemma m1c3 : M 3 5 2 1 2 2 0 0 6 0 0 := J 2 0 1 m1c2 (N 0 6 2 0 (V (U ojo)))
lemma m1c4 : M 5 5 2 1 2 2 5 0 4 0 0 := I 2 0 1 m1bz m1c3
lemma m1c5 : M 5 5 6 3 8 8 3 0 4 0 0 := K 3 1 2 m1c4 (N 0 4 0 2 (V (U o1h1)))
lemma m1c6 : M 9 5 6 5 6 14 6 0 0 0 0 := I 6 2 3 m1by m1c5
lemma m1c7 : M 9 11 6 8 13 11 24 0 0 0 0 := J 11 5 3 m1c6 (N 0 0 5 0 (U (V o1h4)))
lemma m1c8 : M 9 11 13 17 41 16 15 0 0 0 0 := K 15 8 9 m1c7 (N 0 0 0 6 (V (U o1h8)))
lemma m1c9 : M 9 22 13 33 88 0 29 0 0 0 0 := J 0 17 16 m1c8 (N 0 0 11 0 o1hj)
lemma m1ca : M 9 22 26 62 191 0 0 0 0 0 0 := K 0 33 29 m1c9 (N 0 0 0 13 (V o1i1))
lemma leaf96 : Aug 22 26 37 255 0 0 0 := (V (U (combine (by decide) m1bp m1ca)))
lemma o1i2 : Aug 2 4 6 0 6 6 2 := Y 6 0 0 o9n o9n
lemma o1i3 : Aug 2 6 8 1 12 3 5 := Z 5 0 1 (V o1i2) (V osy)
lemma o1i4 : Aug 2 4 6 0 10 4 2 := Z 2 0 0 (V ol) (V ol)
lemma o1i5 : Aug 2 5 8 1 14 3 3 := Z 3 0 1 (V o5t) (V o25)
lemma o1i6 : Aug 2 6 8 1 20 3 3 := Z 3 0 1 (V o1i4) (V o8u)
lemma o1i7 : Aug 2 8 11 2 34 6 2 := Z 2 1 1 (V o1i5) (V o1i6)
lemma o1i8 : Aug 2 3 4 0 12 0 0 := Z 0 0 0 (V (U ocs)) (V (U ocs))
lemma o1i9 : Aug 2 5 6 1 6 5 2 := Z 2 0 1 (V ou) (V oc9)
lemma o1ia : Aug 2 6 9 1 15 3 5 := Z 5 0 1 (V ogn) (V o1i9)
lemma o1ib : Aug 2 5 9 1 17 3 3 := Z 3 0 1 (V o23) of2
lemma o1ic : Aug 2 6 9 1 24 3 3 := Z 3 0 1 (V oux) (V ot8)
lemma o1id : Aug 2 9 11 2 41 6 2 := Z 2 1 1 (V o1ib) (V o1ic)
lemma o1ie : Aug 2 11 17 4 75 4 4 := Z 4 2 2 (V o1i7) (V o1id)
lemma o1if : Aug 6 6 7 2 7 13 14 := Z 14 0 2 (V (U o10n)) (V (U o18j))
lemma o1ig : Aug 6 6 7 4 7 12 10 := Z 10 3 1 (V (U o10i)) (V (U o1gl))
lemma o1ih : Aug 4 4 6 0 9 9 4 := Z 4 0 0 (U (V (U o8k))) (V (U o8k))
lemma o1ii : Aug 4 6 6 0 15 5 9 := Z 9 0 0 (V (U ogn)) (V o1ih)
lemma o1ij : Aug 6 6 8 3 9 14 12 := Z 12 0 3 (V (U o1ii)) (V (U o123))
lemma o1ik : Aug 6 8 11 6 22 24 6 := Z 6 3 3 (V (U o1ga)) (V (U o1ij))
lemma o1il : Aug 5 6 8 3 15 11 6 := Z 6 1 2 (V (U odo)) (V (U o102))
lemma o1im : Aug 6 6 8 4 10 14 9 := Z 9 2 2 (V (U o114)) (V (U o114))
lemma o1in : Aug 6 8 11 7 21 15 11 := Z 11 3 4 (V (U o1il)) (V o1im)
lemma o1io : Aug 8 11 12 13 39 17 15 := Z 15 6 7 (V (U o1ik)) (V (U o1in))
lemma o1ip : Aug 5 6 7 2 9 7 13 := Z 13 1 1 (V (U o1cb)) (V (U orl))
lemma o1iq : Aug 6 7 11 5 22 22 6 := Z 6 2 3 (V (U o1ip)) (V (U o19x))
lemma o1ir : Aug 7 11 12 10 44 12 17 := Z 17 5 5 (V (U o1iq)) (V (U o1iq))
lemma o1is : Aug 5 6 8 4 10 7 10 := Z 10 2 2 (V (U o17h)) (V (U o1gd))
lemma o1it : Aug 6 8 11 8 21 19 6 := Z 6 4 4 (V (U o1is)) (V (U o1im))
lemma o1iu : Aug 8 11 12 16 38 12 13 := Z 13 8 8 (V (U o1it)) (V (U o1it))
lemma o1iv : Aug 11 12 15 26 24 30 28 := Z 28 10 16 (V (U o1ir)) (V (U o1iu))
lemma o1iw : Aug 4 4 5 0 3 7 8 := Z 8 0 0 (V (U o3e)) (V (U o1o))
lemma o1ix : Aug 3 3 6 0 6 12 0 := X 6 0 0 o9t o13k
lemma o1iy : Aug 3 6 7 3 15 3 3 := Z 3 0 3 (V (U o1ix)) (V o15h)
lemma o1iz : Aug 4 4 6 2 6 9 2 := Z 2 0 2 (V (U odi)) (U (V (U o33)))
lemma o1j0 : Aug 4 6 7 4 14 4 4 := Z 4 2 2 (V (U o122)) (V (U o1iz))
lemma o1j1 : Aug 6 7 7 7 7 7 11 := Z 11 3 4 (V (U o1iy)) (V (U o1j0))
lemma o1j2 : Aug 3 3 4 0 0 8 3 := X 0 0 0 opt opu
lemma o1j3 : Aug 3 4 6 1 8 8 1 := Z 1 0 1 (V (U odq)) (V (U oj5))
lemma o1j4 : Aug 4 6 7 2 15 5 7 := Z 7 1 1 (V (U o1j3)) (V o113)
lemma o1j5 : Aug 6 7 7 4 8 12 13 := Z 13 2 2 (V (U o14v)) (V (U o1j4))
lemma o1j6 : Aug 4 5 7 1 9 11 5 := Z 5 0 1 (V (U obw)) (V (U o2l))
lemma o1j7 : Aug 4 5 7 2 8 2 10 := Z 10 1 1 (V (U o7u)) (V o67)
lemma o1j8 : Aug 5 7 8 3 13 15 7 := Z 7 1 2 (V (U o1j6)) (V (U o1j7))
lemma o1j9 : Aug 6 7 8 4 12 12 13 := Z 13 2 2 (V (U o14g)) (V (U o14g))
lemma o1ja : Aug 7 8 11 7 27 20 9 := Z 9 3 4 (V (U o1j8)) (V (U o1j9))
lemma o1jb : Aug 5 7 8 4 10 10 11 := Z 11 2 2 (V (U o5m)) (V (U o5m))
lemma o1jc : Aug 6 7 8 4 10 16 11 := Z 11 2 2 (V (U o14n)) (V (U o14n))
lemma o1jd : Aug 7 8 11 8 26 22 6 := Z 6 4 4 (V (U o1jb)) (V (U o1jc))
lemma o1je : Aug 8 11 14 15 42 15 19 := Z 19 7 8 (V (U o1ja)) (V (U o1jd))
lemma o1jf : Aug 3 4 7 2 9 3 3 := Z 3 0 2 (V ons) o73
lemma o1jg : Aug 4 4 7 2 9 9 2 := Z 2 0 2 (V (U o8k)) (U (V (U o6z)))
lemma o1jh : Aug 4 7 7 4 12 5 7 := Z 7 2 2 (V (U o1jf)) (V o1jg)
lemma o1ji : Aug 7 7 11 4 14 31 12 := Z 12 4 0 (U (V (U o1jh))) (V o1ew)
lemma o1jj : Aug 7 11 14 8 62 24 10 := Z 10 4 4 (V (U o1ji)) (V (U o1ji))
lemma o1jk : Aug 4 5 7 4 9 4 4 := Z 4 2 2 (V (U ozg)) (V o6h)
lemma o1jl : Aug 5 7 8 5 7 13 8 := Z 8 1 4 (V (U onf)) (V (U o1jk))
lemma o1jm : Aug 4 4 6 1 5 13 2 := Z 2 1 0 (V (U ohr)) (V obr)
lemma o1jn : Aug 4 6 7 2 20 5 4 := Z 4 1 1 (V (U o16w)) (V (U o1jm))
lemma o1jo : Aug 6 7 8 5 7 9 17 := Z 17 2 3 (V (U o1jn)) (V (U o1fb))
lemma o1jp : Aug 7 8 11 10 22 25 2 := Z 2 5 5 (V (U o1jl)) (V (U o1jo))
lemma o1jq : Aug 8 11 14 20 50 4 12 := Z 12 10 10 (V (U o1jp)) (V (U o1jp))
lemma o1jr : Aug 11 14 15 28 28 22 42 := Z 42 8 20 (V (U o1jj)) (V (U o1jq))
lemma o1js : Aug 5 5 6 2 7 9 7 := Z 7 1 1 (V (U o3k)) (V (U o13t))
lemma o1jt : Aug 5 6 9 3 12 14 8 := Z 8 1 2 (V (U oyv)) (V o1js)
lemma o1ju : Aug 6 9 11 6 30 19 9 := Z 9 3 3 (V (U o1jt)) (V (U o1hl))
lemma o1jv : Aug 5 6 9 4 12 11 8 := Z 8 2 2 (V (U oyz)) (V oro)
lemma o1jw : Aug 4 6 6 0 12 6 10 := Z 10 0 0 (V (U o1g5)) (V (U o1g5))
lemma o1jx : Aug 6 6 9 3 13 18 9 := Z 9 0 3 (V (U o1jw)) (V (U ofc))
lemma o1jy : Aug 6 9 11 7 29 17 9 := Z 9 4 3 (V (U o1jv)) (V (U o1jx))
lemma o1jz : Aug 9 11 12 13 36 18 23 := Z 23 6 7 (V (U o1ju)) (V (U o1jy))
lemma o1k0 : Aug 5 6 9 4 15 13 5 := Z 5 2 2 (V (U o102)) (V (U o1js))
lemma o1k1 : Aug 6 9 11 7 31 12 12 := Z 12 4 3 (V (U o1k0)) (V (U o1h4))
lemma o1k2 : Aug 5 6 9 4 6 13 10 := Z 10 2 2 (V (U o17h)) (V oh6)
lemma o1k3 : Aug 5 6 6 1 15 4 11 := Z 11 0 1 (V (U o1ax)) (V (U oz8))
lemma o1k4 : Aug 6 6 9 3 7 18 13 := Z 13 2 1 (V (U o10o)) (V (U o1k3))
lemma o1k5 : Aug 6 9 11 7 31 23 3 := Z 3 4 3 (V (U o1k2)) (V (U o1k4))
lemma o1k6 : Aug 9 11 12 14 35 15 24 := Z 24 7 7 (V (U o1k1)) (V (U o1k5))
lemma o1k7 : Aug 11 12 18 27 33 47 22 := Z 22 13 14 (V (U o1jz)) (V (U o1k6))
lemma o1k8 : Aug 5 6 9 4 15 10 7 := Z 7 2 2 (V (U o10r)) (V o1js)
lemma o1k9 : Aug 4 4 4 0 4 6 6 := Z 6 0 0 (V (U o2j)) (V (U o2j))
lemma o1ka : Aug 4 4 6 0 6 9 6 := Z 6 0 0 (V (U o2j)) o1k9
lemma o1kb : Aug 4 6 6 0 12 7 9 := Z 9 0 0 (V (U ogn)) (V o1ka)
lemma o1kc : Aug 6 6 9 3 15 16 9 := Z 9 0 3 (V (U o1kb)) (U (V (U ofc)))
lemma o1kd : Aug 6 9 11 7 25 16 12 := Z 12 4 3 (V (U o1k8)) (V o1kc)
lemma o1ke : Aug 4 4 6 0 9 12 2 := Z 2 0 0 (V (U o4q)) (V (U olz))
lemma o1kf : Aug 4 6 6 0 18 3 9 := Z 9 0 0 (V (U ogn)) (V (U o1ke))
lemma o1kg : Aug 6 6 9 3 7 15 15 := Z 15 0 3 (V (U o1kf)) (V (U ohj))
lemma o1kh : Aug 6 9 11 7 25 27 3 := Z 3 4 3 (V (U o1hp)) (V (U o1kg))
lemma o1ki : Aug 9 11 12 14 43 15 18 := Z 18 7 7 (V (U o1kd)) (V (U o1kh))
lemma o1kj : Aug 6 6 9 6 8 9 12 := Z 12 3 3 (U (V (U o1gp))) (V (U ohj))
lemma o1kk : Aug 6 9 11 9 22 20 6 := Z 6 3 6 (V (U o1jt)) (V o1kj)
lemma o1kl : Aug 2 5 6 2 8 2 2 := Y 2 1 1 oac of5
lemma o1km : Aug 3 5 6 2 8 6 2 := X 8 0 2 o1di o1kl
lemma o1kn : Aug 5 6 6 4 12 4 6 := Z 6 2 2 (V (U o1km)) (V (U o1km))
lemma o1ko : Aug 6 6 9 6 10 10 10 := Z 10 2 4 (V (U o18j)) (U (V (U o1kn)))
lemma o1kp : Aug 6 9 11 10 21 18 6 := Z 6 4 6 (V (U o1jv)) (V o1ko)
lemma o1kq : Aug 9 11 12 19 38 12 12 := Z 12 9 10 (V (U o1kk)) (V (U o1kp))
lemma o1kr : Aug 11 12 18 33 27 30 24 := Z 24 14 19 (V (U o1ki)) (V (U o1kq))
lemma o1ks : Aug 12 18 22 60 77 46 0 := Z 0 27 33 (V (U o1k7)) (V (U o1kr))
lemma o1kt : Aug 5 7 9 4 11 16 8 := Z 8 2 2 (V (U on1)) (V oxk)
lemma o1ku : Aug 7 9 10 7 25 23 8 := Z 8 3 4 (V (U okj)) (V (U o1kt))
lemma o1kv : Aug 7 9 10 8 24 20 9 := Z 9 4 4 (V (U o1he)) (V (U o1he))
lemma o1kw : Aug 9 10 14 15 43 17 17 := Z 17 7 8 (V (U o1ku)) (V (U o1kv))
lemma o1kx : Aug 5 7 9 4 18 11 8 := Z 8 2 2 (V (U on1)) (V (U olv))
lemma o1ky : Aug 7 9 10 8 22 16 14 := Z 14 4 4 (V (U o1kx)) (V (U o1kx))
lemma o1kz : Aug 9 10 14 16 42 19 14 := Z 14 8 8 (V (U o1ky)) (V (U oyj))
lemma o1l0 : Aug 10 14 18 31 36 31 27 := Z 27 15 16 (V (U o1kw)) (V (U o1kz))
lemma o1l1 : Aug 6 6 8 3 10 13 12 := Z 12 0 3 (V (U o1ii)) (U (V (U o123)))
lemma o1l2 : Aug 6 6 8 4 9 11 12 := Z 12 2 2 (V (U o18j)) (V (U osz))
lemma o1l3 : Aug 6 8 12 7 24 24 6 := Z 6 3 4 (V (U o1l1)) (V (U o1l2))
lemma o1l4 : Aug 6 8 8 4 16 10 16 := Z 16 2 2 (V (U oe0)) (V (U oe0))
lemma o1l5 : Aug 4 6 8 4 14 4 6 := Z 6 2 2 (V ooo) (V ooo)
lemma o1l6 : Aug 4 6 8 4 14 8 3 := Z 3 2 2 (V (U obs)) (V (U obs))
lemma o1l7 : Aug 6 8 8 8 12 9 10 := Z 10 4 4 (V (U o1l5)) (V (U o1l6))
lemma o1l8 : Aug 8 8 12 12 19 26 8 := Z 8 4 8 (V (U o1l4)) (V (U o1l7))
lemma o1l9 : Aug 8 12 14 19 50 14 12 := Z 12 7 12 (V (U o1l3)) (V (U o1l8))
lemma o1la : Aug 5 6 7 2 14 4 12 := Z 12 0 2 (V (U o1fq)) (V (U o1gd))
lemma o1lb : Aug 6 7 10 4 15 18 12 := Z 12 2 2 (V (U o1la)) (V (U o132))
lemma o1lc : Aug 7 10 12 8 36 24 11 := Z 11 4 4 (V (U o1lb)) (V (U o1lb))
lemma o1ld : Aug 5 6 7 2 15 2 13 := Z 13 1 1 (V (U o1cb)) (V (U ovy))
lemma o1le : Aug 6 7 10 4 11 20 13 := Z 13 2 2 (V (U o1ld)) (V (U o1hx))
lemma o1lf : Aug 4 5 6 0 12 12 2 := Z 2 0 0 (V (U oib)) (V (U oar))
lemma o1lg : Aug 5 6 7 2 18 3 10 := Z 10 2 0 (V (U o61)) (V (U o1lf))
lemma o1lh : Aug 5 6 7 3 17 7 5 := Z 5 1 2 (V (U o1ht)) (V (U oaj))
lemma o1li : Aug 6 7 10 5 10 15 15 := Z 15 2 3 (V (U o1lg)) (V (U o1lh))
lemma o1lj : Aug 7 10 12 9 35 28 6 := Z 6 4 5 (V (U o1le)) (V (U o1li))
lemma o1lk : Aug 10 12 14 17 52 17 27 := Z 27 8 9 (V (U o1lc)) (V (U o1lj))
lemma o1ll : Aug 12 14 18 36 31 39 33 := Z 33 19 17 (V (U o1l9)) (V (U o1lk))
lemma o1lm : Aug 14 18 22 67 70 60 0 := Z 0 31 36 (V (U o1l0)) (V (U o1ll))
lemma o1ln : Aug 18 22 26 127 106 0 10 := Z 10 60 67 (V (U o1ks)) (V (U o1lm))
lemma m1cb : M 2 1 2 0 0 1 1 1 0 0 2 := Q (by decide)
lemma m1cc : M 2 2 1 0 1 0 1 1 0 1 2 := R (by decide)
lemma m1cd : M 2 2 1 0 0 1 1 1 0 1 3 := R (by decide)
lemma m1ce : M 2 2 2 0 1 1 1 1 0 1 2 := K 1 0 0 m1cc m1cd
lemma m1cf : M 2 3 2 0 1 1 2 1 0 0 2 := J 1 0 0 m1cb m1ce
lemma m1cg : M 2 3 4 0 1 1 2 1 0 0 0 := K 2 0 0 m4x m1cf
lemma m1ch : M 1 2 4 0 4 0 0 1 0 3 0 := P (by decide)
lemma m1ci : M 2 2 4 1 3 0 0 1 0 3 0 := I 3 0 1 m1ch (N 1 1 3 0 om)
lemma m1cj : M 2 5 4 1 4 0 2 1 0 0 0 := J 0 0 1 m1cg m1ci
lemma m1ck : M 2 1 4 0 1 3 0 1 0 0 4 := Q (by decide)
lemma m1cl : M 2 2 1 0 1 0 1 1 0 1 4 := R (by decide)
lemma m1cm : M 2 2 1 0 0 1 1 1 0 1 5 := R (by decide)
lemma m1cn : M 2 2 2 0 1 1 1 1 0 1 4 := K 1 0 0 m1cl m1cm
lemma m1co : M 1 2 2 0 0 0 1 1 0 1 6 := P (by decide)
lemma m1cp : M 2 2 2 0 0 2 1 1 0 1 6 := I 0 0 0 m1co (N 1 1 1 6 (V o1))
lemma m1cq : M 2 2 4 0 1 3 1 1 0 1 4 := K 1 0 0 m1cn m1cp
lemma m1cr : M 2 4 4 0 2 3 3 1 0 1 4 := J 3 0 0 m1cq (N 1 0 3 4 o4p)
lemma m1cs : M 2 5 4 0 3 3 3 1 0 0 4 := J 3 0 0 m1ck m1cr
lemma m1ct : M 2 5 8 1 7 3 2 1 0 0 0 := K 2 1 0 m1cj m1cs
lemma m1cu : M 2 1 2 0 0 0 1 1 0 5 0 := Q (by decide)
lemma m1cv : M 2 3 2 0 0 0 3 1 0 5 0 := J 0 0 0 m1cu m12q
lemma m1cw : M 2 3 4 1 0 1 2 1 0 5 0 := K 2 0 1 m1cv (N 1 0 5 2 (V ob0))
lemma m1cx : M 2 1 4 0 0 2 1 1 0 9 0 := Q (by decide)
lemma m1cy : M 2 1 4 0 2 2 0 1 0 10 0 := Q (by decide)
lemma m1cz : M 2 2 4 0 2 2 1 1 0 9 0 := J 2 0 0 m1cx m1cy
lemma m1d0 : M 2 3 4 0 2 2 2 1 0 8 0 := J 2 0 0 mid m1cz
lemma m1d1 : M 2 6 4 1 2 1 4 1 0 5 0 := J 1 1 0 m1cw m1d0
lemma m1d2 : M 2 6 8 1 10 3 4 1 0 5 0 := K 4 1 0 m1d1 (N 1 0 5 4 (V og6))
lemma m1d3 : M 2 11 8 2 17 2 6 1 0 0 0 := J 2 1 1 m1ct m1d2
lemma m1d4 : M 2 4 2 1 0 1 1 1 0 0 8 := J 1 0 1 m12i (N 1 0 2 8 o8)
lemma m1d5 : M 2 4 2 0 4 0 2 1 0 0 10 := J 0 0 0 mj7 (N 1 0 2 10 (U (V o3o)))
lemma m1d6 : M 2 4 4 1 4 1 1 1 0 0 8 := K 1 1 0 m1d4 m1d5
lemma m1d7 : M 2 5 4 1 7 1 1 1 0 0 8 := J 1 1 0 m1d6 (N 1 0 4 8 (U oj))
lemma m1d8 : M 2 4 1 0 0 1 2 1 0 0 12 := R (by decide)
lemma m1d9 : M 2 4 1 0 2 0 2 1 0 0 13 := R (by decide)
lemma m1da : M 2 4 2 0 2 1 2 1 0 0 12 := K 2 0 0 m1d8 m1d9
lemma m1db : M 2 4 1 0 0 1 2 1 0 0 14 := R (by decide)
lemma m1dc : M 2 4 2 0 2 1 2 1 0 0 14 := K 2 0 0 m1db mg1
lemma m1dd : M 2 4 4 0 4 2 2 1 0 0 12 := K 2 0 0 m1da m1dc
lemma m1de : M 2 5 4 0 7 2 2 1 0 0 12 := J 2 0 0 m1dd (N 1 0 4 12 (U oj))
lemma m1df : M 2 5 8 1 14 3 1 1 0 0 8 := K 1 1 0 m1d7 m1de
lemma m1dg : M 2 11 8 2 26 2 6 1 0 0 8 := J 2 1 1 m1df (N 1 0 5 8 o1i3)
lemma m1dh : M 2 11 16 4 43 4 4 1 0 0 0 := K 4 2 2 m1d3 m1dg
lemma m1di : M 2 2 4 0 0 2 2 1 0 11 0 := K 2 0 0 m64 (N 1 0 11 2 o2)
lemma m1dj : M 2 1 4 0 2 2 0 1 0 13 0 := Q (by decide)
lemma m1dk : M 2 2 2 0 0 0 2 1 0 14 0 := I 0 0 0 m2k (N 1 1 14 0 o1)
lemma m1dl : M 2 2 4 1 0 1 1 1 0 14 0 := K 1 0 1 m1dk (N 1 0 14 2 o8)
lemma m1dm : M 2 3 4 1 2 1 1 1 0 13 0 := J 1 0 1 m1dj m1dl
lemma m1dn : M 2 5 4 1 2 1 3 1 0 11 0 := J 1 0 1 m1di m1dm
lemma m1do : M 2 5 8 1 9 3 3 1 0 11 0 := K 3 1 0 m1dn (N 1 0 11 4 (V o5t))
lemma m1dp : M 2 3 4 1 0 1 2 1 0 16 0 := K 2 0 1 m142 (N 1 0 16 2 (V ob0))
lemma m1dq : M 2 1 4 0 0 2 1 1 0 20 0 := Q (by decide)
lemma m1dr : M 2 1 4 0 2 2 0 1 0 21 0 := Q (by decide)
lemma m1ds : M 2 2 4 0 2 2 1 1 0 20 0 := J 2 0 0 m1dq m1dr
lemma m1dt : M 2 3 4 0 4 2 1 1 0 19 0 := J 2 0 0 moi m1ds
lemma m1du : M 2 6 4 1 4 1 3 1 0 16 0 := J 1 1 0 m1dp m1dt
lemma m1dv : M 2 6 8 1 14 3 3 1 0 16 0 := K 3 1 0 m1du (N 1 0 16 4 (V o1i4))
lemma m1dw : M 2 11 8 2 23 2 6 1 0 11 0 := J 2 1 1 m1do m1dv
lemma m1dx : M 2 11 16 4 57 4 4 1 0 11 0 := K 4 2 2 m1dw (N 1 0 11 8 (V o1i7))
lemma m1dy : M 2 22 16 8 100 0 8 1 0 0 0 := J 0 4 4 m1dh m1dx
lemma m1dz : M 1 2 2 0 0 0 0 1 0 0 16 := P (by decide)
lemma m1e0 : M 2 2 2 0 0 2 0 1 0 0 16 := I 0 0 0 m1dz (N 1 1 0 16 (V o1))
lemma m1e1 : M 2 4 2 1 0 1 1 1 0 0 16 := J 1 0 1 m1e0 (N 1 0 2 16 o8)
lemma m1e2 : M 2 2 2 0 0 0 2 1 0 0 18 := I 0 0 0 m2x (N 1 1 0 18 o1)
lemma m1e3 : M 2 4 2 0 4 0 2 1 0 0 18 := J 0 0 0 m1e2 (N 1 0 2 18 (U (V o3o)))
lemma m1e4 : M 2 4 4 1 4 1 1 1 0 0 16 := K 1 1 0 m1e1 m1e3
lemma m1e5 : M 2 5 4 1 7 1 1 1 0 0 16 := J 1 1 0 m1e4 (N 1 0 4 16 (U oj))
lemma m1e6 : M 2 4 1 0 0 1 2 1 0 0 22 := R (by decide)
lemma m1e7 : M 2 4 1 0 2 0 2 1 0 0 23 := R (by decide)
lemma m1e8 : M 2 4 2 0 2 1 2 1 0 0 22 := K 2 0 0 m1e6 m1e7
lemma m1e9 : M 2 4 4 0 4 2 2 1 0 0 20 := K 2 0 0 m32 m1e8
lemma m1ea : M 2 5 4 0 7 2 2 1 0 0 20 := J 2 0 0 m1e9 (N 1 0 4 20 (U oj))
lemma m1eb : M 2 5 8 1 14 3 1 1 0 0 16 := K 1 1 0 m1e5 m1ea
lemma m1ec : M 2 11 8 2 26 2 6 1 0 0 16 := J 2 1 1 m1eb (N 1 0 5 16 o1i3)
lemma m1ed : M 2 2 4 0 0 0 2 1 0 0 24 := K 2 0 0 mgh mgm
lemma m1ee : M 2 5 4 0 12 0 2 1 0 0 24 := J 0 0 0 m1ed (N 1 0 2 24 o1i8)
lemma m1ef : M 2 1 2 0 0 2 0 1 0 0 28 := Q (by decide)
lemma m1eg : M 2 1 2 0 0 2 0 1 0 1 28 := Q (by decide)
lemma m1eh : M 2 2 2 0 1 2 0 1 0 1 28 := J 2 0 0 m1eg (N 1 0 2 28 (U (V o6)))
lemma m1ei : M 2 3 2 0 1 2 0 1 0 0 28 := J 2 0 0 m1ef m1eh
lemma m1ej : M 1 3 3 0 3 0 0 1 0 0 30 := P (by decide)
lemma m1ek : M 2 3 3 0 3 2 0 1 0 0 30 := I 3 0 0 m1ej (N 1 1 0 30 (V of))
lemma m1el : M 2 3 5 0 4 4 0 1 0 0 28 := K 0 0 0 m1ei m1ek
lemma m1em : M 2 5 5 1 5 3 1 1 0 0 28 := J 3 0 1 m1el (N 1 0 3 28 o13)
lemma m1en : M 2 5 9 1 17 3 1 1 0 0 24 := K 1 0 1 m1ee m1em
lemma m1eo : M 2 11 9 2 32 2 6 1 0 0 24 := J 2 1 1 m1en (N 1 0 5 24 o1ia)
lemma m1ep : M 2 11 17 4 58 4 4 1 0 0 16 := K 4 2 2 m1ec m1eo
lemma m1eq : M 2 22 17 8 133 0 8 1 0 0 16 := J 0 4 4 m1ep (N 1 0 11 16 o1ie)
lemma m1er : M 2 22 33 16 233 0 0 1 0 0 0 := K 0 8 8 m1dy m1eq
lemma m1es : M 2 2 3 0 2 1 0 0 0 0 0 := K 0 0 0 m44 (N 0 0 0 2 (U (V (U o1))))
lemma m1et : M 2 5 3 0 5 1 3 0 0 0 0 := J 1 0 0 m1es (N 0 0 2 0 o4t)
lemma m1eu : M 2 2 2 0 0 1 2 0 2 0 1 := K 2 0 0 m48 (N 0 2 0 2 (V (U o6)))
lemma m1ev : M 2 2 3 0 0 1 2 0 2 0 0 := K 2 0 0 m47 m1eu
lemma m1ew : M 2 2 2 0 0 1 2 0 4 0 1 := K 2 0 0 m4e (N 0 4 0 2 (V (U o6)))
lemma m1ex : M 2 2 3 0 0 1 2 0 4 0 0 := K 2 0 0 m4d m1ew
lemma m1ey : M 4 2 3 0 0 2 4 0 2 0 0 := I 0 0 0 m1ev m1ex
lemma m1ez : M 4 5 3 1 4 1 7 0 2 0 0 := J 1 0 1 m1ey (N 0 2 2 0 (U (V oj5)))
lemma m1f0 : M 6 5 3 1 4 2 10 0 0 0 0 := I 4 0 1 m1et m1ez
lemma m1f1 : M 6 5 7 2 11 7 9 0 0 0 0 := K 9 1 1 m1f0 (N 0 0 0 3 (U (V (U oyv))))
lemma m1f2 : M 6 11 7 4 24 5 23 0 0 0 0 := J 5 2 2 m1f1 (N 0 0 5 0 (U o1if))
lemma m1f3 : M 3 2 2 1 0 0 2 0 6 0 1 := K 2 0 1 m16i (N 0 6 0 2 (U (V (U o35))))
lemma m1f4 : M 3 2 3 1 0 0 2 0 6 0 0 := K 2 0 1 m16h m1f3
lemma m1f5 : M 3 5 3 1 6 0 4 0 6 0 0 := J 0 1 0 m1f4 (N 0 6 2 0 (U (V o5z)))
lemma m1f6 : M 3 2 1 0 0 0 3 0 9 0 0 := R (by decide)
lemma m1f7 : M 3 1 2 0 1 0 0 0 9 1 1 := Q (by decide)
lemma m1f8 : M 3 2 2 0 1 0 3 0 9 0 1 := J 0 0 0 (N 0 9 0 1 (U (V od))) m1f7
lemma m1f9 : M 3 2 3 0 1 0 3 0 9 0 0 := K 3 0 0 m1f6 m1f8
lemma m1fa : M 3 5 3 0 7 0 6 0 9 0 0 := J 0 0 0 m1f9 (N 0 9 2 0 (U (V ohg)))
lemma m1fb : M 6 5 3 1 6 0 10 0 6 0 0 := I 6 1 0 m1f5 m1fa
lemma m1fc : M 6 5 7 3 9 8 8 0 6 0 0 := K 8 1 2 m1fb (N 0 6 0 3 (U (V (U o10r))))
lemma m1fd : M 6 11 7 7 21 4 18 0 6 0 0 := J 4 3 4 m1fc (N 0 6 5 0 (U o1ig))
lemma m1fe : M 12 11 7 11 17 9 41 0 0 0 0 := I 17 4 7 m1f2 m1fd
lemma m1ff : M 12 11 15 24 32 26 28 0 0 0 0 := K 28 11 13 m1fe (N 0 0 0 7 (U (V (U o1io))))
lemma m1fg : M 12 22 15 50 62 0 56 0 0 0 0 := J 0 24 26 m1ff (N 0 0 11 0 (U o1iv))
lemma m1fh : M 3 2 1 0 0 0 3 0 12 0 0 := R (by decide)
lemma m1fi : M 3 1 2 0 1 0 0 0 12 1 1 := Q (by decide)
lemma m1fj : M 3 2 2 0 1 0 3 0 12 0 1 := J 0 0 0 (N 0 12 0 1 (U (V od))) m1fi
lemma m1fk : M 3 2 3 0 1 0 3 0 12 0 0 := K 3 0 0 m1fh m1fj
lemma m1fl : M 3 5 3 0 7 0 6 0 12 0 0 := J 0 0 0 m1fk (N 0 12 2 0 (U (V ohg)))
lemma m1fm : M 3 5 7 0 14 3 6 0 12 0 0 := K 6 0 0 m1fl (N 0 12 0 3 (V odv))
lemma m1fn : M 1 3 3 0 4 1 0 0 15 0 0 := P (by decide)
lemma m1fo : M 1 3 3 0 4 0 1 0 16 0 0 := P (by decide)
lemma m1fp : M 2 3 3 0 4 1 1 0 15 0 0 := I 4 0 0 m1fn m1fo
lemma m1fq : M 2 1 3 0 1 2 0 0 17 0 0 := Q (by decide)
lemma m1fr : M 1 2 2 0 1 1 0 0 17 1 1 := P (by decide)
lemma m1fs : M 1 2 2 0 1 1 0 0 18 1 1 := P (by decide)
lemma m1ft : M 2 2 2 0 1 2 0 0 17 1 1 := I 1 0 0 m1fr m1fs
lemma m1fu : M 2 2 3 0 3 2 0 0 17 1 0 := K 0 0 0 (N 0 17 1 0 (U (V (U o1)))) m1ft
lemma m1fv : M 2 3 3 0 4 2 0 0 17 0 0 := J 2 0 0 m1fq m1fu
lemma m1fw : M 4 3 3 0 4 3 1 0 15 0 0 := I 4 0 0 m1fp m1fv
lemma m1fx : M 4 5 3 0 7 3 3 0 15 0 0 := J 3 0 0 m1fw (N 0 15 3 0 (U (V obq)))
lemma m1fy : M 4 5 7 0 14 11 3 0 15 0 0 := K 3 0 0 m1fx (N 0 15 0 3 (V (U o1iw)))
lemma m1fz : M 7 5 7 0 14 14 9 0 12 0 0 := I 14 0 0 m1fm m1fy
lemma m1g0 : M 7 11 7 7 21 7 20 0 12 0 0 := J 7 0 7 m1fz (N 0 12 5 0 (U o1j1))
lemma m1g1 : M 1 2 3 0 2 1 0 0 19 0 0 := P (by decide)
lemma m1g2 : M 2 2 1 0 1 0 0 0 20 0 0 := R (by decide)
lemma m1g3 : M 1 2 2 0 1 1 0 0 20 0 1 := P (by decide)
lemma m1g4 : M 1 2 2 0 1 1 0 0 21 0 1 := P (by decide)
lemma m1g5 : M 2 2 2 0 1 2 0 0 20 0 1 := I 1 0 0 m1g3 m1g4
lemma m1g6 : M 2 2 3 0 2 2 0 0 20 0 0 := K 0 0 0 m1g2 m1g5
lemma m1g7 : M 3 2 3 0 2 3 0 0 19 0 0 := I 2 0 0 m1g1 m1g6
lemma m1g8 : M 3 5 3 0 3 3 5 0 19 0 0 := J 3 0 0 m1g7 (N 0 19 2 0 o6a)
lemma m1g9 : M 3 5 7 1 11 5 4 0 19 0 0 := K 4 0 1 m1g8 (N 0 19 0 3 (V o46))
lemma m1ga : M 2 2 1 0 1 0 0 0 22 0 0 := R (by decide)
lemma m1gb : M 1 2 2 0 3 0 0 0 22 0 1 := P (by decide)
lemma m1gc : M 1 2 2 0 3 0 0 0 23 0 1 := P (by decide)
lemma m1gd : M 2 2 2 0 3 0 0 0 22 0 1 := I 3 0 0 m1gb m1gc
lemma m1ge : M 2 2 3 0 4 0 0 0 22 0 0 := K 0 0 0 m1ga m1gd
lemma m1gf : M 2 2 1 0 1 0 0 0 24 0 0 := R (by decide)
lemma m1gg : M 1 2 2 0 3 0 0 0 24 0 1 := P (by decide)
lemma m1gh : M 1 2 2 0 3 0 0 0 25 0 1 := P (by decide)
lemma m1gi : M 2 2 2 0 3 0 0 0 24 0 1 := I 3 0 0 m1gg m1gh
lemma m1gj : M 2 2 3 0 4 0 0 0 24 0 0 := K 0 0 0 m1gf m1gi
lemma m1gk : M 4 2 3 0 4 0 0 0 22 0 0 := I 4 0 0 m1ge m1gj
lemma m1gl : M 4 5 3 0 7 0 8 0 22 0 0 := J 0 0 0 m1gk (N 0 22 2 0 (U (V o1j2)))
lemma m1gm : M 4 5 7 1 11 5 7 0 22 0 0 := K 7 0 1 m1gl (N 0 22 0 3 (V o5r))
lemma m1gn : M 7 5 7 2 10 10 11 0 19 0 0 := I 10 1 1 m1g9 m1gm
lemma m1go : M 7 11 7 6 22 6 24 0 19 0 0 := J 6 2 4 m1gn (N 0 19 5 0 (U o1j5))
lemma m1gp : M 14 11 7 13 15 13 44 0 12 0 0 := I 15 7 6 m1g0 m1go
lemma m1gq : M 14 11 15 28 34 28 29 0 12 0 0 := K 29 13 15 m1gp (N 0 12 0 7 (U (V (U o1je))))
lemma m1gr : M 14 22 15 56 56 0 71 0 12 0 0 := J 0 28 28 m1gq (N 0 12 11 0 (U o1jr))
lemma m1gs : M 26 22 15 106 6 0 127 0 0 0 0 := I 6 50 56 m1fg m1gr
lemma m1gt : M 26 22 33 233 16 0 0 0 0 0 0 := K 0 106 127 m1gs (N 0 0 0 15 (U (V (U o1ln))))
lemma leaf98 : Aug 22 28 33 251 0 0 0 := (U (combine (by decide) m1er m1gt))
lemma o1lo : Aug 5 7 12 5 28 14 6 := Z 6 2 3 (V o1hx) (V o133)
lemma o1lp : Aug 1 4 6 0 12 3 0 := matrix_leaf (by decide)
lemma o1lq : Aug 2 4 6 0 12 6 0 := X 12 0 0 o1lp o1lp
lemma o1lr : Aug 4 5 6 1 10 11 2 := Y 11 0 1 (U o1lq) (U o8s)
lemma o1ls : Aug 5 6 7 2 17 5 9 := Z 9 1 1 (V (U of7)) (V (U o1lr))
lemma o1lt : Aug 5 6 12 4 24 14 6 := Z 6 2 2 o13b o13b
lemma o1lu : Aug 2 3 4 2 0 2 1 := Y 2 1 1 (U om) or
lemma o1lv : Aug 2 4 5 3 0 2 1 := Z 1 1 2 (V or) (V o1lu)
lemma o1lw : Aug 4 4 5 0 2 3 12 := Z 12 0 0 (V (U oc1)) (V (U oc2))
lemma o1lx : Aug 4 5 6 3 4 13 0 := Z 0 3 0 (V (U o1lv)) (V o1lw)
lemma o1ly : Aug 5 6 7 3 22 4 4 := Z 4 0 3 (V (U oif)) (V (U o1lx))
lemma o1lz : Aug 5 7 12 5 39 13 2 := Z 2 2 3 (V o1ls) (V o1ly)
lemma o1m0 : Aug 5 12 13 9 63 8 9 := Z 9 4 5 (V o1lt) (V o1lz)
lemma o1m1 : Aug 4 6 10 3 20 11 4 := Z 4 1 2 (V (U odf)) (V o114)
lemma o1m2 : Aug 4 6 6 1 10 6 9 := Z 9 0 1 (V (U o1g5)) (V (U owi))
lemma o1m3 : Aug 6 6 10 4 16 19 7 := Z 7 1 3 (V (U o1m2)) (V (U o115))
lemma o1m4 : Aug 6 10 10 7 27 11 16 := Z 16 3 4 (V (U o1m1)) (V o1m3)
lemma o1m5 : Aug 2 3 5 1 3 2 2 := Z 2 0 1 (V o1h) ojo
lemma o1m6 : Aug 5 5 6 1 10 10 6 := Y 10 0 1 (U okb) (U of7)
lemma o1m7 : Aug 5 6 10 1 23 11 10 := Z 10 0 1 (V (U o1e5)) (V o1m6)
lemma o1m8 : Aug 6 6 10 4 14 16 10 := Z 10 2 2 (V (U o13b)) (V (U o13b))
lemma o1m9 : Aug 4 6 10 3 22 8 5 := Z 5 1 2 (V ow9) (V oyz)
lemma o1ma : Aug 6 10 10 7 27 9 18 := Z 18 3 4 (V (U o1m9)) (V otb)
lemma o1mb : Aug 4 6 10 4 17 10 4 := Z 4 2 2 (V o102) (V oyz)
lemma o1mc : Aug 2 6 6 1 12 2 4 := Z 4 0 1 (V ofp) (V ovi)
lemma o1md : Aug 6 6 6 6 6 7 7 := Z 7 1 5 (V (U o1mc)) (U (V (U o1gv)))
lemma o1me : Aug 6 6 10 8 12 13 5 := Z 5 2 6 (V (U o114)) (U o1md)
lemma o1mf : Aug 6 10 10 12 22 9 9 := Z 9 4 8 (V (U o1mb)) (V o1me)
lemma o1mg : Aug 10 10 12 19 18 27 15 := Z 15 7 12 (V (U o1ma)) (V (U o1mf))
lemma o1mh : Aug 5 5 6 3 7 11 3 := Z 3 1 2 (V (U of2)) (V (U oo1))
lemma o1mi : Aug 5 6 10 6 22 6 4 := Z 4 3 3 (V (U o1mh)) (V (U o1mh))
lemma o1mj : Aug 6 6 10 4 16 24 4 := Z 4 2 2 (V (U ou3)) (V (U ou3))
lemma o1mk : Aug 6 10 11 10 22 8 18 := Z 18 6 4 (V (U o1mi)) (V o1mj)
lemma o1ml : Aug 5 6 10 5 13 10 8 := Z 8 2 3 (V og3) (V of4)
lemma o1mm : Aug 5 6 6 1 15 6 9 := Z 9 0 1 (V (U o13i)) (V (U ogu))
lemma o1mn : Aug 6 6 10 5 12 13 11 := Z 11 1 4 (V (U o1mm)) (U (V (U o1kn)))
lemma o1mo : Aug 6 10 11 10 22 19 8 := Z 8 5 5 (V (U o1ml)) (V o1mn)
lemma o1mp : Aug 10 11 12 20 27 26 12 := Z 12 10 10 (V (U o1mk)) (V (U o1mo))
lemma o1mq : Aug 10 12 21 39 45 27 7 := Z 7 19 20 (V o1mg) (V o1mp)
lemma o1mr : Aug 5 5 8 1 6 18 8 := Z 8 1 0 (V (U ouo)) (V oxe)
lemma o1ms : Aug 5 8 10 2 12 16 17 := Z 17 1 1 (V o1mr) (V o1mr)
lemma o1mt : Aug 4 5 6 0 14 8 4 := Z 4 0 0 (V (U ocg)) (V (U ocg))
lemma o1mu : Aug 4 5 6 1 13 11 0 := Z 0 1 0 (V (U ozq)) (V (U o3g))
lemma o1mv : Aug 5 6 8 1 19 4 13 := Z 13 0 1 (V (U o1mt)) (V (U o1mu))
lemma o1mw : Aug 4 5 6 0 11 8 6 := Z 6 0 0 (V (U obw)) (V (U o5i))
lemma o1mx : Aug 5 6 8 1 19 8 10 := Z 10 0 1 (V (U o1mw)) (V (U o1lr))
lemma o1my : Aug 6 8 10 2 12 23 18 := Z 18 1 1 (V (U o1mv)) (V (U o1mx))
lemma o1mz : Aug 8 10 11 4 39 35 10 := Z 10 2 2 (V (U o1ms)) (V (U o1my))
lemma o1n0 : Aug 1 2 8 0 8 4 0 := matrix_leaf (by decide)
lemma o1n1 : Aug 1 2 8 1 7 0 0 := matrix_leaf (by decide)
lemma o1n2 : Aug 2 2 8 1 4 7 0 := Y 7 0 1 (U o1n0) (U o1n1)
lemma o1n3 : Aug 2 3 8 2 4 6 0 := Y 6 1 1 (U o1n1) o1n2
lemma o1n4 : Aug 2 5 8 3 8 5 0 := Y 5 1 2 o1n2 o1n3
lemma o1n5 : Aug 3 5 8 5 6 0 4 := Z 4 2 3 (V op6) (V ows)
lemma o1n6 : Aug 5 5 8 8 3 5 4 := X 3 3 5 o1n4 o1n5
lemma o1n7 : Aug 5 8 10 11 21 8 0 := Z 0 3 8 (V (U obj)) (V (U o1n6))
lemma o1n8 : Aug 4 5 6 3 9 3 5 := Z 5 1 2 (V (U o2s)) (V (U ozg))
lemma o1n9 : Aug 5 6 8 6 6 10 6 := Z 6 3 3 (V (U o1n8)) (V (U o1n8))
lemma o1na : Aug 6 8 10 12 20 12 0 := Z 0 6 6 (V (U o1n9)) (V (U o1n9))
lemma o1nb : Aug 8 10 11 23 20 0 9 := Z 9 11 12 (V (U o1n7)) (V (U o1na))
lemma o1nc : Aug 10 11 16 27 35 19 16 := Z 16 4 23 (V (U o1mz)) (V (U o1nb))
lemma o1nd : Aug 5 5 8 1 12 12 8 := Z 8 1 0 (U (V (U og2))) (V oxe)
lemma o1ne : Aug 4 5 6 1 6 13 3 := Z 3 0 1 (V (U ocf)) (V o1u)
lemma o1nf : Aug 5 6 8 2 20 11 5 := Z 5 1 1 (V (U oa8)) (V (U o1ne))
lemma o1ng : Aug 5 8 11 3 32 13 10 := Z 10 1 2 (V o1nd) (V o1nf)
lemma o1nh : Aug 4 5 6 0 10 4 10 := Z 10 0 0 (V (U o2a)) (V (U o2a))
lemma o1ni : Aug 5 6 8 1 11 16 9 := Z 9 0 1 (V (U o1nh)) (V (U ogv))
lemma o1nj : Aug 6 6 8 2 10 16 12 := Z 12 1 1 (V (U o19p)) (V (U o19p))
lemma o1nk : Aug 6 8 11 3 32 21 9 := Z 9 1 2 (V (U o1ni)) (V (U o1nj))
lemma o1nl : Aug 8 11 11 6 34 19 29 := Z 29 3 3 (V (U o1ng)) (V (U o1nk))
lemma o1nm : Aug 5 5 8 4 11 13 2 := Z 2 2 2 (V (U of3)) (V (U o1h1))
lemma o1nn : Aug 4 5 6 3 6 9 2 := Z 2 0 3 (V (U ocv)) (V (U ows))
lemma o1no : Aug 5 6 8 6 12 9 3 := Z 3 3 3 (V (U or6)) (V (U o1nn))
lemma o1np : Aug 5 8 11 10 25 5 5 := Z 5 4 6 (V (U o1nm)) (V o1no)
lemma o1nq : Aug 6 6 8 4 8 16 9 := Z 9 2 2 (V (U o17d)) (V (U o17d))
lemma o1nr : Aug 6 8 11 7 28 18 5 := Z 5 3 4 (V (U o19h)) (V (U o1nq))
lemma o1ns : Aug 8 11 11 17 23 10 18 := Z 18 10 7 (V (U o1np)) (V (U o1nr))
lemma o1nt : Aug 11 11 16 23 37 39 17 := Z 17 6 17 (V (U o1nl)) (U (V (U o1ns)))
lemma o1nu : Aug 11 16 21 50 56 33 12 := Z 12 27 23 (V (U o1nc)) (V o1nt)
lemma o1nv : Aug 6 8 10 6 22 12 12 := Z 12 3 3 (V (U o1il)) (V (U o1il))
lemma o1nw : Aug 5 6 8 3 11 9 10 := Z 10 1 2 (V (U ow9)) (V (U owe))
lemma o1nx : Aug 5 6 8 3 11 13 7 := Z 7 1 2 (V (U ogv)) (V (U o12o))
lemma o1ny : Aug 6 8 10 6 22 17 8 := Z 8 3 3 (V (U o1nw)) (V (U o1nx))
lemma o1nz : Aug 8 10 12 12 29 20 16 := Z 16 6 6 (V (U o1nv)) (V (U o1ny))
lemma o1o0 : Aug 5 6 8 3 15 7 9 := Z 9 1 2 (V (U oz8)) (V (U oyz))
lemma o1o1 : Aug 6 8 10 6 18 15 12 := Z 12 3 3 (V (U o1o0)) (V (U o1il))
lemma o1o2 : Aug 6 6 8 4 9 15 9 := Z 9 2 2 (V (U o17d)) (V (U o114))
lemma o1o3 : Aug 6 8 10 7 17 13 12 := Z 12 3 4 (V (U o18q)) (V o1o2)
lemma o1o4 : Aug 8 10 12 13 28 24 11 := Z 11 6 7 (V (U o1o1)) (V (U o1o3))
lemma o1o5 : Aug 10 12 16 25 44 27 16 := Z 16 12 13 (V (U o1nz)) (V (U o1o4))
lemma o1o6 : Aug 5 6 8 2 14 8 11 := Z 11 1 1 (V (U ow9)) (V (U ow9))
lemma o1o7 : Aug 6 8 11 5 18 23 11 := Z 11 2 3 (V (U o1o6)) (V o1l1)
lemma o1o8 : Aug 4 6 6 0 12 4 12 := Z 12 0 0 (V (U oqv)) (V (U oqv))
lemma o1o9 : Aug 6 6 8 3 8 19 9 := Z 9 0 3 (V (U o1o8)) (V (U o12u))
lemma o1oa : Aug 6 8 11 6 17 14 16 := Z 16 3 3 (V (U oda)) (V o1o9)
lemma o1ob : Aug 8 11 12 11 37 27 12 := Z 12 5 6 (V (U o1o7)) (V (U o1oa))
lemma o1oc : Aug 5 6 8 2 9 11 12 := Z 12 1 1 (V (U oh5)) (V (U ous))
lemma o1od : Aug 6 8 11 5 26 24 6 := Z 6 2 3 (V (U o1oc)) (V (U o1g7))
lemma o1oe : Aug 4 5 6 3 5 5 6 := Z 6 1 2 (V (U o8c)) (V o7d)
lemma o1of : Aug 4 5 6 4 4 8 2 := Z 2 2 2 (V (U oe1)) (V (U oe1))
lemma o1og : Aug 5 6 8 7 13 8 1 := Z 1 3 4 (V (U o1oe)) (V (U o1of))
lemma o1oh : Aug 4 6 6 4 7 4 6 := Z 6 2 2 (V (U owj)) (V (U o14m))
lemma o1oi : Aug 6 6 8 8 8 12 3 := Z 3 4 4 (V (U o1oh)) (V (U o1oh))
lemma o1oj : Aug 6 8 11 15 16 4 5 := Z 5 7 8 (V (U o1og)) (V o1oi)
lemma o1ok : Aug 8 11 12 20 28 11 11 := Z 11 5 15 (V (U o1od)) (V (U o1oj))
lemma o1ol : Aug 11 12 16 31 38 23 17 := Z 17 11 20 (V (U o1ob)) (V (U o1ok))
lemma o1om : Aug 12 16 21 56 50 33 13 := Z 13 25 31 (V (U o1o5)) (V (U o1ol))
lemma o1on : Aug 16 21 23 106 66 25 0 := Z 0 50 56 (V (U o1nu)) (V (U o1om))
lemma m1gu : M 2 1 3 0 1 2 0 1 0 2 0 := Q (by decide)
lemma m1gv : M 2 2 1 0 0 1 0 1 0 3 0 := R (by decide)
lemma m1gw : M 1 2 2 0 2 0 0 1 0 3 1 := P (by decide)
lemma m1gx : M 2 2 2 0 2 1 0 1 0 3 1 := I 2 0 0 m1gw (N 1 1 3 1 (V o6))
lemma m1gy : M 2 2 3 0 2 2 0 1 0 3 0 := K 0 0 0 m1gv m1gx
lemma m1gz : M 2 3 3 0 3 2 0 1 0 2 0 := J 2 0 0 m1gu m1gy
lemma m1h0 : M 2 5 3 0 3 2 0 1 0 0 0 := J 2 0 0 m11w m1gz
lemma m1h1 : M 1 3 3 1 2 0 0 1 2 0 0 := P (by decide)
lemma m1h2 : M 2 1 3 0 1 2 0 1 3 0 0 := Q (by decide)
lemma m1h3 : M 1 2 2 1 0 0 0 1 3 1 1 := P (by decide)
lemma m1h4 : M 1 2 2 0 1 0 1 1 4 1 1 := P (by decide)
lemma m1h5 : M 2 2 2 1 0 0 1 1 3 1 1 := I 0 1 0 m1h3 m1h4
lemma m1h6 : M 2 2 3 2 0 0 0 1 3 1 0 := K 0 1 1 (N 1 3 1 0 (V (U o7))) m1h5
lemma m1h7 : M 2 3 3 2 1 0 0 1 3 0 0 := J 0 0 2 m1h2 m1h6
lemma m1h8 : M 3 3 3 3 0 0 0 1 2 0 0 := I 0 1 2 m1h1 m1h7
lemma m1h9 : M 3 5 3 3 0 0 4 1 2 0 0 := J 0 3 0 m1h8 (N 1 2 3 0 (U o28))
lemma m1ha : M 5 5 3 3 0 2 4 1 0 0 0 := I 0 0 3 m1h0 m1h9
lemma m1hb : M 2 1 3 0 0 3 0 1 0 0 3 := Q (by decide)
lemma m1hc : M 2 2 2 1 0 1 0 1 0 1 4 := J 1 0 1 mmx (N 1 0 2 4 (U o7))
lemma m1hd : M 2 2 3 1 0 2 0 1 0 1 3 := K 0 0 1 m1cd m1hc
lemma m1he : M 2 3 3 1 0 2 0 1 0 0 3 := J 2 0 1 m1hb m1hd
lemma m1hf : M 5 3 3 1 0 7 3 1 0 0 3 := I 0 1 0 m1he (N 1 2 0 3 (V o6a))
lemma m1hg : M 5 5 3 1 1 7 6 1 0 0 3 := J 7 1 0 m1hf (N 1 0 3 3 (U (V o3s)))
lemma m1hh : M 5 5 6 4 1 9 3 1 0 0 0 := K 3 3 1 m1ha m1hg
lemma m1hi : M 5 2 2 0 0 3 5 1 0 5 0 := I 0 0 0 mi9 (N 1 2 5 0 (U (V o1h)))
lemma m1hj : M 5 2 6 0 0 13 5 1 0 5 0 := K 5 0 0 m1hi (N 1 0 5 2 (U (V o6r)))
lemma m1hk : M 1 2 2 0 0 1 0 1 0 7 1 := P (by decide)
lemma m1hl : M 2 2 2 0 0 3 0 1 0 7 1 := I 0 0 0 m1hk (N 1 1 7 1 (V o1))
lemma m1hm : M 2 2 3 0 0 4 0 1 0 7 0 := K 0 0 0 mbk m1hl
lemma m1hn : M 1 2 2 0 0 1 0 1 0 9 1 := P (by decide)
lemma m1ho : M 2 2 2 0 0 3 0 1 0 9 1 := I 0 0 0 m1hn (N 1 1 9 1 (V o1))
lemma m1hp : M 2 2 3 0 0 4 0 1 0 9 0 := K 0 0 0 mdf m1ho
lemma m1hq : M 2 4 3 0 0 4 0 1 0 7 0 := J 4 0 0 m1hm m1hp
lemma m1hr : M 5 4 3 0 0 7 8 1 0 7 0 := I 0 0 0 m1hq (N 1 2 7 0 (V o1j2))
lemma m1hs : M 5 4 6 4 0 9 4 1 0 7 0 := K 4 0 4 m1hr (N 1 0 7 3 (U (V (U oj1))))
lemma m1ht : M 5 6 6 4 0 9 9 1 0 5 0 := J 9 0 4 m1hj m1hs
lemma m1hu : M 5 11 6 8 1 5 12 1 0 0 0 := J 5 4 4 m1hh m1ht
lemma m1hv : M 2 2 2 0 0 2 0 1 0 0 6 := I 0 0 0 msb (N 1 1 0 6 (V o1))
lemma m1hw : M 2 5 2 1 1 1 1 1 0 0 6 := J 1 0 1 m1hv (N 1 0 2 6 (V ob))
lemma m1hx : M 5 5 2 2 0 2 8 1 0 0 6 := I 0 1 1 m1hw (N 1 2 0 6 (V (U o5p)))
lemma m1hy : M 2 2 2 0 0 0 2 1 0 0 8 := I 0 0 0 m12h (N 1 1 0 8 o1)
lemma m1hz : M 2 2 1 0 0 0 2 1 0 0 10 := R (by decide)
lemma m1i0 : M 2 2 3 0 0 0 2 1 0 0 10 := K 2 0 0 m1hz mnp
lemma m1i1 : M 2 2 5 0 0 0 2 1 0 0 8 := K 2 0 0 m1hy m1i0
lemma m1i2 : M 5 2 5 0 0 5 6 1 0 0 8 := I 0 0 0 m1i1 (N 1 2 0 8 (U o97))
lemma m1i3 : M 5 5 5 0 8 5 10 1 0 0 8 := J 5 0 0 m1i2 (N 1 0 2 8 (U (V o88)))
lemma m1i4 : M 5 5 7 2 8 7 8 1 0 0 6 := K 8 2 0 m1hx m1i3
lemma m1i5 : M 5 11 7 4 24 5 16 1 0 0 6 := J 5 2 2 m1i4 (N 1 0 5 6 ogw)
lemma m1i6 : M 5 11 13 12 25 10 8 1 0 0 0 := K 8 8 4 m1hu m1i5
lemma m1i7 : M 2 1 3 0 0 1 1 1 0 11 0 := Q (by decide)
lemma m1i8 : M 2 2 1 0 0 0 2 1 0 12 0 := R (by decide)
lemma m1i9 : M 2 1 2 1 0 0 0 1 0 12 1 := Q (by decide)
lemma m1ia : M 2 1 2 0 0 1 1 1 0 13 1 := Q (by decide)
lemma m1ib : M 2 2 2 1 0 0 1 1 0 12 1 := J 0 1 0 m1i9 m1ia
lemma m1ic : M 2 2 3 1 0 0 1 1 0 12 0 := K 1 0 1 m1i8 m1ib
lemma m1id : M 2 3 3 1 0 0 2 1 0 11 0 := J 0 0 1 m1i7 m1ic
lemma m1ie : M 5 3 3 1 0 6 4 1 0 11 0 := I 0 1 0 m1id (N 1 2 11 0 (V o5z))
lemma m1if : M 5 3 6 2 3 9 3 1 0 11 0 := K 3 1 1 m1ie (N 1 0 11 3 (U (V o16)))
lemma m1ig : M 2 1 3 0 1 2 0 1 0 14 0 := Q (by decide)
lemma m1ih : M 2 2 1 0 0 1 0 1 0 15 0 := R (by decide)
lemma m1ii : M 1 2 2 0 2 0 0 1 0 15 1 := P (by decide)
lemma m1ij : M 2 2 2 0 2 1 0 1 0 15 1 := I 2 0 0 m1ii (N 1 1 15 1 (V o6))
lemma m1ik : M 2 2 3 0 2 2 0 1 0 15 0 := K 0 0 0 m1ih m1ij
lemma m1il : M 2 3 3 0 3 2 0 1 0 14 0 := J 2 0 0 m1ig m1ik
lemma m1im : M 5 3 3 0 3 5 3 1 0 14 0 := I 3 0 0 m1il (N 1 2 14 0 ose)
lemma m1in : M 5 3 6 1 6 10 2 1 0 14 0 := K 2 0 1 m1im (N 1 0 14 3 (U (V (U ozf))))
lemma m1io : M 5 6 6 3 9 8 5 1 0 11 0 := J 8 2 1 m1if m1in
lemma m1ip : M 2 3 3 0 3 0 2 1 0 17 0 := I 3 0 0 mka (N 1 1 17 0 of)
lemma m1iq : M 5 3 3 0 3 2 6 1 0 17 0 := I 3 0 0 m1ip (N 1 2 17 0 (U o4h))
lemma m1ir : M 5 3 6 0 3 11 6 1 0 17 0 := K 6 0 0 m1iq (N 1 0 17 3 (U (V (U oo9))))
lemma m1is : M 2 1 3 0 0 1 1 1 0 20 0 := Q (by decide)
lemma m1it : M 2 2 1 0 0 0 2 1 0 21 0 := R (by decide)
lemma m1iu : M 2 1 2 1 0 0 0 1 0 21 1 := Q (by decide)
lemma m1iv : M 2 1 2 0 0 1 1 1 0 22 1 := Q (by decide)
lemma m1iw : M 2 2 2 1 0 0 1 1 0 21 1 := J 0 1 0 m1iu m1iv
lemma m1ix : M 2 2 3 1 0 0 1 1 0 21 0 := K 1 0 1 m1it m1iw
lemma m1iy : M 2 3 3 1 0 0 2 1 0 20 0 := J 0 0 1 m1is m1ix
lemma m1iz : M 5 3 3 1 0 6 4 1 0 20 0 := I 0 1 0 m1iy (N 1 2 20 0 (V o5z))
lemma m1j0 : M 5 3 6 2 3 9 3 1 0 20 0 := K 3 1 1 m1iz (N 1 0 20 3 (U (V o16)))
lemma m1j1 : M 5 6 6 2 6 9 9 1 0 17 0 := J 9 0 2 m1ir m1j0
lemma m1j2 : M 5 12 6 5 15 6 14 1 0 11 0 := J 6 3 2 m1io m1j1
lemma m1j3 : M 5 12 13 10 43 12 9 1 0 11 0 := K 9 5 5 m1j2 (N 1 0 11 6 (V o1lo))
lemma m1j4 : M 5 23 13 22 68 0 17 1 0 0 0 := J 0 12 10 m1i6 m1j3
lemma m1j5 : M 1 3 3 0 3 0 0 1 0 0 13 := P (by decide)
lemma m1j6 : M 2 3 3 0 3 2 0 1 0 0 13 := I 3 0 0 m1j5 (N 1 1 0 13 (V of))
lemma m1j7 : M 2 5 3 1 4 1 1 1 0 0 13 := J 1 0 1 m1j6 (N 1 0 3 13 ob)
lemma m1j8 : M 5 5 3 1 4 4 6 1 0 0 13 := I 4 1 0 m1j7 (N 1 2 0 13 (V osf))
lemma m1j9 : M 1 3 3 0 3 0 0 1 0 0 16 := P (by decide)
lemma m1ja : M 2 3 3 0 3 2 0 1 0 0 16 := I 3 0 0 m1j9 (N 1 1 0 16 (V of))
lemma m1jb : M 2 5 3 1 4 1 1 1 0 0 16 := J 1 0 1 m1ja (N 1 0 3 16 ob)
lemma m1jc : M 5 5 3 1 4 4 6 1 0 0 16 := I 4 1 0 m1jb (N 1 2 0 16 (V osf))
lemma m1jd : M 5 5 6 2 8 8 5 1 0 0 13 := K 5 1 1 m1j8 m1jc
lemma m1je : M 5 11 6 4 14 6 17 1 0 0 13 := J 6 2 2 m1jd (N 1 0 5 13 ou3)
lemma m1jf : M 1 2 2 0 0 0 0 1 0 0 19 := P (by decide)
lemma m1jg : M 2 2 2 0 0 0 2 1 0 0 19 := I 0 0 0 m1jf (N 1 1 0 19 o1)
lemma m1jh : M 2 5 2 0 4 0 4 1 0 0 19 := J 0 0 0 m1jg (N 1 0 2 19 (V (U ode)))
lemma m1ji : M 5 5 2 2 2 0 8 1 0 0 19 := I 2 0 2 m1jh (N 1 2 0 19 (V (U ohy)))
lemma m1jj : M 1 2 2 0 0 0 0 1 0 0 21 := P (by decide)
lemma m1jk : M 2 2 2 0 0 0 2 1 0 0 21 := I 0 0 0 m1jj (N 1 1 0 21 o1)
lemma m1jl : M 2 2 1 0 0 0 2 1 0 0 23 := R (by decide)
lemma m1jm : M 2 2 3 0 0 0 2 1 0 0 23 := K 2 0 0 m1jl mgh
lemma m1jn : M 2 2 5 0 0 0 2 1 0 0 21 := K 2 0 0 m1jk m1jm
lemma m1jo : M 5 2 5 0 0 5 6 1 0 0 21 := I 0 0 0 m1jn (N 1 2 0 21 (U o97))
lemma m1jp : M 5 5 5 0 8 5 10 1 0 0 21 := J 5 0 0 m1jo (N 1 0 2 21 (U (V o88)))
lemma m1jq : M 5 5 7 2 10 5 8 1 0 0 19 := K 8 2 0 m1ji m1jp
lemma m1jr : M 5 11 7 4 27 3 17 1 0 0 19 := J 3 2 2 m1jq (N 1 0 5 19 o1ls)
lemma m1js : M 5 11 13 8 41 9 13 1 0 0 13 := K 13 4 4 m1je m1jr
lemma m1jt : M 5 23 13 17 104 0 22 1 0 0 13 := J 0 8 9 m1js (N 1 0 11 13 o1m0)
lemma m1ju : M 5 23 26 39 172 0 0 1 0 0 0 := K 0 22 17 m1j4 m1jt
lemma m1jv : M 2 2 5 0 3 4 0 0 0 0 0 := K 0 0 0 m44 (N 0 0 0 2 o1h)
lemma m1jw : M 2 5 5 0 7 4 2 0 0 0 0 := J 4 0 0 m1jv (N 0 0 2 0 o3j)
lemma m1jx : M 1 2 2 0 2 0 0 0 2 0 0 := P (by decide)
lemma m1jy : M 1 2 2 0 2 0 0 0 3 0 0 := P (by decide)
lemma m1jz : M 1 2 2 0 2 0 0 0 4 0 0 := P (by decide)
lemma m1k0 : M 2 2 2 0 2 0 0 0 3 0 0 := I 2 0 0 m1jy m1jz
lemma m1k1 : M 3 2 2 0 2 0 0 0 2 0 0 := I 2 0 0 m1jx m1k0
lemma m1k2 : M 3 2 5 0 4 6 0 0 2 0 0 := K 0 0 0 m1k1 (N 0 2 0 2 (U (V oe7)))
lemma m1k3 : M 3 5 5 1 6 5 3 0 2 0 0 := J 5 0 1 m1k2 (N 0 2 2 0 ozf)
lemma m1k4 : M 5 5 5 1 6 9 5 0 0 0 0 := I 6 0 1 m1jw m1k3
lemma m1k5 : M 5 5 10 1 15 19 5 0 0 0 0 := K 5 1 0 m1k4 (N 0 0 0 5 (V (U oxe)))
lemma m1k6 : M 2 1 5 0 2 4 0 0 5 0 0 := Q (by decide)
lemma m1k7 : M 2 2 1 0 0 0 2 0 5 1 1 := R (by decide)
lemma m1k8 : M 2 2 2 1 0 0 1 0 5 1 0 := K 1 1 0 (N 0 5 1 0 (V (U o7))) m1k7
lemma m1k9 : M 2 4 2 1 1 0 3 0 5 1 0 := J 0 1 0 m1k8 (N 0 5 3 0 o9)
lemma m1ka : M 2 4 5 2 1 2 2 0 5 1 0 := K 2 1 1 m1k9 (N 0 5 1 2 (V ob1))
lemma m1kb : M 2 5 5 2 3 2 2 0 5 0 0 := J 2 0 2 m1k6 m1ka
lemma m1kc : M 2 2 1 0 0 0 2 0 8 0 0 := R (by decide)
lemma m1kd : M 2 2 1 0 0 0 2 0 8 0 1 := R (by decide)
lemma m1ke : M 2 2 2 0 0 0 2 0 8 0 0 := K 2 0 0 m1kc m1kd
lemma m1kf : M 2 2 4 2 0 0 0 0 8 0 0 := K 0 0 2 m1ke (N 0 8 0 2 o1ed)
lemma m1kg : M 3 2 4 2 0 2 0 0 7 0 0 := I 0 0 2 mqa m1kf
lemma m1kh : M 3 2 5 2 0 4 0 0 7 0 0 := K 0 2 0 m1kg (N 0 7 0 4 (U (V (U ocl))))
lemma m1ki : M 3 5 5 3 2 3 3 0 7 0 0 := J 3 2 1 m1kh (N 0 7 2 0 ozf)
lemma m1kj : M 5 5 5 5 0 5 5 0 5 0 0 := I 0 2 3 m1kb m1ki
lemma m1kk : M 5 5 10 5 11 9 5 0 5 0 0 := K 5 5 0 m1kj (N 0 5 0 5 (U (V ojf)))
lemma m1kl : M 10 5 10 6 10 28 10 0 0 0 0 := I 10 1 5 m1k5 m1kk
lemma m1km : M 10 11 10 13 21 21 26 0 0 0 0 := J 21 6 7 m1kl (N 0 0 5 0 (U o1m4))
lemma m1kn : M 2 2 1 0 0 0 2 0 10 0 0 := R (by decide)
lemma m1ko : M 2 2 1 0 0 0 2 0 10 0 1 := R (by decide)
lemma m1kp : M 2 2 2 0 0 0 2 0 10 0 0 := K 2 0 0 m1kn m1ko
lemma m1kq : M 2 2 5 1 0 2 1 0 10 0 0 := K 1 0 1 m1kp (N 0 10 0 2 ob0)
lemma m1kr : M 2 5 5 2 3 1 3 0 10 0 0 := J 1 1 1 m1kq (N 0 10 2 0 o1m5)
lemma m1ks : M 3 2 1 0 0 0 3 0 12 0 1 := R (by decide)
lemma m1kt : M 3 2 2 0 0 0 3 0 12 0 0 := K 3 0 0 m1fh m1ks
lemma m1ku : M 3 2 5 3 0 0 0 0 12 0 0 := K 0 0 3 m1kt (N 0 12 0 2 (U o8d))
lemma m1kv : M 3 5 5 3 2 0 6 0 12 0 0 := J 0 3 0 m1ku (N 0 12 2 0 obe)
lemma m1kw : M 5 5 5 5 0 1 9 0 10 0 0 := I 0 2 3 m1kr m1kv
lemma m1kx : M 5 5 10 5 5 7 9 0 10 0 0 := K 9 5 0 m1kw (N 0 10 0 5 orx)
lemma m1ky : M 5 11 10 6 28 6 19 0 10 0 0 := J 6 5 1 m1kx (N 0 10 5 0 o1m7)
lemma m1kz : M 1 2 4 0 2 2 0 0 15 0 0 := P (by decide)
lemma m1l0 : M 2 2 1 0 0 0 2 0 16 0 0 := R (by decide)
lemma m1l1 : M 2 2 1 0 0 0 2 0 16 0 1 := R (by decide)
lemma m1l2 : M 2 2 2 0 0 0 2 0 16 0 0 := K 2 0 0 m1l0 m1l1
lemma m1l3 : M 2 2 4 1 1 0 1 0 16 0 0 := K 1 0 1 m1l2 (N 0 16 0 2 (U o8))
lemma m1l4 : M 3 2 4 1 1 2 1 0 15 0 0 := I 1 0 1 m1kz m1l3
lemma m1l5 : M 3 2 5 1 1 4 1 0 15 0 0 := K 1 1 0 m1l4 (N 0 15 0 4 (U (V (U ocl))))
lemma m1l6 : M 3 5 5 1 6 4 4 0 15 0 0 := J 4 1 0 m1l5 (N 0 15 2 0 osf)
lemma m1l7 : M 1 2 4 0 2 2 0 0 18 0 0 := P (by decide)
lemma m1l8 : M 2 2 1 0 0 0 2 0 19 0 0 := R (by decide)
lemma m1l9 : M 2 2 1 0 0 0 2 0 19 0 1 := R (by decide)
lemma m1la : M 2 2 2 0 0 0 2 0 19 0 0 := K 2 0 0 m1l8 m1l9
lemma m1lb : M 2 2 4 1 1 0 1 0 19 0 0 := K 1 0 1 m1la (N 0 19 0 2 (U o8))
lemma m1lc : M 3 2 4 1 1 2 1 0 18 0 0 := I 1 0 1 m1l7 m1lb
lemma m1ld : M 3 2 5 1 1 4 1 0 18 0 0 := K 1 1 0 m1lc (N 0 18 0 4 (U (V (U ocl))))
lemma m1le : M 3 5 5 1 6 4 4 0 18 0 0 := J 4 1 0 m1ld (N 0 18 2 0 osf)
lemma m1lf : M 6 5 5 2 5 8 8 0 15 0 0 := I 5 1 1 m1l6 m1le
lemma m1lg : M 6 5 10 4 12 16 6 0 15 0 0 := K 6 2 2 m1lf (N 0 15 0 5 (U (V o13u)))
lemma m1lh : M 6 11 10 8 26 12 16 0 15 0 0 := J 12 4 4 m1lg (N 0 15 5 0 o1m8)
lemma m1li : M 11 11 10 14 20 18 35 0 10 0 0 := I 20 6 8 m1ky m1lh
lemma m1lj : M 21 11 10 27 7 39 61 0 0 0 0 := I 7 13 14 m1km m1li
lemma m1lk : M 21 23 10 66 14 0 106 0 0 0 0 := J 0 27 39 m1lj (N 0 0 11 0 (U (V (U o1mq))))
lemma m1ll : M 21 23 26 172 39 0 0 0 0 0 0 := K 0 66 106 m1lk (N 0 0 0 10 (V (U o1on)))
lemma leaf100 : Aug 23 26 26 213 0 0 0 := (U (combine (by decide) m1ju m1ll))
lemma o1oo : Aug 3 3 6 0 5 7 3 := Z 3 0 0 (V o4h) ose
lemma o1op : Aug 3 3 6 3 2 4 1 := Z 1 1 2 (V (U ovm)) ox5
lemma o1oq : Aug 3 6 6 3 7 4 4 := Z 4 0 3 (V o1oo) (V o1op)
lemma o1or : Aug 4 6 6 2 8 6 8 := Z 8 1 1 (V (U owi)) (V (U owi))
lemma o1os : Aug 6 6 7 5 10 12 5 := Z 5 3 2 (V (U o1oq)) (V (U o1or))
lemma o1ot : Aug 3 6 6 0 10 4 9 := Y 4 0 0 ozb (U o10t)
lemma o1ou : Aug 6 6 7 2 9 18 8 := Z 8 0 2 (V (U o1ot)) (V (U o8y))
lemma o1ov : Aug 6 7 12 4 36 16 7 := Z 7 2 2 (V (U o1ou)) (V (U o1ou))
lemma o1ow : Aug 6 6 7 3 6 10 15 := Z 15 0 3 (V (U ov0)) (V (U o1gp))
lemma o1ox : Aug 6 7 12 5 23 29 4 := Z 4 2 3 (V (U o1if)) (V (U o1ow))
lemma o1oy : Aug 7 7 12 6 22 26 9 := Z 9 3 3 (V (U o1f5)) (V (U o1f5))
lemma o1oz : Aug 7 12 13 11 55 13 17 := Z 17 5 6 (V (U o1ox)) (V (U o1oy))
lemma o1p0 : Aug 4 4 4 0 2 7 7 := X 2 0 0 (V o4q) o4q
lemma o1p1 : Aug 4 4 6 0 10 11 2 := Z 2 0 0 (V (U o4q)) (V (U o1p0))
lemma o1p2 : Aug 4 6 6 1 13 3 10 := Z 10 1 0 (V (U o8u)) (V o1p1)
lemma o1p3 : Aug 6 6 7 4 5 14 10 := Z 10 3 1 (V (U o12j)) (V (U o1p2))
lemma o1p4 : Aug 5 6 7 3 14 6 8 := Z 8 1 2 (V (U of7)) (V (U o10r))
lemma o1p5 : Aug 2 6 6 0 12 4 4 := X 12 0 0 o12q (V o12q)
lemma o1p6 : Aug 3 6 6 0 12 4 8 := X 12 0 0 o12q o1p5
lemma o1p7 : Aug 6 6 7 3 9 14 9 := Z 9 0 3 (V (U o1p6)) (V (U o19w))
lemma o1p8 : Aug 6 7 11 6 15 17 11 := Z 11 3 3 (V (U o1p4)) (V o1p7)
lemma o1p9 : Aug 3 5 7 1 13 5 4 := Z 4 1 0 (V o16) (V o2a)
lemma o1pa : Aug 5 7 7 3 15 6 11 := Z 11 1 2 (V (U o1p9)) (V (U oer))
lemma o1pb : Aug 3 4 6 2 6 2 4 := Z 4 1 1 (V o1d) (V o1d)
lemma o1pc : Aug 3 6 7 2 14 7 2 := Z 2 0 2 (V (U o10t)) (V o1pb)
lemma o1pd : Aug 6 7 7 5 13 7 11 := Z 11 2 3 (V (U o1pc)) (V (U o15k))
lemma o1pe : Aug 7 7 11 8 13 22 10 := Z 10 3 5 (V (U o1pa)) (V (U o1pd))
lemma o1pf : Aug 7 11 13 14 39 21 7 := Z 7 6 8 (V (U o1p8)) (V (U o1pe))
lemma o1pg : Aug 6 6 6 0 8 14 14 := Z 14 0 0 (V (U o12i)) (V (U o12i))
lemma o1ph : Aug 6 6 12 3 15 24 11 := Z 11 0 3 o1pg o145
lemma o1pi : Aug 3 6 6 0 8 6 8 := Y 6 0 0 o129 o129
lemma o1pj : Aug 4 6 6 1 7 8 9 := Z 9 0 1 (V (U o1g5)) (V (U o190))
lemma o1pk : Aug 6 6 7 1 14 17 7 := Z 7 0 1 (V (U o1pi)) (V (U o1pj))
lemma o1pl : Aug 3 3 6 0 6 6 3 := X 6 0 0 o9r ogs
lemma o1pm : Aug 3 6 6 0 10 6 7 := Y 6 0 0 o129 o1pl
lemma o1pn : Aug 6 6 7 2 13 14 8 := Z 8 0 2 (V (U o1pm)) (V (U o1h2))
lemma o1po : Aug 6 7 12 3 31 15 12 := Z 12 1 2 (V (U o1pk)) (V (U o1pn))
lemma o1pp : Aug 6 12 13 6 55 23 12 := Z 12 3 3 (V (U o1ph)) (V o1po)
lemma o1pq : Aug 1 6 6 0 18 0 3 := matrix_leaf (by decide)
lemma o1pr : Aug 2 6 6 0 18 2 4 := Y 2 0 0 ohb ohb
lemma o1ps : Aug 3 6 6 0 18 2 7 := X 18 0 0 o1pq o1pr
lemma o1pt : Aug 6 6 7 3 5 11 15 := Z 15 0 3 (V (U o1ps)) (V (U o1gp))
lemma o1pu : Aug 3 4 6 0 12 9 0 := X 12 0 0 o1lp o1lq
lemma o1pv : Aug 4 6 6 1 13 2 11 := Z 11 0 1 (V (U o1pu)) (V (U o8s))
lemma o1pw : Aug 6 6 7 4 4 15 10 := Z 10 3 1 (V (U o12j)) (V (U o1pv))
lemma o1px : Aug 6 7 12 7 26 25 1 := Z 1 3 4 (V (U o1pt)) (V (U o1pw))
lemma o1py : Aug 6 7 7 3 12 8 16 := Z 16 1 2 (V (U o1fe)) (V (U o16x))
lemma o1pz : Aug 4 4 6 4 4 5 2 := Z 2 0 4 (V (U oi)) (U (V o1eg))
lemma o1q0 : Aug 4 6 7 7 11 2 1 := Z 1 3 4 (V (U o166)) (V (U o1pz))
lemma o1q1 : Aug 6 7 7 10 5 4 8 := Z 8 3 7 (V (U o1iy)) (V (U o1q0))
lemma o1q2 : Aug 7 7 12 13 16 20 2 := Z 2 3 10 (V (U o1py)) (U (V (U o1q1)))
lemma o1q3 : Aug 7 12 13 20 41 3 13 := Z 13 7 13 (V (U o1px)) (V o1q2)
lemma o1q4 : Aug 12 13 13 26 26 25 35 := Z 35 6 20 (V (U o1pp)) (V (U o1q3))
lemma o1q5 : Aug 6 6 9 3 11 17 11 := Z 11 1 2 (V (U o19p)) (V (U oi3))
lemma o1q6 : Aug 5 7 9 5 18 7 9 := Z 9 2 3 (V (U oer)) (V o1g)
lemma o1q7 : Aug 2 4 6 1 5 4 2 := Y 4 0 1 ofp o168
lemma o1q8 : Aug 3 4 6 1 5 4 5 := X 5 0 1 oab o1q7
lemma o1q9 : Aug 4 6 7 2 11 11 4 := Z 4 1 1 (V (U o1q8)) (V (U o8q))
lemma o1qa : Aug 5 6 7 3 10 7 10 := Z 10 1 2 (V (U owb)) (V (U owe))
lemma o1qb : Aug 6 7 9 5 18 14 8 := Z 8 2 3 (V (U o1q9)) (V (U o1qa))
lemma o1qc : Aug 7 9 11 10 21 17 13 := Z 13 5 5 (V (U o1q6)) (V (U o1qb))
lemma o1qd : Aug 3 4 6 0 8 6 4 := Z 4 0 0 (V ocb) (V ocb)
lemma o1qe : Aug 4 6 6 0 15 6 8 := Z 8 0 0 (V (U o1qd)) (V (U og7))
lemma o1qf : Aug 6 6 8 3 11 12 12 := Z 12 0 3 (V (U o1qe)) (U (V (U o123)))
lemma o1qg : Aug 6 8 12 7 26 21 7 := Z 7 3 4 (V (U o1qf)) (V (U o1im))
lemma o1qh : Aug 3 4 6 1 8 5 3 := Z 3 0 1 (V ocb) (V (U oqc))
lemma o1qi : Aug 4 6 7 2 12 7 7 := Z 7 1 1 (V (U o1qh)) (V o113)
lemma o1qj : Aug 4 6 7 2 12 8 6 := Z 6 1 1 (V (U og9)) (V o8q)
lemma o1qk : Aug 6 7 8 4 15 13 10 := Z 10 2 2 (V (U o1qi)) (V (U o1qj))
lemma o1ql : Aug 4 6 7 3 12 9 3 := Z 3 1 2 (V (U o16w)) (V (U o16b))
lemma o1qm : Aug 6 7 8 5 14 11 10 := Z 10 2 3 (V (U o14n)) (V (U o1ql))
lemma o1qn : Aug 7 8 12 9 24 20 10 := Z 10 4 5 (V (U o1qk)) (V (U o1qm))
lemma o1qo : Aug 8 12 13 16 41 17 17 := Z 17 7 9 (V (U o1qg)) (V (U o1qn))
lemma o1qp : Aug 6 6 9 3 17 20 5 := Z 5 1 2 (V (U o1pj)) (V (U ot6))
lemma o1qq : Aug 4 6 6 4 10 3 5 := Z 5 1 3 (V (U ovi)) (V o1gu)
lemma o1qr : Aug 6 6 9 9 7 11 5 := Z 5 4 5 (V (U o1qq)) (V (U oi7))
lemma o1qs : Aug 6 9 12 12 27 10 8 := Z 8 3 9 (V (U o1qp)) (V o1qr)
lemma o1qt : Aug 6 7 9 3 12 12 18 := Z 18 1 2 (V (U o1ea)) (V (U oig))
lemma o1qu : Aug 4 6 7 1 13 4 11 := Z 11 0 1 (V (U oqv)) (V o15v)
lemma o1qv : Aug 6 7 9 3 12 21 11 := Z 11 1 2 (V (U o1qu)) (V (U oz9))
lemma o1qw : Aug 7 9 12 6 33 29 9 := Z 9 3 3 (V (U o1qt)) (V (U o1qv))
lemma o1qx : Aug 9 12 13 18 39 17 21 := Z 21 12 6 (V (U o1qs)) (V (U o1qw))
lemma o1qy : Aug 12 13 17 34 34 38 23 := Z 23 16 18 (V (U o1qo)) (V (U o1qx))
lemma o1qz : Aug 4 5 6 2 8 10 2 := Z 2 1 1 (V (U oby)) (V (U oby))
lemma o1r0 : Aug 5 6 8 3 17 8 7 := Z 7 1 2 (V (U ogv)) (V (U o1qz))
lemma o1r1 : Aug 2 6 6 0 9 3 6 := Z 6 0 0 (V oud) (V ogs)
lemma o1r2 : Aug 2 6 6 0 9 4 5 := Y 4 0 0 oha org
lemma o1r3 : Aug 4 6 6 0 9 7 11 := X 9 0 0 o1r1 o1r2
lemma o1r4 : Aug 6 6 8 3 14 17 6 := Z 6 0 3 (V (U o1r3)) (U (V (U owk)))
lemma o1r5 : Aug 6 8 11 6 22 13 14 := Z 14 3 3 (V (U o1r0)) (V o1r4)
lemma o1r6 : Aug 4 5 7 1 16 4 6 := Z 6 1 0 (V (U o5l)) (V (U ojc))
lemma o1r7 : Aug 4 5 7 2 15 9 1 := Z 1 1 1 (V (U oek)) (V o7m)
lemma o1r8 : Aug 5 7 8 3 13 7 14 := Z 14 1 2 (V (U o1r6)) (V (U o1r7))
lemma o1r9 : Aug 4 6 7 1 14 8 7 := Z 7 0 1 (V (U og7)) (V o8q)
lemma o1ra : Aug 6 7 8 3 13 15 12 := Z 12 1 2 (V (U o1r9)) (V (U o14n))
lemma o1rb : Aug 7 8 11 6 22 26 10 := Z 10 3 3 (V (U o1r8)) (V (U o1ra))
lemma o1rc : Aug 8 11 13 12 39 24 16 := Z 16 6 6 (V (U o1r5)) (V (U o1rb))
lemma o1rd : Aug 5 5 6 3 6 6 8 := Z 8 1 2 (V (U o13g)) (V (U op7))
lemma o1re : Aug 5 6 9 3 12 17 6 := Z 6 0 3 (V (U or5)) (V o1rd)
lemma o1rf : Aug 2 6 6 0 12 2 6 := Z 6 0 0 (V ogs) (V ogs)
lemma o1rg : Aug 4 6 6 0 12 5 11 := X 12 0 0 o1rf o12s
lemma o1rh : Aug 6 6 9 3 12 19 9 := Z 9 0 3 (V (U o1rg)) (V (U ofc))
lemma o1ri : Aug 6 9 11 6 36 15 9 := Z 9 3 3 (V (U o1re)) (V (U o1rh))
lemma o1rj : Aug 5 7 9 3 10 13 13 := Z 13 1 2 (V (U o6t)) (V o63)
lemma o1rk : Aug 3 4 6 1 13 4 1 := Z 1 0 1 (V (U o27)) (V o1t)
lemma o1rl : Aug 4 4 6 1 8 13 0 := Z 0 1 0 (V (U ool)) (V (U o18g))
lemma o1rm : Aug 4 6 7 2 12 1 12 := Z 12 1 1 (V (U o1rk)) (V o1rl)
lemma o1rn : Aug 6 7 9 4 9 22 10 := Z 10 2 2 (V (U o1rm)) (V (U oz9))
lemma o1ro : Aug 7 9 11 7 35 23 6 := Z 6 3 4 (V (U o1rj)) (V (U o1rn))
lemma o1rp : Aug 9 11 13 13 38 15 29 := Z 29 6 7 (V (U o1ri)) (V (U o1ro))
lemma o1rq : Aug 11 13 17 25 39 45 26 := Z 26 12 13 (V (U o1rc)) (V (U o1rp))
lemma o1rr : Aug 6 8 12 6 20 27 8 := Z 8 3 3 (V o1gq) (V (U o1qf))
lemma o1rs : Aug 3 4 6 1 1 7 5 := Z 5 0 1 (V (U o1i)) ox6
lemma o1rt : Aug 4 4 4 0 1 7 8 := Z 8 0 0 (V (U o2y)) (V (U o3e))
lemma o1ru : Aug 4 4 6 1 1 11 6 := Z 6 1 0 (V (U oet)) (V o1rt)
lemma o1rv : Aug 4 6 7 2 18 11 0 := Z 0 1 1 (V (U o1rs)) (V (U o1ru))
lemma o1rw : Aug 6 7 8 4 15 6 16 := Z 16 2 2 (V (U o192)) (V (U o1rv))
lemma o1rx : Aug 7 8 12 9 17 26 10 := Z 10 4 5 (V (U o1rw)) (V (U o1qm))
lemma o1ry : Aug 8 12 13 15 53 18 11 := Z 11 6 9 (V (U o1rr)) (V (U o1rx))
lemma o1rz : Aug 5 6 6 1 15 5 10 := Z 10 0 1 (V (U oi5)) (V (U of7))
lemma o1s0 : Aug 6 6 9 3 9 16 13 := Z 13 2 1 (V (U o18j)) (V (U o1rz))
lemma o1s1 : Aug 5 6 6 3 15 3 7 := Z 7 1 2 (V (U ogu)) (V (U o1km))
lemma o1s2 : Aug 6 6 9 6 6 11 12 := Z 12 3 3 (V (U o1gp)) (V (U o1s1))
lemma o1s3 : Aug 6 9 12 9 27 25 3 := Z 3 3 6 (V (U o1s0)) (V (U o1s2))
lemma o1s4 : Aug 1 4 6 0 4 5 0 := matrix_leaf (by decide)
lemma o1s5 : Aug 3 4 6 1 3 10 2 := X 3 0 1 o1s4 o9q
lemma o1s6 : Aug 4 4 6 2 2 7 6 := Z 6 0 2 (V (U ol7)) (U (V (U oat)))
lemma o1s7 : Aug 4 6 7 3 17 8 1 := Z 1 1 2 (V (U o1s5)) (V (U o1s6))
lemma o1s8 : Aug 5 6 7 4 16 4 6 := Z 6 2 2 (V (U o1km)) (V (U o1qz))
lemma o1s9 : Aug 6 7 9 7 12 7 13 := Z 13 3 4 (V (U o1s7)) (V (U o1s8))
lemma o1sa : Aug 3 4 6 2 10 5 0 := Z 0 0 2 (V (U o29)) (V (U opw))
lemma o1sb : Aug 4 6 7 4 10 2 8 := Z 8 2 2 (V (U o1sa)) (V otk)
lemma o1sc : Aug 5 6 7 4 10 9 6 := Z 6 2 2 (V (U o1km)) (V (U o12o))
lemma o1sd : Aug 6 7 9 8 11 14 6 := Z 6 4 4 (V (U o1sb)) (V (U o1sc))
lemma o1se : Aug 7 9 12 15 21 19 4 := Z 4 7 8 (V (U o1s9)) (V (U o1sd))
lemma o1sf : Aug 9 12 13 24 44 7 12 := Z 12 9 15 (V (U o1s3)) (V (U o1se))
lemma o1sg : Aug 12 13 17 39 25 23 29 := Z 29 15 24 (V (U o1ry)) (V (U o1sf))
lemma o1sh : Aug 13 17 23 64 68 55 0 := Z 0 25 39 (V (U o1rq)) (V (U o1sg))
lemma m1lm : M 1 3 3 0 3 0 0 1 0 2 0 := P (by decide)
lemma m1ln : M 3 3 3 0 3 1 3 1 0 2 0 := I 3 0 0 m1lm (N 1 1 2 0 o4t)
lemma m1lo : M 3 5 3 0 3 1 5 1 0 0 0 := J 1 0 0 mhm m1ln
lemma m1lp : M 1 2 3 0 0 0 0 1 0 0 3 := P (by decide)
lemma m1lq : M 3 2 3 0 0 3 2 1 0 0 3 := I 0 0 0 m1lp (N 1 1 0 3 oe)
lemma m1lr : M 3 5 3 0 3 3 5 1 0 0 3 := J 3 0 0 m1lq (N 1 0 2 3 ose)
lemma m1ls : M 3 5 6 0 6 4 5 1 0 0 0 := K 5 0 0 m1lo m1lr
lemma m1lt : M 1 2 3 0 2 1 0 1 3 0 0 := P (by decide)
lemma m1lu : M 2 2 1 0 1 0 0 1 4 0 0 := R (by decide)
lemma m1lv : M 1 2 2 0 1 1 0 1 4 0 1 := P (by decide)
lemma m1lw : M 2 2 2 0 1 2 0 1 4 0 1 := I 1 0 0 m1lv mru
lemma m1lx : M 2 2 3 0 2 2 0 1 4 0 0 := K 0 0 0 m1lu m1lw
lemma m1ly : M 3 2 3 0 2 3 0 1 3 0 0 := I 2 0 0 m1lt m1lx
lemma m1lz : M 3 5 3 0 2 3 6 1 3 0 0 := J 3 0 0 m1ly (N 1 3 2 0 ohg)
lemma m1m0 : M 3 5 6 0 6 6 6 1 3 0 0 := K 6 0 0 m1lz (N 1 3 0 3 (V odu))
lemma m1m1 : M 6 5 6 0 6 10 11 1 0 0 0 := I 6 0 0 m1ls m1m0
lemma m1m2 : M 2 1 4 0 2 2 0 1 0 5 0 := Q (by decide)
lemma m1m3 : M 2 2 4 1 0 1 1 1 0 6 0 := K 1 0 1 m12q (N 1 0 6 2 o8)
lemma m1m4 : M 2 3 4 1 2 1 1 1 0 5 0 := J 1 0 1 m1m2 m1m3
lemma m1m5 : M 2 3 6 1 3 3 1 1 0 5 0 := K 1 1 0 m1m4 (N 1 0 5 4 (V ot))
lemma m1m6 : M 2 1 4 0 2 2 0 1 0 8 0 := Q (by decide)
lemma m1m7 : M 2 1 4 1 0 1 0 1 0 9 0 := Q (by decide)
lemma m1m8 : M 2 2 4 1 2 1 0 1 0 9 0 := J 1 1 0 m1m7 m1cy
lemma m1m9 : M 2 3 4 1 4 1 0 1 0 8 0 := J 1 0 1 m1m6 m1m8
lemma m1ma : M 2 3 6 1 6 3 0 1 0 8 0 := K 0 1 0 m1m9 (N 1 0 8 4 (V (U ot)))
lemma m1mb : M 2 6 6 2 9 2 1 1 0 5 0 := J 2 1 1 m1m5 m1ma
lemma m1mc : M 6 6 6 3 8 7 11 1 0 5 0 := I 8 2 1 m1mb (N 1 2 5 0 o11z)
lemma m1md : M 6 11 6 3 14 7 22 1 0 0 0 := J 7 0 3 m1m1 m1mc
lemma m1me : M 1 5 3 0 9 0 0 1 0 0 6 := P (by decide)
lemma m1mf : M 3 5 3 1 8 0 2 1 0 0 6 := I 8 0 1 m1me (N 1 1 0 6 (V o2p))
lemma m1mg : M 6 5 3 1 8 0 8 1 0 0 6 := I 8 1 0 m1mf (N 1 3 0 6 (V (U oo9)))
lemma m1mh : M 3 3 1 1 0 0 2 1 0 0 9 := R (by decide)
lemma m1mi : M 3 3 3 0 3 1 3 1 0 0 10 := I 3 0 0 msj (N 1 1 0 10 o4t)
lemma m1mj : M 3 3 4 1 3 1 2 1 0 0 9 := K 2 1 0 m1mh m1mi
lemma m1mk : M 3 5 4 1 7 1 4 1 0 0 9 := J 1 1 0 m1mj (N 1 0 3 9 (U o27))
lemma m1ml : M 6 5 4 1 7 5 8 1 0 0 9 := I 7 1 0 m1mk (N 1 3 0 9 (V occ))
lemma m1mm : M 6 5 7 2 15 5 7 1 0 0 6 := K 7 1 1 m1mg m1ml
lemma m1mn : M 6 11 7 4 30 3 21 1 0 0 6 := J 3 2 2 m1mm (N 1 0 5 6 (U o11u))
lemma m1mo : M 6 11 13 7 44 10 18 1 0 0 0 := K 18 3 4 m1md m1mn
lemma m1mp : M 1 2 3 0 2 1 0 1 6 0 0 := P (by decide)
lemma m1mq : M 2 2 1 0 1 0 0 1 7 0 0 := R (by decide)
lemma m1mr : M 1 2 2 0 1 1 0 1 7 0 1 := P (by decide)
lemma m1ms : M 2 2 2 0 1 2 0 1 7 0 1 := I 1 0 0 m1mr my4
lemma m1mt : M 2 2 3 0 2 2 0 1 7 0 0 := K 0 0 0 m1mq m1ms
lemma m1mu : M 3 2 3 0 2 3 0 1 6 0 0 := I 2 0 0 m1mp m1mt
lemma m1mv : M 3 5 3 0 5 3 3 1 6 0 0 := J 3 0 0 m1mu (N 1 6 2 0 ose)
lemma m1mw : M 3 5 6 1 10 6 2 1 6 0 0 := K 2 0 1 m1mv (N 1 6 0 3 (V (U ozf)))
lemma m1mx : M 1 3 3 0 4 1 0 1 9 0 0 := P (by decide)
lemma m1my : M 1 3 3 0 4 0 1 1 10 0 0 := P (by decide)
lemma m1mz : M 2 3 3 0 4 1 1 1 9 0 0 := I 4 0 0 m1mx m1my
lemma m1n0 : M 1 3 3 0 4 1 0 1 11 0 0 := P (by decide)
lemma m1n1 : M 1 3 3 0 4 0 1 1 12 0 0 := P (by decide)
lemma m1n2 : M 2 3 3 0 4 1 1 1 11 0 0 := I 4 0 0 m1n0 m1n1
lemma m1n3 : M 4 3 3 0 4 2 2 1 9 0 0 := I 4 0 0 m1mz m1n2
lemma m1n4 : M 4 5 3 2 5 0 4 1 9 0 0 := J 0 0 2 m1n3 (N 1 9 3 0 (U (V o1lu)))
lemma m1n5 : M 4 5 6 4 7 4 2 1 9 0 0 := K 2 2 2 m1n4 (N 1 9 0 3 (V (U oe1)))
lemma m1n6 : M 7 5 6 5 6 10 4 1 6 0 0 := I 6 1 4 m1mw m1n5
lemma m1n7 : M 7 11 6 10 11 5 16 1 6 0 0 := J 5 5 5 m1n6 (N 1 6 5 0 (U (V o1os)))
lemma m1n8 : M 7 11 13 19 32 11 7 1 6 0 0 := K 7 10 9 m1n7 (N 1 6 0 6 (V (U o16r)))
lemma m1n9 : M 13 11 13 26 25 21 25 1 0 0 0 := I 25 7 19 m1mo m1n8
lemma m1na : M 2 1 4 0 0 2 1 1 0 11 0 := Q (by decide)
lemma m1nb : M 2 2 4 0 2 2 1 1 0 11 0 := J 2 0 0 m1na msu
lemma m1nc : M 2 2 6 0 4 3 1 1 0 11 0 := K 1 0 0 m1nb (N 1 0 11 4 (U (V o9)))
lemma m1nd : M 2 2 2 0 0 2 0 1 0 15 0 := I 0 0 0 mk7 (N 1 1 15 0 (V o1))
lemma m1ne : M 2 2 4 0 4 2 0 1 0 15 0 := K 0 0 0 m1nd (N 1 0 15 2 (U (V o3o)))
lemma m1nf : M 2 4 4 1 4 1 1 1 0 13 0 := J 1 1 0 msx m1ne
lemma m1ng : M 2 4 6 1 8 2 1 1 0 13 0 := K 1 1 0 m1nf (N 1 0 13 4 (V (U o5)))
lemma m1nh : M 2 6 6 1 12 2 2 1 0 11 0 := J 2 0 1 m1nc m1ng
lemma m1ni : M 6 6 6 3 10 9 7 1 0 11 0 := I 10 1 2 m1nh (N 1 2 11 0 (V o114))
lemma m1nj : M 2 2 6 0 4 3 1 1 0 17 0 := K 1 0 0 mdw (N 1 0 17 4 (U (V o9)))
lemma m1nk : M 1 2 2 0 0 0 0 1 0 19 0 := P (by decide)
lemma m1nl : M 2 2 2 0 0 0 2 1 0 19 0 := I 0 0 0 m1nk (N 1 1 19 0 o1)
lemma m1nm : M 2 2 4 1 0 1 1 1 0 19 0 := K 1 0 1 m1nl (N 1 0 19 2 o8)
lemma m1nn : M 1 2 2 0 0 0 0 1 0 21 0 := P (by decide)
lemma m1no : M 2 2 2 0 0 2 0 1 0 21 0 := I 0 0 0 m1nn (N 1 1 21 0 (V o1))
lemma m1np : M 2 2 4 0 4 2 0 1 0 21 0 := K 0 0 0 m1no (N 1 0 21 2 (U (V o3o)))
lemma m1nq : M 2 4 4 1 4 1 1 1 0 19 0 := J 1 1 0 m1nm m1np
lemma m1nr : M 2 4 6 1 8 2 1 1 0 19 0 := K 1 1 0 m1nq (N 1 0 19 4 (V (U o5)))
lemma m1ns : M 2 6 6 1 12 2 2 1 0 17 0 := J 2 0 1 m1nj m1nr
lemma m1nt : M 6 6 6 3 10 9 7 1 0 17 0 := I 10 1 2 m1ns (N 1 2 17 0 (V o114))
lemma m1nu : M 6 12 6 6 20 6 14 1 0 11 0 := J 6 3 3 m1ni m1nt
lemma m1nv : M 6 12 13 10 56 13 10 1 0 11 0 := K 10 6 4 m1nu (N 1 0 11 6 (V o1ov))
lemma m1nw : M 13 12 13 21 45 26 27 1 0 11 0 := I 45 10 11 m1nv (N 1 6 11 0 o1oz)
lemma m1nx : M 13 23 13 47 70 0 52 1 0 0 0 := J 0 26 21 m1n9 m1nw
lemma m1ny : M 3 3 1 0 1 0 4 1 0 0 13 := R (by decide)
lemma m1nz : M 3 3 1 0 1 0 4 1 0 0 14 := R (by decide)
lemma m1o0 : M 3 3 1 0 0 1 4 1 0 0 15 := R (by decide)
lemma m1o1 : M 3 3 2 0 1 1 4 1 0 0 14 := K 4 0 0 m1nz m1o0
lemma m1o2 : M 3 3 3 0 2 1 4 1 0 0 13 := K 4 0 0 m1ny m1o1
lemma m1o3 : M 3 5 3 1 4 0 6 1 0 0 13 := J 0 0 1 m1o2 (N 1 0 3 13 (U ojo))
lemma m1o4 : M 1 2 3 0 0 0 0 1 0 0 16 := P (by decide)
lemma m1o5 : M 3 2 3 0 0 0 4 1 0 0 16 := I 0 0 0 m1o4 (N 1 1 0 16 o6n)
lemma m1o6 : M 3 5 3 0 6 0 7 1 0 0 16 := J 0 0 0 m1o5 (N 1 0 2 16 (U (V ohg)))
lemma m1o7 : M 3 5 6 1 10 0 6 1 0 0 13 := K 6 1 0 m1o3 m1o6
lemma m1o8 : M 6 5 6 2 9 6 9 1 0 0 13 := I 9 1 1 m1o7 (N 1 3 0 13 of7)
lemma m1o9 : M 6 11 6 5 19 3 22 1 0 0 13 := J 3 2 3 m1o8 (N 1 0 5 13 (U o13d))
lemma m1oa : M 2 1 3 0 0 0 1 1 0 0 19 := Q (by decide)
lemma m1ob : M 2 2 1 0 1 0 1 1 0 1 19 := R (by decide)
lemma m1oc : M 1 2 2 0 2 0 0 1 0 1 20 := P (by decide)
lemma m1od : M 2 2 2 0 2 0 1 1 0 1 20 := I 2 0 0 m1oc (N 1 1 1 20 o6)
lemma m1oe : M 2 2 3 0 3 0 1 1 0 1 19 := K 1 0 0 m1ob m1od
lemma m1of : M 2 3 3 0 3 0 2 1 0 0 19 := J 0 0 0 m1oa m1oe
lemma m1og : M 4 3 3 0 3 2 4 1 0 0 19 := I 3 0 0 m1of (N 1 2 0 19 og)
lemma m1oh : M 4 5 3 0 5 2 8 1 0 0 19 := J 2 0 0 m1og (N 1 0 3 19 (U (V o27)))
lemma m1oi : M 6 5 3 0 5 3 13 1 0 0 19 := I 5 0 0 m1oh (N 1 4 0 19 (V otf))
lemma m1oj : M 3 3 1 0 1 0 4 1 0 0 22 := R (by decide)
lemma m1ok : M 3 3 1 0 0 1 4 1 0 0 23 := R (by decide)
lemma m1ol : M 3 3 2 0 1 1 4 1 0 0 22 := K 4 0 0 m1oj m1ok
lemma m1om : M 3 3 1 0 1 0 4 1 0 0 24 := R (by decide)
lemma m1on : M 3 3 1 0 0 1 4 1 0 0 25 := R (by decide)
lemma m1oo : M 3 3 2 0 1 1 4 1 0 0 24 := K 4 0 0 m1om m1on
lemma m1op : M 3 3 4 0 2 2 4 1 0 0 22 := K 4 0 0 m1ol m1oo
lemma m1oq : M 3 5 4 2 4 0 5 1 0 0 22 := J 0 0 2 m1op (N 1 0 3 22 (U o1lu))
lemma m1or : M 6 5 4 3 3 3 10 1 0 0 22 := I 3 2 1 m1oq (N 1 3 0 22 (V o2i))
lemma m1os : M 6 5 7 3 8 6 10 1 0 0 19 := K 10 0 3 m1oi m1or
lemma m1ot : M 6 11 7 7 22 2 20 1 0 0 19 := J 2 3 4 m1os (N 1 0 5 19 (U o1p3))
lemma m1ou : M 6 11 13 12 41 5 15 1 0 0 13 := K 15 5 7 m1o9 m1ot
lemma m1ov : M 13 11 13 26 27 26 22 1 0 0 13 := I 27 12 14 m1ou (N 1 6 0 13 o1pf)
lemma m1ow : M 13 23 13 52 62 0 47 1 0 0 13 := J 0 26 26 m1ov (N 1 0 11 13 (U (V o1q4)))
lemma m1ox : M 13 23 26 99 132 0 0 1 0 0 0 := K 0 47 52 m1nx m1ow
lemma m1oy : M 2 2 3 0 0 3 0 0 0 0 0 := K 0 0 0 m44 (N 0 0 0 2 (V (U o1)))
lemma m1oz : M 4 2 3 0 0 4 2 0 0 0 0 := I 0 0 0 m1oy m1ev
lemma m1p0 : M 4 5 3 1 4 3 3 0 0 0 0 := J 3 0 1 m1oz (N 0 0 2 0 (U (V (U oj5))))
lemma m1p1 : M 4 5 6 1 11 7 3 0 0 0 0 := K 3 1 0 m1p0 (N 0 0 0 3 (V (U ocg)))
lemma m1p2 : M 2 1 2 0 1 0 0 0 4 1 1 := Q (by decide)
lemma m1p3 : M 2 2 2 0 1 0 2 0 4 0 1 := J 0 0 0 (N 0 4 0 1 (U o1)) m1p2
lemma m1p4 : M 2 2 3 0 1 0 2 0 4 0 0 := K 2 0 0 m4d m1p3
lemma m1p5 : M 2 1 2 0 1 0 0 0 6 1 1 := Q (by decide)
lemma m1p6 : M 2 2 2 0 1 0 2 0 6 0 1 := J 0 0 0 (N 0 6 0 1 (U o1)) m1p5
lemma m1p7 : M 2 2 3 0 1 0 2 0 6 0 0 := K 2 0 0 m4h m1p6
lemma m1p8 : M 4 2 3 0 1 0 4 0 4 0 0 := I 1 0 0 m1p4 m1p7
lemma m1p9 : M 4 2 6 0 3 2 4 0 4 0 0 := K 4 0 0 m1p8 (N 0 4 0 3 (U (V o27)))
lemma m1pa : M 4 5 6 0 12 2 9 0 4 0 0 := J 2 0 0 m1p9 (N 0 4 2 0 (U ojw))
lemma m1pb : M 8 5 6 1 11 9 12 0 0 0 0 := I 11 1 0 m1p1 m1pa
lemma m1pc : M 8 11 6 3 26 7 26 0 0 0 0 := J 7 1 2 m1pb (N 0 0 5 0 (U (V o1gk)))
lemma m1pd : M 8 11 13 16 39 15 13 0 0 0 0 := K 13 3 13 m1pc (N 0 0 0 6 (V (U o176)))
lemma m1pe : M 1 3 3 0 4 1 0 0 8 0 0 := P (by decide)
lemma m1pf : M 1 3 3 0 4 0 1 0 9 0 0 := P (by decide)
lemma m1pg : M 2 3 3 0 4 1 1 0 8 0 0 := I 4 0 0 m1pe m1pf
lemma m1ph : M 2 1 3 0 1 2 0 0 10 0 0 := Q (by decide)
lemma m1pi : M 1 2 2 0 1 1 0 0 10 1 1 := P (by decide)
lemma m1pj : M 1 2 2 0 1 1 0 0 11 1 1 := P (by decide)
lemma m1pk : M 2 2 2 0 1 2 0 0 10 1 1 := I 1 0 0 m1pi m1pj
lemma m1pl : M 2 2 3 0 3 2 0 0 10 1 0 := K 0 0 0 (N 0 10 1 0 (U (V (U o1)))) m1pk
lemma m1pm : M 2 3 3 0 4 2 0 0 10 0 0 := J 2 0 0 m1ph m1pl
lemma m1pn : M 4 3 3 0 4 3 1 0 8 0 0 := I 4 0 0 m1pg m1pm
lemma m1po : M 4 5 3 1 5 2 4 0 8 0 0 := J 2 0 1 m1pn (N 0 8 3 0 (U (V os)))
lemma m1pp : M 4 5 6 2 12 4 3 0 8 0 0 := K 3 1 1 m1po (N 0 8 0 3 (V (U o5q)))
lemma m1pq : M 2 5 2 0 3 0 5 0 12 0 0 := J 0 0 0 m16y (N 0 12 2 0 (V o1h))
lemma m1pr : M 3 1 2 0 0 3 0 0 14 0 0 := Q (by decide)
lemma m1ps : M 3 1 2 0 0 3 0 0 14 1 0 := Q (by decide)
lemma m1pt : M 3 2 2 0 0 3 0 0 14 0 0 := J 3 0 0 m1pr m1ps
lemma m1pu : M 3 5 2 1 2 2 0 0 14 0 0 := J 2 0 1 m1pt (N 0 14 2 0 (V (U ojo)))
lemma m1pv : M 5 5 2 1 2 2 5 0 12 0 0 := I 2 0 1 m1pq m1pu
lemma m1pw : M 5 5 6 3 11 5 3 0 12 0 0 := K 3 1 2 m1pv (N 0 12 0 2 (U (V (U oky))))
lemma m1px : M 9 5 6 5 9 9 6 0 8 0 0 := I 9 2 3 m1pp m1pw
lemma m1py : M 9 11 6 8 20 6 23 0 8 0 0 := J 6 5 3 m1px (N 0 8 5 0 (U (V o1q5)))
lemma m1pz : M 9 11 13 18 37 19 13 0 8 0 0 := K 13 8 10 m1py (N 0 8 0 6 (V (U o1qc)))
lemma m1q0 : M 17 11 13 34 21 34 26 0 0 0 0 := I 21 16 18 m1pd m1pz
lemma m1q1 : M 17 23 13 68 44 0 64 0 0 0 0 := J 0 34 34 m1q0 (N 0 0 11 0 (U (V o1qy)))
lemma m1q2 : M 17 23 26 132 99 0 0 0 0 0 0 := K 0 68 64 m1q1 (N 0 0 0 13 (V (U o1sh)))
lemma leaf101 : Aug 23 26 30 233 0 0 0 := (V (U (combine (by decide) m1ox m1q2)))
lemma o1si : Aug 3 5 6 2 6 6 3 := Y 6 2 0 (U o5y) o10t
lemma o1sj : Aug 5 6 6 3 15 5 5 := Z 5 1 2 (V (U o1ht)) (V (U o1si))
lemma o1sk : Aug 6 6 9 3 9 13 15 := Z 15 0 3 (V (U oh8)) (V (U o1sj))
lemma o1sl : Aug 3 3 5 1 2 7 2 := Z 2 0 1 (V (U o28)) (V o137)
lemma o1sm : Aug 3 5 6 1 9 8 2 := Z 2 0 1 (V obe) (V (U o1sl))
lemma o1sn : Aug 5 6 6 1 14 7 9 := Z 9 0 1 (V (U o13i)) (V (U o1sm))
lemma o1so : Aug 6 6 9 4 12 13 11 := Z 11 3 1 (U (V (U o123))) (V (U o1sn))
lemma o1sp : Aug 6 6 9 3 10 12 15 := Z 15 0 3 (V (U oh8)) (U (V (U ohj)))
lemma o1sq : Aug 6 9 11 6 21 25 9 := Z 9 3 3 (V (U o1hk)) (V o1sp)
lemma o1sr : Aug 3 4 6 0 6 12 1 := Z 1 0 0 (V (U ofd)) (V (U ofd))
lemma o1ss : Aug 4 6 6 1 19 4 5 := Z 5 0 1 (V (U o1sr)) (V (U o16w))
lemma o1st : Aug 1 2 3 0 3 2 0 := matrix_leaf (by decide)
lemma o1su : Aug 2 3 3 0 5 0 3 := Z 3 0 0 (V (U o1st)) (V o1h)
lemma o1sv : Aug 3 3 5 0 3 4 5 := Z 5 0 0 (V (U o1su)) (U o6a)
lemma o1sw : Aug 3 5 6 0 8 10 3 := Z 3 0 0 (V (U o1sv)) (V (U o1sv))
lemma o1sx : Aug 5 6 6 1 19 5 7 := Z 7 0 1 (V (U o1sw)) (V (U o1ht))
lemma o1sy : Aug 6 6 9 2 9 12 18 := Z 18 1 1 (V (U o1ss)) (V (U o1sx))
lemma o1sz : Aug 1 3 3 1 2 0 1 := matrix_leaf (by decide)
lemma o1t0 : Aug 2 3 3 1 2 1 2 := X 2 0 1 of (V o1sz)
lemma o1t1 : Aug 3 3 3 1 1 2 4 := Y 2 0 1 (U of) (U o1t0)
lemma o1t2 : Aug 3 3 5 1 1 5 4 := Z 4 0 1 (V (U o1su)) o1t1
lemma o1t3 : Aug 3 5 6 1 8 10 1 := Z 1 0 1 (V (U obe)) (V (U o1t2))
lemma o1t4 : Aug 5 6 6 2 16 5 7 := Z 7 1 1 (V (U ofy)) (V (U o1t3))
lemma o1t5 : Aug 6 6 9 2 9 15 16 := Z 16 0 2 (V (U oh8)) (V (U o1t4))
lemma o1t6 : Aug 6 9 12 4 27 34 7 := Z 7 2 2 (V (U o1sy)) (V (U o1t5))
lemma o1t7 : Aug 6 6 9 6 8 12 10 := Z 10 2 4 (V (U o18j)) (V (U o1kn))
lemma o1t8 : Aug 6 6 9 6 11 12 8 := Z 8 4 2 (U (V (U o1qq))) (V (U oi3))
lemma o1t9 : Aug 6 9 12 12 19 18 6 := Z 6 6 6 (V o1t7) (V o1t8)
lemma o1ta : Aug 9 12 12 16 52 13 15 := Z 15 4 12 (V (U o1t6)) (V (U o1t9))
lemma o1tb : Aug 3 5 6 1 6 6 5 := Z 5 0 1 (V odu) (V ozf)
lemma o1tc : Aug 2 3 4 0 6 3 1 := X 6 0 0 oy6 o1a
lemma o1td : Aug 3 4 5 0 5 4 6 := Z 6 0 0 (V (U o1tc)) (V o29)
lemma o1te : Aug 4 5 6 1 6 12 4 := Z 4 0 1 (V (U o1td)) (V (U oca))
lemma o1tf : Aug 5 6 7 2 18 9 5 := Z 5 1 1 (V (U o1tb)) (V (U o1te))
lemma o1tg : Aug 6 7 9 4 13 11 16 := Z 16 2 2 (V (U o192)) (V (U o1tf))
lemma o1th : Aug 5 6 9 3 12 8 12 := Z 12 1 2 (V (U orl)) (V o1cc)
lemma o1ti : Aug 6 9 11 6 18 27 9 := Z 9 3 3 (V (U o1th)) (V o1sp)
lemma o1tj : Aug 2 5 5 2 0 3 3 := Y 3 1 1 o8b oun
lemma o1tk : Aug 5 5 7 2 13 16 0 := Z 0 2 0 (V (U o1tj)) (V (U osr))
lemma o1tl : Aug 5 7 9 3 19 4 15 := Z 15 1 2 (V (U oir)) (V o1tk)
lemma o1tm : Aug 5 6 7 2 13 13 5 := Z 5 0 2 (V (U oif)) (V (U oaf))
lemma o1tn : Aug 6 7 9 4 18 13 11 := Z 11 2 2 (V (U o14n)) (V (U o1tm))
lemma o1to : Aug 7 9 11 7 17 26 15 := Z 15 3 4 (V (U o1tl)) (V (U o1tn))
lemma o1tp : Aug 9 11 13 13 53 24 11 := Z 11 6 7 (V (U o1ti)) (V (U o1to))
lemma o1tq : Aug 5 6 6 1 15 7 8 := Z 8 0 1 (V (U ohd)) (V (U ofy))
lemma o1tr : Aug 6 6 9 3 12 13 13 := Z 13 2 1 (V (U osz)) (V (U o1tq))
lemma o1ts : Aug 6 9 12 9 22 23 7 := Z 7 3 6 (V o1tr) (V o1ko)
lemma o1tt : Aug 3 4 6 1 1 10 3 := Z 3 0 1 (V out) (V oj5)
lemma o1tu : Aug 4 6 7 2 21 9 0 := Z 0 1 1 (V (U o1tt)) (V (U o1ru))
lemma o1tv : Aug 6 7 9 4 13 7 19 := Z 19 2 2 (V (U o1tu)) (V (U ozs))
lemma o1tw : Aug 6 7 9 4 13 16 12 := Z 12 2 2 (V (U o1f4)) (V (U o1la))
lemma o1tx : Aug 7 9 12 8 23 31 9 := Z 9 4 4 (V (U o1tv)) (V (U o1tw))
lemma o1ty : Aug 9 12 13 17 54 16 14 := Z 14 9 8 (V (U o1ts)) (V (U o1tx))
lemma o1tz : Aug 12 13 18 34 32 28 37 := Z 37 17 17 (V (U o1ty)) (V (U o1ty))
lemma o1u0 : Aug 6 6 11 4 15 15 12 := Z 12 1 3 (V (U o1tq)) (U ovq)
lemma o1u1 : Aug 5 6 11 3 31 10 5 := Z 5 1 2 (V (U o79)) o1hu
lemma o1u2 : Aug 3 5 6 0 16 6 2 := Z 2 0 0 (V (U o4i)) (V (U o4i))
lemma o1u3 : Aug 5 6 6 1 9 5 15 := Z 15 0 1 (V (U o1u2)) (V (U otn))
lemma o1u4 : Aug 3 6 6 3 15 1 3 := Z 3 0 3 (V (U o1ix)) (V ovo)
lemma o1u5 : Aug 6 6 6 3 6 7 15 := Z 15 0 3 (V (U ov0)) (U (V (U o1u4)))
lemma o1u6 : Aug 6 6 11 4 11 30 6 := Z 6 1 3 (V (U o1u3)) (V o1u5)
lemma o1u7 : Aug 6 11 11 7 21 11 27 := Z 27 3 4 (V (U o1u1)) (V o1u6)
lemma o1u8 : Aug 3 5 6 0 8 6 6 := Z 6 0 0 (V odu) (V odu)
lemma o1u9 : Aug 3 5 6 0 18 0 6 := Z 6 0 0 (V (U oo9)) (V (U oo9))
lemma o1ua : Aug 3 5 6 0 18 6 1 := Y 6 0 0 (U o13k) (U ogt)
lemma o1ub : Aug 5 6 6 0 6 7 18 := Z 18 0 0 (V (U o1u9)) (V (U o1ua))
lemma o1uc : Aug 3 6 6 0 20 2 6 := Z 6 0 0 (V (U ogt)) (V (U ogt))
lemma o1ud : Aug 3 3 6 0 5 11 1 := Z 1 0 0 (V (U o5z)) (V (U o6a))
lemma o1ue : Aug 3 6 6 3 17 1 2 := Z 2 0 3 (V (U o1ud)) (V (U ohh))
lemma o1uf : Aug 6 6 6 3 3 8 17 := Z 17 0 3 (V (U o1uc)) (V (U o1ue))
lemma o1ug : Aug 6 6 11 3 15 35 3 := Z 3 0 3 (V (U o1ub)) (V (U o1uf))
lemma o1uh : Aug 5 6 6 1 3 8 17 := Z 17 0 1 (V (U o1u9)) (V (U o1bj))
lemma o1ui : Aug 2 6 6 2 18 0 2 := Z 2 1 1 (V ogb) (V ogb)
lemma o1uj : Aug 4 6 6 1 19 1 8 := Z 8 0 1 (V (U ogn)) (V (U o1rl))
lemma o1uk : Aug 6 6 6 3 1 10 17 := Z 17 2 1 (V (U o1ui)) (V (U o1uj))
lemma o1ul : Aug 6 6 11 4 18 34 0 := Z 0 1 3 (V (U o1uh)) (V (U o1uk))
lemma o1um : Aug 6 11 12 7 33 3 31 := Z 31 3 4 (V o1ug) (V o1ul)
lemma o1un : Aug 3 5 6 0 10 12 0 := Z 0 0 0 (V (U ofx)) (V (U ofx))
lemma o1uo : Aug 5 6 6 0 18 5 10 := Z 10 0 0 (V (U o13i)) (V (U o1un))
lemma o1up : Aug 6 6 11 3 11 17 15 := Z 15 0 3 (V (U o1uo)) o1u5
lemma o1uq : Aug 6 11 12 6 34 30 8 := Z 8 3 3 (V (U o1up)) (V (U o1up))
lemma o1ur : Aug 5 6 6 0 18 6 9 := Z 9 0 0 (V (U ohd)) (V (U ohd))
lemma o1us : Aug 6 6 11 3 13 15 15 := Z 15 0 3 (V (U o1ur)) (U o1u5)
lemma o1ut : Aug 6 6 11 4 12 18 12 := Z 12 1 3 (V (U o1rz)) ovq
lemma o1uu : Aug 6 11 12 7 33 27 9 := Z 9 3 4 (V (U o1us)) (V (U o1ut))
lemma o1uv : Aug 11 12 12 13 57 17 27 := Z 27 6 7 (V (U o1uq)) (V (U o1uu))
lemma o1uw : Aug 6 6 6 0 8 10 18 := Z 18 0 0 (V (U o1fv)) (V (U o1fv))
lemma o1ux : Aug 6 6 6 3 5 9 14 := Z 14 2 1 (U (V (U ogc))) (V (U opr))
lemma o1uy : Aug 6 6 12 3 19 32 5 := Z 5 0 3 (V (U o1uw)) (V (U o1ux))
lemma o1uz : Aug 6 12 12 6 64 10 16 := Z 16 3 3 (V (U o1uy)) (V (U o1uy))
lemma o1v0 : Aug 6 6 12 6 15 29 3 := Z 3 3 3 (V (U o1u5)) (V (U ogd))
lemma o1v1 : Aug 6 12 12 12 58 6 9 := Z 9 6 6 (V (U o1v0)) (V (U o1v0))
lemma o1v2 : Aug 12 12 12 18 19 22 52 := Z 52 6 12 (V (U o1uz)) (U (V (U o1v1)))
lemma o1v3 : Aug 12 12 23 31 36 49 39 := Z 39 13 18 (V (U o1uv)) o1v2
lemma o1v4 : Aug 5 6 6 3 9 4 11 := Z 11 0 3 (V (U o1fq)) (V (U o1al))
lemma o1v5 : Aug 5 6 11 5 20 18 2 := Z 2 2 3 (V (U og3)) (V o1v4)
lemma o1v6 : Aug 6 6 11 5 12 20 9 := Z 9 2 3 (V (U osp)) o145
lemma o1v7 : Aug 6 11 11 10 30 11 15 := Z 15 5 5 (V (U o1v5)) (V o1v6)
lemma o1v8 : Aug 5 6 7 2 13 6 11 := Z 11 1 1 (V (U owb)) (V (U ow9))
lemma o1v9 : Aug 5 7 11 4 29 16 4 := Z 4 2 2 (V (U ohp)) (V o1v8)
lemma o1va : Aug 6 6 7 2 10 17 8 := Z 8 0 2 (V (U o1ot)) (V (U o1or))
lemma o1vb : Aug 6 7 11 4 29 16 8 := Z 8 2 2 (V (U o128)) (V (U o1va))
lemma o1vc : Aug 7 11 11 8 32 12 25 := Z 25 4 4 (V (U o1v9)) (V (U o1vb))
lemma o1vd : Aug 11 11 13 18 23 40 22 := Z 22 10 8 (V (U o1v7)) (V (U o1vc))
lemma o1ve : Aug 6 6 11 4 13 17 12 := Z 12 1 3 (V (U o1mm)) ovq
lemma o1vf : Aug 6 6 11 5 16 16 9 := Z 9 2 3 (V (U o13b)) (U o12k)
lemma o1vg : Aug 6 11 12 9 29 21 12 := Z 12 4 5 (V o1ve) (V o1vf)
lemma o1vh : Aug 6 7 11 5 15 17 13 := Z 13 2 3 (V (U ogw)) (V o19x)
lemma o1vi : Aug 5 6 7 3 19 3 7 := Z 7 1 2 (V (U ogu)) (V (U o1qz))
lemma o1vj : Aug 3 6 6 0 6 5 10 := Z 10 0 0 (V o185) (V ozw)
lemma o1vk : Aug 2 4 6 3 9 0 0 := Z 0 1 2 (V (U on)) o2z
lemma o1vl : Aug 3 4 6 3 9 0 2 := X 9 0 3 ocx o1vk
lemma o1vm : Aug 4 6 6 3 3 6 9 := Z 9 0 3 (V (U obt)) (V (U o1vl))
lemma o1vn : Aug 6 6 7 3 11 19 3 := Z 3 0 3 (V (U o1vj)) (V (U o1vm))
lemma o1vo : Aug 6 7 11 6 14 10 16 := Z 16 3 3 (V (U o1vi)) (V o1vn)
lemma o1vp : Aug 7 11 12 11 27 29 9 := Z 9 5 6 (V (U o1vh)) (V (U o1vo))
lemma o1vq : Aug 11 12 13 20 50 21 18 := Z 18 9 11 (V (U o1vg)) (V (U o1vp))
lemma o1vr : Aug 11 13 23 38 90 40 3 := Z 3 18 20 (V (U o1vd)) (V o1vq)
lemma o1vs : Aug 6 6 11 6 13 21 6 := Z 6 3 3 (V (U o10h)) (V ozl)
lemma o1vt : Aug 6 11 12 12 26 12 15 := Z 15 6 6 (V o1vs) (V o1vs)
lemma o1vu : Aug 5 6 7 4 11 7 7 := Z 7 2 2 (V (U ofb)) (V (U o10r))
lemma o1vv : Aug 6 7 11 8 22 11 7 := Z 7 4 4 (V (U o1vu)) (V (U o10w))
lemma o1vw : Aug 7 11 12 16 22 14 14 := Z 14 8 8 (V (U o1vv)) (V (U o1vv))
lemma o1vx : Aug 11 12 13 28 26 29 10 := Z 10 12 16 (V (U o1vt)) (V (U o1vw))
lemma o1vy : Aug 2 4 6 0 11 5 1 := Z 1 0 0 (V (U o4p)) (V o3e)
lemma o1vz : Aug 2 6 6 0 15 2 5 := Z 5 0 0 (V ofp) (V o1vy)
lemma o1w0 : Aug 6 6 6 3 5 11 12 := Z 12 0 3 (V (U o1vz)) (V (U ozk))
lemma o1w1 : Aug 6 6 12 6 9 25 8 := Z 8 3 3 (V o1fx) (V o1w0)
lemma o1w2 : Aug 6 6 12 6 11 25 7 := Z 7 3 3 (V o13d) (V o19g)
lemma o1w3 : Aug 6 12 12 12 20 15 19 := Z 19 6 6 (V o1w1) (V o1w2)
lemma o1w4 : Aug 3 6 6 0 4 6 10 := Z 10 0 0 (V o185) (V o185)
lemma o1w5 : Aug 2 4 6 1 10 0 3 := Z 3 0 1 (V o1b) (V oo)
lemma o1w6 : Aug 4 4 6 1 2 10 6 := Z 6 1 0 (V (U oet)) o1p0
lemma o1w7 : Aug 4 6 6 2 2 9 9 := Z 9 1 1 (V (U o1w5)) (V o1w6)
lemma o1w8 : Aug 6 6 7 2 15 19 2 := Z 2 0 2 (V (U o1w4)) (V (U o1w7))
lemma o1w9 : Aug 2 4 6 0 4 4 4 := Y 4 0 0 oha oha
lemma o1wa : Aug 3 4 6 0 4 9 4 := X 4 0 0 o1s4 o1w9
lemma o1wb : Aug 3 6 6 0 6 6 9 := Z 9 0 0 (V (U ohb)) (V o1wa)
lemma o1wc : Aug 4 4 6 2 3 9 4 := Z 4 1 1 (V (U o7r)) (V (U op))
lemma o1wd : Aug 4 6 6 3 3 7 8 := Z 8 1 2 (V (U o1w5)) (V o1wc)
lemma o1we : Aug 6 6 7 3 14 16 3 := Z 3 0 3 (V (U o1wb)) (U (V (U o1wd)))
lemma o1wf : Aug 6 7 12 5 35 5 12 := Z 12 2 3 (V (U o1w8)) (V (U o1we))
lemma o1wg : Aug 6 6 7 2 8 19 8 := Z 8 0 2 (V (U ozx)) (V (U o8y))
lemma o1wh : Aug 6 7 12 5 35 17 5 := Z 5 2 3 (V (U o1wg)) (V (U o12v))
lemma o1wi : Aug 7 12 12 10 22 17 30 := Z 30 5 5 (V (U o1wf)) (V (U o1wh))
lemma o1wj : Aug 12 12 13 22 32 49 10 := Z 10 12 10 (V (U o1w3)) (V (U o1wi))
lemma o1wk : Aug 12 13 23 50 78 20 4 := Z 4 28 22 (V (U o1vx)) (V (U o1wj))
lemma o1wl : Aug 13 23 23 88 60 7 40 := Z 40 38 50 (V (U o1vr)) (V (U o1wk))
lemma o1wm : Aug 2 3 5 0 3 3 3 := Z 3 0 0 (V oe) o4t
lemma o1wn : Aug 2 6 6 1 9 3 4 := Z 4 0 1 (V ofp) (V o1q7)
lemma o1wo : Aug 2 6 10 1 17 5 4 := Z 4 0 1 (V og6) o1wn
lemma o1wp : Aug 2 5 6 0 9 6 2 := Z 2 0 0 (V (U ou)) (V op5)
lemma o1wq : Aug 2 5 6 1 9 5 1 := Z 1 0 1 (V (U ou)) (V oai)
lemma o1wr : Aug 2 6 10 1 18 3 5 := Z 5 0 1 (V o1wp) (V o1wq)
lemma o1ws : Aug 2 6 10 1 23 3 4 := Z 4 0 1 (V o1vy) o1mc
lemma o1wt : Aug 2 10 12 2 41 9 2 := Z 2 1 1 (V o1wr) (V o1ws)
lemma o1wu : Aug 2 5 7 0 13 6 2 := Z 2 0 0 (V o53) (V op5)
lemma o1wv : Aug 2 5 7 1 13 5 1 := Z 1 0 1 (V o53) (V oai)
lemma o1ww : Aug 2 7 10 1 26 3 5 := Z 5 0 1 (V o1wu) (V o1wv)
lemma o1wx : Aug 2 10 13 2 44 10 2 := Z 2 1 1 (V o1wr) (V o1ww)
lemma o1wy : Aug 2 5 7 1 7 6 2 := Z 2 0 1 (V o1wm) (V oc9)
lemma o1wz : Aug 2 7 10 2 14 4 5 := Z 5 1 1 (V o1wy) (V o1wy)
lemma o1x0 : Aug 2 10 13 3 31 9 3 := Z 3 1 2 (V o1wo) (V o1wz)
lemma o1x1 : Aug 2 13 20 5 75 5 7 := Z 7 2 3 (V o1wx) (V o1x0)
lemma o1x2 : Aug 2 10 12 2 34 8 4 := Z 4 1 1 (V o1wo) (V o1wo)
lemma o1x3 : Aug 2 6 11 1 23 6 3 := Z 3 0 1 (V okb) o10c
lemma o1x4 : Aug 2 6 6 1 6 3 5 := Z 5 0 1 (V oud) (V oza)
lemma o1x5 : Aug 2 6 11 2 12 5 4 := Z 4 1 1 (V o1i9) o1x4
lemma o1x6 : Aug 2 11 12 3 35 7 4 := Z 4 1 2 (V o1x3) (V o1x5)
lemma o1x7 : Aug 2 12 21 5 69 8 5 := Z 5 2 3 (V o1x2) (V o1x6)
lemma o1x8 : Aug 2 6 10 2 12 4 4 := Z 4 1 1 (V o1i9) (V o1i9)
lemma o1x9 : Aug 2 10 13 4 26 9 2 := Z 2 2 2 (V o1x8) (V o1wz)
lemma o1xa : Aug 2 3 6 0 3 4 3 := Z 3 0 0 ohf o4t
lemma o1xb : Aug 2 4 6 1 4 3 3 := Z 3 0 1 (V o27) (V os)
lemma o1xc : Aug 2 6 7 1 7 6 3 := Z 3 0 1 (V o1xa) (V o1xb)
lemma o1xd : Aug 2 7 11 2 14 5 5 := Z 5 1 1 (V o1wy) (V o1xc)
lemma o1xe : Aug 2 11 13 4 26 9 3 := Z 3 2 2 (V o1x5) (V o1xd)
lemma o1xf : Aug 2 13 21 8 52 5 5 := Z 5 4 4 (V o1x9) (V o1xe)
lemma o1xg : Aug 2 21 25 13 121 10 0 := Z 0 5 8 (V o1x7) (V o1xf)
lemma m1q3 : M 1 4 2 0 0 0 0 1 0 0 0 := P (by decide)
lemma m1q4 : M 2 4 2 0 0 0 6 1 1 0 0 := J 0 0 0 m4 (N 1 1 2 0 o3o)
lemma m1q5 : M 2 4 2 0 0 2 2 1 3 0 0 := J 2 0 0 mmo (N 1 3 2 0 o2)
lemma m1q6 : M 4 4 2 0 0 2 8 1 1 0 0 := I 0 0 0 m1q4 m1q5
lemma m1q7 : M 5 4 2 0 0 2 8 1 0 0 0 := I 0 0 0 m1q3 m1q6
lemma m1q8 : M 2 2 2 0 0 2 0 1 0 0 2 := I 0 0 0 m6 (N 1 1 0 2 (V o1))
lemma m1q9 : M 2 4 2 0 0 2 2 1 0 0 2 := J 2 0 0 m1q8 (N 1 0 2 2 o2)
lemma m1qa : M 5 4 2 0 0 5 8 1 0 0 2 := I 0 0 0 m1q9 (N 1 2 0 2 (V (U o1i)))
lemma m1qb : M 5 4 4 0 0 7 8 1 0 0 0 := K 8 0 0 m1q7 m1qa
lemma m1qc : M 2 2 4 1 1 0 1 1 0 4 0 := K 1 0 1 m5b (N 1 0 4 2 (U o8))
lemma m1qd : M 5 2 4 2 0 5 2 1 0 4 0 := I 0 1 1 m1qc (N 1 2 4 0 (U o1c))
lemma m1qe : M 5 6 4 2 0 5 10 1 0 0 0 := J 5 0 2 m1qb m1qd
lemma m1qf : M 2 1 2 0 0 0 1 1 0 0 4 := Q (by decide)
lemma m1qg : M 1 2 2 0 2 0 0 1 0 1 4 := P (by decide)
lemma m1qh : M 2 2 2 0 2 0 1 1 0 1 4 := I 2 0 0 m1qg (N 1 1 1 4 o6)
lemma m1qi : M 2 3 2 0 2 0 2 1 0 0 4 := J 0 0 0 m1qf m1qh
lemma m1qj : M 2 1 3 0 0 0 1 1 0 0 6 := Q (by decide)
lemma m1qk : M 2 2 1 0 1 0 1 1 0 1 6 := R (by decide)
lemma m1ql : M 1 2 2 0 2 0 0 1 0 1 7 := P (by decide)
lemma m1qm : M 2 2 2 0 2 0 1 1 0 1 7 := I 2 0 0 m1ql (N 1 1 1 7 o6)
lemma m1qn : M 2 2 3 0 3 0 1 1 0 1 6 := K 1 0 0 m1qk m1qm
lemma m1qo : M 2 3 3 0 3 0 2 1 0 0 6 := J 0 0 0 m1qj m1qn
lemma m1qp : M 2 3 5 0 5 0 2 1 0 0 4 := K 2 0 0 m1qi m1qo
lemma m1qq : M 5 3 5 1 4 3 5 1 0 0 4 := I 4 0 1 m1qp (N 1 2 0 4 (U o16))
lemma m1qr : M 5 6 5 2 10 2 10 1 0 0 4 := J 2 1 1 m1qq (N 1 0 3 4 (U (V o52)))
lemma m1qs : M 5 6 9 4 10 7 8 1 0 0 0 := K 8 2 2 m1qe m1qr
lemma m1qt : M 1 3 4 1 4 0 0 1 5 0 0 := P (by decide)
lemma m1qu : M 2 1 4 0 2 2 0 1 6 0 0 := Q (by decide)
lemma m1qv : M 1 2 4 0 3 0 1 1 6 1 0 := P (by decide)
lemma m1qw : M 1 2 4 0 3 2 0 1 7 1 0 := P (by decide)
lemma m1qx : M 2 2 4 0 3 2 1 1 6 1 0 := I 3 0 0 m1qv m1qw
lemma m1qy : M 2 3 4 0 5 2 1 1 6 0 0 := J 2 0 0 m1qu m1qx
lemma m1qz : M 3 3 4 1 4 2 1 1 5 0 0 := I 4 1 0 m1qt m1qy
lemma m1r0 : M 3 6 4 1 5 2 7 1 5 0 0 := J 2 1 0 m1qz (N 1 5 3 0 ofd)
lemma m1r1 : M 1 3 2 0 2 0 1 1 8 0 0 := P (by decide)
lemma m1r2 : M 2 1 2 0 1 0 0 1 9 0 0 := Q (by decide)
lemma m1r3 : M 1 2 2 0 1 0 1 1 9 1 0 := P (by decide)
lemma m1r4 : M 1 2 2 0 1 0 1 1 10 1 0 := P (by decide)
lemma m1r5 : M 2 2 2 0 1 0 2 1 9 1 0 := I 1 0 0 m1r3 m1r4
lemma m1r6 : M 2 3 2 0 2 0 2 1 9 0 0 := J 0 0 0 m1r2 m1r5
lemma m1r7 : M 3 3 2 0 2 0 3 1 8 0 0 := I 2 0 0 m1r1 m1r6
lemma m1r8 : M 3 3 4 0 2 4 3 1 8 0 0 := K 3 0 0 m1r7 (N 1 8 0 2 (V (U o28)))
lemma m1r9 : M 3 6 4 0 6 4 6 1 8 0 0 := J 4 0 0 m1r8 (N 1 8 3 0 ocb)
lemma m1ra : M 6 6 4 1 5 6 13 1 5 0 0 := I 5 1 0 m1r0 m1r9
lemma m1rb : M 6 6 9 3 11 15 11 1 5 0 0 := K 11 1 2 m1ra (N 1 5 0 4 (V (U oi3)))
lemma m1rc : M 11 6 9 7 7 22 19 1 0 0 0 := I 7 4 3 m1qs m1rb
lemma m1rd : M 2 1 4 0 2 2 0 1 0 6 0 := Q (by decide)
lemma m1re : M 2 1 4 0 0 2 1 1 0 7 0 := Q (by decide)
lemma m1rf : M 2 2 4 0 2 2 1 1 0 7 0 := J 2 0 0 m1re m1m6
lemma m1rg : M 2 3 4 0 4 2 1 1 0 6 0 := J 2 0 0 m1rd m1rf
lemma m1rh : M 5 3 4 1 3 3 5 1 0 6 0 := I 3 0 1 m1rg (N 1 2 6 0 (U oj5))
lemma m1ri : M 2 1 4 0 0 2 1 1 0 10 0 := Q (by decide)
lemma m1rj : M 2 1 4 0 2 2 0 1 0 11 0 := Q (by decide)
lemma m1rk : M 2 2 4 0 2 2 1 1 0 10 0 := J 2 0 0 m1ri m1rj
lemma m1rl : M 2 3 4 0 2 2 2 1 0 9 0 := J 2 0 0 m1cx m1rk
lemma m1rm : M 5 3 4 0 2 4 8 1 0 9 0 := I 2 0 0 m1rl (N 1 2 9 0 oed)
lemma m1rn : M 5 6 4 1 5 3 13 1 0 6 0 := J 3 1 0 m1rh m1rm
lemma m1ro : M 5 6 9 3 9 10 11 1 0 6 0 := K 11 1 2 m1rn (N 1 0 6 4 (V oh6))
lemma m1rp : M 11 6 9 6 6 23 26 1 0 6 0 := I 6 3 3 m1ro (N 1 5 6 0 o1sk)
lemma m1rq : M 11 12 9 13 13 16 45 1 0 0 0 := J 16 7 6 m1rc m1rp
lemma m1rr : M 2 1 2 0 0 0 1 1 0 0 9 := Q (by decide)
lemma m1rs : M 1 2 2 0 2 0 0 1 0 1 9 := P (by decide)
lemma m1rt : M 2 2 2 0 2 0 1 1 0 1 9 := I 2 0 0 m1rs (N 1 1 1 9 o6)
lemma m1ru : M 2 3 2 0 2 0 2 1 0 0 9 := J 0 0 0 m1rr m1rt
lemma m1rv : M 2 1 2 0 0 0 1 1 0 0 11 := Q (by decide)
lemma m1rw : M 1 2 2 0 2 0 0 1 0 1 11 := P (by decide)
lemma m1rx : M 2 2 2 0 2 0 1 1 0 1 11 := I 2 0 0 m1rw (N 1 1 1 11 o6)
lemma m1ry : M 2 3 2 0 2 0 2 1 0 0 11 := J 0 0 0 m1rv m1rx
lemma m1rz : M 2 3 4 0 4 0 2 1 0 0 9 := K 2 0 0 m1ru m1ry
lemma m1s0 : M 5 3 4 1 3 5 3 1 0 0 9 := I 3 0 1 m1rz (N 1 2 0 9 o1d)
lemma m1s1 : M 5 6 4 1 5 5 11 1 0 0 9 := J 5 1 0 m1s0 (N 1 0 3 9 (U (V o5i)))
lemma m1s2 : M 2 1 2 0 0 0 1 1 0 0 13 := Q (by decide)
lemma m1s3 : M 2 2 2 0 2 0 1 1 0 1 13 := I 2 0 0 m6k (N 1 1 1 13 o6)
lemma m1s4 : M 2 3 2 0 2 0 2 1 0 0 13 := J 0 0 0 m1s2 m1s3
lemma m1s5 : M 2 1 3 0 0 0 1 1 0 0 15 := Q (by decide)
lemma m1s6 : M 2 2 2 0 2 0 1 1 0 1 16 := I 2 0 0 m13d (N 1 1 1 16 o6)
lemma m1s7 : M 2 2 3 0 3 0 1 1 0 1 15 := K 1 0 0 m6t m1s6
lemma m1s8 : M 2 3 3 0 3 0 2 1 0 0 15 := J 0 0 0 m1s5 m1s7
lemma m1s9 : M 2 3 5 0 5 0 2 1 0 0 13 := K 2 0 0 m1s4 m1s8
lemma m1sa : M 5 3 5 0 5 5 5 1 0 0 13 := I 5 0 0 m1s9 (N 1 2 0 13 osf)
lemma m1sb : M 5 6 5 2 9 3 10 1 0 0 13 := J 3 0 2 m1sa (N 1 0 3 13 (U o139))
lemma m1sc : M 5 6 9 3 14 8 9 1 0 0 9 := K 9 1 2 m1s1 m1sb
lemma m1sd : M 11 6 9 7 10 20 20 1 0 0 9 := I 10 3 4 m1sc (N 1 5 0 9 (U o1so))
lemma m1se : M 11 12 9 13 19 14 45 1 0 0 9 := J 14 7 6 m1sd (N 1 0 6 9 (U (V o1sq)))
lemma m1sf : M 11 12 18 26 32 30 32 1 0 0 0 := K 32 13 13 m1rq m1se
lemma m1sg : M 2 1 2 0 1 0 0 1 11 0 0 := Q (by decide)
lemma m1sh : M 1 2 2 0 1 0 1 1 11 1 0 := P (by decide)
lemma m1si : M 1 2 2 0 1 0 1 1 12 1 0 := P (by decide)
lemma m1sj : M 2 2 2 0 1 0 2 1 11 1 0 := I 1 0 0 m1sh m1si
lemma m1sk : M 2 3 2 0 2 0 2 1 11 0 0 := J 0 0 0 m1sg m1sj
lemma m1sl : M 2 3 4 1 3 1 1 1 11 0 0 := K 1 0 1 m1sk (N 1 11 0 2 (V ob))
lemma m1sm : M 2 6 4 1 6 1 4 1 11 0 0 := J 1 1 0 m1sl (N 1 11 3 0 obq)
lemma m1sn : M 1 2 4 0 2 2 0 1 13 0 0 := P (by decide)
lemma m1so : M 3 2 2 0 0 0 3 1 14 0 0 := K 3 0 0 mza mzb
lemma m1sp : M 3 2 4 1 1 0 2 1 14 0 0 := K 2 0 1 m1so (N 1 14 0 2 (U (V ob0)))
lemma m1sq : M 4 2 4 1 1 2 2 1 13 0 0 := I 1 0 1 m1sn m1sp
lemma m1sr : M 4 6 4 1 6 2 10 1 13 0 0 := J 2 1 0 m1sq (N 1 13 2 0 (U ois))
lemma m1ss : M 6 6 4 2 5 3 14 1 11 0 0 := I 5 1 1 m1sm m1sr
lemma m1st : M 6 6 9 3 11 12 13 1 11 0 0 := K 13 2 1 m1ss (N 1 11 0 4 (V (U o1mm)))
lemma m1su : M 6 12 9 6 21 9 28 1 11 0 0 := J 9 3 3 m1st (N 1 11 6 0 o1sp)
lemma m1sv : M 2 1 2 0 1 0 0 1 17 0 0 := Q (by decide)
lemma m1sw : M 1 2 2 0 1 0 1 1 17 1 0 := P (by decide)
lemma m1sx : M 1 2 2 0 1 0 1 1 18 1 0 := P (by decide)
lemma m1sy : M 2 2 2 0 1 0 2 1 17 1 0 := I 1 0 0 m1sw m1sx
lemma m1sz : M 2 3 2 0 2 0 2 1 17 0 0 := J 0 0 0 m1sv m1sy
lemma m1t0 : M 2 3 4 1 3 1 1 1 17 0 0 := K 1 0 1 m1sz (N 1 17 0 2 (V ob))
lemma m1t1 : M 2 6 4 1 6 1 4 1 17 0 0 := J 1 1 0 m1t0 (N 1 17 3 0 obq)
lemma m1t2 : M 1 2 4 0 2 2 0 1 19 0 0 := P (by decide)
lemma m1t3 : M 3 2 1 0 0 0 3 1 20 0 0 := R (by decide)
lemma m1t4 : M 3 2 1 0 0 0 3 1 20 0 1 := R (by decide)
lemma m1t5 : M 3 2 2 0 0 0 3 1 20 0 0 := K 3 0 0 m1t3 m1t4
lemma m1t6 : M 3 2 4 1 1 0 2 1 20 0 0 := K 2 0 1 m1t5 (N 1 20 0 2 (U (V ob0)))
lemma m1t7 : M 4 2 4 1 1 2 2 1 19 0 0 := I 1 0 1 m1t2 m1t6
lemma m1t8 : M 4 6 4 1 6 2 10 1 19 0 0 := J 2 1 0 m1t7 (N 1 19 2 0 (U ois))
lemma m1t9 : M 6 6 4 2 5 3 14 1 17 0 0 := I 5 1 1 m1t1 m1t8
lemma m1ta : M 6 6 9 3 11 12 13 1 17 0 0 := K 13 2 1 m1t9 (N 1 17 0 4 (V (U o1mm)))
lemma m1tb : M 6 12 9 6 21 9 28 1 17 0 0 := J 9 3 3 m1ta (N 1 17 6 0 o1sp)
lemma m1tc : M 12 12 9 12 15 18 56 1 11 0 0 := I 15 6 6 m1su m1tb
lemma m1td : M 12 12 18 28 30 31 40 1 11 0 0 := K 40 12 16 m1tc (N 1 11 0 9 (U (V (U o1ta))))
lemma m1te : M 23 12 18 54 4 61 72 1 0 0 0 := I 4 26 28 m1sf m1td
lemma m1tf : M 2 1 4 0 0 2 1 1 0 13 0 := Q (by decide)
lemma m1tg : M 2 1 4 0 2 2 0 1 0 14 0 := Q (by decide)
lemma m1th : M 2 2 4 0 2 2 1 1 0 13 0 := J 2 0 0 m1tf m1tg
lemma m1ti : M 2 3 4 0 4 2 1 1 0 12 0 := J 2 0 0 msu m1th
lemma m1tj : M 5 3 4 1 3 3 5 1 0 12 0 := I 3 0 1 m1ti (N 1 2 12 0 (U oj5))
lemma m1tk : M 2 1 4 0 0 2 1 1 0 16 0 := Q (by decide)
lemma m1tl : M 2 1 4 0 2 2 0 1 0 17 0 := Q (by decide)
lemma m1tm : M 2 2 4 0 2 2 1 1 0 16 0 := J 2 0 0 m1tk m1tl
lemma m1tn : M 2 3 4 0 2 2 2 1 0 15 0 := J 2 0 0 mof m1tm
lemma m1to : M 5 3 4 0 2 4 8 1 0 15 0 := I 2 0 0 m1tn (N 1 2 15 0 oed)
lemma m1tp : M 5 6 4 1 5 3 13 1 0 12 0 := J 3 1 0 m1tj m1to
lemma m1tq : M 5 6 9 3 9 10 11 1 0 12 0 := K 11 1 2 m1tp (N 1 0 12 4 (V oh6))
lemma m1tr : M 11 6 9 6 6 23 26 1 0 12 0 := I 6 3 3 m1tq (N 1 5 12 0 o1sk)
lemma m1ts : M 2 1 2 0 0 0 1 1 0 18 0 := Q (by decide)
lemma m1tt : M 2 3 2 0 0 0 3 1 0 18 0 := J 0 0 0 m1ts m1nl
lemma m1tu : M 2 3 4 0 3 0 3 1 0 18 0 := K 3 0 0 m1tt (N 1 0 18 2 (V o1h))
lemma m1tv : M 5 3 4 1 2 6 4 1 0 18 0 := I 2 0 1 m1tu (N 1 2 18 0 o4l)
lemma m1tw : M 2 2 2 0 0 0 2 1 0 21 0 := I 0 0 0 m1nn (N 1 1 21 0 o1)
lemma m1tx : M 2 2 4 0 0 2 2 1 0 21 0 := K 2 0 0 m1tw (N 1 0 21 2 o2)
lemma m1ty : M 2 1 4 0 0 2 1 1 0 23 0 := Q (by decide)
lemma m1tz : M 2 1 4 0 2 2 0 1 0 24 0 := Q (by decide)
lemma m1u0 : M 2 2 4 0 2 2 1 1 0 23 0 := J 2 0 0 m1ty m1tz
lemma m1u1 : M 2 4 4 0 2 2 3 1 0 21 0 := J 2 0 0 m1tx m1u0
lemma m1u2 : M 5 4 4 1 1 6 8 1 0 21 0 := I 1 0 1 m1u1 (N 1 2 21 0 ox6)
lemma m1u3 : M 5 7 4 2 3 5 12 1 0 18 0 := J 5 1 1 m1tv m1u2
lemma m1u4 : M 5 7 9 4 13 10 10 1 0 18 0 := K 10 2 2 m1u3 (N 1 0 18 4 (V olv))
lemma m1u5 : M 11 7 9 8 9 21 26 1 0 18 0 := I 9 4 4 m1u4 (N 1 5 18 0 o1tg)
lemma m1u6 : M 11 13 9 14 15 15 52 1 0 12 0 := J 15 6 8 m1tr m1u5
lemma m1u7 : M 11 13 18 27 39 26 39 1 0 12 0 := K 39 14 13 m1u6 (N 1 0 12 9 (V (U o1tp)))
lemma m1u8 : M 23 13 18 61 5 54 76 1 0 12 0 := I 5 27 34 m1u7 (N 1 11 12 0 o1tz)
lemma m1u9 : M 23 25 18 115 9 0 148 1 0 0 0 := J 0 54 61 m1te m1u8
lemma m1ua : M 2 1 2 0 0 2 0 1 0 0 18 := Q (by decide)
lemma m1ub : M 2 1 2 0 0 2 0 1 0 1 18 := Q (by decide)
lemma m1uc : M 2 2 2 0 1 2 0 1 0 1 18 := J 2 0 0 m1ub (N 1 0 2 18 (U (V o6)))
lemma m1ud : M 2 3 2 0 1 2 0 1 0 0 18 := J 2 0 0 m1ua m1uc
lemma m1ue : M 1 3 3 0 3 0 0 1 0 0 20 := P (by decide)
lemma m1uf : M 2 3 3 0 3 2 0 1 0 0 20 := I 3 0 0 m1ue (N 1 1 0 20 (V of))
lemma m1ug : M 2 3 5 0 4 4 0 1 0 0 18 := K 0 0 0 m1ud m1uf
lemma m1uh : M 5 3 5 0 4 5 6 1 0 0 18 := I 4 0 0 m1ug (N 1 2 0 18 (U oe8))
lemma m1ui : M 5 6 5 0 7 5 15 1 0 0 18 := J 5 0 0 m1uh (N 1 0 3 18 (U ovw))
lemma m1uj : M 5 3 3 0 3 1 7 1 0 0 23 := I 3 0 0 m14k (N 1 2 0 23 (U o6a))
lemma m1uk : M 2 1 3 0 0 0 1 1 0 0 26 := Q (by decide)
lemma m1ul : M 2 2 1 0 1 0 1 1 0 1 26 := R (by decide)
lemma m1um : M 2 2 2 0 2 0 1 1 0 1 27 := I 2 0 0 m8p (N 1 1 1 27 o6)
lemma m1un : M 2 2 3 0 3 0 1 1 0 1 26 := K 1 0 0 m1ul m1um
lemma m1uo : M 2 3 3 0 3 0 2 1 0 0 26 := J 0 0 0 m1uk m1un
lemma m1up : M 5 3 3 3 0 0 4 1 0 0 26 := I 0 0 3 m1uo (N 1 2 0 26 o98)
lemma m1uq : M 5 3 6 3 3 1 4 1 0 0 23 := K 4 0 3 m1uj m1up
lemma m1ur : M 5 6 6 3 9 1 12 1 0 0 23 := J 1 3 0 m1uq (N 1 0 3 23 (U o12a))
lemma m1us : M 5 6 11 3 16 6 12 1 0 0 18 := K 12 0 3 m1ui m1ur
lemma m1ut : M 11 6 11 7 12 21 24 1 0 0 18 := I 12 3 4 m1us (N 1 5 0 18 o1u0)
lemma m1uu : M 11 12 11 14 23 14 51 1 0 0 18 := J 14 7 7 m1ut (N 1 0 6 18 (U o1u7))
lemma m1uv : M 2 1 3 0 0 3 0 1 0 0 29 := Q (by decide)
lemma m1uw : M 2 2 1 0 0 1 1 1 0 1 29 := R (by decide)
lemma m1ux : M 2 1 2 0 0 2 0 1 0 1 30 := Q (by decide)
lemma m1uy : M 2 2 2 1 0 1 0 1 0 1 30 := J 1 0 1 m1ux (N 1 0 2 30 (U o7))
lemma m1uz : M 2 2 3 1 0 2 0 1 0 1 29 := K 0 0 1 m1uw m1uy
lemma m1v0 : M 2 3 3 1 0 2 0 1 0 0 29 := J 2 0 1 m1uv m1uz
lemma m1v1 : M 5 3 3 1 0 5 5 1 0 0 29 := I 0 1 0 m1v0 (N 1 2 0 29 o6a)
lemma m1v2 : M 2 1 3 0 0 0 1 1 0 0 32 := Q (by decide)
lemma m1v3 : M 2 2 1 0 1 0 1 1 0 1 32 := R (by decide)
lemma m1v4 : M 1 2 2 0 2 0 0 1 0 1 33 := P (by decide)
lemma m1v5 : M 2 2 2 0 2 0 1 1 0 1 33 := I 2 0 0 m1v4 (N 1 1 1 33 o6)
lemma m1v6 : M 2 2 3 0 3 0 1 1 0 1 32 := K 1 0 0 m1v3 m1v5
lemma m1v7 : M 2 3 3 0 3 0 2 1 0 0 32 := J 0 0 0 m1v2 m1v6
lemma m1v8 : M 5 3 3 0 3 2 6 1 0 0 32 := I 3 0 0 m1v7 (N 1 2 0 32 (U o4h))
lemma m1v9 : M 5 3 6 1 3 7 5 1 0 0 29 := K 5 1 0 m1v1 m1v8
lemma m1va : M 5 6 6 1 9 7 11 1 0 0 29 := J 7 1 0 m1v9 (N 1 0 3 29 (U o1u8))
lemma m1vb : M 11 6 6 4 6 16 23 1 0 0 29 := I 6 1 3 m1va (N 1 5 0 29 ozl)
lemma m1vc : M 2 1 3 0 0 3 0 1 0 0 35 := Q (by decide)
lemma m1vd : M 2 2 1 0 0 1 1 1 0 1 35 := R (by decide)
lemma m1ve : M 2 1 2 0 0 2 0 1 0 1 36 := Q (by decide)
lemma m1vf : M 2 2 2 1 0 1 0 1 0 1 36 := J 1 0 1 m1ve (N 1 0 2 36 (U o7))
lemma m1vg : M 2 2 3 1 0 2 0 1 0 1 35 := K 0 0 1 m1vd m1vf
lemma m1vh : M 2 3 3 1 0 2 0 1 0 0 35 := J 2 0 1 m1vc m1vg
lemma m1vi : M 5 3 3 1 0 5 5 1 0 0 35 := I 0 1 0 m1vh (N 1 2 0 35 o6a)
lemma m1vj : M 2 1 3 0 0 0 1 1 0 0 38 := Q (by decide)
lemma m1vk : M 2 2 1 0 1 0 1 1 0 1 38 := R (by decide)
lemma m1vl : M 2 2 3 0 3 0 1 1 0 1 38 := K 1 0 0 m1vk m15q
lemma m1vm : M 2 3 3 0 3 0 2 1 0 0 38 := J 0 0 0 m1vj m1vl
lemma m1vn : M 5 3 3 0 3 2 6 1 0 0 38 := I 3 0 0 m1vm (N 1 2 0 38 (U o4h))
lemma m1vo : M 5 3 6 1 3 7 5 1 0 0 35 := K 5 1 0 m1vi m1vn
lemma m1vp : M 5 6 6 1 9 7 11 1 0 0 35 := J 7 1 0 m1vo (N 1 0 3 35 (U o1u8))
lemma m1vq : M 11 6 6 4 6 16 23 1 0 0 35 := I 6 1 3 m1vp (N 1 5 0 35 ozl)
lemma m1vr : M 11 6 12 8 12 32 19 1 0 0 29 := K 19 4 4 m1vb m1vq
lemma m1vs : M 11 12 12 15 15 25 50 1 0 0 29 := J 25 8 7 m1vr (N 1 0 6 29 (U o1um))
lemma m1vt : M 11 12 23 29 38 39 36 1 0 0 18 := K 36 14 15 m1uu m1vs
lemma m1vu : M 23 12 23 60 7 88 75 1 0 0 18 := I 7 29 31 m1vt (N 1 11 0 18 o1v3)
lemma m1vv : M 23 25 23 148 14 0 115 1 0 0 18 := J 0 60 88 m1vu (N 1 0 12 18 (U o1wl))
lemma m1vw : M 23 25 41 263 23 0 0 1 0 0 0 := K 0 115 148 m1u9 m1vv
lemma m1vx : M 2 3 2 0 0 0 3 0 0 0 0 := J 0 0 0 mlq (N 0 0 2 0 (U o1))
lemma m1vy : M 2 3 5 1 0 2 2 0 0 0 0 := K 2 0 1 m1vx (N 0 0 0 2 ojo)
lemma m1vz : M 2 6 5 1 3 2 5 0 0 0 0 := J 2 1 0 m1vy (N 0 0 3 0 o1wm)
lemma m1w0 : M 2 6 10 2 9 4 4 0 0 0 0 := K 4 1 1 m1vz (N 0 0 0 5 (V o1i9))
lemma m1w1 : M 2 12 10 3 26 3 8 0 0 0 0 := J 3 2 1 m1w0 (N 0 0 6 0 o1wo)
lemma m1w2 : M 2 12 20 5 67 5 6 0 0 0 0 := K 6 3 2 m1w1 (N 0 0 0 10 (V o1wt))
lemma m1w3 : M 2 25 20 10 142 0 13 0 0 0 0 := J 0 5 5 m1w2 (N 0 0 12 0 o1x1)
lemma m1w4 : M 2 25 41 23 263 0 0 0 0 0 0 := K 0 10 13 m1w3 (N 0 0 0 20 (V o1xg))
lemma leaf106 : Aug 25 25 41 288 0 0 0 := (combine (by decide) m1vw m1w4)
lemma o1xh : Aug 4 4 5 0 3 12 4 := Z 4 0 0 (V (U o2w)) (V (U o1z))
lemma o1xi : Aug 4 5 7 0 21 7 3 := Z 3 0 0 (V (U ofe)) (V (U o1xh))
lemma o1xj : Aug 5 7 9 1 12 8 20 := Z 20 0 1 (V (U o1xi)) (V o4o)
lemma o1xk : Aug 4 5 6 1 15 1 7 := Z 7 0 1 (V (U ol8)) (V (U o2s))
lemma o1xl : Aug 5 6 9 3 9 9 13 := Z 13 1 2 (V (U o1xk)) (V o13v)
lemma o1xm : Aug 4 7 9 5 20 4 6 := Z 6 2 3 (V o1jg) (V o16k)
lemma o1xn : Aug 4 5 7 3 7 7 5 := Z 5 1 2 (V (U o1e)) (V o6h)
lemma o1xo : Aug 5 7 9 6 19 10 4 := Z 4 3 3 (V (U o1xn)) (V (U o48))
lemma o1xp : Aug 7 9 9 11 14 10 14 := Z 14 5 6 (V (U o1xm)) (V (U o1xo))
lemma o1xq : Aug 4 5 6 4 9 4 2 := Z 2 2 2 (V (U oe1)) (V (U op6))
lemma o1xr : Aug 5 5 6 2 11 11 2 := Z 2 1 1 (U (V (U orb))) (V (U orb))
lemma o1xs : Aug 5 6 9 6 15 4 7 := Z 7 4 2 (V (U o1xq)) (V o1xr)
lemma o1xt : Aug 4 5 7 1 11 8 6 := Z 6 0 1 (V (U odv)) (V o2l)
lemma o1xu : Aug 5 5 7 1 7 18 5 := Z 5 1 0 (V (U of2)) (V o56)
lemma o1xv : Aug 5 7 9 2 15 7 17 := Z 17 1 1 (V (U oy4)) (V o1xu)
lemma o1xw : Aug 4 6 9 3 18 8 5 := Z 5 1 2 (V (U o113)) (V oyz)
lemma o1xx : Aug 5 6 9 3 18 12 6 := Z 6 1 2 (V (U odo)) (V (U o1js))
lemma o1xy : Aug 6 9 9 6 20 11 15 := Z 15 3 3 (V (U o1xw)) (V (U o1xx))
lemma o1xz : Aug 4 5 7 1 13 5 7 := Z 7 0 1 (V (U ol8)) (V o5r)
lemma o1y0 : Aug 4 7 9 2 24 12 4 := Z 4 1 1 (V (U odh)) (V o1xz)
lemma o1y1 : Aug 4 5 7 1 11 11 4 := Z 4 0 1 (V (U o1td)) (V (U o5r))
lemma o1y2 : Aug 5 7 9 3 23 9 9 := Z 9 1 2 (V (U o1y1)) (V (U olv))
lemma o1y3 : Aug 7 9 9 5 21 13 21 := Z 21 2 3 (V (U o1y0)) (V (U o1y2))
lemma o1y4 : Aug 9 9 13 11 24 36 15 := Z 15 6 5 (V (U o1xy)) (V (U o1y3))
lemma o1y5 : Aug 3 4 4 2 2 3 3 := Z 3 0 2 (V (U ol)) (V (U o37))
lemma o1y6 : Aug 5 6 9 5 15 10 5 := Z 5 2 3 (V (U o1qz)) (V o1dr)
lemma o1y7 : Aug 4 4 7 0 4 17 4 := Z 4 0 0 (V (U odi)) (V oly)
lemma o1y8 : Aug 4 7 9 1 29 13 3 := Z 3 0 1 (V (U o1y7)) (V onf)
lemma o1y9 : Aug 5 7 9 2 28 8 9 := Z 9 1 1 (V (U och)) (V (U o6v))
lemma o1ya : Aug 7 9 9 3 21 12 27 := Z 27 1 2 (V (U o1y8)) (V (U o1y9))
lemma o1yb : Aug 4 6 9 3 18 11 3 := Z 3 1 2 (V (U o8x)) (V o12o)
lemma o1yc : Aug 6 9 9 9 15 10 12 := Z 12 3 6 (V (U o1yb)) (V (U o1xs))
lemma o1yd : Aug 4 7 9 1 28 11 5 := Z 5 0 1 (V (U o156)) (V o1xz)
lemma o1ye : Aug 5 7 9 2 27 10 8 := Z 8 1 1 (V (U o1j6)) (V (U ojb))
lemma o1yf : Aug 7 9 9 3 21 13 26 := Z 26 1 2 (V (U o1yd)) (V (U o1ye))
lemma o1yg : Aug 9 9 13 12 25 36 12 := Z 12 9 3 (U (V (U o1yc))) (V (U o1yf))
lemma o1yh : Aug 9 13 18 24 50 24 24 := Z 24 12 12 (V o1yg) (V o1yg)
lemma o1yi : Aug 5 6 8 2 12 15 7 := Z 7 0 2 (V (U or5)) (V (U o102))
lemma o1yj : Aug 4 4 7 1 4 12 5 := Z 5 1 0 (V (U op)) (V olz)
lemma o1yk : Aug 4 7 8 2 24 10 3 := Z 3 1 1 (V (U o1yj)) (V (U o1yj))
lemma o1yl : Aug 7 8 9 5 19 9 21 := Z 21 2 3 (V (U o1yk)) (V (U od9))
lemma o1ym : Aug 4 7 9 2 28 11 3 := Z 3 1 1 (V (U o1yj)) (V o1r6)
lemma o1yn : Aug 7 9 9 4 19 12 26 := Z 26 2 2 (V (U o1ym)) (V (U o1y9))
lemma o1yo : Aug 4 6 8 2 22 4 6 := Z 6 1 1 (V (U o15v)) (V (U o15v))
lemma o1yp : Aug 5 6 8 2 22 8 6 := Z 6 1 1 (V (U ocw)) (V (U ocw))
lemma o1yq : Aug 6 8 9 4 12 12 20 := Z 20 2 2 (V (U o1yo)) (V (U o1yp))
lemma o1yr : Aug 4 4 7 1 11 12 1 := Z 1 0 1 (U (V (U o4q))) o6g
lemma o1ys : Aug 4 7 8 2 22 2 11 := Z 11 1 1 (V o1yr) (V o1yr)
lemma o1yt : Aug 5 7 8 2 22 10 8 := Z 8 1 1 (V (U o1j6)) (V (U o1j6))
lemma o1yu : Aug 7 8 9 4 12 19 20 := Z 20 2 2 (V (U o1ys)) (V (U o1yt))
lemma o1yv : Aug 8 9 13 8 31 40 8 := Z 8 4 4 (V (U o1yq)) (V (U o1yu))
lemma o1yw : Aug 4 6 9 5 14 8 3 := Z 3 2 3 (V o15j) (V ove)
lemma o1yx : Aug 6 9 9 9 18 10 10 := Z 10 5 4 (V (U o1yw)) (V (U o1k8))
lemma o1yy : Aug 4 7 9 4 20 4 8 := Z 8 2 2 (V o1em) (V oer)
lemma o1yz : Aug 4 5 5 1 12 3 5 := Y 3 0 1 (U om1) (U oby)
lemma o1z0 : Aug 5 5 7 3 5 7 10 := Z 10 2 1 (V (U osl)) (V (U o1yz))
lemma o1z1 : Aug 5 7 9 5 19 14 3 := Z 3 2 3 (V (U obx)) (V (U o1z0))
lemma o1z2 : Aug 7 9 9 9 18 11 15 := Z 15 4 5 (V (U o1yy)) (V (U o1z1))
lemma o1z3 : Aug 9 9 13 18 21 25 9 := Z 9 9 9 (V (U o1yx)) (V (U o1z2))
lemma o1z4 : Aug 9 13 17 26 65 17 13 := Z 13 8 18 (V (U o1yv)) (V (U o1z3))
lemma o1z5 : Aug 5 6 8 2 18 14 4 := Z 4 1 1 (V (U ocd)) (V (U ocd))
lemma o1z6 : Aug 6 8 9 4 22 9 16 := Z 16 2 2 (V (U oe0)) (V (U o1z5))
lemma o1z7 : Aug 4 4 7 1 7 9 5 := Z 5 1 0 (V (U o2k)) o1k9
lemma o1z8 : Aug 4 7 8 2 18 10 6 := Z 6 1 1 (V (U o1z7)) (V (U o1z7))
lemma o1z9 : Aug 5 7 8 3 17 11 8 := Z 8 1 2 (V (U o199)) (V (U oci))
lemma o1za : Aug 7 8 9 5 21 14 15 := Z 15 2 3 (V (U o1z8)) (V (U o1z9))
lemma o1zb : Aug 8 9 13 9 23 31 17 := Z 17 4 5 (V (U o1z6)) (V (U o1za))
lemma o1zc : Aug 4 6 9 3 21 9 3 := Z 3 1 2 (V (U o8x)) (V owe)
lemma o1zd : Aug 5 6 9 3 21 8 7 := Z 7 1 2 (V (U ogv)) (V (U o13v))
lemma o1ze : Aug 6 9 9 6 17 10 18 := Z 18 3 3 (V (U o1zc)) (V (U o1zd))
lemma o1zf : Aug 9 9 13 10 22 44 13 := Z 13 6 4 (V (U o1ze)) (V (U o1yn))
lemma o1zg : Aug 9 13 17 19 75 30 13 := Z 13 9 10 (V (U o1zb)) (V (U o1zf))
lemma o1zh : Aug 6 8 9 5 12 15 15 := Z 15 2 3 (V (U o17m)) (V (U o1r0))
lemma o1zi : Aug 4 7 8 2 25 6 6 := Z 6 1 1 (V (U o1z7)) (V (U on0))
lemma o1zj : Aug 7 8 9 5 12 14 22 := Z 22 2 3 (V (U o1zi)) (V (U ocj))
lemma o1zk : Aug 8 9 13 10 29 37 7 := Z 7 5 5 (V (U o1zh)) (V (U o1zj))
lemma o1zl : Aug 4 6 9 4 16 8 4 := Z 4 2 2 (V o15j) (V oyz)
lemma o1zm : Aug 5 5 6 3 9 9 3 := Z 3 1 2 (V (U of2)) (V (U o1h1))
lemma o1zn : Aug 5 6 9 5 15 7 7 := Z 7 2 3 (V (U oyz)) (V o1zm)
lemma o1zo : Aug 6 9 9 9 15 11 11 := Z 11 4 5 (V (U o1zl)) (V (U o1zn))
lemma o1zp : Aug 3 4 4 1 4 3 4 := X 4 0 1 o5a (V o8v)
lemma o1zq : Aug 4 4 7 1 8 10 4 := Z 4 1 0 (V (U o1zp)) (V o112)
lemma o1zr : Aug 4 7 9 3 24 7 6 := Z 6 1 2 (V (U o1zq)) (V o5s)
lemma o1zs : Aug 5 7 9 4 23 10 6 := Z 6 2 2 (V (U odx)) (V (U o63))
lemma o1zt : Aug 7 9 9 7 17 12 20 := Z 20 3 4 (V (U o1zr)) (V (U o1zs))
lemma o1zu : Aug 9 9 13 16 23 31 8 := Z 8 9 7 (V (U o1zo)) (V (U o1zt))
lemma o1zv : Aug 9 13 17 26 68 15 13 := Z 13 10 16 (V (U o1zk)) (V (U o1zu))
lemma o1zw : Aug 13 17 18 45 45 26 49 := Z 49 19 26 (V (U o1zg)) (V (U o1zv))
lemma o1zx : Aug 4 6 8 2 16 8 6 := Z 6 1 1 (V (U o113)) (V (U o113))
lemma o1zy : Aug 6 8 9 5 15 15 13 := Z 13 2 3 (V (U o1zx)) (V (U o1o0))
lemma o1zz : Aug 4 7 8 2 28 10 1 := Z 1 1 1 (V (U o1f6)) (V (U o1f6))
lemma o200 : Aug 4 5 7 2 8 16 0 := Z 0 2 0 (V (U opx)) (V (U o1lw))
lemma o201 : Aug 5 7 8 3 27 5 7 := Z 7 1 2 (V (U o1j6)) (V (U o200))
lemma o202 : Aug 7 8 9 5 15 8 25 := Z 25 2 3 (V (U o1zz)) (V (U o201))
lemma o203 : Aug 8 9 13 10 23 38 10 := Z 10 5 5 (V (U o1zy)) (V (U o202))
lemma o204 : Aug 4 4 6 0 4 11 6 := Z 6 0 0 (V (U oi)) (V o8p)
lemma o205 : Aug 4 6 9 1 22 14 3 := Z 3 0 1 (V (U o204)) (V o9w)
lemma o206 : Aug 6 9 9 3 25 10 20 := Z 20 1 2 (V (U o205)) (V (U o1af))
lemma o207 : Aug 4 4 7 2 5 6 6 := Z 6 0 2 (V (U o1o)) (U ok2)
lemma o208 : Aug 4 7 9 4 19 11 3 := Z 3 2 2 (V (U o207)) (V o5m)
lemma o209 : Aug 5 7 9 4 19 9 9 := Z 9 2 2 (V (U o2m)) (V oq4)
lemma o20a : Aug 7 9 9 8 20 12 15 := Z 15 4 4 (V (U o208)) (V (U o209))
lemma o20b : Aug 9 9 13 11 22 35 17 := Z 17 3 8 (V (U o206)) (V (U o20a))
lemma o20c : Aug 9 13 17 21 73 27 12 := Z 12 10 11 (V (U o203)) (V (U o20b))
lemma o20d : Aug 4 6 8 2 14 8 7 := Z 7 1 1 (V o113) (V o113)
lemma o20e : Aug 6 8 9 5 18 15 11 := Z 11 2 3 (V (U o20d)) (V (U o1gf))
lemma o20f : Aug 4 4 7 1 9 14 1 := Z 1 0 1 (U (V (U o4q))) o67
lemma o20g : Aug 4 7 8 3 24 3 7 := Z 7 1 2 (V (U o20f)) (V (U o1em))
lemma o20h : Aug 7 8 9 6 17 8 21 := Z 21 3 3 (V (U o20g)) (V (U ocq))
lemma o20i : Aug 8 9 13 11 23 32 12 := Z 12 5 6 (V (U o20e)) (V (U o20h))
lemma o20j : Aug 9 9 13 12 22 39 12 := Z 12 9 3 (V (U o1yc)) (V (U o1ya))
lemma o20k : Aug 9 13 17 23 71 24 11 := Z 11 11 12 (V (U o20i)) (V (U o20j))
lemma o20l : Aug 13 17 18 44 51 23 50 := Z 50 21 23 (V (U o20c)) (V (U o20k))
lemma o20m : Aug 4 6 8 2 20 8 4 := Z 4 1 1 (V (U o8x)) (V (U o8x))
lemma o20n : Aug 6 8 9 4 19 9 18 := Z 18 2 2 (V (U o20m)) (V (U o1nf))
lemma o20o : Aug 4 4 7 1 8 8 5 := Z 5 1 0 (V (U o2k)) o112
lemma o20p : Aug 4 4 7 1 8 15 1 := Z 1 0 1 (V (U o4q)) o67
lemma o20q : Aug 4 7 8 2 23 6 7 := Z 7 1 1 (V o20o) (V (U o20p))
lemma o20r : Aug 7 8 9 5 18 11 20 := Z 20 2 3 (V (U o20q)) (V (U oey))
lemma o20s : Aug 8 9 13 9 20 38 14 := Z 14 4 5 (V (U o20n)) (V (U o20r))
lemma o20t : Aug 4 6 9 2 17 13 4 := Z 4 1 1 (V (U o8q)) (V oyv)
lemma o20u : Aug 6 9 9 6 26 9 13 := Z 13 2 4 (V (U o20t)) (V (U o1k0))
lemma o20v : Aug 4 7 9 2 23 10 6 := Z 6 1 1 (V (U o1z7)) (V o5j)
lemma o20w : Aug 4 5 7 1 5 10 8 := Z 8 1 0 (V (U o46)) (V o3g)
lemma o20x : Aug 5 7 9 2 23 18 4 := Z 4 1 1 (V (U o20w)) (V (U ojg))
lemma o20y : Aug 7 9 9 4 28 10 21 := Z 21 2 2 (V (U o20v)) (V (U o20x))
lemma o20z : Aug 9 9 13 10 19 34 22 := Z 22 6 4 (V (U o20u)) (V (U o20y))
lemma o210 : Aug 9 13 17 19 72 36 10 := Z 10 9 10 (V (U o20s)) (V (U o20z))
lemma o211 : Aug 5 6 8 3 19 5 8 := Z 8 1 2 (V (U o1lr)) (V (U o10r))
lemma o212 : Aug 6 8 9 6 11 12 16 := Z 16 3 3 (V (U or1)) (V (U o211))
lemma o213 : Aug 4 7 8 3 20 3 9 := Z 9 1 2 (V (U o1yr)) (V o1em)
lemma o214 : Aug 5 7 8 4 19 7 8 := Z 8 2 2 (V (U on1)) (V (U onp))
lemma o215 : Aug 7 8 9 7 10 17 16 := Z 16 3 4 (V (U o213)) (V (U o214))
lemma o216 : Aug 8 9 13 13 29 32 4 := Z 4 6 7 (V (U o212)) (V (U o215))
lemma o217 : Aug 4 6 9 4 19 6 4 := Z 4 2 2 (V (U o1iz)) (V oyz)
lemma o218 : Aug 6 9 9 6 17 11 17 := Z 17 4 2 (V (U o217)) (V (U o1af))
lemma o219 : Aug 4 4 5 3 2 6 3 := Z 3 2 1 (V (U ok4)) (V (U o7r))
lemma o21a : Aug 4 5 7 4 8 9 1 := Z 1 1 3 (V (U oca)) (V (U o219))
lemma o21b : Aug 5 5 7 4 8 8 5 := Z 5 1 3 (V (U o3k)) (U (V (U o1be)))
lemma o21c : Aug 5 7 9 8 17 6 4 := Z 4 4 4 (V (U o21a)) (V o21b)
lemma o21d : Aug 7 9 9 13 10 10 12 := Z 12 5 8 (V (U o1xm)) (V (U o21c))
lemma o21e : Aug 9 9 13 19 23 27 4 := Z 4 6 13 (V (U o218)) (U (V (U o21d)))
lemma o21f : Aug 9 13 17 32 59 8 10 := Z 10 13 19 (V (U o216)) (V (U o21e))
lemma o21g : Aug 13 17 18 51 44 20 40 := Z 40 19 32 (V (U o210)) (V (U o21f))
lemma o21h : Aug 17 18 26 95 43 90 0 := Z 0 44 51 (V (U o20l)) (V (U o21g))
lemma m1w5 : M 1 2 4 0 0 0 0 1 0 0 0 := P (by decide)
lemma m1w6 : M 3 2 1 0 0 0 3 1 1 0 0 := R (by decide)
lemma m1w7 : M 3 2 1 0 0 0 3 1 1 0 1 := R (by decide)
lemma m1w8 : M 3 2 2 0 0 0 3 1 1 0 0 := K 3 0 0 m1w6 m1w7
lemma m1w9 : M 3 2 4 0 0 3 3 1 1 0 0 := K 3 0 0 m1w8 (N 1 1 0 2 (U (V o1h)))
lemma m1wa : M 4 2 4 0 0 3 3 1 0 0 0 := I 0 0 0 m1w5 m1w9
lemma m1wb : M 2 1 4 1 0 1 0 1 0 2 0 := Q (by decide)
lemma m1wc : M 2 2 4 1 2 1 0 1 0 2 0 := J 1 1 0 m1wb m59
lemma m1wd : M 2 2 2 0 0 2 0 1 0 4 0 := I 0 0 0 m5a (N 1 1 4 0 (V o1))
lemma m1we : M 2 2 4 0 4 2 0 1 0 4 0 := K 0 0 0 m1wd (N 1 0 4 2 (U (V o3o)))
lemma m1wf : M 2 4 4 1 6 1 0 1 0 2 0 := J 1 1 0 m1wc m1we
lemma m1wg : M 4 4 4 2 5 1 3 1 0 2 0 := I 5 1 1 m1wf (N 1 2 2 0 oet)
lemma m1wh : M 4 6 4 2 5 1 6 1 0 0 0 := J 1 0 2 m1wa m1wg
lemma m1wi : M 4 1 2 0 0 2 2 1 0 0 4 := Q (by decide)
lemma m1wj : M 4 2 2 0 1 2 3 1 0 1 4 := I 1 0 0 m1cn (N 1 2 1 4 o9)
lemma m1wk : M 4 3 2 0 1 2 5 1 0 0 4 := J 2 0 0 m1wi m1wj
lemma m1wl : M 4 1 3 0 0 3 2 1 0 0 6 := Q (by decide)
lemma m1wm : M 2 2 1 0 0 1 1 1 0 1 6 := R (by decide)
lemma m1wn : M 2 2 2 1 1 0 0 1 0 1 7 := I 1 0 1 m1ql (N 1 1 1 7 o7)
lemma m1wo : M 2 2 3 1 1 1 0 1 0 1 6 := K 0 0 1 m1wm m1wn
lemma m1wp : M 4 2 3 1 1 2 2 1 0 1 6 := I 1 1 0 m1wo (N 1 2 1 6 (U ot))
lemma m1wq : M 4 3 3 1 1 2 4 1 0 0 6 := J 2 0 1 m1wl m1wp
lemma m1wr : M 4 3 5 1 2 4 4 1 0 0 4 := K 4 0 1 m1wk m1wq
lemma m1ws : M 4 6 5 2 9 3 6 1 0 0 4 := J 3 1 1 m1wr (N 1 0 3 4 (U o5q))
lemma m1wt : M 4 6 9 4 14 4 4 1 0 0 0 := K 4 2 2 m1wh m1ws
lemma m1wu : M 2 1 2 0 1 0 0 1 4 0 0 := Q (by decide)
lemma m1wv : M 1 2 2 0 1 0 1 1 4 1 0 := P (by decide)
lemma m1ww : M 1 2 2 0 1 0 1 1 5 1 0 := P (by decide)
lemma m1wx : M 2 2 2 0 1 0 2 1 4 1 0 := I 1 0 0 m1wv m1ww
lemma m1wy : M 2 3 2 0 2 0 2 1 4 0 0 := J 0 0 0 m1wu m1wx
lemma m1wz : M 2 3 4 1 3 1 1 1 4 0 0 := K 1 0 1 m1wy (N 1 4 0 2 (V ob))
lemma m1x0 : M 1 3 2 0 2 0 1 1 6 0 0 := P (by decide)
lemma m1x1 : M 3 3 2 0 2 0 3 1 6 0 0 := I 2 0 0 m1x0 m19
lemma m1x2 : M 3 3 4 0 4 2 3 1 6 0 0 := K 3 0 0 m1x1 (N 1 6 0 2 (V (U og)))
lemma m1x3 : M 5 3 4 1 3 3 4 1 4 0 0 := I 3 1 0 m1wz m1x2
lemma m1x4 : M 5 6 4 2 8 2 8 1 4 0 0 := J 2 1 1 m1x3 (N 1 4 3 0 (U (V oby)))
lemma m1x5 : M 5 6 9 5 13 10 5 1 4 0 0 := K 5 2 3 m1x4 (N 1 4 0 4 (V o1dr))
lemma m1x6 : M 9 6 9 9 9 14 9 1 0 0 0 := I 9 4 5 m1wt m1x5
lemma m1x7 : M 2 1 4 0 0 2 1 1 0 6 0 := Q (by decide)
lemma m1x8 : M 2 3 4 0 2 2 2 1 0 6 0 := J 2 0 0 m1x7 m1rf
lemma m1x9 : M 4 3 4 0 2 6 4 1 0 6 0 := I 2 0 0 m1x8 (N 1 2 6 0 o27)
lemma m1xa : M 2 2 4 0 0 2 2 1 0 9 0 := K 2 0 0 m62 (N 1 0 9 2 o2)
lemma m1xb : M 2 4 4 0 2 2 3 1 0 9 0 := J 2 0 0 m1xa m1nb
lemma m1xc : M 4 4 4 0 2 6 6 1 0 9 0 := I 2 0 0 m1xb (N 1 2 9 0 (V o4q))
lemma m1xd : M 4 7 4 0 4 6 10 1 0 6 0 := J 6 0 0 m1x9 m1xc
lemma m1xe : M 4 7 9 1 12 13 9 1 0 6 0 := K 9 0 1 m1xd (N 1 0 6 4 (V od7))
lemma m1xf : M 9 7 9 2 11 21 29 1 0 6 0 := I 11 1 1 m1xe (N 1 4 6 0 o1xj)
lemma m1xg : M 9 13 9 11 20 12 38 1 0 0 0 := J 12 9 2 m1x6 m1xf
lemma m1xh : M 1 2 4 0 0 0 0 1 0 0 9 := P (by decide)
lemma m1xi : M 4 2 4 0 0 6 3 1 0 0 9 := I 0 0 0 m1xh (N 1 1 0 9 (U o1i))
lemma m1xj : M 4 6 4 0 5 6 8 1 0 0 9 := J 6 0 0 m1xi (N 1 0 2 9 (V o112))
lemma m1xk : M 4 2 2 0 0 3 3 1 0 0 13 := I 0 0 0 m21 (N 1 1 0 13 (U (V o1h)))
lemma m1xl : M 4 4 2 0 1 3 6 1 0 0 13 := J 3 0 0 m1xk (N 1 0 2 13 (U (V o3c)))
lemma m1xm : M 2 4 1 0 0 1 2 1 0 0 15 := R (by decide)
lemma m1xn : M 2 4 3 0 2 2 2 1 0 0 15 := K 2 0 0 m1xm mg4
lemma m1xo : M 4 4 3 0 2 4 6 1 0 0 15 := I 2 0 0 m1xn (N 1 2 0 15 (V o27))
lemma m1xp : M 4 4 5 0 3 7 6 1 0 0 13 := K 6 0 0 m1xl m1xo
lemma m1xq : M 4 6 5 0 7 7 8 1 0 0 13 := J 7 0 0 m1xp (N 1 0 4 13 (U o5t))
lemma m1xr : M 4 6 9 0 12 13 8 1 0 0 9 := K 8 0 0 m1xj m1xq
lemma m1xs : M 9 6 9 3 9 22 21 1 0 0 9 := I 9 0 3 m1xr (N 1 4 0 9 o1xl)
lemma m1xt : M 9 13 9 14 19 11 35 1 0 0 9 := J 11 3 11 m1xs (N 1 0 6 9 (U o1xp))
lemma m1xu : M 9 13 18 25 39 23 24 1 0 0 0 := K 24 11 14 m1xg m1xt
lemma m1xv : M 2 2 4 1 1 0 1 1 0 13 0 := K 1 0 1 msw (N 1 0 13 2 (U o8))
lemma m1xw : M 4 2 4 1 1 4 2 1 0 13 0 := I 1 1 0 m1xv (N 1 2 13 0 o5)
lemma m1xx : M 2 2 2 0 0 2 0 1 0 17 0 := I 0 0 0 m140 (N 1 1 17 0 (V o1))
lemma m1xy : M 2 2 4 0 4 2 0 1 0 17 0 := K 0 0 0 m1xx (N 1 0 17 2 (U (V o3o)))
lemma m1xz : M 2 4 4 0 6 2 1 1 0 15 0 := J 2 0 0 mog m1xy
lemma m1y0 : M 4 4 4 0 6 5 3 1 0 15 0 := I 6 0 0 m1xz (N 1 2 15 0 (V o2j))
lemma m1y1 : M 4 6 4 1 7 4 5 1 0 13 0 := J 4 1 0 m1xw m1y0
lemma m1y2 : M 4 6 9 3 18 9 3 1 0 13 0 := K 3 1 2 m1y1 (N 1 0 13 4 (V owe))
lemma m1y3 : M 9 6 9 9 12 13 10 1 0 13 0 := I 12 3 6 m1y2 (N 1 4 13 0 o1xs)
lemma m1y4 : M 2 1 4 0 0 2 1 1 0 19 0 := Q (by decide)
lemma m1y5 : M 2 3 4 0 2 2 2 1 0 19 0 := J 2 0 0 m1y4 m1ds
lemma m1y6 : M 4 3 4 0 2 6 4 1 0 19 0 := I 2 0 0 m1y5 (N 1 2 19 0 o27)
lemma m1y7 : M 2 1 4 0 0 2 1 1 0 22 0 := Q (by decide)
lemma m1y8 : M 2 1 4 0 2 2 0 1 0 23 0 := Q (by decide)
lemma m1y9 : M 2 2 4 0 2 2 1 1 0 22 0 := J 2 0 0 m1y7 m1y8
lemma m1ya : M 4 2 4 0 2 6 2 1 0 22 0 := I 2 0 0 m1y9 (N 1 2 22 0 o5)
lemma m1yb : M 1 2 2 0 0 0 0 1 0 24 0 := P (by decide)
lemma m1yc : M 4 2 2 0 0 3 3 1 0 24 0 := I 0 0 0 m1yb (N 1 1 24 0 (U (V o1h)))
lemma m1yd : M 4 2 4 0 1 6 3 1 0 24 0 := K 3 0 0 m1yc (N 1 0 24 2 (U (V o3c)))
lemma m1ye : M 4 4 4 0 3 6 5 1 0 22 0 := J 6 0 0 m1ya m1yd
lemma m1yf : M 4 7 4 0 5 6 9 1 0 19 0 := J 6 0 0 m1y6 m1ye
lemma m1yg : M 4 7 9 1 16 12 8 1 0 19 0 := K 8 0 1 m1yf (N 1 0 19 4 (V o1xt))
lemma m1yh : M 9 7 9 3 14 19 25 1 0 19 0 := I 14 1 2 m1yg (N 1 4 19 0 o1xv)
lemma m1yi : M 9 13 9 12 26 10 35 1 0 13 0 := J 10 9 3 m1y3 m1yh
lemma m1yj : M 9 13 18 23 50 25 24 1 0 13 0 := K 24 12 11 m1yi (N 1 0 13 9 (V o1y4))
lemma m1yk : M 9 26 18 48 89 0 48 1 0 0 0 := J 0 25 23 m1xu m1yj
lemma m1yl : M 2 1 2 0 0 0 1 1 0 0 18 := Q (by decide)
lemma m1ym : M 2 2 2 0 2 0 1 1 0 1 18 := I 2 0 0 m70 (N 1 1 1 18 o6)
lemma m1yn : M 2 3 2 0 2 0 2 1 0 0 18 := J 0 0 0 m1yl m1ym
lemma m1yo : M 2 1 2 0 0 0 1 1 0 0 20 := Q (by decide)
lemma m1yp : M 2 3 2 0 2 0 2 1 0 0 20 := J 0 0 0 m1yo m1od
lemma m1yq : M 2 3 4 0 4 0 2 1 0 0 18 := K 2 0 0 m1yn m1yp
lemma m1yr : M 4 3 4 0 4 4 3 1 0 0 18 := I 4 0 0 m1yq (N 1 2 0 18 o1n)
lemma m1ys : M 4 6 4 2 7 2 6 1 0 0 18 := J 2 0 2 m1yr (N 1 0 3 18 (U o1y5))
lemma m1yt : M 2 2 1 0 1 0 1 1 0 1 22 := R (by decide)
lemma m1yu : M 2 2 1 0 0 1 1 1 0 1 23 := R (by decide)
lemma m1yv : M 2 2 2 0 1 1 1 1 0 1 22 := K 1 0 0 m1yt m1yu
lemma m1yw : M 4 2 2 0 1 2 3 1 0 1 22 := I 1 0 0 m1yv (N 1 2 1 22 o9)
lemma m1yx : M 4 3 2 0 1 2 5 1 0 0 22 := J 2 0 0 mv5 m1yw
lemma m1yy : M 4 1 3 0 0 3 2 1 0 0 24 := Q (by decide)
lemma m1yz : M 2 2 1 0 0 1 1 1 0 1 24 := R (by decide)
lemma m1z0 : M 1 2 2 0 2 0 0 1 0 1 25 := P (by decide)
lemma m1z1 : M 2 2 2 1 1 0 0 1 0 1 25 := I 1 0 1 m1z0 (N 1 1 1 25 o7)
lemma m1z2 : M 2 2 3 1 1 1 0 1 0 1 24 := K 0 0 1 m1yz m1z1
lemma m1z3 : M 4 2 3 1 1 2 2 1 0 1 24 := I 1 1 0 m1z2 (N 1 2 1 24 (U ot))
lemma m1z4 : M 4 3 3 1 1 2 4 1 0 0 24 := J 2 0 1 m1yy m1z3
lemma m1z5 : M 4 3 5 1 2 4 4 1 0 0 22 := K 4 0 1 m1yx m1z4
lemma m1z6 : M 4 6 5 2 9 3 6 1 0 0 22 := J 3 1 1 m1z5 (N 1 0 3 22 (U o5q))
lemma m1z7 : M 4 6 9 4 16 5 4 1 0 0 18 := K 4 2 2 m1ys m1z6
lemma m1z8 : M 9 6 9 9 11 15 9 1 0 0 18 := I 11 4 5 m1z7 (N 1 4 0 18 o1y6)
lemma m1z9 : M 9 13 9 12 23 12 36 1 0 0 18 := J 12 9 3 m1z8 (N 1 0 6 18 (U o1ya))
lemma m1za : M 2 1 2 0 0 0 1 1 0 0 27 := Q (by decide)
lemma m1zb : M 2 3 2 0 2 0 2 1 0 0 27 := J 0 0 0 m1za m1um
lemma m1zc : M 2 1 2 0 0 0 1 1 0 0 29 := Q (by decide)
lemma m1zd : M 2 3 2 0 2 0 2 1 0 0 29 := J 0 0 0 m1zc m14w
lemma m1ze : M 2 3 4 0 4 0 2 1 0 0 27 := K 2 0 0 m1zb m1zd
lemma m1zf : M 4 3 4 0 4 4 3 1 0 0 27 := I 4 0 0 m1ze (N 1 2 0 27 o1n)
lemma m1zg : M 4 6 4 2 7 2 6 1 0 0 27 := J 2 0 2 m1zf (N 1 0 3 27 (U o1y5))
lemma m1zh : M 4 1 2 0 0 2 2 1 0 0 31 := Q (by decide)
lemma m1zi : M 2 2 1 0 0 1 1 1 0 1 32 := R (by decide)
lemma m1zj : M 2 2 2 0 1 1 1 1 0 1 31 := K 1 0 0 m96 m1zi
lemma m1zk : M 4 2 2 0 1 2 3 1 0 1 31 := I 1 0 0 m1zj (N 1 2 1 31 o9)
lemma m1zl : M 4 3 2 0 1 2 5 1 0 0 31 := J 2 0 0 m1zh m1zk
lemma m1zm : M 4 1 3 0 0 3 2 1 0 0 33 := Q (by decide)
lemma m1zn : M 2 2 1 0 0 1 1 1 0 1 33 := R (by decide)
lemma m1zo : M 2 2 2 1 1 0 0 1 0 1 34 := I 1 0 1 m15b (N 1 1 1 34 o7)
lemma m1zp : M 2 2 3 1 1 1 0 1 0 1 33 := K 0 0 1 m1zn m1zo
lemma m1zq : M 4 2 3 1 1 2 2 1 0 1 33 := I 1 1 0 m1zp (N 1 2 1 33 (U ot))
lemma m1zr : M 4 3 3 1 1 2 4 1 0 0 33 := J 2 0 1 m1zm m1zq
lemma m1zs : M 4 3 5 1 2 4 4 1 0 0 31 := K 4 0 1 m1zl m1zr
lemma m1zt : M 4 6 5 2 9 3 6 1 0 0 31 := J 3 1 1 m1zs (N 1 0 3 31 (U o5q))
lemma m1zu : M 4 6 9 4 16 5 4 1 0 0 27 := K 4 2 2 m1zg m1zt
lemma m1zv : M 9 6 9 9 11 15 9 1 0 0 27 := I 11 4 5 m1zu (N 1 4 0 27 o1y6)
lemma m1zw : M 9 13 9 12 23 12 36 1 0 0 27 := J 12 9 3 m1zv (N 1 0 6 27 (U o1ya))
lemma m1zx : M 9 13 18 24 46 24 24 1 0 0 18 := K 24 12 12 m1z9 m1zw
lemma m1zy : M 9 26 18 48 96 0 48 1 0 0 18 := J 0 24 24 m1zx (N 1 0 13 18 o1yh)
lemma m1zz : M 9 26 36 96 185 0 0 1 0 0 0 := K 0 48 48 m1yk m1zy
lemma m200 : M 2 3 4 0 3 0 3 0 0 0 0 := K 3 0 0 m1vx (N 0 0 0 2 (V o1h))
lemma m201 : M 2 1 2 0 0 2 0 0 2 0 0 := Q (by decide)
lemma m202 : M 2 1 2 0 0 2 0 0 2 1 0 := Q (by decide)
lemma m203 : M 2 2 2 1 0 1 0 0 2 1 0 := J 1 0 1 m202 (N 0 2 2 0 (U o7))
lemma m204 : M 2 3 2 1 0 1 0 0 2 0 0 := J 1 0 1 m201 m203
lemma m205 : M 2 3 4 1 2 3 0 0 2 0 0 := K 0 1 0 m204 (N 0 2 0 2 (V (U ot)))
lemma m206 : M 4 3 4 1 2 3 3 0 0 0 0 := I 2 0 1 m200 m205
lemma m207 : M 4 6 4 1 9 3 5 0 0 0 0 := J 3 1 0 m206 (N 0 0 3 0 (U (V odi)))
lemma m208 : M 1 2 4 0 2 2 0 0 4 0 0 := P (by decide)
lemma m209 : M 3 2 4 1 1 0 2 0 5 0 0 := K 2 0 1 mm6 (N 0 5 0 2 (U (V ob0)))
lemma m20a : M 4 2 4 1 1 2 2 0 4 0 0 := I 1 0 1 m208 m209
lemma m20b : M 4 6 4 1 9 2 7 0 4 0 0 := J 2 1 0 m20a (N 0 4 2 0 (U (V ois)))
lemma m20c : M 8 6 4 2 8 5 12 0 0 0 0 := I 8 1 1 m207 m20b
lemma m20d : M 8 6 9 4 15 20 10 0 0 0 0 := K 10 2 2 m20c (N 0 0 0 4 (U (V (U o1yi))))
lemma m20e : M 8 13 9 9 24 15 31 0 0 0 0 := J 15 4 5 m20d (N 0 0 6 0 (U o1yl))
lemma m20f : M 2 2 4 1 1 0 1 0 8 0 0 := K 1 0 1 m1ke (N 0 8 0 2 (U o8))
lemma m20g : M 2 1 2 0 0 2 0 0 10 0 0 := Q (by decide)
lemma m20h : M 2 1 2 0 0 2 0 0 10 1 0 := Q (by decide)
lemma m20i : M 2 2 2 0 0 2 0 0 10 0 0 := J 2 0 0 m20g m20h
lemma m20j : M 2 2 4 0 2 4 0 0 10 0 0 := K 0 0 0 m20i (N 0 10 0 2 (V (U o2)))
lemma m20k : M 4 2 4 1 1 4 1 0 8 0 0 := I 1 1 0 m20f m20j
lemma m20l : M 4 6 4 1 6 4 7 0 8 0 0 := J 4 1 0 m20k (N 0 8 2 0 o112)
lemma m20m : M 4 6 9 2 15 10 6 0 8 0 0 := K 6 1 1 m20l (N 0 8 0 4 (V ogv))
lemma m20n : M 2 1 2 0 0 2 0 0 12 0 0 := Q (by decide)
lemma m20o : M 2 1 2 0 0 2 0 0 12 1 0 := Q (by decide)
lemma m20p : M 2 2 2 1 0 1 0 0 12 1 0 := J 1 0 1 m20o (N 0 12 2 0 (U o7))
lemma m20q : M 2 3 2 1 0 1 0 0 12 0 0 := J 1 0 1 m20n m20p
lemma m20r : M 2 3 4 1 2 3 0 0 12 0 0 := K 0 1 0 m20q (N 0 12 0 2 (V (U ot)))
lemma m20s : M 1 3 2 0 2 0 1 0 14 0 0 := P (by decide)
lemma m20t : M 2 1 2 0 1 0 0 0 15 0 0 := Q (by decide)
lemma m20u : M 1 2 2 0 1 0 1 0 15 1 0 := P (by decide)
lemma m20v : M 1 2 2 0 1 0 1 0 16 1 0 := P (by decide)
lemma m20w : M 2 2 2 0 1 0 2 0 15 1 0 := I 1 0 0 m20u m20v
lemma m20x : M 2 3 2 0 2 0 2 0 15 0 0 := J 0 0 0 m20t m20w
lemma m20y : M 3 3 2 0 2 0 3 0 14 0 0 := I 2 0 0 m20s m20x
lemma m20z : M 3 3 4 0 3 3 3 0 14 0 0 := K 3 0 0 m20y (N 0 14 0 2 (V (U o4t)))
lemma m210 : M 5 3 4 1 2 6 3 0 12 0 0 := I 2 1 0 m20r m20z
lemma m211 : M 5 6 4 2 2 5 11 0 12 0 0 := J 5 1 1 m210 (N 0 12 3 0 (U (V o5l)))
lemma m212 : M 5 6 9 4 13 7 9 0 12 0 0 := K 9 2 2 m211 (N 0 12 0 4 (V o1xr))
lemma m213 : M 9 6 9 6 11 17 15 0 8 0 0 := I 11 2 4 m20m m212
lemma m214 : M 9 13 9 10 23 13 41 0 8 0 0 := J 13 6 4 m213 (N 0 8 6 0 (U o1yn))
lemma m215 : M 17 13 9 19 14 28 72 0 0 0 0 := I 14 9 10 m20e m214
lemma m216 : M 17 13 18 45 27 45 46 0 0 0 0 := K 46 19 26 m215 (N 0 0 0 9 (U (V (U o1z4))))
lemma m217 : M 17 26 18 90 53 0 95 0 0 0 0 := J 0 45 45 m216 (N 0 0 13 0 (U o1zw))
lemma m218 : M 17 26 36 185 96 0 0 0 0 0 0 := K 0 90 95 m217 (N 0 0 0 18 (V o21h))
lemma leaf108 : Aug 26 26 36 283 0 0 0 := (combine (by decide) m1zz m218)
lemma o21i : Aug 3 4 4 0 0 0 12 := Z 12 0 0 (V (U o1i8)) (V (U o1i8))
lemma o21j : Aug 3 4 7 1 9 6 3 := Z 3 0 1 (V ocb) o2k
lemma o21k : Aug 4 7 7 3 16 5 7 := Z 7 1 2 (V (U o21j)) (V (U o1em))
lemma o21l : Aug 5 7 7 2 17 6 12 := Z 12 1 1 (V (U o1p9)) (V (U oeq))
lemma o21m : Aug 7 7 9 5 11 19 14 := Z 14 3 2 (V (U o21k)) (V (U o21l))
lemma o21n : Aug 3 4 7 0 9 9 3 := Z 3 0 0 (V (U o4j)) o17x
lemma o21o : Aug 4 4 7 2 7 11 2 := Z 2 0 2 (V (U o1z)) (V (U o6z))
lemma o21p : Aug 4 7 7 2 20 5 7 := Z 7 0 2 (V (U o21n)) (V (U o21o))
lemma o21q : Aug 3 6 7 1 12 8 4 := Z 4 0 1 (V ofa) (V o10d)
lemma o21r : Aug 6 7 7 3 19 8 10 := Z 10 1 2 (V (U o21q)) (V (U o1q9))
lemma o21s : Aug 7 7 10 5 13 17 17 := Z 17 2 3 (V (U o21p)) (V (U o21r))
lemma o21t : Aug 5 6 7 2 11 10 9 := Z 9 1 1 (V (U of7)) (V (U oyv))
lemma o21u : Aug 6 7 10 4 20 18 9 := Z 9 2 2 (V (U o21t)) (V (U o21t))
lemma o21v : Aug 4 7 7 2 20 4 8 := Z 8 1 1 (V (U o21j)) (V (U o20f))
lemma o21w : Aug 3 6 7 1 13 11 1 := Z 1 0 1 (V (U ozb)) (V o190)
lemma o21x : Aug 6 7 7 3 19 7 11 := Z 11 1 2 (V (U o21w)) (V (U o1qj))
lemma o21y : Aug 7 7 10 5 11 19 17 := Z 17 2 3 (V (U o21v)) (V (U o21x))
lemma o21z : Aug 7 10 13 9 29 26 15 := Z 15 4 5 (V (U o21u)) (V o21y)
lemma o220 : Aug 5 6 7 3 11 5 11 := Z 11 1 2 (V (U o78)) (V (U o1gd))
lemma o221 : Aug 4 6 7 1 15 5 9 := Z 9 0 1 (V (U oft)) (V odf)
lemma o222 : Aug 6 7 9 3 9 21 13 := Z 13 1 2 (V (U o221)) (V (U o1la))
lemma o223 : Aug 4 7 7 1 24 4 8 := Z 8 0 1 (V (U o21n)) (V (U o20p))
lemma o224 : Aug 3 5 7 1 10 11 1 := Z 1 0 1 (V (U obe)) (V o1e)
lemma o225 : Aug 5 7 7 3 22 4 8 := Z 8 1 2 (V (U o224)) (V (U oci))
lemma o226 : Aug 7 7 9 4 8 16 21 := Z 21 1 3 (V (U o223)) (V (U o225))
lemma o227 : Aug 7 9 13 7 37 34 5 := Z 5 3 4 (V (U o222)) (V (U o226))
lemma o228 : Aug 3 5 6 1 3 9 4 := Z 4 0 1 (V ofx) (V o16)
lemma o229 : Aug 4 5 6 1 3 7 10 := Z 10 0 1 (V (U ox)) (V o7s)
lemma o22a : Aug 5 6 7 2 16 14 2 := Z 2 1 1 (V (U o228)) (V (U o229))
lemma o22b : Aug 6 7 10 4 21 10 14 := Z 14 2 2 (V (U ogw)) (V (U o22a))
lemma o22c : Aug 4 7 7 2 13 8 8 := Z 8 1 1 (V (U o21j)) (V o1z7)
lemma o22d : Aug 3 6 7 1 14 7 4 := Z 4 0 1 (V (U ohc)) (V o1q8)
lemma o22e : Aug 6 7 7 3 12 12 12 := Z 12 1 2 (V (U o22d)) (V (U o14n))
lemma o22f : Aug 7 7 10 5 20 20 10 := Z 10 2 3 (V (U o22c)) (V (U o22e))
lemma o22g : Aug 7 10 13 9 30 24 16 := Z 16 4 5 (V (U o22b)) (V o22f)
lemma o22h : Aug 4 5 6 3 4 7 5 := Z 5 1 2 (V (U o1e)) (V (U ozg))
lemma o22i : Aug 5 6 7 3 16 9 4 := Z 4 0 3 (V (U oif)) (V (U o22h))
lemma o22j : Aug 6 7 10 5 14 13 14 := Z 14 2 3 (V (U o1ls)) (V (U o22i))
lemma o22k : Aug 4 7 7 2 20 6 6 := Z 6 1 1 (V (U omz)) (V (U o1z7))
lemma o22l : Aug 7 7 10 5 14 16 17 := Z 17 2 3 (V (U o22k)) (V (U o21r))
lemma o22m : Aug 7 10 13 10 29 31 9 := Z 9 5 5 (V (U o22j)) (V (U o22l))
lemma o22n : Aug 10 13 14 19 55 25 20 := Z 20 9 10 (V (U o22g)) (V (U o22m))
lemma o22o : Aug 4 4 7 1 6 10 5 := Z 5 1 0 (V (U o2k)) (V o8p)
lemma o22p : Aug 4 7 7 1 17 6 10 := Z 10 0 1 (V (U o154)) (V o22o)
lemma o22q : Aug 3 5 7 1 11 9 2 := Z 2 0 1 (V obe) (V o7g)
lemma o22r : Aug 5 7 7 3 15 8 9 := Z 9 1 2 (V (U o22q)) (V (U on1))
lemma o22s : Aug 7 7 9 4 14 19 14 := Z 14 1 3 (V (U o22p)) (V (U o22r))
lemma o22t : Aug 5 6 8 2 12 11 10 := Z 10 1 1 (V (U o9w)) (V (U oz8))
lemma o22u : Aug 4 5 6 0 17 8 2 := Z 2 0 0 (V (U oib)) (V (U on3))
lemma o22v : Aug 5 6 7 2 11 3 15 := Z 15 2 0 (V (U o1b7)) (V (U o22u))
lemma o22w : Aug 6 7 10 4 13 24 9 := Z 9 2 2 (V (U o22v)) (V (U o21t))
lemma o22x : Aug 7 7 10 5 12 18 17 := Z 17 2 3 (V (U o21p)) (V (U o21x))
lemma o22y : Aug 7 10 13 9 42 26 8 := Z 8 4 5 (V (U o22w)) (V (U o22x))
lemma o22z : Aug 4 6 8 2 15 6 8 := Z 8 1 1 (V odf) (V ohs)
lemma o230 : Aug 6 6 8 3 13 14 9 := Z 9 0 3 (V (U o1kb)) (U (V (U o19w)))
lemma o231 : Aug 6 8 10 5 19 17 12 := Z 12 2 3 (V (U o22z)) (V o230)
lemma o232 : Aug 4 5 7 1 16 11 1 := Z 1 0 1 (V (U oib)) (V o2t)
lemma o233 : Aug 5 7 8 2 15 7 15 := Z 15 1 1 (V (U o1r6)) (V (U o232))
lemma o234 : Aug 5 7 8 3 14 12 9 := Z 9 1 2 (V (U o1xt)) (V (U on1))
lemma o235 : Aug 7 8 10 5 19 24 12 := Z 12 2 3 (V (U o233)) (V (U o234))
lemma o236 : Aug 8 10 13 10 41 24 14 := Z 14 5 5 (V (U o231)) (V (U o235))
lemma o237 : Aug 10 13 15 19 50 22 32 := Z 32 9 10 (V (U o22y)) (V (U o236))
lemma o238 : Aug 4 4 6 1 3 9 6 := Z 6 1 0 (V (U o6y)) o1p0
lemma o239 : Aug 4 6 7 2 19 8 2 := Z 2 1 1 (V (U o1s5)) (V (U o238))
lemma o23a : Aug 6 7 9 5 13 8 16 := Z 16 2 3 (V (U o239)) (V (U ofz))
lemma o23b : Aug 4 4 7 3 6 7 3 := Z 3 1 2 (V (U o2k)) ok5
lemma o23c : Aug 4 7 7 3 16 6 6 := Z 6 0 3 (V (U o21n)) (V (U o23b))
lemma o23d : Aug 4 5 7 1 12 10 4 := Z 4 1 0 (V (U oca)) (V (U o20))
lemma o23e : Aug 5 7 7 2 17 7 11 := Z 11 1 1 (V (U oq3)) (V (U o23d))
lemma o23f : Aug 7 7 9 5 13 17 14 := Z 14 3 2 (V (U o23c)) (V (U o23e))
lemma o23g : Aug 7 9 13 10 25 30 8 := Z 8 5 5 (V (U o23a)) (V (U o23f))
lemma o23h : Aug 4 6 8 3 21 6 3 := Z 3 1 2 (V (U o1jm)) (V (U o172))
lemma o23i : Aug 6 8 9 6 16 6 18 := Z 18 3 3 (V (U o23h)) (V (U oen))
lemma o23j : Aug 4 7 8 3 17 7 7 := Z 7 1 2 (V o1z7) (V (U o1em))
lemma o23k : Aug 5 7 8 4 16 8 9 := Z 9 2 2 (V (U o2m)) (V (U o2m))
lemma o23l : Aug 7 8 9 7 15 16 13 := Z 13 3 4 (V (U o23j)) (V (U o23k))
lemma o23m : Aug 8 9 13 13 22 31 9 := Z 9 6 7 (V (U o23i)) (V (U o23l))
lemma o23n : Aug 9 13 15 23 61 17 12 := Z 12 10 13 (V (U o23g)) (V (U o23m))
lemma o23o : Aug 3 4 5 0 2 6 6 := Z 6 0 0 (V (U o1i)) (V o29)
lemma o23p : Aug 3 5 6 0 3 9 6 := Z 6 0 0 (V (U owp)) (V o23o)
lemma o23q : Aug 4 5 6 3 0 9 6 := Z 6 1 2 (V (U o8c)) (V oic)
lemma o23r : Aug 5 6 7 3 18 12 0 := Z 0 0 3 (V (U o23p)) (V (U o23q))
lemma o23s : Aug 6 7 10 6 17 6 15 := Z 15 3 3 (V (U ofz)) (V (U o23r))
lemma o23t : Aug 5 7 7 4 13 7 9 := Z 9 2 2 (V (U o15c)) (V (U o2m))
lemma o23u : Aug 3 5 7 2 10 7 2 := Z 2 0 2 (V (U odu)) (V oe1)
lemma o23v : Aug 5 7 7 4 13 8 8 := Z 8 2 2 (V (U o23u)) (V (U on1))
lemma o23w : Aug 7 7 10 8 15 17 9 := Z 9 4 4 (V (U o23t)) (V (U o23v))
lemma o23x : Aug 7 10 13 14 23 24 9 := Z 9 6 8 (V (U o23s)) (V (U o23w))
lemma o23y : Aug 5 7 8 4 20 4 10 := Z 10 2 2 (V (U oer)) (V (U oer))
lemma o23z : Aug 5 7 8 4 20 12 3 := Z 3 2 2 (V (U oex)) (V (U oex))
lemma o240 : Aug 7 8 10 8 16 13 16 := Z 16 4 4 (V (U o23y)) (V (U o23z))
lemma o241 : Aug 8 10 13 14 23 32 10 := Z 10 6 8 (V (U odb)) (V (U o240))
lemma o242 : Aug 10 13 15 28 56 19 9 := Z 9 14 14 (V (U o23x)) (V (U o241))
lemma o243 : Aug 13 15 19 51 36 21 33 := Z 33 23 28 (V (U o23n)) (V (U o242))
lemma o244 : Aug 1 3 7 0 9 4 0 := matrix_leaf (by decide)
lemma o245 : Aug 3 3 7 1 7 8 1 := Y 8 0 1 (U o244) (U o16h)
lemma o246 : Aug 3 4 7 1 10 7 2 := Z 2 0 1 (V ofd) o1t
lemma o247 : Aug 3 7 7 2 18 3 6 := Z 6 1 1 (V (U o245)) (V o246)
lemma o248 : Aug 3 5 7 0 15 12 0 := Z 0 0 0 (V (U ofx)) (V ole)
lemma o249 : Aug 5 7 7 1 19 5 14 := Z 14 0 1 (V (U o248)) (V (U o5j))
lemma o24a : Aug 7 7 8 3 8 20 17 := Z 17 2 1 (V (U o247)) (V (U o249))
lemma o24b : Aug 4 6 7 3 15 7 3 := Z 3 1 2 (V (U o16w)) (V (U o172))
lemma o24c : Aug 6 7 8 5 10 11 13 := Z 13 2 3 (V (U oht)) (V (U o24b))
lemma o24d : Aug 3 3 7 0 5 9 3 := Z 3 0 0 (V o4h) ons
lemma o24e : Aug 3 7 7 1 16 4 8 := Z 8 0 1 (V o24d) (V o14i)
lemma o24f : Aug 5 7 7 4 13 6 10 := Z 10 2 2 (V (U o14s)) (V (U oer))
lemma o24g : Aug 7 7 8 5 10 18 12 := Z 12 1 4 (V (U o24e)) (V (U o24f))
lemma o24h : Aug 7 8 13 10 29 25 5 := Z 5 5 5 (V (U o24c)) (V (U o24g))
lemma o24i : Aug 4 6 7 2 16 9 3 := Z 3 1 1 (V (U o1hf)) (V (U o110))
lemma o24j : Aug 6 7 9 4 16 11 14 := Z 14 2 2 (V (U o24i)) (V (U ogw))
lemma o24k : Aug 3 4 7 0 10 10 2 := Z 2 0 0 (V oed) (V o1o)
lemma o24l : Aug 4 7 7 1 17 7 9 := Z 9 0 1 (V (U o24k)) (V o1z7)
lemma o24m : Aug 7 7 9 4 16 17 14 := Z 14 1 3 (V (U o24l)) (U (V (U o22r)))
lemma o24n : Aug 7 9 13 8 28 28 12 := Z 12 4 4 (V (U o24j)) (V (U o24m))
lemma o24o : Aug 6 7 8 3 18 5 17 := Z 17 1 2 (V (U o17y)) (V (U o1rv))
lemma o24p : Aug 4 7 7 2 13 7 9 := Z 9 1 1 (V (U o246)) (V o22o)
lemma o24q : Aug 7 7 8 4 15 17 11 := Z 11 2 2 (V (U o24p)) (V (U o22c))
lemma o24r : Aug 7 8 13 7 20 28 14 := Z 14 3 4 (V (U o24o)) (V o24q)
lemma o24s : Aug 4 6 7 2 21 2 6 := Z 6 0 2 (V (U o1f9)) (V (U o1iz))
lemma o24t : Aug 6 7 8 4 11 6 19 := Z 19 2 2 (V (U o24s)) (V (U o1tu))
lemma o24u : Aug 7 7 8 4 11 13 18 := Z 18 2 2 (V (U o21p)) (V (U o22k))
lemma o24v : Aug 7 8 13 8 19 37 7 := Z 7 4 4 (V (U o24t)) (V (U o24u))
lemma o24w : Aug 8 13 14 15 65 21 12 := Z 12 7 8 (V (U o24r)) (V (U o24v))
lemma o24x : Aug 4 4 6 0 10 14 0 := Z 0 0 0 (V (U o4d)) (V (U o43))
lemma o24y : Aug 4 6 7 0 23 1 10 := Z 10 0 0 (V (U oft)) (V (U o24x))
lemma o24z : Aug 5 6 7 1 22 7 6 := Z 6 0 1 (V (U oif)) (V (U o1ne))
lemma o250 : Aug 6 7 9 1 8 16 22 := Z 22 0 1 (V (U o24y)) (V (U o24z))
lemma o251 : Aug 2 4 7 1 13 3 1 := Z 1 0 1 (V oz) (V o6y)
lemma o252 : Aug 2 7 7 2 21 2 2 := Z 2 1 1 (V o16h) (V o251)
lemma o253 : Aug 1 7 7 0 21 0 4 := matrix_leaf (by decide)
lemma o254 : Aug 2 3 7 0 12 6 0 := Z 0 0 0 (V oe7) o1b
lemma o255 : Aug 2 2 7 0 1 6 2 := Z 2 0 0 oe o4p
lemma o256 : Aug 1 2 7 0 6 4 0 := matrix_leaf (by decide)
lemma o257 : Aug 2 2 7 0 6 8 0 := X 6 0 0 o256 o256
lemma o258 : Aug 2 4 7 0 9 6 2 := Y 6 0 0 o255 (U o257)
lemma o259 : Aug 2 7 7 0 21 2 6 := Z 6 0 0 (V o254) (V o258)
lemma o25a : Aug 3 7 7 0 21 2 10 := X 21 0 0 o253 o259
lemma o25b : Aug 2 3 7 0 9 8 0 := X 9 0 0 o244 o244
lemma o25c : Aug 1 4 7 0 12 4 0 := matrix_leaf (by decide)
lemma o25d : Aug 2 4 7 0 12 8 0 := X 12 0 0 o25c o25c
lemma o25e : Aug 2 7 7 0 21 0 8 := Z 8 0 0 (V o25b) (V o25d)
lemma o25f : Aug 2 4 7 0 11 5 2 := Z 2 0 0 (V ol) (V o2j)
lemma o25g : Aug 2 7 7 0 21 3 5 := Z 5 0 0 (V o14q) (V o25f)
lemma o25h : Aug 4 7 7 0 21 3 13 := X 21 0 0 o25e o25g
lemma o25i : Aug 7 7 7 0 5 21 23 := Y 21 0 0 (U o25a) (U o25h)
lemma o25j : Aug 7 7 9 2 7 23 21 := Z 21 2 0 (V (U o252)) o25i
lemma o25k : Aug 7 9 13 3 39 43 6 := Z 6 1 2 (V (U o250)) (V (U o25j))
lemma o25l : Aug 4 6 7 3 9 4 9 := Z 9 1 2 (V (U o8s)) (V otk)
lemma o25m : Aug 5 6 7 3 9 9 9 := Z 9 1 2 (V (U ot9)) (V (U oyz))
lemma o25n : Aug 6 7 9 6 13 18 6 := Z 6 3 3 (V (U o25l)) (V (U o25m))
lemma o25o : Aug 3 5 7 3 9 5 2 := Z 2 1 2 (V o16) (V ozg)
lemma o25p : Aug 5 7 7 6 16 3 6 := Z 6 3 3 (V (U o25o)) (V (U o170))
lemma o25q : Aug 7 7 9 8 10 11 14 := Z 14 2 6 (V (U o21v)) (U (V (U o25p)))
lemma o25r : Aug 7 9 13 14 28 20 5 := Z 5 6 8 (V (U o25n)) (V o25q)
lemma o25s : Aug 9 13 14 17 63 11 25 := Z 25 3 14 (V (U o25k)) (V (U o25r))
lemma o25t : Aug 13 14 17 32 32 37 48 := Z 48 15 17 (V (U o24w)) (V (U o25s))
lemma o25u : Aug 4 4 6 2 2 4 8 := Z 8 1 1 (V (U o1t)) (V (U o1t))
lemma o25v : Aug 4 6 7 2 13 12 2 := Z 2 0 2 (V (U o1wa)) (V (U o25u))
lemma o25w : Aug 6 7 8 4 17 10 11 := Z 11 2 2 (V (U o14n)) (V (U o25v))
lemma o25x : Aug 3 3 7 0 6 8 3 := Z 3 0 0 (V o4h) ocb
lemma o25y : Aug 3 7 7 1 16 5 7 := Z 7 0 1 (V o25x) (V o246)
lemma o25z : Aug 7 7 8 5 12 16 12 := Z 12 1 4 (V (U o25y)) (V (U o23t))
lemma o260 : Aug 7 8 13 9 22 23 12 := Z 12 4 5 (V (U o25w)) (V o25z)
lemma o261 : Aug 4 4 7 2 3 8 6 := Z 6 0 2 (V (U ol7)) (U ok2)
lemma o262 : Aug 4 7 8 3 20 11 2 := Z 2 1 2 (V (U o1yj)) (V (U o261))
lemma o263 : Aug 7 8 8 6 14 11 17 := Z 17 3 3 (V (U o213)) (V (U o262))
lemma o264 : Aug 8 8 13 10 21 33 10 := Z 10 4 6 (V (U o1l4)) (V (U o263))
lemma o265 : Aug 8 13 15 19 56 22 12 := Z 12 9 10 (V (U o260)) (V (U o264))
lemma o266 : Aug 3 4 7 0 12 12 0 := Z 0 0 0 (V (U out)) (V ol7)
lemma o267 : Aug 4 7 7 1 17 5 11 := Z 11 0 1 (V (U o266)) (V odh)
lemma o268 : Aug 7 7 9 4 11 22 14 := Z 14 1 3 (V (U o267)) (V (U o1pa))
lemma o269 : Aug 7 9 13 7 34 32 8 := Z 8 3 4 (V (U o1qt)) (V (U o268))
lemma o26a : Aug 4 4 6 2 2 10 4 := Z 4 1 1 (V (U o7r)) (V (U o7r))
lemma o26b : Aug 4 6 8 3 9 6 9 := Z 9 1 2 (V o15v) (V o26a)
lemma o26c : Aug 6 8 9 6 18 18 6 := Z 6 3 3 (V (U o26b)) (V (U o19h))
lemma o26d : Aug 4 7 8 4 20 4 6 := Z 6 2 2 (V (U o1em)) (V (U o1em))
lemma o26e : Aug 7 8 9 8 16 9 16 := Z 16 4 4 (V (U o26d)) (V (U o23z))
lemma o26f : Aug 8 9 13 14 27 22 10 := Z 10 6 8 (V (U o26c)) (V (U o26e))
lemma o26g : Aug 9 13 15 21 54 18 20 := Z 20 7 14 (V (U o269)) (V (U o26f))
lemma o26h : Aug 13 15 17 40 40 32 35 := Z 35 19 21 (V (U o265)) (V (U o26g))
lemma o26i : Aug 15 17 26 80 64 70 0 := Z 0 40 40 (V (U o26h)) (V (U o26h))
lemma m219 : M 2 1 3 0 0 2 0 1 0 0 0 := Q (by decide)
lemma m21a : M 2 2 1 0 0 1 0 1 0 1 0 := R (by decide)
lemma m21b : M 1 2 2 0 1 0 0 1 0 1 1 := P (by decide)
lemma m21c : M 1 2 2 0 1 1 0 1 1 1 1 := P (by decide)
lemma m21d : M 2 2 2 0 1 1 0 1 0 1 1 := I 1 0 0 m21b m21c
lemma m21e : M 2 2 3 0 1 2 0 1 0 1 0 := K 0 0 0 m21a m21d
lemma m21f : M 2 3 3 0 1 2 0 1 0 0 0 := J 2 0 0 m219 m21e
lemma m21g : M 2 1 3 0 1 2 0 1 2 0 0 := Q (by decide)
lemma m21h : M 2 2 1 0 0 0 2 1 2 1 1 := R (by decide)
lemma m21i : M 2 2 2 0 0 1 2 1 2 1 1 := K 2 0 0 m21h (N 1 2 1 2 (V (U o6)))
lemma m21j : M 2 2 3 0 0 2 2 1 2 1 0 := K 2 0 0 (N 1 2 1 0 (V (U o6))) m21i
lemma m21k : M 2 3 3 0 1 2 2 1 2 0 0 := J 2 0 0 m21g m21j
lemma m21l : M 4 3 3 0 1 4 2 1 0 0 0 := I 1 0 0 m21f m21k
lemma m21m : M 4 1 3 0 0 4 2 1 0 3 0 := Q (by decide)
lemma m21n : M 2 2 1 0 0 1 0 1 0 4 0 := R (by decide)
lemma m21o : M 1 2 2 0 2 0 0 1 0 4 1 := P (by decide)
lemma m21p : M 2 2 2 0 2 1 0 1 0 4 1 := I 2 0 0 m21o (N 1 1 4 1 (V o6))
lemma m21q : M 2 2 3 0 2 2 0 1 0 4 0 := K 0 0 0 m21n m21p
lemma m21r : M 4 2 3 1 1 3 1 1 0 4 0 := I 1 0 1 m21q (N 1 2 4 0 ob)
lemma m21s : M 4 3 3 1 1 3 3 1 0 3 0 := J 3 0 1 m21m m21r
lemma m21t : M 4 6 3 1 2 3 5 1 0 0 0 := J 3 0 1 m21l m21s
lemma m21u : M 2 1 2 0 0 0 1 1 0 0 3 := Q (by decide)
lemma m21v : M 1 2 2 0 2 0 0 1 0 1 3 := P (by decide)
lemma m21w : M 2 2 2 0 2 0 1 1 0 1 3 := I 2 0 0 m21v (N 1 1 1 3 o6)
lemma m21x : M 2 3 2 0 2 0 2 1 0 0 3 := J 0 0 0 m21u m21w
lemma m21y : M 2 1 2 0 0 0 1 1 0 0 5 := Q (by decide)
lemma m21z : M 1 2 2 0 2 0 0 1 0 1 5 := P (by decide)
lemma m220 : M 2 2 2 0 2 0 1 1 0 1 5 := I 2 0 0 m21z (N 1 1 1 5 o6)
lemma m221 : M 2 3 2 0 2 0 2 1 0 0 5 := J 0 0 0 m21y m220
lemma m222 : M 2 3 4 0 4 0 2 1 0 0 3 := K 2 0 0 m21x m221
lemma m223 : M 4 3 4 0 4 0 6 1 0 0 3 := I 4 0 0 m222 (N 1 2 0 3 o2h)
lemma m224 : M 4 6 4 0 16 0 6 1 0 0 3 := J 0 0 0 m223 (N 1 0 3 3 (U (V o21i)))
lemma m225 : M 4 6 7 1 18 3 5 1 0 0 0 := K 5 1 0 m21t m224
lemma m226 : M 2 1 2 0 1 0 0 1 4 1 1 := Q (by decide)
lemma m227 : M 2 2 2 0 1 0 2 1 4 0 1 := J 0 0 0 (N 1 4 0 1 (U o1)) m226
lemma m228 : M 2 2 3 0 1 0 2 1 4 0 0 := K 2 0 0 mbt m227
lemma m229 : M 2 3 3 0 1 0 4 1 4 0 0 := J 0 0 0 m228 (N 1 4 2 0 (U oc))
lemma m22a : M 3 1 3 0 0 6 0 1 6 0 0 := Q (by decide)
lemma m22b : M 1 2 2 0 1 1 0 1 6 1 1 := P (by decide)
lemma m22c : M 1 2 2 0 1 1 0 1 7 1 1 := P (by decide)
lemma m22d : M 1 2 2 0 1 1 0 1 8 1 1 := P (by decide)
lemma m22e : M 2 2 2 0 1 2 0 1 7 1 1 := I 1 0 0 m22c m22d
lemma m22f : M 3 2 2 0 1 3 0 1 6 1 1 := I 1 0 0 m22b m22e
lemma m22g : M 3 2 3 0 1 6 0 1 6 1 0 := K 0 0 0 (N 1 6 1 0 (U (V (U od)))) m22f
lemma m22h : M 3 3 3 0 1 6 0 1 6 0 0 := J 6 0 0 m22a m22g
lemma m22i : M 5 3 3 0 1 6 4 1 4 0 0 := I 1 0 0 m229 m22h
lemma m22j : M 5 6 3 1 4 5 6 1 4 0 0 := J 5 0 1 m22i (N 1 4 3 0 (U (V (U ozf))))
lemma m22k : M 5 6 7 2 17 8 5 1 4 0 0 := K 5 1 1 m22j (N 1 4 0 3 (V (U o1ne)))
lemma m22l : M 9 6 7 3 16 11 10 1 0 0 0 := I 16 1 2 m225 m22k
lemma m22m : M 1 3 3 0 3 0 0 1 0 6 0 := P (by decide)
lemma m22n : M 2 3 3 0 3 0 2 1 0 6 0 := I 3 0 0 m22m (N 1 1 6 0 of)
lemma m22o : M 4 3 3 0 3 1 5 1 0 6 0 := I 3 0 0 m22n (N 1 2 6 0 o4t)
lemma m22p : M 4 3 7 0 7 5 5 1 0 6 0 := K 5 0 0 m22o (N 1 0 6 3 (U o8k))
lemma m22q : M 2 2 1 0 0 0 2 1 0 9 0 := R (by decide)
lemma m22r : M 2 1 2 1 0 0 0 1 0 9 1 := Q (by decide)
lemma m22s : M 2 1 2 0 0 1 1 1 0 10 1 := Q (by decide)
lemma m22t : M 2 2 2 1 0 0 1 1 0 9 1 := J 0 1 0 m22r m22s
lemma m22u : M 2 2 3 1 0 0 1 1 0 9 0 := K 1 0 1 m22q m22t
lemma m22v : M 4 2 3 1 0 2 3 1 0 9 0 := I 0 1 0 m22u (N 1 2 9 0 ot)
lemma m22w : M 2 2 1 0 0 1 0 1 0 11 0 := R (by decide)
lemma m22x : M 1 2 2 0 2 0 0 1 0 11 1 := P (by decide)
lemma m22y : M 2 2 2 0 2 1 0 1 0 11 1 := I 2 0 0 m22x (N 1 1 11 1 (V o6))
lemma m22z : M 2 2 3 0 2 2 0 1 0 11 0 := K 0 0 0 m22w m22y
lemma m230 : M 4 2 3 0 2 3 2 1 0 11 0 := I 2 0 0 m22z (N 1 2 11 0 (U ot))
lemma m231 : M 4 4 3 1 2 2 5 1 0 9 0 := J 2 1 0 m22v m230
lemma m232 : M 4 4 7 1 10 4 5 1 0 9 0 := K 5 1 0 m231 (N 1 0 9 3 (U (V olz)))
lemma m233 : M 4 7 7 1 17 4 10 1 0 6 0 := J 4 0 1 m22p m232
lemma m234 : M 9 7 7 4 14 10 21 1 0 6 0 := I 14 1 3 m233 (N 1 4 6 0 o1pa)
lemma m235 : M 9 13 7 7 30 7 31 1 0 0 0 := J 7 3 4 m22l m234
lemma m236 : M 4 1 3 0 0 3 2 1 0 0 7 := Q (by decide)
lemma m237 : M 2 2 1 0 0 1 1 1 0 1 7 := R (by decide)
lemma m238 : M 1 2 2 0 2 0 0 1 0 1 8 := P (by decide)
lemma m239 : M 2 2 2 1 1 0 0 1 0 1 8 := I 1 0 1 m238 (N 1 1 1 8 o7)
lemma m23a : M 2 2 3 1 1 1 0 1 0 1 7 := K 0 0 1 m237 m239
lemma m23b : M 4 2 3 1 1 2 2 1 0 1 7 := I 1 1 0 m23a (N 1 2 1 7 (U ot))
lemma m23c : M 4 3 3 1 1 2 4 1 0 0 7 := J 2 0 1 m236 m23b
lemma m23d : M 4 6 3 1 7 2 5 1 0 0 7 := J 2 1 0 m23c (N 1 0 3 7 (U (V (U ofd))))
lemma m23e : M 1 4 2 0 4 0 0 1 0 0 10 := P (by decide)
lemma m23f : M 2 4 2 0 4 1 0 1 0 0 10 := I 4 0 0 m23e (N 1 1 0 10 (V o3))
lemma m23g : M 1 4 2 0 4 0 0 1 0 0 12 := P (by decide)
lemma m23h : M 2 4 2 0 4 1 0 1 0 0 12 := I 4 0 0 m23g (N 1 1 0 12 (V o3))
lemma m23i : M 2 4 4 0 8 2 0 1 0 0 10 := K 0 0 0 m23f m23h
lemma m23j : M 4 4 4 0 8 3 3 1 0 0 10 := I 8 0 0 m23i (N 1 2 0 10 o3e)
lemma m23k : M 4 6 4 1 11 2 5 1 0 0 10 := J 2 0 1 m23j (N 1 0 4 10 (U (V ohr)))
lemma m23l : M 4 6 7 2 18 4 4 1 0 0 7 := K 4 1 1 m23d m23k
lemma m23m : M 9 6 7 5 15 11 9 1 0 0 7 := I 15 2 3 m23l (N 1 4 0 7 o1lh)
lemma m23n : M 9 13 7 10 29 6 28 1 0 0 7 := J 6 5 5 m23m (N 1 0 6 7 (U (V o21m)))
lemma m23o : M 9 13 14 17 59 13 21 1 0 0 0 := K 21 7 10 m235 m23n
lemma m23p : M 2 1 3 0 1 2 0 1 9 0 0 := Q (by decide)
lemma m23q : M 1 2 2 1 0 0 0 1 9 1 1 := P (by decide)
lemma m23r : M 1 2 2 0 1 0 1 1 10 1 1 := P (by decide)
lemma m23s : M 2 2 2 1 0 0 1 1 9 1 1 := I 0 1 0 m23q m23r
lemma m23t : M 2 2 3 1 0 1 1 1 9 1 0 := K 1 0 1 (N 1 9 1 0 (V (U o6))) m23s
lemma m23u : M 2 3 3 1 1 1 1 1 9 0 0 := J 1 0 1 m23p m23t
lemma m23v : M 3 1 3 0 1 3 0 1 11 0 0 := Q (by decide)
lemma m23w : M 1 2 2 0 1 0 1 1 11 1 1 := P (by decide)
lemma m23x : M 1 2 2 0 1 1 0 1 12 1 1 := P (by decide)
lemma m23y : M 1 2 2 0 1 0 1 1 13 1 1 := P (by decide)
lemma m23z : M 2 2 2 0 1 1 1 1 12 1 1 := I 1 0 0 m23x m23y
lemma m240 : M 3 2 2 0 1 1 2 1 11 1 1 := I 1 0 0 m23w m23z
lemma m241 : M 3 2 3 0 1 3 2 1 11 1 0 := K 2 0 0 (N 1 11 1 0 (U (V (U ocl)))) m240
lemma m242 : M 3 3 3 0 2 3 2 1 11 0 0 := J 3 0 0 m23v m241
lemma m243 : M 5 3 3 1 1 4 3 1 9 0 0 := I 1 1 0 m23u m242
lemma m244 : M 5 6 3 1 4 4 8 1 9 0 0 := J 4 1 0 m243 (N 1 9 3 0 (U (V osf)))
lemma m245 : M 5 6 7 3 16 5 6 1 9 0 0 := K 6 1 2 m244 (N 1 9 0 3 (V (U oel)))
lemma m246 : M 2 2 1 0 0 0 2 1 14 0 0 := R (by decide)
lemma m247 : M 2 1 2 0 1 0 0 1 14 1 1 := Q (by decide)
lemma m248 : M 2 2 2 0 1 0 2 1 14 0 1 := J 0 0 0 (N 1 14 0 1 (U o1)) m247
lemma m249 : M 2 2 3 0 1 0 2 1 14 0 0 := K 2 0 0 m246 m248
lemma m24a : M 2 3 3 0 1 0 4 1 14 0 0 := J 0 0 0 m249 (N 1 14 2 0 (U oc))
lemma m24b : M 3 1 3 0 0 6 0 1 16 0 0 := Q (by decide)
lemma m24c : M 1 2 2 0 1 1 0 1 16 1 1 := P (by decide)
lemma m24d : M 1 2 2 0 1 1 0 1 17 1 1 := P (by decide)
lemma m24e : M 1 2 2 0 1 1 0 1 18 1 1 := P (by decide)
lemma m24f : M 2 2 2 0 1 2 0 1 17 1 1 := I 1 0 0 m24d m24e
lemma m24g : M 3 2 2 0 1 3 0 1 16 1 1 := I 1 0 0 m24c m24f
lemma m24h : M 3 2 3 0 1 6 0 1 16 1 0 := K 0 0 0 (N 1 16 1 0 (U (V (U od)))) m24g
lemma m24i : M 3 3 3 0 1 6 0 1 16 0 0 := J 6 0 0 m24b m24h
lemma m24j : M 5 3 3 0 1 6 4 1 14 0 0 := I 1 0 0 m24a m24i
lemma m24k : M 5 6 3 1 4 5 6 1 14 0 0 := J 5 0 1 m24j (N 1 14 3 0 (U (V (U ozf))))
lemma m24l : M 5 6 7 2 17 8 5 1 14 0 0 := K 5 1 1 m24k (N 1 14 0 3 (V (U o1ne)))
lemma m24m : M 10 6 7 5 14 13 11 1 9 0 0 := I 14 3 2 m245 m24l
lemma m24n : M 10 13 7 10 31 8 28 1 9 0 0 := J 8 5 5 m24m (N 1 9 6 0 (U (V o21s)))
lemma m24o : M 10 13 14 19 57 23 19 1 9 0 0 := K 19 10 9 m24n (N 1 9 0 7 (V (U o21z)))
lemma m24p : M 19 13 14 36 40 36 40 1 0 0 0 := I 40 17 19 m23o m24o
lemma m24q : M 2 2 1 0 0 1 0 1 0 13 0 := R (by decide)
lemma m24r : M 2 2 2 0 2 1 0 1 0 13 1 := I 2 0 0 mjy (N 1 1 13 1 (V o6))
lemma m24s : M 2 2 3 0 2 2 0 1 0 13 0 := K 0 0 0 m24q m24r
lemma m24t : M 4 2 3 0 2 3 2 1 0 13 0 := I 2 0 0 m24s (N 1 2 13 0 (U ot))
lemma m24u : M 2 2 1 0 0 0 2 1 0 15 0 := R (by decide)
lemma m24v : M 2 1 2 1 0 0 0 1 0 15 1 := Q (by decide)
lemma m24w : M 2 1 2 0 0 1 1 1 0 16 1 := Q (by decide)
lemma m24x : M 2 2 2 1 0 0 1 1 0 15 1 := J 0 1 0 m24v m24w
lemma m24y : M 2 2 3 1 0 0 1 1 0 15 0 := K 1 0 1 m24u m24x
lemma m24z : M 4 2 3 1 0 2 3 1 0 15 0 := I 0 1 0 m24y (N 1 2 15 0 ot)
lemma m250 : M 2 2 1 0 0 1 0 1 0 17 0 := R (by decide)
lemma m251 : M 1 2 2 0 2 0 0 1 0 17 1 := P (by decide)
lemma m252 : M 2 2 2 0 2 1 0 1 0 17 1 := I 2 0 0 m251 (N 1 1 17 1 (V o6))
lemma m253 : M 2 2 3 0 2 2 0 1 0 17 0 := K 0 0 0 m250 m252
lemma m254 : M 4 2 3 0 2 3 2 1 0 17 0 := I 2 0 0 m253 (N 1 2 17 0 (U ot))
lemma m255 : M 4 4 3 1 2 2 5 1 0 15 0 := J 2 1 0 m24z m254
lemma m256 : M 4 6 3 1 4 2 7 1 0 13 0 := J 2 0 1 m24t m255
lemma m257 : M 4 6 7 2 12 6 6 1 0 13 0 := K 6 1 1 m256 (N 1 0 13 3 (V (U o113)))
lemma m258 : M 9 6 7 5 9 11 17 1 0 13 0 := I 9 2 3 m257 (N 1 4 13 0 o220)
lemma m259 : M 1 3 3 0 3 0 0 1 0 19 0 := P (by decide)
lemma m25a : M 2 3 3 0 3 0 2 1 0 19 0 := I 3 0 0 m259 (N 1 1 19 0 of)
lemma m25b : M 4 3 3 0 3 2 4 1 0 19 0 := I 3 0 0 m25a (N 1 2 19 0 og)
lemma m25c : M 4 3 7 1 6 7 3 1 0 19 0 := K 3 0 1 m25b (N 1 0 19 3 (U o2k))
lemma m25d : M 2 2 1 0 0 1 0 1 0 22 0 := R (by decide)
lemma m25e : M 1 2 2 0 2 0 0 1 0 22 1 := P (by decide)
lemma m25f : M 2 2 2 0 2 1 0 1 0 22 1 := I 2 0 0 m25e (N 1 1 22 1 (V o6))
lemma m25g : M 2 2 3 0 2 2 0 1 0 22 0 := K 0 0 0 m25d m25f
lemma m25h : M 2 2 1 0 0 1 0 1 0 24 0 := R (by decide)
lemma m25i : M 1 2 2 0 2 0 0 1 0 24 1 := P (by decide)
lemma m25j : M 2 2 2 0 2 1 0 1 0 24 1 := I 2 0 0 m25i (N 1 1 24 1 (V o6))
lemma m25k : M 2 2 3 0 2 2 0 1 0 24 0 := K 0 0 0 m25h m25j
lemma m25l : M 2 4 3 0 4 2 0 1 0 22 0 := J 2 0 0 m25g m25k
lemma m25m : M 4 4 3 0 4 3 4 1 0 22 0 := I 4 0 0 m25l (N 1 2 22 0 (V o1n))
lemma m25n : M 4 4 7 2 10 6 2 1 0 22 0 := K 2 0 2 m25m (N 1 0 22 3 (U (V (U ok2))))
lemma m25o : M 4 7 7 3 16 5 5 1 0 19 0 := J 5 1 2 m25c m25n
lemma m25p : M 9 7 7 5 14 11 17 1 0 19 0 := I 14 3 2 m25o (N 1 4 19 0 o21l)
lemma m25q : M 9 13 7 10 23 6 34 1 0 13 0 := J 6 5 5 m258 m25p
lemma m25r : M 9 13 14 17 57 11 27 1 0 13 0 := K 27 10 7 m25q (N 1 0 13 7 (V (U o227)))
lemma m25s : M 19 13 14 36 38 36 47 1 0 13 0 := I 38 17 19 m25r (N 1 9 13 0 o22n)
lemma m25t : M 19 26 14 72 78 0 87 1 0 0 0 := J 0 36 36 m24p m25s
lemma m25u : M 4 3 1 0 0 2 4 1 0 0 14 := R (by decide)
lemma m25v : M 2 1 2 0 0 0 1 1 0 0 15 := Q (by decide)
lemma m25w : M 1 2 2 0 2 0 0 1 0 1 15 := P (by decide)
lemma m25x : M 2 2 2 0 2 0 1 1 0 1 15 := I 2 0 0 m25w (N 1 1 1 15 o6)
lemma m25y : M 2 3 2 0 2 0 2 1 0 0 15 := J 0 0 0 m25v m25x
lemma m25z : M 4 3 2 1 1 1 3 1 0 0 15 := I 1 0 1 m25y (N 1 2 0 15 (V ob))
lemma m260 : M 4 3 3 1 1 3 3 1 0 0 14 := K 3 0 1 m25u m25z
lemma m261 : M 4 6 3 1 4 3 7 1 0 0 14 := J 3 1 0 m260 (N 1 0 3 14 (U (V ocb)))
lemma m262 : M 1 4 4 0 4 0 1 1 0 0 17 := P (by decide)
lemma m263 : M 2 4 4 0 4 3 1 1 0 0 17 := I 4 0 0 m262 (N 1 1 0 17 (V o1x))
lemma m264 : M 4 4 4 0 4 5 5 1 0 0 17 := I 4 0 0 m263 (N 1 2 0 17 o1w)
lemma m265 : M 4 6 4 1 6 4 7 1 0 0 17 := J 4 0 1 m264 (N 1 0 4 17 (U o59))
lemma m266 : M 4 6 7 2 10 7 6 1 0 0 14 := K 6 1 1 m261 m265
lemma m267 : M 9 6 7 4 8 19 14 1 0 0 14 := I 8 2 2 m266 (N 1 4 0 14 o128)
lemma m268 : M 9 13 7 8 22 15 28 1 0 0 14 := J 15 4 4 m267 (N 1 0 6 14 (U (V (U o22s))))
lemma m269 : M 1 4 4 0 4 0 1 1 0 0 21 := P (by decide)
lemma m26a : M 2 4 4 0 4 3 1 1 0 0 21 := I 4 0 0 m269 (N 1 1 0 21 (V o1x))
lemma m26b : M 4 4 4 0 4 5 5 1 0 0 21 := I 4 0 0 m26a (N 1 2 0 21 o1w)
lemma m26c : M 4 6 4 1 6 4 7 1 0 0 21 := J 4 0 1 m26b (N 1 0 4 21 (U o59))
lemma m26d : M 1 4 4 0 4 0 1 1 0 0 25 := P (by decide)
lemma m26e : M 2 4 4 0 4 3 1 1 0 0 25 := I 4 0 0 m26d (N 1 1 0 25 (V o1x))
lemma m26f : M 4 4 4 0 4 5 5 1 0 0 25 := I 4 0 0 m26e (N 1 2 0 25 o1w)
lemma m26g : M 4 6 4 1 6 4 7 1 0 0 25 := J 4 0 1 m26f (N 1 0 4 25 (U o59))
lemma m26h : M 4 6 8 2 12 8 6 1 0 0 21 := K 6 1 1 m26c m26g
lemma m26i : M 9 6 8 4 10 19 16 1 0 0 21 := I 10 2 2 m26h (N 1 4 0 21 o22t)
lemma m26j : M 9 13 8 9 30 14 27 1 0 0 21 := J 14 4 5 m26i (N 1 0 6 21 (U (V o20r)))
lemma m26k : M 9 13 15 17 52 29 19 1 0 0 14 := K 19 8 9 m268 m26j
lemma m26l : M 19 13 15 36 33 51 51 1 0 0 14 := I 33 17 19 m26k (N 1 9 0 14 o237)
lemma m26m : M 19 26 15 87 66 0 72 1 0 0 14 := J 0 36 51 m26l (N 1 0 13 14 (U (V o243)))
lemma m26n : M 19 26 29 159 144 0 0 1 0 0 0 := K 0 72 87 m25t m26m
lemma m26o : M 1 3 3 0 2 0 1 0 0 0 0 := P (by decide)
lemma m26p : M 3 3 1 0 1 0 3 0 1 0 0 := R (by decide)
lemma m26q : M 1 2 2 0 1 1 0 0 2 1 1 := P (by decide)
lemma m26r : M 1 2 2 0 1 0 1 0 3 1 1 := P (by decide)
lemma m26s : M 2 2 2 0 1 1 1 0 2 1 1 := I 1 0 0 m26q m26r
lemma m26t : M 3 2 2 0 1 2 1 0 1 1 1 := I 1 0 0 m1bs m26s
lemma m26u : M 3 3 2 0 1 2 3 0 1 0 1 := J 2 0 0 (N 0 1 0 1 (U (V ocl))) m26t
lemma m26v : M 3 3 3 0 2 2 3 0 1 0 0 := K 3 0 0 m26p m26u
lemma m26w : M 4 3 3 0 2 2 4 0 0 0 0 := I 2 0 0 m26o m26v
lemma m26x : M 4 6 3 0 5 2 10 0 0 0 0 := J 2 0 0 m26w (N 0 0 3 0 (U (V o29)))
lemma m26y : M 4 6 7 1 17 2 9 0 0 0 0 := K 9 0 1 m26x (N 0 0 0 3 (V (U oon)))
lemma m26z : M 1 3 3 0 4 1 0 0 4 0 0 := P (by decide)
lemma m270 : M 1 3 3 0 4 0 1 0 5 0 0 := P (by decide)
lemma m271 : M 2 3 3 0 4 1 1 0 4 0 0 := I 4 0 0 m26z m270
lemma m272 : M 2 1 3 0 1 2 0 0 6 0 0 := Q (by decide)
lemma m273 : M 1 2 2 0 1 1 0 0 6 1 1 := P (by decide)
lemma m274 : M 1 2 2 0 1 1 0 0 7 1 1 := P (by decide)
lemma m275 : M 2 2 2 0 1 2 0 0 6 1 1 := I 1 0 0 m273 m274
lemma m276 : M 2 2 3 0 3 2 0 0 6 1 0 := K 0 0 0 (N 0 6 1 0 (U (V (U o1)))) m275
lemma m277 : M 2 3 3 0 4 2 0 0 6 0 0 := J 2 0 0 m272 m276
lemma m278 : M 4 3 3 0 4 3 1 0 4 0 0 := I 4 0 0 m271 m277
lemma m279 : M 4 6 3 0 7 3 6 0 4 0 0 := J 3 0 0 m278 (N 0 4 3 0 (U (V ons)))
lemma m27a : M 4 6 7 1 17 7 5 0 4 0 0 := K 5 0 1 m279 (N 0 4 0 3 (V (U o8x)))
lemma m27b : M 8 6 7 2 16 9 14 0 0 0 0 := I 16 1 1 m26y m27a
lemma m27c : M 8 13 7 5 33 6 34 0 0 0 0 := J 6 2 3 m27b (N 0 0 6 0 (U (V o24a)))
lemma m27d : M 8 13 14 15 58 11 24 0 0 0 0 := K 24 5 10 m27c (N 0 0 0 7 (V (U o24h)))
lemma m27e : M 4 6 3 1 5 2 7 0 8 0 0 := J 2 0 1 m1pn (N 0 8 3 0 (U (V o4l)))
lemma m27f : M 4 6 7 2 16 4 6 0 8 0 0 := K 6 1 1 m27e (N 0 8 0 3 (V (U o15v)))
lemma m27g : M 2 1 3 0 1 2 0 0 12 0 0 := Q (by decide)
lemma m27h : M 1 2 2 1 0 0 0 0 12 1 1 := P (by decide)
lemma m27i : M 1 2 2 0 1 0 1 0 13 1 1 := P (by decide)
lemma m27j : M 2 2 2 1 0 0 1 0 12 1 1 := I 0 1 0 m27h m27i
lemma m27k : M 2 2 3 1 0 1 1 0 12 1 0 := K 1 0 1 (N 0 12 1 0 (V (U o6))) m27j
lemma m27l : M 2 3 3 1 1 1 1 0 12 0 0 := J 1 0 1 m27g m27k
lemma m27m : M 3 3 1 0 1 0 3 0 14 0 0 := R (by decide)
lemma m27n : M 1 2 2 0 1 1 0 0 14 1 1 := P (by decide)
lemma m27o : M 1 2 2 0 1 1 0 0 15 1 1 := P (by decide)
lemma m27p : M 1 2 2 0 1 0 1 0 16 1 1 := P (by decide)
lemma m27q : M 2 2 2 0 1 1 1 0 15 1 1 := I 1 0 0 m27o m27p
lemma m27r : M 3 2 2 0 1 2 1 0 14 1 1 := I 1 0 0 m27n m27q
lemma m27s : M 3 3 2 0 1 2 3 0 14 0 1 := J 2 0 0 (N 0 14 0 1 (U (V ocl))) m27r
lemma m27t : M 3 3 3 0 2 2 3 0 14 0 0 := K 3 0 0 m27m m27s
lemma m27u : M 5 3 3 1 1 3 4 0 12 0 0 := I 1 1 0 m27l m27t
lemma m27v : M 5 6 3 1 7 3 5 0 12 0 0 := J 3 1 0 m27u (N 0 12 3 0 (U (V (U oe8))))
lemma m27w : M 5 6 7 2 16 10 4 0 12 0 0 := K 4 1 1 m27v (N 0 12 0 3 (V (U ocd)))
lemma m27x : M 9 6 7 4 14 14 10 0 8 0 0 := I 14 2 2 m27f m27w
lemma m27y : M 9 13 7 9 28 9 27 0 8 0 0 := J 9 4 5 m27x (N 0 8 6 0 (U (V o23f)))
lemma m27z : M 9 13 14 17 56 21 19 0 8 0 0 := K 19 9 8 m27y (N 0 8 0 7 (V (U o24n)))
lemma m280 : M 17 13 14 32 41 32 43 0 0 0 0 := I 41 15 17 m27d m27z
lemma m281 : M 17 26 14 64 89 0 80 0 0 0 0 := J 0 32 32 m280 (N 0 0 13 0 (U (V o25t)))
lemma m282 : M 17 26 29 144 159 0 0 0 0 0 0 := K 0 64 80 m281 (N 0 0 0 14 (V (U o26i)))
lemma leaf110 : Aug 26 29 36 305 0 0 0 := (V (U (combine (by decide) m26n m282)))
lemma o26j : Aug 3 5 7 0 18 6 3 := Z 3 0 0 (V (U oj9)) (V obw)
lemma o26k : Aug 5 6 7 1 10 17 6 := Y 17 0 1 (U o26j) (U oho)
lemma o26l : Aug 4 5 7 1 7 7 9 := Z 9 0 1 (V (U o2a)) (V o95)
lemma o26m : Aug 3 4 5 1 4 6 3 := Z 3 0 1 (V (U o2h)) (V (U oqc))
lemma o26n : Aug 3 5 6 1 6 5 6 := Z 6 0 1 (V (U o53)) (V o26m)
lemma o26o : Aug 5 6 7 2 12 14 5 := Z 5 1 1 (V (U o26n)) (V (U oa8))
lemma o26p : Aug 5 7 7 2 10 9 14 := Z 14 0 2 (V (U oef)) (V (U o5s))
lemma o26q : Aug 5 7 13 4 22 14 12 := Z 12 2 2 (V o26o) o26p
lemma o26r : Aug 1 5 6 0 5 5 0 := matrix_leaf (by decide)
lemma o26s : Aug 5 6 6 1 9 4 16 := Z 16 0 1 (V (U o1b6)) (V (U ouv))
lemma o26t : Aug 5 6 7 1 14 16 4 := Z 4 0 1 (V (U o26r)) (V o26s)
lemma o26u : Aug 5 7 7 2 10 8 15 := Z 15 1 1 (V (U oja)) (V (U o1r6))
lemma o26v : Aug 5 7 13 3 24 12 14 := Z 14 1 2 (V o26t) o26u
lemma o26w : Aug 5 7 7 2 17 4 14 := Z 14 1 1 (V (U o6u)) (V (U o16t))
lemma o26x : Aug 5 7 13 4 26 11 12 := Z 12 2 2 (V o103) o26w
lemma o26y : Aug 5 13 14 7 50 26 8 := Z 8 3 4 (V o26v) (V o26x)
lemma o26z : Aug 4 5 6 0 5 8 10 := Z 10 0 0 (V (U ole)) (V (U o2a))
lemma o270 : Aug 5 6 7 2 4 17 8 := Z 8 1 1 (V (U o127)) (V (U o1dj))
lemma o271 : Aug 2 5 7 2 17 1 1 := Z 1 1 1 (V o2p) (V ob4)
lemma o272 : Aug 4 5 5 0 15 2 6 := X 15 0 0 o3m o54
lemma o273 : Aug 4 5 7 0 19 10 2 := Z 2 0 0 (V (U oib)) (V o272)
lemma o274 : Aug 5 6 7 2 11 17 3 := Y 17 2 0 (U o271) (U o273)
lemma o275 : Aug 5 7 12 4 15 11 15 := Z 15 2 2 (V o270) (V o274)
lemma o276 : Aug 4 5 7 3 6 5 7 := Z 7 1 2 (V (U o7g)) (V o34)
lemma o277 : Aug 5 6 7 3 2 16 8 := Z 8 1 2 (V (U oke)) (V (U oyw))
lemma o278 : Aug 5 7 7 3 8 6 16 := Z 16 1 2 (V (U oko)) (V (U okl))
lemma o279 : Aug 5 7 13 6 10 14 13 := Z 13 3 3 (V o277) o278
lemma o27a : Aug 5 6 7 1 7 16 9 := Z 9 0 1 (V (U o13i)) (V (U o1dj))
lemma o27b : Aug 5 7 12 3 19 13 14 := Z 14 1 2 (V o27a) (V o109)
lemma o27c : Aug 5 7 12 4 28 12 9 := Z 9 2 2 (V o132) (V o132)
lemma o27d : Aug 5 12 14 7 47 23 9 := Z 9 3 4 (V o27b) (V o27c)
lemma o27e : Aug 5 7 7 2 10 10 13 := Z 13 1 1 (V (U ooa)) (V (U o5j))
lemma o27f : Aug 5 7 13 4 23 15 11 := Z 11 2 2 (V o1tm) o27e
lemma o27g : Aug 5 13 14 8 46 22 11 := Z 11 4 4 (V o27f) (V o27f)
lemma o27h : Aug 5 14 25 15 93 20 15 := Z 15 7 8 (V o27d) (V o27g)
lemma o27i : Aug 6 7 11 5 29 16 6 := Z 6 2 3 (V (U o103)) (V (U o19x))
lemma o27j : Aug 6 6 7 3 12 18 3 := Z 3 0 3 (V (U o1vj)) (V (U o1wd))
lemma o27k : Aug 6 7 11 5 31 8 10 := Z 10 2 3 (V (U o1tm)) (V (U o27j))
lemma o27l : Aug 3 6 6 0 12 2 10 := Z 10 0 0 (V ogt) (V ogt)
lemma o27m : Aug 4 6 6 3 9 3 8 := Z 8 1 2 (V (U o8u)) (V o1iz)
lemma o27n : Aug 6 6 7 3 5 18 9 := Z 9 0 3 (V (U o27l)) (V (U o27m))
lemma o27o : Aug 6 7 11 5 31 19 3 := Z 3 2 3 (V (U o10m)) (V (U o27n))
lemma o27p : Aug 7 11 12 10 27 13 26 := Z 26 5 5 (V (U o27k)) (V (U o27o))
lemma o27q : Aug 6 7 11 5 33 11 7 := Z 7 2 3 (V (U o12c)) (V (U o1p7))
lemma o27r : Aug 7 11 12 10 22 14 28 := Z 28 5 5 (V (U o27q)) (V (U o27q))
lemma o27s : Aug 2 5 6 0 10 2 5 := Z 5 0 0 (V otf) (V otf)
lemma o27t : Aug 3 5 5 0 15 0 6 := X 15 0 0 o3l o3m
lemma o27u : Aug 5 5 6 0 2 10 15 := Z 15 0 0 (V (U o27t)) (V (U o55))
lemma o27v : Aug 5 6 7 0 4 20 10 := Z 10 0 0 (V (U o27s)) (V o27u)
lemma o27w : Aug 3 6 6 0 14 2 9 := Z 9 0 0 (V oi4) (V oi4)
lemma o27x : Aug 4 6 6 1 13 1 12 := Z 12 0 1 (V (U oux)) (V oon)
lemma o27y : Aug 6 6 7 1 3 21 13 := Z 13 0 1 (V (U o27w)) (V (U o27x))
lemma o27z : Aug 6 7 11 1 41 23 3 := Z 3 0 1 (V (U o27v)) (V (U o27y))
lemma o280 : Aug 3 5 6 2 5 3 6 := Y 3 2 0 (U of9) okd
lemma o281 : Aug 5 6 7 4 7 15 3 := Z 3 2 2 (V (U o280)) (V (U oaf))
lemma o282 : Aug 3 3 6 3 0 6 1 := Z 1 1 2 (V (U o4z)) opw
lemma o283 : Aug 3 6 6 3 5 3 6 := Z 6 0 3 (V ohc) (V o282)
lemma o284 : Aug 2 4 6 0 14 2 2 := Z 2 0 0 (V oz) (V oz)
lemma o285 : Aug 4 6 6 1 7 4 13 := Z 13 0 1 (V (U o284)) (V o1jm)
lemma o286 : Aug 6 6 7 4 7 19 4 := Z 4 3 1 (V (U o283)) (V (U o285))
lemma o287 : Aug 6 7 11 8 34 7 3 := Z 3 4 4 (V (U o281)) (V (U o286))
lemma o288 : Aug 7 11 12 9 30 6 33 := Z 33 1 8 (V (U o27z)) (V (U o287))
lemma o289 : Aug 6 7 11 4 27 13 11 := Z 11 2 2 (V (U o1tm)) (V (U o1pn))
lemma o28a : Aug 6 7 11 5 26 17 7 := Z 7 2 3 (V (U o128)) (V (U o1p7))
lemma o28b : Aug 7 11 12 9 30 18 22 := Z 22 4 5 (V (U o289)) (V (U o28a))
lemma o28c : Aug 11 12 14 18 24 55 21 := Z 21 9 9 (V (U o288)) (V (U o28b))
lemma o28d : Aug 12 14 22 36 110 42 6 := Z 6 18 18 (V (U o28c)) (V (U o28c))
lemma o28e : Aug 4 5 6 0 7 4 12 := Z 12 0 0 (V (U o23)) (V o1xh)
lemma o28f : Aug 5 6 7 2 7 18 5 := Z 5 2 0 (V (U o280)) (V (U o28e))
lemma o28g : Aug 6 7 10 3 32 15 6 := Z 6 1 2 (V (U ozv)) (V (U o28f))
lemma o28h : Aug 7 10 12 6 30 12 29 := Z 29 3 3 (V (U o28g)) (V (U o28g))
lemma o28i : Aug 5 6 7 2 5 15 9 := Z 9 1 1 (V (U oke)) (V (U oyv))
lemma o28j : Aug 6 7 10 3 33 17 4 := Z 4 1 2 (V (U o11o)) (V (U o28i))
lemma o28k : Aug 5 6 7 2 8 16 6 := Z 6 1 1 (V (U ozc)) (V (U or3))
lemma o28l : Aug 6 7 10 4 32 12 6 := Z 6 2 2 (V (U o28k)) (V (U o28k))
lemma o28m : Aug 7 10 12 7 29 10 29 := Z 29 3 4 (V (U o28j)) (V (U o28l))
lemma o28n : Aug 10 12 14 13 22 58 23 := Z 23 6 7 (V (U o28h)) (V (U o28m))
lemma o28o : Aug 3 6 6 0 14 3 8 := Y 3 0 0 ot3 (U oue)
lemma o28p : Aug 6 6 7 1 7 17 13 := Z 13 0 1 (V (U o28o)) (V (U o1gl))
lemma o28q : Aug 3 3 6 0 4 12 1 := Z 1 0 0 (V (U o5z)) (V (U o5z))
lemma o28r : Aug 3 6 6 0 8 2 12 := Z 12 0 0 (V o28q) (V o28q)
lemma o28s : Aug 6 6 7 1 7 24 7 := Z 7 0 1 (V (U o28r)) (V (U oot))
lemma o28t : Aug 6 7 12 2 41 20 6 := Z 6 1 1 (V (U o28p)) (V (U o28s))
lemma o28u : Aug 6 6 7 1 6 18 13 := Z 13 0 1 (V (U o28o)) (V (U o1p2))
lemma o28v : Aug 3 6 6 0 10 1 12 := Z 12 0 0 (V o28q) (V o1ix)
lemma o28w : Aug 6 6 7 2 5 22 8 := Z 8 0 2 (V (U o28v)) (V (U o8t))
lemma o28x : Aug 6 7 12 3 40 21 4 := Z 4 1 2 (V (U o28u)) (V (U o28w))
lemma o28y : Aug 7 12 12 5 41 10 38 := Z 38 2 3 (V (U o28t)) (V (U o28x))
lemma o28z : Aug 6 6 7 0 5 16 18 := Z 18 0 0 (V (U o1ps)) (V (U o1kf))
lemma o290 : Aug 4 4 6 0 8 13 2 := Z 2 0 0 (U (V (U o4q))) (V (U oly))
lemma o291 : Aug 4 6 6 0 12 3 13 := Z 13 0 0 (V (U oux)) (V o290)
lemma o292 : Aug 6 6 7 0 5 23 12 := Z 12 0 0 (V (U o27l)) (V (U o291))
lemma o293 : Aug 6 7 12 0 39 30 5 := Z 5 0 0 (V (U o28z)) (V (U o292))
lemma o294 : Aug 3 6 6 3 7 3 5 := Y 3 0 3 o129 ovo
lemma o295 : Aug 3 4 6 3 7 0 3 := Z 3 0 3 (V o18z) (V o14z)
lemma o296 : Aug 4 6 6 5 5 4 5 := Z 5 2 3 (V (U o14m)) (V (U o295))
lemma o297 : Aug 6 6 7 8 7 10 2 := Z 2 3 5 (V (U o294)) (V (U o296))
lemma o298 : Aug 6 7 12 11 28 5 4 := Z 4 3 8 (V (U o27j)) (V (U o297))
lemma o299 : Aug 7 12 12 11 35 9 28 := Z 28 0 11 (V (U o293)) (V (U o298))
lemma o29a : Aug 12 12 14 16 19 66 30 := Z 30 5 11 (V (U o28y)) (V (U o299))
lemma o29b : Aug 12 14 22 29 124 53 6 := Z 6 13 16 (V (U o28n)) (V (U o29a))
lemma o29c : Aug 6 7 10 4 30 8 10 := Z 10 2 2 (V (U o109)) (V (U o109))
lemma o29d : Aug 6 7 10 5 29 13 5 := Z 5 2 3 (V (U o28k)) (V (U o12p))
lemma o29e : Aug 7 10 12 9 21 15 25 := Z 25 4 5 (V (U o29c)) (V (U o29d))
lemma o29f : Aug 3 5 6 3 0 6 4 := Z 4 1 2 (V (U o50)) (V opx)
lemma o29g : Aug 4 5 6 0 3 6 13 := Z 13 0 0 (V (U oxg)) (V on3)
lemma o29h : Aug 5 6 7 3 12 17 0 := Z 0 3 0 (V (U o29f)) (V (U o29g))
lemma o29i : Aug 6 7 10 5 30 5 10 := Z 10 2 3 (V (U o1tm)) (V (U o29h))
lemma o29j : Aug 7 10 12 10 20 13 25 := Z 25 5 5 (V (U o29i)) (V (U o12f))
lemma o29k : Aug 10 12 14 19 28 50 11 := Z 11 9 10 (V (U o29e)) (V (U o29j))
lemma o29l : Aug 4 6 6 0 9 5 13 := Z 13 0 0 (V (U oux)) (V oos)
lemma o29m : Aug 6 6 6 0 8 9 19 := Y 9 0 0 (U o1r1) (U o29l)
lemma o29n : Aug 6 6 12 3 17 34 5 := Z 5 0 3 (V (U o29m)) (V (U ov2))
lemma o29o : Aug 2 6 6 1 18 1 3 := Z 3 0 1 (V ofq) (V ogb)
lemma o29p : Aug 6 6 6 3 4 8 16 := Z 16 1 2 (V (U o29o)) (V (U otl))
lemma o29q : Aug 6 6 12 6 9 31 5 := Z 5 3 3 (V o29p) (V ov2)
lemma o29r : Aug 6 12 12 9 26 10 28 := Z 28 3 6 (V o29n) (V o29q)
lemma o29s : Aug 4 6 6 0 9 6 12 := Z 12 0 0 (V (U obt)) (V (U oqv))
lemma o29t : Aug 6 6 8 3 12 19 6 := Z 6 0 3 (V (U o29s)) (V (U owk))
lemma o29u : Aug 6 6 8 4 11 21 3 := Z 3 2 2 (V (U o1a8)) (V (U obv))
lemma o29v : Aug 6 8 12 7 40 9 8 := Z 8 3 4 (V (U o29t)) (V (U o29u))
lemma o29w : Aug 4 6 6 3 6 5 8 := Z 8 1 2 (V (U o8u)) (V o1wc)
lemma o29x : Aug 6 6 8 3 10 21 6 := Z 6 0 3 (V (U o29l)) (V (U o29w))
lemma o29y : Aug 6 8 12 7 40 12 6 := Z 6 3 4 (V (U o29x)) (V (U o8z))
lemma o29z : Aug 8 12 12 14 21 14 33 := Z 33 7 7 (V (U o29v)) (V (U o29y))
lemma o2a0 : Aug 12 12 14 23 24 61 12 := Z 12 9 14 (V (U o29r)) (V (U o29z))
lemma o2a1 : Aug 12 14 22 42 111 23 5 := Z 5 19 23 (V (U o29k)) (V (U o2a0))
lemma o2a2 : Aug 14 22 24 71 76 11 82 := Z 82 29 42 (V (U o29b)) (V (U o2a1))
lemma o2a3 : Aug 5 6 7 1 11 15 7 := Z 7 0 1 (V (U o1u8)) (V (U or3))
lemma o2a4 : Aug 6 7 11 3 32 15 9 := Z 9 1 2 (V (U o2a3)) (V (U o1va))
lemma o2a5 : Aug 7 11 13 7 40 14 28 := Z 28 3 4 (V (U o2a4)) (V o159)
lemma o2a6 : Aug 6 7 11 4 32 15 7 := Z 7 2 2 (V (U o103)) (V (U o1ou))
lemma o2a7 : Aug 7 11 13 8 39 12 28 := Z 28 4 4 (V (U o2a6)) (V o17t)
lemma o2a8 : Aug 11 13 14 15 26 56 32 := Z 32 7 8 (V (U o2a5)) (V (U o2a7))
lemma o2a9 : Aug 1 6 7 0 12 5 0 := matrix_leaf (by decide)
lemma o2aa : Aug 4 4 6 0 2 4 12 := Z 12 0 0 (V (U oc2)) (V (U oc2))
lemma o2ab : Aug 4 6 7 1 11 17 1 := Z 1 1 0 (V (U o1rs)) (V (U o2aa))
lemma o2ac : Aug 5 6 7 1 11 22 1 := X 11 0 1 o2a9 o2ab
lemma o2ad : Aug 6 7 11 3 39 9 9 := Z 9 1 2 (V (U o2ac)) (V (U o1va))
lemma o2ae : Aug 3 4 7 0 19 5 1 := Z 1 0 0 (V (U o4u)) (V oc2)
lemma o2af : Aug 3 7 7 0 28 4 5 := Z 5 0 0 (V (U o24d)) (V o2ae)
lemma o2ag : Aug 1 4 7 0 7 0 3 := matrix_leaf (by decide)
lemma o2ah : Aug 3 4 6 0 2 12 3 := Z 3 0 0 (V ofd) (V ofd)
lemma o2ai : Aug 3 4 4 0 4 0 9 := Z 9 0 0 (V (U oct)) (V (U oct))
lemma o2aj : Aug 4 4 6 0 2 16 4 := Z 4 0 0 (V (U o2ai)) (V (U odi))
lemma o2ak : Aug 4 6 7 0 28 7 2 := Z 2 0 0 (V (U o2ah)) (V (U o2aj))
lemma o2al : Aug 4 7 7 0 28 5 7 := Z 7 0 0 (V (U o2ag)) (V o2ak)
lemma o2am : Aug 7 7 7 0 9 12 28 := Z 28 0 0 (V (U o2af)) (V (U o2al))
lemma o2an : Aug 7 7 11 4 18 38 5 := Z 5 4 0 (V (U o17s)) (V (U o2am))
lemma o2ao : Aug 7 11 13 7 27 14 35 := Z 35 3 4 (V (U o2ad)) (V o2an)
lemma o2ap : Aug 3 6 6 0 4 4 12 := Z 12 0 0 (V o11s) (V o11s)
lemma o2aq : Aug 2 4 6 1 14 1 1 := Z 1 0 1 (V oct) (V o1c)
lemma o2ar : Aug 2 4 6 0 15 0 3 := Z 3 0 0 (V (U o3d)) o6o
lemma o2as : Aug 4 4 6 1 1 14 4 := Y 14 0 1 (U o2ar) (U o2aq)
lemma o2at : Aug 4 6 6 2 2 5 13 := Z 13 1 1 (V (U o2aq)) (V o2as)
lemma o2au : Aug 6 6 7 2 9 25 2 := Z 2 0 2 (V (U o2ap)) (V (U o2at))
lemma o2av : Aug 6 7 11 4 39 9 7 := Z 7 2 2 (V (U o103)) (V (U o2au))
lemma o2aw : Aug 7 7 11 4 17 39 5 := Z 5 4 0 (V (U o152)) (V (U o2am))
lemma o2ax : Aug 7 11 13 8 26 12 35 := Z 35 4 4 (V (U o2av)) (V o2aw)
lemma o2ay : Aug 11 13 14 15 26 70 19 := Z 19 7 8 (V (U o2ao)) (V (U o2ax))
lemma o2az : Aug 13 14 22 30 126 51 11 := Z 11 15 15 (V (U o2a8)) (V (U o2ay))
lemma o2b0 : Aug 5 7 7 2 10 6 17 := Z 17 1 1 (V (U oko)) (V (U oy4))
lemma o2b1 : Aug 3 3 6 0 3 9 3 := Z 3 0 0 (V o6a) (V o4h)
lemma o2b2 : Aug 3 4 6 0 14 3 3 := Z 3 0 0 (V (U ons)) (V (U ocu))
lemma o2b3 : Aug 3 6 7 0 23 6 3 := Z 3 0 0 (V (U o2b1)) (V o2b2)
lemma o2b4 : Aug 4 6 7 1 22 5 5 := Z 5 0 1 (V (U o1sr)) (V (U o8x))
lemma o2b5 : Aug 6 7 7 1 11 8 22 := Z 22 0 1 (V (U o2b3)) (V (U o2b4))
lemma o2b6 : Aug 7 7 11 3 14 39 9 := Z 9 2 1 (V (U o2b0)) (V (U o2b5))
lemma o2b7 : Aug 7 11 13 6 23 18 36 := Z 36 3 3 (V (U o2ad)) (V o2b6)
lemma o2b8 : Aug 11 13 14 12 36 72 17 := Z 17 6 6 (V (U o2b7)) (V (U o2b7))
lemma o2b9 : Aug 5 7 7 1 12 7 17 := Z 17 0 1 (V (U o26j)) (V (U oir))
lemma o2ba : Aug 3 6 7 2 18 5 2 := Z 2 0 2 (V (U ozw)) (V owj)
lemma o2bb : Aug 6 7 7 4 9 8 16 := Z 16 2 2 (V (U o2ba)) (V (U o192))
lemma o2bc : Aug 7 7 11 5 15 33 8 := Z 8 1 4 (V (U o2b9)) (V (U o2bb))
lemma o2bd : Aug 7 11 13 9 33 12 29 := Z 29 4 5 (V (U o19l)) (V o2bc)
lemma o2be : Aug 6 6 7 4 8 11 10 := Z 10 3 1 (V (U o10i)) (V (U o19p))
lemma o2bf : Aug 6 7 11 7 27 13 5 := Z 5 3 4 (V (U o140)) (V (U o2be))
lemma o2bg : Aug 7 7 11 9 13 25 6 := Z 6 6 3 (V (U o16l)) (V (U o193))
lemma o2bh : Aug 7 11 13 16 26 11 18 := Z 18 7 9 (V (U o2bf)) (V o2bg)
lemma o2bi : Aug 11 13 14 25 23 47 17 := Z 17 9 16 (V (U o2bd)) (V (U o2bh))
lemma o2bj : Aug 13 14 22 37 119 34 11 := Z 11 12 25 (V (U o2b8)) (V (U o2bi))
lemma o2bk : Aug 14 22 26 67 85 22 89 := Z 89 30 37 (V (U o2az)) (V (U o2bj))
lemma o2bl : Aug 6 6 10 4 9 26 7 := Z 7 1 3 (V (U oqw)) (V ov2)
lemma o2bm : Aug 6 6 10 4 14 26 4 := Z 4 2 2 (V (U otr)) (V (U otr))
lemma o2bn : Aug 6 10 12 8 23 11 22 := Z 22 4 4 (V o2bl) (V o2bm)
lemma o2bo : Aug 4 6 8 2 15 14 2 := Z 2 0 2 (V (U o204)) (V (U o25u))
lemma o2bp : Aug 6 8 10 5 31 8 12 := Z 12 2 3 (V (U o2bo)) (V (U o1r4))
lemma o2bq : Aug 6 6 8 3 10 17 9 := Z 9 0 3 (V (U o1rg)) (V (U o19w))
lemma o2br : Aug 6 8 10 5 31 13 8 := Z 8 2 3 (V (U o8r)) (V (U o2bq))
lemma o2bs : Aug 8 10 12 10 21 20 26 := Z 26 5 5 (V (U o2bp)) (V (U o2br))
lemma o2bt : Aug 10 12 14 18 31 48 13 := Z 13 8 10 (V (U o2bn)) (V (U o2bs))
lemma o2bu : Aug 3 6 6 0 10 5 8 := Y 5 0 0 ofa ofa
lemma o2bv : Aug 6 6 6 0 9 10 17 := Y 10 0 0 (U o1ot) (U o2bu)
lemma o2bw : Aug 6 6 6 3 6 9 13 := Z 13 0 3 (V (U o10n)) (U (V (U ovp)))
lemma o2bx : Aug 6 6 12 3 19 30 6 := Z 6 0 3 (V (U o2bv)) (V (U o2bw))
lemma o2by : Aug 6 6 12 6 11 27 6 := Z 6 3 3 (V o1ux) (V o2bw)
lemma o2bz : Aug 6 12 12 9 30 12 24 := Z 24 3 6 (V o2bx) (V o2by)
lemma o2c0 : Aug 6 8 12 6 38 12 9 := Z 9 3 3 (V (U o29t)) (V (U o29t))
lemma o2c1 : Aug 6 8 12 6 38 15 7 := Z 7 3 3 (V (U o2bq)) (V (U o29x))
lemma o2c2 : Aug 8 12 12 12 27 16 32 := Z 32 6 6 (V (U o2c0)) (V (U o2c1))
lemma o2c3 : Aug 12 12 14 21 28 56 18 := Z 18 9 12 (V (U o2bz)) (V (U o2c2))
lemma o2c4 : Aug 12 14 22 39 104 31 10 := Z 10 18 21 (V (U o2bt)) (V (U o2c3))
lemma o2c5 : Aug 6 8 10 6 30 11 8 := Z 8 3 3 (V (U o1nx)) (V (U oag))
lemma o2c6 : Aug 6 10 14 10 57 12 7 := Z 7 4 6 (V (U ots)) (V o2c5)
lemma o2c7 : Aug 7 8 10 4 14 30 13 := Z 13 2 2 (V (U o233)) (V (U o233))
lemma o2c8 : Aug 5 7 8 2 16 4 17 := Z 17 1 1 (V (U oy4)) (V (U oy4))
lemma o2c9 : Aug 5 7 8 3 15 9 11 := Z 11 1 2 (V (U o1xz)) (V (U oer))
lemma o2ca : Aug 7 8 10 5 13 28 13 := Z 13 2 3 (V (U o2c8)) (V (U o2c9))
lemma o2cb : Aug 8 10 14 9 58 26 9 := Z 9 4 5 (V (U o2c7)) (V (U o2ca))
lemma o2cc : Aug 10 14 14 19 38 16 48 := Z 48 10 9 (V (U o2c6)) (V (U o2cb))
lemma o2cd : Aug 7 7 12 6 17 31 9 := Z 9 3 3 (V (U o1py)) (V (U o16q))
lemma o2ce : Aug 4 4 6 0 2 10 8 := Z 8 0 0 (V (U ol7)) (V (U o1o))
lemma o2cf : Aug 4 6 7 0 22 11 2 := Z 2 0 0 (V (U o2ah)) (V (U o2ce))
lemma o2cg : Aug 6 7 7 0 14 8 22 := Z 22 0 0 (V (U o1f8)) (V (U o2cf))
lemma o2ch : Aug 7 7 12 7 16 32 7 := Z 7 0 7 (V (U o2cg)) (V (U o16d))
lemma o2ci : Aug 7 12 14 13 63 16 10 := Z 10 6 7 (V (U o2cd)) (V (U o2ch))
lemma o2cj : Aug 3 3 6 0 3 15 0 := X 3 0 0 ot1 ot2
lemma o2ck : Aug 3 6 7 0 21 7 3 := Z 3 0 0 (V (U o2cj)) (V orf)
lemma o2cl : Aug 4 4 6 0 6 12 4 := Z 4 0 0 (V (U o1z)) (V (U o1z))
lemma o2cm : Aug 4 6 7 0 21 7 6 := Z 6 0 0 (V (U o17x)) (V (U o2cl))
lemma o2cn : Aug 6 7 7 0 14 9 21 := Z 21 0 0 (V (U o2ck)) (V (U o2cm))
lemma o2co : Aug 7 7 12 7 17 31 7 := Z 7 0 7 (V (U o2cn)) (V (U o16d))
lemma o2cp : Aug 7 12 14 14 62 14 10 := Z 10 7 7 (V (U o2co)) (V (U o2co))
lemma o2cq : Aug 12 14 14 27 30 20 49 := Z 49 13 14 (V (U o2ci)) (V (U o2cp))
lemma o2cr : Aug 14 14 22 46 36 97 11 := Z 11 19 27 (V (U o2cc)) (V (U o2cq))
lemma o2cs : Aug 14 22 26 85 67 21 58 := Z 58 39 46 (V (U o2c4)) (V o2cr)
lemma o2ct : Aug 22 26 28 152 43 147 0 := Z 0 67 85 (V (U o2bk)) (V (U o2cs))
lemma m283 : M 1 2 4 0 2 2 0 1 2 0 0 := P (by decide)
lemma m284 : M 2 2 4 2 0 0 0 1 3 0 0 := K 0 0 2 me (N 1 3 0 2 o1ed)
lemma m285 : M 3 2 4 2 0 2 0 1 2 0 0 := I 0 0 2 m283 m284
lemma m286 : M 3 3 4 2 0 2 2 1 2 0 0 := J 2 2 0 m285 (N 1 2 2 0 (U o2g))
lemma m287 : M 5 3 4 2 0 2 4 1 0 0 0 := I 0 0 2 m52 m286
lemma m288 : M 5 3 2 0 1 3 6 1 0 0 4 := I 1 0 0 mmz (N 1 2 0 4 (V (U o3r)))
lemma m289 : M 5 3 6 2 1 5 4 1 0 0 0 := K 4 2 0 m287 m288
lemma m28a : M 2 1 4 0 0 2 1 1 0 3 0 := Q (by decide)
lemma m28b : M 2 2 4 0 2 2 1 1 0 3 0 := J 2 0 0 m28a mi7
lemma m28c : M 2 1 4 0 0 2 1 1 0 5 0 := Q (by decide)
lemma m28d : M 2 2 4 0 2 2 1 1 0 5 0 := J 2 0 0 m28c m1rd
lemma m28e : M 2 4 4 0 4 2 2 1 0 3 0 := J 2 0 0 m28b m28d
lemma m28f : M 5 4 4 0 4 4 9 1 0 3 0 := I 4 0 0 m28e (N 1 2 3 0 odi)
lemma m28g : M 5 4 6 0 6 7 9 1 0 3 0 := K 9 0 0 m28f (N 1 0 3 4 (U (V (U o45))))
lemma m28h : M 5 7 6 2 7 5 13 1 0 0 0 := J 5 2 0 m289 m28g
lemma m28i : M 2 1 3 0 0 3 0 1 0 0 6 := Q (by decide)
lemma m28j : M 2 1 2 0 0 2 0 1 0 1 7 := Q (by decide)
lemma m28k : M 2 2 2 1 0 1 0 1 0 1 7 := J 1 0 1 m28j (N 1 0 2 7 (U o7))
lemma m28l : M 2 2 3 1 0 2 0 1 0 1 6 := K 0 0 1 m1wm m28k
lemma m28m : M 2 3 3 1 0 2 0 1 0 0 6 := J 2 0 1 m28i m28l
lemma m28n : M 5 3 3 1 0 4 6 1 0 0 6 := I 0 1 0 m28m (N 1 2 0 6 o5z)
lemma m28o : M 2 1 3 0 0 0 1 1 0 0 9 := Q (by decide)
lemma m28p : M 2 2 1 0 1 0 1 1 0 1 9 := R (by decide)
lemma m28q : M 1 2 2 0 2 0 0 1 0 1 10 := P (by decide)
lemma m28r : M 2 2 2 0 2 0 1 1 0 1 10 := I 2 0 0 m28q (N 1 1 1 10 o6)
lemma m28s : M 2 2 3 0 3 0 1 1 0 1 9 := K 1 0 0 m28p m28r
lemma m28t : M 2 3 3 0 3 0 2 1 0 0 9 := J 0 0 0 m28o m28s
lemma m28u : M 5 3 3 0 3 1 7 1 0 0 9 := I 3 0 0 m28t (N 1 2 0 9 (U o6a))
lemma m28v : M 5 3 6 1 3 5 6 1 0 0 6 := K 6 1 0 m28n m28u
lemma m28w : M 5 7 6 2 12 4 13 1 0 0 6 := J 4 1 1 m28v (N 1 0 3 6 (U ocd))
lemma m28x : M 5 7 12 4 19 9 11 1 0 0 0 := K 11 2 2 m28h m28w
lemma m28y : M 2 1 3 0 0 1 1 1 0 7 0 := Q (by decide)
lemma m28z : M 2 2 1 0 0 0 2 1 0 8 0 := R (by decide)
lemma m290 : M 2 1 2 1 0 0 0 1 0 8 1 := Q (by decide)
lemma m291 : M 2 2 2 1 0 0 1 1 0 8 1 := J 0 1 0 m290 mxf
lemma m292 : M 2 2 3 1 0 0 1 1 0 8 0 := K 1 0 1 m28z m291
lemma m293 : M 2 3 3 1 0 0 2 1 0 7 0 := J 0 0 1 m28y m292
lemma m294 : M 5 3 3 1 0 3 7 1 0 7 0 := I 0 1 0 m293 (N 1 2 7 0 o6a)
lemma m295 : M 5 3 6 1 3 5 7 1 0 7 0 := K 7 1 0 m294 (N 1 0 7 3 (U (V o4i)))
lemma m296 : M 1 4 3 0 4 0 0 1 0 10 0 := P (by decide)
lemma m297 : M 5 4 3 1 3 0 9 1 0 10 0 := I 3 0 1 m296 (N 1 1 10 0 (U (V (U ofk))))
lemma m298 : M 5 4 6 1 5 5 9 1 0 10 0 := K 9 1 0 m297 (N 1 0 10 3 (U (V (U o2a))))
lemma m299 : M 5 7 6 2 8 4 16 1 0 7 0 := J 4 1 1 m295 m298
lemma m29a : M 5 7 12 3 18 10 15 1 0 7 0 := K 15 2 1 m299 (N 1 0 7 6 (V o26k))
lemma m29b : M 5 14 12 7 37 6 26 1 0 0 0 := J 6 4 3 m28x m29a
lemma m29c : M 2 1 2 0 0 0 1 1 0 0 12 := Q (by decide)
lemma m29d : M 1 2 2 0 2 0 0 1 0 1 12 := P (by decide)
lemma m29e : M 2 2 2 0 2 0 1 1 0 1 12 := I 2 0 0 m29d (N 1 1 1 12 o6)
lemma m29f : M 2 3 2 0 2 0 2 1 0 0 12 := J 0 0 0 m29c m29e
lemma m29g : M 5 3 2 0 2 2 5 1 0 0 12 := I 2 0 0 m29f (N 1 2 0 12 (V (U og)))
lemma m29h : M 2 1 2 0 0 2 0 1 0 0 14 := Q (by decide)
lemma m29i : M 2 1 2 0 0 2 0 1 0 1 14 := Q (by decide)
lemma m29j : M 2 2 2 0 1 2 0 1 0 1 14 := J 2 0 0 m29i (N 1 0 2 14 (U (V o6)))
lemma m29k : M 2 3 2 0 1 2 0 1 0 0 14 := J 2 0 0 m29h m29j
lemma m29l : M 2 1 2 0 0 2 0 1 0 0 16 := Q (by decide)
lemma m29m : M 2 1 2 0 0 2 0 1 0 1 16 := Q (by decide)
lemma m29n : M 2 2 2 0 1 2 0 1 0 1 16 := J 2 0 0 m29m (N 1 0 2 16 (U (V o6)))
lemma m29o : M 2 3 2 0 1 2 0 1 0 0 16 := J 2 0 0 m29l m29n
lemma m29p : M 2 3 4 0 2 4 0 1 0 0 14 := K 0 0 0 m29k m29o
lemma m29q : M 5 3 4 1 1 7 4 1 0 0 14 := I 1 0 1 m29p (N 1 2 0 14 oj5)
lemma m29r : M 5 3 6 1 3 9 4 1 0 0 12 := K 4 0 1 m29g m29q
lemma m29s : M 5 7 6 2 4 8 15 1 0 0 12 := J 8 1 1 m29r (N 1 0 3 12 (U o1dj))
lemma m29t : M 2 1 3 0 0 3 0 1 0 0 18 := Q (by decide)
lemma m29u : M 2 2 1 0 0 1 1 1 0 1 18 := R (by decide)
lemma m29v : M 1 2 2 0 0 0 1 1 0 1 19 := P (by decide)
lemma m29w : M 2 2 2 0 0 2 1 1 0 1 19 := I 0 0 0 m29v (N 1 1 1 19 (V o1))
lemma m29x : M 2 2 3 0 0 3 1 1 0 1 18 := K 1 0 0 m29u m29w
lemma m29y : M 2 3 3 0 0 3 1 1 0 0 18 := J 3 0 0 m29t m29x
lemma m29z : M 5 3 3 0 0 6 7 1 0 0 18 := I 0 0 0 m29y (N 1 2 0 18 ohg)
lemma m2a0 : M 2 1 2 0 0 0 1 1 0 0 23 := Q (by decide)
lemma m2a1 : M 1 2 2 0 2 0 0 1 0 1 23 := P (by decide)
lemma m2a2 : M 2 2 2 0 2 0 1 1 0 1 23 := I 2 0 0 m2a1 (N 1 1 1 23 o6)
lemma m2a3 : M 2 3 2 0 2 0 2 1 0 0 23 := J 0 0 0 m2a0 m2a2
lemma m2a4 : M 2 3 4 0 4 0 2 1 0 0 21 := K 2 0 0 m14d m2a3
lemma m2a5 : M 5 3 4 1 3 1 6 1 0 0 21 := I 3 0 1 m2a4 (N 1 2 0 21 (U oj5))
lemma m2a6 : M 5 3 7 1 3 7 6 1 0 0 18 := K 6 0 1 m29z m2a5
lemma m2a7 : M 5 7 7 2 10 6 15 1 0 0 18 := J 6 1 1 m2a6 (N 1 0 3 18 (U o26l))
lemma m2a8 : M 5 7 13 4 14 14 13 1 0 0 12 := K 13 2 2 m29s m2a7
lemma m2a9 : M 5 14 13 8 36 10 25 1 0 0 12 := J 10 4 4 m2a8 (N 1 0 7 12 o26q)
lemma m2aa : M 5 14 25 15 73 16 18 1 0 0 0 := K 18 7 8 m29b m2a9
lemma m2ab : M 2 1 3 0 0 1 1 1 0 14 0 := Q (by decide)
lemma m2ac : M 2 3 3 1 0 0 2 1 0 14 0 := J 0 0 1 m2ab m24y
lemma m2ad : M 5 3 3 1 0 5 5 1 0 14 0 := I 0 1 0 m2ac (N 1 2 14 0 (V o6a))
lemma m2ae : M 5 3 6 1 3 9 5 1 0 14 0 := K 5 1 0 m2ad (N 1 0 14 3 (U (V odu)))
lemma m2af : M 2 2 1 0 0 0 2 1 0 17 0 := R (by decide)
lemma m2ag : M 2 1 2 1 0 0 0 1 0 17 1 := Q (by decide)
lemma m2ah : M 2 1 2 0 0 1 1 1 0 18 1 := Q (by decide)
lemma m2ai : M 2 2 2 1 0 0 1 1 0 17 1 := J 0 1 0 m2ag m2ah
lemma m2aj : M 2 2 3 1 0 0 1 1 0 17 0 := K 1 0 1 m2af m2ai
lemma m2ak : M 2 2 1 0 0 0 2 1 0 19 0 := R (by decide)
lemma m2al : M 1 2 2 0 0 1 0 1 0 19 1 := P (by decide)
lemma m2am : M 2 2 2 0 0 1 2 1 0 19 1 := I 0 0 0 m2al (N 1 1 19 1 o1)
lemma m2an : M 2 2 3 0 0 1 2 1 0 19 0 := K 2 0 0 m2ak m2am
lemma m2ao : M 2 4 3 1 0 0 3 1 0 17 0 := J 0 1 0 m2aj m2an
lemma m2ap : M 5 4 3 1 0 3 10 1 0 17 0 := I 0 1 0 m2ao (N 1 2 17 0 (V o4u))
lemma m2aq : M 5 4 6 2 0 8 9 1 0 17 0 := K 9 1 1 m2ap (N 1 0 17 3 (U (V (U ob2))))
lemma m2ar : M 5 7 6 3 3 7 14 1 0 14 0 := J 7 1 2 m2ae m2aq
lemma m2as : M 5 7 12 5 15 11 12 1 0 14 0 := K 12 3 2 m2ar (N 1 0 14 6 (V o109))
lemma m2at : M 2 1 3 0 0 1 1 1 0 21 0 := Q (by decide)
lemma m2au : M 2 2 1 0 0 0 2 1 0 22 0 := R (by decide)
lemma m2av : M 2 1 2 1 0 0 0 1 0 22 1 := Q (by decide)
lemma m2aw : M 2 1 2 0 0 1 1 1 0 23 1 := Q (by decide)
lemma m2ax : M 2 2 2 1 0 0 1 1 0 22 1 := J 0 1 0 m2av m2aw
lemma m2ay : M 2 2 3 1 0 0 1 1 0 22 0 := K 1 0 1 m2au m2ax
lemma m2az : M 2 3 3 1 0 0 2 1 0 21 0 := J 0 0 1 m2at m2ay
lemma m2b0 : M 5 3 3 1 0 6 4 1 0 21 0 := I 0 1 0 m2az (N 1 2 21 0 (V o5z))
lemma m2b1 : M 5 3 6 1 6 6 4 1 0 21 0 := K 4 1 0 m2b0 (N 1 0 21 3 (U (V ofx)))
lemma m2b2 : M 2 2 1 0 0 0 2 1 0 24 0 := R (by decide)
lemma m2b3 : M 2 1 2 1 0 0 0 1 0 24 1 := Q (by decide)
lemma m2b4 : M 2 1 2 0 0 1 1 1 0 25 1 := Q (by decide)
lemma m2b5 : M 2 2 2 1 0 0 1 1 0 24 1 := J 0 1 0 m2b3 m2b4
lemma m2b6 : M 2 2 3 1 0 0 1 1 0 24 0 := K 1 0 1 m2b2 m2b5
lemma m2b7 : M 2 2 1 0 0 0 2 1 0 26 0 := R (by decide)
lemma m2b8 : M 1 2 2 0 0 1 0 1 0 26 1 := P (by decide)
lemma m2b9 : M 2 2 2 0 0 1 2 1 0 26 1 := I 0 0 0 m2b8 (N 1 1 26 1 o1)
lemma m2ba : M 2 2 3 0 0 1 2 1 0 26 0 := K 2 0 0 m2b7 m2b9
lemma m2bb : M 2 4 3 1 0 0 3 1 0 24 0 := J 0 1 0 m2b6 m2ba
lemma m2bc : M 5 4 3 1 0 3 10 1 0 24 0 := I 0 1 0 m2bb (N 1 2 24 0 (V o4u))
lemma m2bd : M 5 4 6 1 3 6 10 1 0 24 0 := K 10 1 0 m2bc (N 1 0 24 3 (U (V (U o11m))))
lemma m2be : M 5 7 6 2 9 5 14 1 0 21 0 := J 5 1 1 m2b1 m2bd
lemma m2bf : M 5 7 12 4 18 12 12 1 0 21 0 := K 12 2 2 m2be (N 1 0 21 6 (V o103))
lemma m2bg : M 5 14 12 9 33 7 24 1 0 14 0 := J 7 5 4 m2as m2bf
lemma m2bh : M 5 14 25 16 83 15 17 1 0 14 0 := K 17 9 7 m2bg (N 1 0 14 12 (V o26y))
lemma m2bi : M 5 28 25 31 156 0 35 1 0 0 0 := J 0 15 16 m2aa m2bh
lemma m2bj : M 2 1 2 0 0 0 1 1 0 0 25 := Q (by decide)
lemma m2bk : M 2 2 2 0 2 0 1 1 0 1 25 := I 2 0 0 m1z0 (N 1 1 1 25 o6)
lemma m2bl : M 2 3 2 0 2 0 2 1 0 0 25 := J 0 0 0 m2bj m2bk
lemma m2bm : M 5 3 2 0 2 2 5 1 0 0 25 := I 2 0 0 m2bl (N 1 2 0 25 (V (U og)))
lemma m2bn : M 2 1 2 0 0 2 0 1 0 0 27 := Q (by decide)
lemma m2bo : M 2 1 2 0 0 2 0 1 0 1 27 := Q (by decide)
lemma m2bp : M 2 2 2 0 1 2 0 1 0 1 27 := J 2 0 0 m2bo (N 1 0 2 27 (U (V o6)))
lemma m2bq : M 2 3 2 0 1 2 0 1 0 0 27 := J 2 0 0 m2bn m2bp
lemma m2br : M 2 1 2 0 0 2 0 1 0 0 29 := Q (by decide)
lemma m2bs : M 2 1 2 0 0 2 0 1 0 1 29 := Q (by decide)
lemma m2bt : M 2 2 2 0 1 2 0 1 0 1 29 := J 2 0 0 m2bs (N 1 0 2 29 (U (V o6)))
lemma m2bu : M 2 3 2 0 1 2 0 1 0 0 29 := J 2 0 0 m2br m2bt
lemma m2bv : M 2 3 4 0 2 4 0 1 0 0 27 := K 0 0 0 m2bq m2bu
lemma m2bw : M 5 3 4 1 1 7 4 1 0 0 27 := I 1 0 1 m2bv (N 1 2 0 27 oj5)
lemma m2bx : M 5 3 6 1 3 9 4 1 0 0 25 := K 4 0 1 m2bm m2bw
lemma m2by : M 5 7 6 2 4 8 15 1 0 0 25 := J 8 1 1 m2bx (N 1 0 3 25 (U o1dj))
lemma m2bz : M 5 3 3 0 3 1 7 1 0 0 31 := I 3 0 0 m9a (N 1 2 0 31 (U o6a))
lemma m2c0 : M 3 3 1 0 1 0 4 1 0 0 34 := R (by decide)
lemma m2c1 : M 3 3 1 0 1 0 4 1 0 0 35 := R (by decide)
lemma m2c2 : M 3 3 1 0 0 1 4 1 0 0 36 := R (by decide)
lemma m2c3 : M 3 3 2 0 1 1 4 1 0 0 35 := K 4 0 0 m2c1 m2c2
lemma m2c4 : M 3 3 3 0 2 1 4 1 0 0 34 := K 4 0 0 m2c0 m2c3
lemma m2c5 : M 5 3 3 2 0 2 5 1 0 0 34 := I 0 0 2 m2c4 (N 1 3 0 34 oqm)
lemma m2c6 : M 5 3 6 2 3 3 5 1 0 0 31 := K 5 0 2 m2bz m2c5
lemma m2c7 : M 5 7 6 2 11 3 15 1 0 0 31 := J 3 2 0 m2c6 (N 1 0 3 31 (U o26z))
lemma m2c8 : M 5 7 12 4 15 11 13 1 0 0 25 := K 13 2 2 m2by m2c7
lemma m2c9 : M 5 14 12 8 30 7 28 1 0 0 25 := J 7 4 4 m2c8 (N 1 0 7 25 o275)
lemma m2ca : M 2 1 3 0 0 3 0 1 0 0 37 := Q (by decide)
lemma m2cb : M 2 2 1 0 0 1 1 1 0 1 37 := R (by decide)
lemma m2cc : M 2 1 2 0 0 2 0 1 0 1 38 := Q (by decide)
lemma m2cd : M 2 2 2 1 0 1 0 1 0 1 38 := J 1 0 1 m2cc (N 1 0 2 38 (U o7))
lemma m2ce : M 2 2 3 1 0 2 0 1 0 1 37 := K 0 0 1 m2cb m2cd
lemma m2cf : M 2 3 3 1 0 2 0 1 0 0 37 := J 2 0 1 m2ca m2ce
lemma m2cg : M 5 3 3 1 0 4 6 1 0 0 37 := I 0 1 0 m2cf (N 1 2 0 37 o5z)
lemma m2ch : M 2 1 3 0 0 3 0 1 0 0 40 := Q (by decide)
lemma m2ci : M 2 2 1 0 0 1 1 1 0 1 40 := R (by decide)
lemma m2cj : M 1 2 2 0 0 0 1 1 0 1 41 := P (by decide)
lemma m2ck : M 2 2 2 0 0 2 1 1 0 1 41 := I 0 0 0 m2cj (N 1 1 1 41 (V o1))
lemma m2cl : M 2 2 3 0 0 3 1 1 0 1 40 := K 1 0 0 m2ci m2ck
lemma m2cm : M 2 3 3 0 0 3 1 1 0 0 40 := J 3 0 0 m2ch m2cl
lemma m2cn : M 5 3 3 0 0 6 7 1 0 0 40 := I 0 0 0 m2cm (N 1 2 0 40 ohg)
lemma m2co : M 5 3 6 1 0 10 6 1 0 0 37 := K 6 1 0 m2cg m2cn
lemma m2cp : M 5 7 6 3 2 8 14 1 0 0 37 := J 8 1 2 m2co (N 1 0 3 37 (U oyw))
lemma m2cq : M 2 1 3 0 0 3 0 1 0 0 43 := Q (by decide)
lemma m2cr : M 2 2 1 0 0 1 1 1 0 1 43 := R (by decide)
lemma m2cs : M 1 2 2 0 0 0 1 1 0 1 44 := P (by decide)
lemma m2ct : M 2 2 2 0 0 2 1 1 0 1 44 := I 0 0 0 m2cs (N 1 1 1 44 (V o1))
lemma m2cu : M 2 2 3 0 0 3 1 1 0 1 43 := K 1 0 0 m2cr m2ct
lemma m2cv : M 2 3 3 0 0 3 1 1 0 0 43 := J 3 0 0 m2cq m2cu
lemma m2cw : M 5 3 3 0 0 6 7 1 0 0 43 := I 0 0 0 m2cv (N 1 2 0 43 ohg)
lemma m2cx : M 3 3 1 0 1 0 4 1 0 0 46 := R (by decide)
lemma m2cy : M 3 3 1 0 0 1 4 1 0 0 47 := R (by decide)
lemma m2cz : M 3 3 2 0 1 1 4 1 0 0 46 := K 4 0 0 m2cx m2cy
lemma m2d0 : M 1 3 2 0 2 0 0 1 0 0 48 := P (by decide)
lemma m2d1 : M 3 3 2 0 2 0 4 1 0 0 48 := I 2 0 0 m2d0 (N 1 1 0 48 (V ode))
lemma m2d2 : M 3 3 4 0 3 1 4 1 0 0 46 := K 4 0 0 m2cz m2d1
lemma m2d3 : M 5 3 4 0 3 3 7 1 0 0 46 := I 3 0 0 m2d2 (N 1 3 0 46 obq)
lemma m2d4 : M 5 3 7 0 3 9 7 1 0 0 43 := K 7 0 0 m2cw m2d3
lemma m2d5 : M 5 7 7 3 8 6 14 1 0 0 43 := J 6 0 3 m2d4 (N 1 0 3 43 (U o276))
lemma m2d6 : M 5 7 13 6 10 14 11 1 0 0 37 := K 11 3 3 m2cp m2d5
lemma m2d7 : M 5 14 13 12 20 8 24 1 0 0 37 := J 8 6 6 m2d6 (N 1 0 7 37 o279)
lemma m2d8 : M 5 14 25 20 50 15 16 1 0 0 25 := K 16 8 12 m2c9 m2d7
lemma m2d9 : M 5 28 25 35 143 0 31 1 0 0 25 := J 0 20 15 m2d8 (N 1 0 14 25 o27h)
lemma m2da : M 5 28 50 66 299 0 0 1 0 0 0 := K 0 31 35 m2bi m2d9
lemma m2db : M 1 3 4 0 2 2 0 0 0 0 0 := P (by decide)
lemma m2dc : M 2 3 2 0 0 0 4 0 1 0 0 := J 0 0 0 m11c (N 0 1 2 0 (U o1))
lemma m2dd : M 2 3 4 0 2 0 4 0 1 0 0 := K 4 0 0 m2dc (N 0 1 0 2 (V ode))
lemma m2de : M 2 3 2 0 0 0 4 0 3 0 0 := J 0 0 0 mlw (N 0 3 2 0 (U o1))
lemma m2df : M 2 3 4 0 2 0 4 0 3 0 0 := K 4 0 0 m2de (N 0 3 0 2 (V ode))
lemma m2dg : M 4 3 4 0 2 0 8 0 1 0 0 := I 2 0 0 m2dd m2df
lemma m2dh : M 5 3 4 0 2 2 8 0 0 0 0 := I 2 0 0 m2db m2dg
lemma m2di : M 5 3 6 1 3 3 7 0 0 0 0 := K 7 0 1 m2dh (N 0 0 0 4 (U (V (U o5p))))
lemma m2dj : M 5 7 6 2 10 2 17 0 0 0 0 := J 2 1 1 m2di (N 0 0 3 0 (U o229))
lemma m2dk : M 3 3 1 0 1 0 3 0 5 0 0 := R (by decide)
lemma m2dl : M 1 2 2 0 1 1 0 0 5 1 1 := P (by decide)
lemma m2dm : M 1 2 2 0 1 0 1 0 7 1 1 := P (by decide)
lemma m2dn : M 2 2 2 0 1 1 1 0 6 1 1 := I 1 0 0 m273 m2dm
lemma m2do : M 3 2 2 0 1 2 1 0 5 1 1 := I 1 0 0 m2dl m2dn
lemma m2dp : M 3 3 2 0 1 2 3 0 5 0 1 := J 2 0 0 (N 0 5 0 1 (U (V ocl))) m2do
lemma m2dq : M 3 3 3 0 2 2 3 0 5 0 0 := K 3 0 0 m2dk m2dp
lemma m2dr : M 3 3 6 0 4 6 3 0 5 0 0 := K 3 0 0 m2dq (N 0 5 0 3 (V o4h))
lemma m2ds : M 3 3 1 0 1 0 3 0 8 0 0 := R (by decide)
lemma m2dt : M 1 2 2 0 1 1 0 0 8 1 1 := P (by decide)
lemma m2du : M 1 2 2 0 1 1 0 0 9 1 1 := P (by decide)
lemma m2dv : M 1 2 2 0 1 0 1 0 10 1 1 := P (by decide)
lemma m2dw : M 2 2 2 0 1 1 1 0 9 1 1 := I 1 0 0 m2du m2dv
lemma m2dx : M 3 2 2 0 1 2 1 0 8 1 1 := I 1 0 0 m2dt m2dw
lemma m2dy : M 3 3 2 0 1 2 3 0 8 0 1 := J 2 0 0 (N 0 8 0 1 (U (V ocl))) m2dx
lemma m2dz : M 3 3 3 0 2 2 3 0 8 0 0 := K 3 0 0 m2ds m2dy
lemma m2e0 : M 3 3 6 0 4 6 3 0 8 0 0 := K 3 0 0 m2dz (N 0 8 0 3 (V o4h))
lemma m2e1 : M 6 3 6 0 4 12 6 0 5 0 0 := I 4 0 0 m2dr m2e0
lemma m2e2 : M 6 7 6 3 9 9 12 0 5 0 0 := J 9 0 3 m2e1 (N 0 5 3 0 (U o19w))
lemma m2e3 : M 11 7 6 5 7 11 29 0 0 0 0 := I 7 2 3 m2dj m2e2
lemma m2e4 : M 11 7 12 10 13 27 24 0 0 0 0 := K 24 5 5 m2e3 (N 0 0 0 6 (U (V (U o27i))))
lemma m2e5 : M 11 14 12 20 26 17 50 0 0 0 0 := J 17 10 10 m2e4 (N 0 0 7 0 (U o27p))
lemma m2e6 : M 2 1 3 0 1 2 0 0 11 0 0 := Q (by decide)
lemma m2e7 : M 2 2 1 0 0 0 2 0 11 1 1 := R (by decide)
lemma m2e8 : M 2 2 2 0 0 1 2 0 11 1 1 := K 2 0 0 m2e7 (N 0 11 1 2 (V (U o6)))
lemma m2e9 : M 2 2 3 0 0 2 2 0 11 1 0 := K 2 0 0 (N 0 11 1 0 (V (U o6))) m2e8
lemma m2ea : M 2 3 3 0 1 2 2 0 11 0 0 := J 2 0 0 m2e6 m2e9
lemma m2eb : M 3 2 1 0 0 0 3 0 13 0 0 := R (by decide)
lemma m2ec : M 3 1 2 0 1 0 0 0 13 1 1 := Q (by decide)
lemma m2ed : M 3 2 2 0 1 0 3 0 13 0 1 := J 0 0 0 (N 0 13 0 1 (U (V od))) m2ec
lemma m2ee : M 3 2 3 0 1 0 3 0 13 0 0 := K 3 0 0 m2eb m2ed
lemma m2ef : M 3 3 3 0 1 0 6 0 13 0 0 := J 0 0 0 m2ee (N 0 13 2 0 (U ohe))
lemma m2eg : M 5 3 3 0 1 2 8 0 11 0 0 := I 1 0 0 m2ea m2ef
lemma m2eh : M 5 3 6 0 4 4 8 0 11 0 0 := K 8 0 0 m2eg (N 0 11 0 3 (U (V o4i)))
lemma m2ei : M 5 7 6 2 8 2 19 0 11 0 0 := J 2 0 2 m2eh (N 0 11 3 0 (U o12b))
lemma m2ej : M 3 3 1 0 0 0 6 0 16 0 0 := R (by decide)
lemma m2ek : M 3 3 1 0 0 0 6 0 16 0 1 := R (by decide)
lemma m2el : M 3 3 2 0 0 1 6 0 16 0 1 := K 6 0 0 m2ek (N 0 16 0 2 (V (U o3q)))
lemma m2em : M 3 3 3 0 0 1 6 0 16 0 0 := K 6 0 0 m2ej m2el
lemma m2en : M 3 3 6 0 3 1 6 0 16 0 0 := K 6 0 0 m2em (N 0 16 0 3 (U ohg))
lemma m2eo : M 3 1 3 0 0 6 0 0 19 0 0 := Q (by decide)
lemma m2ep : M 3 1 3 0 0 6 0 0 19 1 0 := Q (by decide)
lemma m2eq : M 3 2 3 0 0 6 1 0 19 1 0 := J 6 0 0 m2ep (N 0 19 2 0 (U o3q))
lemma m2er : M 3 3 3 0 0 6 1 0 19 0 0 := J 6 0 0 m2eo m2eq
lemma m2es : M 3 3 6 0 3 11 1 0 19 0 0 := K 1 0 0 m2er (N 0 19 0 3 (V (U o6a)))
lemma m2et : M 6 3 6 0 3 12 7 0 16 0 0 := I 3 0 0 m2en m2es
lemma m2eu : M 6 7 6 3 7 9 14 0 16 0 0 := J 9 0 3 m2et (N 0 16 3 0 (U o12u))
lemma m2ev : M 11 7 6 5 5 11 33 0 11 0 0 := I 5 2 3 m2ei m2eu
lemma m2ew : M 11 7 12 10 12 22 28 0 11 0 0 := K 28 5 5 m2ev (N 0 11 0 6 (U (V (U o27q))))
lemma m2ex : M 11 14 12 20 26 12 56 0 11 0 0 := J 12 10 10 m2ew (N 0 11 7 0 (U o27r))
lemma m2ey : M 22 14 12 40 6 29 106 0 0 0 0 := I 6 20 20 m2e5 m2ex
lemma m2ez : M 22 14 24 76 12 71 70 0 0 0 0 := K 70 40 36 m2ey (N 0 0 0 12 (U (V (U o28d))))
lemma m2f0 : M 22 28 24 147 23 0 152 0 0 0 0 := J 0 76 71 m2ez (N 0 0 14 0 (U o2a2))
lemma m2f1 : M 22 28 50 299 66 0 0 0 0 0 0 := K 0 147 152 m2f0 (N 0 0 0 24 (V o2ct))
lemma leaf114 : Aug 27 28 50 367 0 0 0 := (combine (by decide) m2da m2f1)
lemma o2cu : Aug 3 5 6 1 5 9 3 := Z 3 0 1 (V oe8) (V (U o16))
lemma o2cv : Aug 5 6 7 2 18 10 4 := Z 4 1 1 (V (U o2cu)) (V (U ocd))
lemma o2cw : Aug 4 6 7 2 11 4 10 := Z 10 1 1 (V (U o8s)) (V o15v)
lemma o2cx : Aug 6 7 9 4 14 19 9 := Z 9 2 2 (V (U o2cw)) (V (U o21t))
lemma o2cy : Aug 7 9 12 8 26 26 11 := Z 11 4 4 (V (U o1hy)) (V (U o1hy))
lemma o2cz : Aug 4 4 6 0 7 8 6 := Z 6 0 0 (V (U o2j)) o112
lemma o2d0 : Aug 4 6 8 3 15 6 6 := Z 6 1 2 (V (U opq)) (V obs)
lemma o2d1 : Aug 6 8 8 6 12 12 12 := Z 12 3 3 (V (U o2d0)) (V (U o2d0))
lemma o2d2 : Aug 5 6 8 2 16 9 9 := Z 9 1 1 (V (U oyv)) (V (U o1lr))
lemma o2d3 : Aug 5 6 8 2 16 13 6 := Z 6 1 1 (V (U or3)) (V (U ocw))
lemma o2d4 : Aug 6 8 10 4 22 15 14 := Z 14 2 2 (V (U o2d2)) (V (U o2d3))
lemma o2d5 : Aug 4 6 8 2 17 10 4 := Z 4 1 1 (V (U o8q)) (V (U o8x))
lemma o2d6 : Aug 6 6 8 3 11 16 9 := Z 9 0 3 (V (U o1jw)) (V (U o19w))
lemma o2d7 : Aug 6 8 10 5 21 13 14 := Z 14 2 3 (V (U o2d5)) (V o2d6)
lemma o2d8 : Aug 8 10 12 9 28 28 17 := Z 17 4 5 (V (U o2d4)) (V (U o2d7))
lemma o2d9 : Aug 5 6 8 2 18 10 7 := Z 7 1 1 (V (U odo)) (V (U odo))
lemma o2da : Aug 6 8 10 5 22 11 15 := Z 15 2 3 (V (U o2d9)) (V (U oe3))
lemma o2db : Aug 5 6 8 2 14 12 8 := Z 8 1 1 (V (U ogv)) (V (U ogv))
lemma o2dc : Aug 6 8 10 5 22 16 11 := Z 11 2 3 (V (U o2db)) (V (U o1gf))
lemma o2dd : Aug 8 10 12 10 27 26 17 := Z 17 5 5 (V (U o2da)) (V (U o2dc))
lemma o2de : Aug 10 12 16 19 54 34 18 := Z 18 9 10 (V (U o2d8)) (V (U o2dd))
lemma o2df : Aug 2 4 4 1 8 0 2 := Z 2 0 1 (V (U o3d)) (V (U on))
lemma o2dg : Aug 4 4 6 1 3 6 8 := Z 8 1 0 (V (U o2df)) o2x
lemma o2dh : Aug 6 7 8 3 14 13 13 := Z 13 1 2 (V (U o221)) (V (U o1f4))
lemma o2di : Aug 6 8 8 4 16 11 15 := Z 15 2 2 (V (U o18p)) (V (U o2d5))
lemma o2dj : Aug 8 8 12 8 22 30 12 := Z 12 4 4 (V (U o2di)) (V (U o2di))
lemma o2dk : Aug 6 8 9 4 17 15 14 := Z 14 2 2 (V (U o1zx)) (V (U o2d2))
lemma o2dl : Aug 6 8 9 5 16 12 15 := Z 15 2 3 (V (U oe0)) (V (U o1r0))
lemma o2dm : Aug 8 9 12 9 27 29 12 := Z 12 4 5 (V (U o2dk)) (V (U o2dl))
lemma o2dn : Aug 4 6 7 2 16 10 2 := Z 2 0 2 (V (U o1wa)) (V (U o1s6))
lemma o2do : Aug 6 7 8 3 16 9 15 := Z 15 1 2 (V (U o1e1)) (V (U o2dn))
lemma o2dp : Aug 7 8 12 7 22 25 12 := Z 12 3 4 (V (U o2do)) (V (U o1qk))
lemma o2dq : Aug 4 4 6 1 6 6 6 := Z 6 1 0 (U (V (U o6y))) o8w
lemma o2dr : Aug 4 6 8 2 15 10 5 := Z 5 1 1 (V o2dq) (V (U odf))
lemma o2ds : Aug 6 8 8 4 20 10 13 := Z 13 2 2 (V (U o2dr)) (V (U o2dr))
lemma o2dt : Aug 4 6 8 2 14 12 4 := Z 4 1 1 (V (U o8q)) (V (U o8q))
lemma o2du : Aug 6 8 8 4 20 11 12 := Z 12 2 2 (V (U o20d)) (V (U o2dt))
lemma o2dv : Aug 8 8 12 8 21 25 16 := Z 16 4 4 (V (U o2ds)) (V (U o2du))
lemma o2dw : Aug 8 12 15 15 50 28 14 := Z 14 7 8 (V (U o2dp)) (V (U o2dv))
lemma o2dx : Aug 6 7 9 4 17 10 14 := Z 14 2 2 (V (U o2dn)) (V (U ogw))
lemma o2dy : Aug 4 6 7 2 9 10 6 := Z 6 1 1 (V (U o10d)) (V o8q)
lemma o2dz : Aug 6 7 9 4 17 19 7 := Z 7 2 2 (V (U o2dy)) (V (U o1ip))
lemma o2e0 : Aug 7 9 12 8 29 21 13 := Z 13 4 4 (V (U o2dx)) (V (U o2dz))
lemma o2e1 : Aug 6 8 9 5 17 9 17 := Z 17 2 3 (V (U o20m)) (V (U oda))
lemma o2e2 : Aug 4 6 8 2 12 8 8 := Z 8 1 1 (V odf) (V odf)
lemma o2e3 : Aug 6 8 9 5 17 18 9 := Z 9 2 3 (V (U o2e2)) (V (U o1nw))
lemma o2e4 : Aug 8 9 12 10 27 26 12 := Z 12 5 5 (V (U o2e1)) (V (U o2e3))
lemma o2e5 : Aug 9 12 15 18 47 25 19 := Z 19 8 10 (V (U o2e0)) (V (U o2e4))
lemma o2e6 : Aug 12 15 17 33 53 33 32 := Z 32 15 18 (V (U o2dw)) (V (U o2e5))
lemma o2e7 : Aug 4 4 8 0 11 13 4 := Z 4 0 0 (V (U o8w)) (V (U o1k9))
lemma o2e8 : Aug 4 4 8 0 13 13 3 := Z 3 0 0 (U (V (U o8p))) (V (U o8p))
lemma o2e9 : Aug 4 8 8 0 24 7 13 := Z 13 0 0 (V o2e7) (V o2e8)
lemma o2ea : Aug 4 4 8 2 9 10 3 := Z 3 0 2 (V o112) (V (U ok5))
lemma o2eb : Aug 4 8 8 4 20 6 7 := Z 7 2 2 (V (U o2ea)) (V (U o2ea))
lemma o2ec : Aug 8 8 8 4 14 19 20 := Z 20 0 4 (V (U o2e9)) (U (V (U o2eb)))
lemma o2ed : Aug 4 7 8 3 14 11 5 := Z 5 1 2 (V (U o1z7)) (V o207)
lemma o2ee : Aug 5 7 8 4 13 9 10 := Z 10 2 2 (V (U o1hd)) (V (U oer))
lemma o2ef : Aug 7 8 9 7 20 15 10 := Z 10 3 4 (V (U o2ed)) (V (U o2ee))
lemma o2eg : Aug 4 4 8 2 10 11 2 := Z 2 0 2 (V (U o8w)) (U (V (U o6z)))
lemma o2eh : Aug 4 8 8 4 22 4 8 := Z 8 2 2 (V (U o2eg)) (V (U o2eg))
lemma o2ei : Aug 4 5 8 2 13 14 1 := Z 1 1 1 (V (U oba)) (V (U o95))
lemma o2ej : Aug 5 8 8 5 21 5 10 := Z 10 2 3 (V (U o2ei)) (V (U oap))
lemma o2ek : Aug 8 8 9 9 9 18 17 := Z 17 4 5 (V (U o2eh)) (V (U o2ej))
lemma o2el : Aug 8 9 15 16 24 27 11 := Z 11 7 9 (V (U o2ef)) (V o2ek)
lemma o2em : Aug 4 4 8 0 8 16 4 := Z 4 0 0 (V o6x) (V o6x)
lemma o2en : Aug 4 8 8 0 18 7 16 := Z 16 0 0 (V o2em) (V oao)
lemma o2eo : Aug 4 5 8 2 14 10 3 := Z 3 1 1 (V (U o5r)) (V (U o5r))
lemma o2ep : Aug 5 8 8 5 13 9 11 := Z 11 2 3 (V (U o2eo)) (V (U o9x))
lemma o2eq : Aug 8 8 9 5 16 27 13 := Z 13 0 5 (V (U o2en)) (V (U o2ep))
lemma o2er : Aug 4 4 7 0 10 11 4 := Z 4 0 0 (V (U o8k)) (V (U o1k9))
lemma o2es : Aug 4 7 9 1 26 7 9 := Z 9 0 1 (V (U o2er)) (V o16t)
lemma o2et : Aug 4 5 7 0 7 14 6 := Z 6 0 0 (V (U obw)) (V o1p)
lemma o2eu : Aug 5 7 9 1 26 16 6 := Z 6 0 1 (V (U o2et)) (V (U o13h))
lemma o2ev : Aug 7 9 9 2 23 15 25 := Z 25 1 1 (V (U o2es)) (V (U o2eu))
lemma o2ew : Aug 4 8 9 4 23 6 8 := Z 8 2 2 (V o2ea) (V o2eo)
lemma o2ex : Aug 4 5 8 3 10 7 5 := Z 5 1 2 (V o5r) (V o6h)
lemma o2ey : Aug 5 8 9 6 21 9 7 := Z 7 3 3 (V (U o2ex)) (V (U opz))
lemma o2ez : Aug 8 9 9 10 15 15 17 := Z 17 4 6 (V (U o2ew)) (V (U o2ey))
lemma o2f0 : Aug 9 9 15 12 32 40 13 := Z 13 2 10 (V (U o2ev)) (U (V (U o2ez)))
lemma o2f1 : Aug 4 4 7 0 8 13 4 := Z 4 0 0 (V (U o1z)) (V (U o8w))
lemma o2f2 : Aug 4 7 8 1 22 9 7 := Z 7 0 1 (V (U o2f1)) (V (U o1z7))
lemma o2f3 : Aug 4 7 8 2 21 6 8 := Z 8 1 1 (V o1z7) (V (U o20f))
lemma o2f4 : Aug 7 8 8 3 15 15 20 := Z 20 1 2 (V (U o2f2)) (V (U o2f3))
lemma o2f5 : Aug 4 4 8 2 9 12 2 := Z 2 0 2 (V (U o8w)) (V (U o6z))
lemma o2f6 : Aug 4 8 8 4 22 5 7 := Z 7 2 2 (V (U o2ea)) (V (U o2f5))
lemma o2f7 : Aug 8 8 8 8 10 14 18 := Z 18 4 4 (V (U o2f6)) (V (U o2f6))
lemma o2f8 : Aug 8 8 15 11 33 34 7 := Z 7 3 8 (V (U o2f4)) (U (V (U o2f7)))
lemma o2f9 : Aug 4 7 8 2 17 6 10 := Z 10 1 1 (V odh) (V (U o1yr))
lemma o2fa : Aug 5 7 8 3 16 6 13 := Z 13 1 2 (V (U o16t)) (V (U o5s))
lemma o2fb : Aug 7 8 9 5 12 23 14 := Z 14 2 3 (V (U o2f9)) (V (U o2fa))
lemma o2fc : Aug 4 4 8 0 12 14 3 := Z 3 0 0 (V (U o8p)) (V (U o8p))
lemma o2fd : Aug 4 4 8 0 14 14 2 := Z 2 0 0 (V (U o1p0)) (V (U o1p0))
lemma o2fe : Aug 4 8 8 0 26 5 14 := Z 14 0 0 (V o2fc) (V o2fd)
lemma o2ff : Aug 4 5 8 2 11 14 2 := Z 2 1 1 (V o1u) (V (U oq))
lemma o2fg : Aug 5 8 8 5 21 7 8 := Z 8 2 3 (V (U o2ff)) (V (U o2ex))
lemma o2fh : Aug 8 8 9 5 12 22 21 := Z 21 0 5 (V (U o2fe)) (V (U o2fg))
lemma o2fi : Aug 8 9 15 10 45 35 7 := Z 7 5 5 (V (U o2fb)) (V (U o2fh))
lemma o2fj : Aug 8 15 17 21 78 14 24 := Z 24 11 10 (V o2f8) (V o2fi)
lemma o2fk : Aug 4 4 7 2 6 12 2 := Z 2 0 2 (V (U o1z)) (V (U ok2))
lemma o2fl : Aug 4 7 8 3 21 7 5 := Z 5 1 2 (V (U o1z7)) (V (U o2fk))
lemma o2fm : Aug 4 5 7 0 5 10 10 := Z 10 0 0 (V (U ole)) (V o20)
lemma o2fn : Aug 5 7 8 3 21 15 2 := Z 2 0 3 (V (U o2fm)) (V (U omo))
lemma o2fo : Aug 7 8 9 6 22 7 18 := Z 18 3 3 (V (U o2fl)) (V (U o2fn))
lemma o2fp : Aug 4 4 8 2 7 10 4 := Z 4 0 2 o1k9 ok5
lemma o2fq : Aug 4 8 8 4 16 7 8 := Z 8 2 2 (V o2fp) (V o2ea)
lemma o2fr : Aug 4 5 8 1 16 5 7 := Z 7 0 1 (V ojc) (V (U o6g))
lemma o2fs : Aug 4 5 8 1 16 13 2 := Z 2 0 1 (V (U o1xh)) (V (U oba))
lemma o2ft : Aug 5 8 8 2 18 9 15 := Z 15 1 1 (V (U o2fr)) (V (U o2fs))
lemma o2fu : Aug 8 8 9 6 17 22 14 := Z 14 4 2 (U (V (U o2fq))) (V (U o2ft))
lemma o2fv : Aug 8 9 15 12 24 32 16 := Z 16 6 6 (V (U o2fo)) (V o2fu)
lemma o2fw : Aug 5 7 9 4 20 16 3 := Z 3 2 2 (V (U oex)) (V (U oxk))
lemma o2fx : Aug 7 9 9 8 20 11 16 := Z 16 4 4 (V (U o1yy)) (V (U o2fw))
lemma o2fy : Aug 4 8 9 2 29 10 6 := Z 6 0 2 (V (U o2em)) (V ol1)
lemma o2fz : Aug 4 5 8 1 8 13 6 := Z 6 0 1 (V (U o5t)) ocz
lemma o2g0 : Aug 5 5 8 1 8 16 8 := Z 8 1 0 (V (U o3k)) (V osh)
lemma o2g1 : Aug 5 8 9 2 29 14 7 := Z 7 1 1 (V (U o2fz)) (V (U o2g0))
lemma o2g2 : Aug 8 9 9 4 24 13 27 := Z 27 2 2 (V (U o2fy)) (V (U o2g1))
lemma o2g3 : Aug 9 9 15 12 24 43 16 := Z 16 8 4 (V (U o2fx)) (V (U o2g2))
lemma o2g4 : Aug 9 15 17 24 75 32 12 := Z 12 12 12 (V (U o2fv)) (V (U o2g3))
lemma o2g5 : Aug 15 17 17 45 46 36 54 := Z 54 21 24 (V (U o2fj)) (V (U o2g4))
lemma o2g6 : Aug 7 8 9 6 18 15 14 := Z 14 3 3 (V (U o23j)) (V (U o1z9))
lemma o2g7 : Aug 4 4 8 2 8 11 3 := Z 3 0 2 (V o8w) (V (U ok5))
lemma o2g8 : Aug 4 8 8 4 24 5 6 := Z 6 2 2 (V (U o2g7)) (V (U o70))
lemma o2g9 : Aug 4 5 8 1 13 9 6 := Z 6 0 1 (V (U ojc)) (V o2l)
lemma o2ga : Aug 4 5 8 1 13 17 1 := Z 1 0 1 (V (U oar)) (V (U o6p))
lemma o2gb : Aug 5 8 8 2 26 7 12 := Z 12 1 1 (V (U o2g9)) (V (U o2ga))
lemma o2gc : Aug 8 8 9 6 12 18 22 := Z 22 4 2 (V (U o2g8)) (V (U o2gb))
lemma o2gd : Aug 8 9 15 12 27 36 12 := Z 12 6 6 (V (U o2g6)) (V o2gc)
lemma o2ge : Aug 4 5 7 2 7 7 7 := Z 7 1 1 (V (U o46)) (V oq)
lemma o2gf : Aug 4 7 9 4 18 9 5 := Z 5 2 2 (V (U o21o)) (V o2ge)
lemma o2gg : Aug 7 9 9 8 20 13 14 := Z 14 4 4 (V (U o2gf)) (V (U o1kx))
lemma o2gh : Aug 4 4 8 0 4 14 7 := Z 7 0 0 o1p0 o1p0
lemma o2gi : Aug 4 5 8 2 14 2 8 := Z 8 1 1 (V o6g) (V o6g)
lemma o2gj : Aug 4 8 9 2 28 15 2 := Z 2 0 2 (V (U o2gh)) (V o2gi)
lemma o2gk : Aug 5 5 8 1 13 19 3 := Z 3 1 0 (U (V (U orb))) (V (U o56))
lemma o2gl : Aug 5 8 9 2 28 9 12 := Z 12 1 1 (V (U o2g9)) (V (U o2gk))
lemma o2gm : Aug 8 9 9 4 24 14 26 := Z 26 2 2 (V (U o2gj)) (V (U o2gl))
lemma o2gn : Aug 9 9 15 12 27 40 16 := Z 16 8 4 (V (U o2gg)) (V (U o2gm))
lemma o2go : Aug 9 15 17 24 76 28 15 := Z 15 12 12 (V (U o2gd)) (V (U o2gn))
lemma o2gp : Aug 4 7 8 3 19 7 6 := Z 6 1 2 (V o20o) (V (U o21o))
lemma o2gq : Aug 5 7 8 3 19 13 5 := Z 5 1 2 (V (U o26l)) (V (U obx))
lemma o2gr : Aug 7 8 9 6 20 11 16 := Z 16 3 3 (V (U o2gp)) (V (U o2gq))
lemma o2gs : Aug 4 4 8 2 8 9 4 := Z 4 0 2 o1k9 (U ok5)
lemma o2gt : Aug 4 8 8 4 18 7 7 := Z 7 2 2 (V o2gs) (V (U o2ea))
lemma o2gu : Aug 4 5 8 1 14 13 3 := Z 3 0 1 (V (U o1p)) (V (U oq))
lemma o2gv : Aug 5 8 8 3 19 9 12 := Z 12 1 2 (V (U o2gu)) (V (U ol1))
lemma o2gw : Aug 8 8 9 7 16 19 15 := Z 15 4 3 (V (U o2gt)) (V (U o2gv))
lemma o2gx : Aug 8 9 15 13 27 31 13 := Z 13 6 7 (V (U o2gr)) (V o2gw)
lemma o2gy : Aug 4 5 7 0 9 11 7 := Z 7 0 0 (V (U odv)) (V o1iw)
lemma o2gz : Aug 5 7 9 1 28 12 8 := Z 8 0 1 (V (U o2gy)) (V (U ory))
lemma o2h0 : Aug 7 9 9 2 23 13 27 := Z 27 1 1 (V (U o1yd)) (V (U o2gz))
lemma o2h1 : Aug 9 9 15 12 28 44 13 := Z 13 2 10 (V (U o2h0)) (V (U o2ez))
lemma o2h2 : Aug 9 15 17 25 75 26 15 := Z 15 13 12 (V (U o2gx)) (V (U o2h1))
lemma o2h3 : Aug 15 17 18 49 54 30 51 := Z 51 24 25 (V (U o2go)) (V (U o2h2))
lemma o2h4 : Aug 5 7 8 3 16 14 6 := Z 6 1 2 (V (U od7)) (V (U o2ge))
lemma o2h5 : Aug 7 8 9 5 20 16 14 := Z 14 2 3 (V (U o2f9)) (V (U o2h4))
lemma o2h6 : Aug 5 8 8 2 26 6 13 := Z 13 1 1 (V (U o2gu)) (V (U o2gu))
lemma o2h7 : Aug 8 8 9 6 11 19 22 := Z 22 4 2 (V (U o2g8)) (V (U o2h6))
lemma o2h8 : Aug 8 9 15 11 27 36 14 := Z 14 5 6 (V (U o2h5)) (V o2h7)
lemma o2h9 : Aug 4 7 9 2 22 8 8 := Z 8 1 1 (V o1z7) (V o16t)
lemma o2ha : Aug 4 5 7 1 4 8 10 := Z 10 0 1 (V (U o11m)) (V o7s)
lemma o2hb : Aug 5 7 9 2 22 20 3 := Z 3 1 1 (V (U o2ha)) (V (U ojj))
lemma o2hc : Aug 7 9 9 4 28 11 20 := Z 20 2 2 (V (U o2h9)) (V (U o2hb))
lemma o2hd : Aug 4 4 8 2 4 9 6 := Z 6 0 2 olz ok2
lemma o2he : Aug 4 5 8 3 9 3 8 := Z 8 1 2 (V o4w) (V o11)
lemma o2hf : Aug 4 8 9 5 18 14 1 := Z 1 2 3 (V (U o2hd)) (V o2he)
lemma o2hg : Aug 5 8 9 6 17 7 11 := Z 11 3 3 (V (U o71)) (V opz)
lemma o2hh : Aug 8 9 9 11 21 12 12 := Z 12 5 6 (V (U o2hf)) (V (U o2hg))
lemma o2hi : Aug 9 9 15 15 23 32 17 := Z 17 4 11 (V (U o2hc)) (V (U o2hh))
lemma o2hj : Aug 9 15 17 26 68 31 12 := Z 12 11 15 (V (U o2h8)) (V (U o2hi))
lemma o2hk : Aug 5 7 8 4 18 10 6 := Z 6 2 2 (V (U odx)) (V (U odx))
lemma o2hl : Aug 7 8 9 7 17 12 15 := Z 15 3 4 (V (U o2gp)) (V (U o2hk))
lemma o2hm : Aug 4 4 5 2 5 6 3 := Z 3 1 1 (V (U o59)) (V (U o1zp))
lemma o2hn : Aug 4 5 8 4 11 5 4 := Z 4 2 2 (V o2hm) (V o6h)
lemma o2ho : Aug 5 8 8 7 12 8 8 := Z 8 3 4 (V (U oap)) (V (U o2hn))
lemma o2hp : Aug 8 8 9 9 15 20 10 := Z 10 2 7 (V (U o18o)) (V (U o2ho))
lemma o2hq : Aug 8 9 15 16 32 25 8 := Z 8 7 9 (V (U o2hl)) (V (U o2hp))
lemma o2hr : Aug 5 7 9 3 22 7 11 := Z 11 1 2 (V (U oeq)) (V olv)
lemma o2hs : Aug 7 9 9 5 17 17 20 := Z 20 2 3 (V (U o20v)) (V (U o2hr))
lemma o2ht : Aug 4 8 9 3 25 4 11 := Z 11 0 3 (V o2fd) (V o94)
lemma o2hu : Aug 5 5 8 2 10 14 6 := Z 6 1 1 (V (U o1f)) (V (U o1f))
lemma o2hv : Aug 5 8 9 4 24 11 8 := Z 8 2 2 (V (U o7o)) (V (U o2hu))
lemma o2hw : Aug 8 9 9 7 15 19 21 := Z 21 3 4 (V (U o2ht)) (V (U o2hv))
lemma o2hx : Aug 9 9 15 12 36 41 10 := Z 10 5 7 (V (U o2hs)) (V (U o2hw))
lemma o2hy : Aug 9 15 17 28 66 18 20 := Z 20 16 12 (V (U o2hq)) (V (U o2hx))
lemma o2hz : Aug 15 17 18 54 49 32 40 := Z 40 26 28 (V (U o2hj)) (V (U o2hy))
lemma o2i0 : Aug 17 18 30 103 62 91 0 := Z 0 49 54 (V (U o2h3)) (V (U o2hz))
lemma m2f2 : M 1 3 2 0 0 0 0 1 0 0 0 := P (by decide)
lemma m2f3 : M 2 3 2 0 0 0 4 1 1 0 0 := J 0 0 0 m4 (N 1 1 2 0 (U o1))
lemma m2f4 : M 3 3 2 0 0 0 4 1 0 0 0 := I 0 0 0 m2f2 m2f3
lemma m2f5 : M 1 3 2 0 2 0 0 1 0 0 2 := P (by decide)
lemma m2f6 : M 3 3 2 0 2 0 4 1 0 0 2 := I 2 0 0 m2f5 (N 1 1 0 2 (V ode))
lemma m2f7 : M 3 3 4 0 2 0 4 1 0 0 0 := K 4 0 0 m2f4 m2f6
lemma m2f8 : M 3 1 4 0 1 6 0 1 3 0 0 := Q (by decide)
lemma m2f9 : M 1 2 2 0 1 0 1 1 3 1 0 := P (by decide)
lemma m2fa : M 2 1 2 0 0 2 0 1 4 1 0 := Q (by decide)
lemma m2fb : M 2 2 2 1 0 1 0 1 4 1 0 := J 1 0 1 m2fa (N 1 4 2 0 (U o7))
lemma m2fc : M 3 2 2 1 0 1 1 1 3 1 0 := I 0 0 1 m2f9 m2fb
lemma m2fd : M 3 2 4 1 0 5 1 1 3 1 0 := K 1 1 0 m2fc (N 1 3 1 2 (U (V (U ode))))
lemma m2fe : M 3 3 4 1 1 5 1 1 3 0 0 := J 5 0 1 m2f8 m2fd
lemma m2ff : M 6 3 4 1 1 5 5 1 0 0 0 := I 1 0 1 m2f7 m2fe
lemma m2fg : M 1 2 2 0 0 0 0 1 0 3 0 := P (by decide)
lemma m2fh : M 2 2 2 0 0 0 2 1 0 3 0 := I 0 0 0 m2fg (N 1 1 3 0 o1)
lemma m2fi : M 2 2 4 1 0 1 1 1 0 3 0 := K 1 0 1 m2fh (N 1 0 3 2 o8)
lemma m2fj : M 2 4 4 1 4 1 1 1 0 3 0 := J 1 1 0 m2fi mrk
lemma m2fk : M 6 4 4 1 4 5 8 1 0 3 0 := I 4 1 0 m2fj (N 1 2 3 0 (U o8w))
lemma m2fl : M 6 7 4 2 5 4 13 1 0 0 0 := J 4 1 1 m2ff m2fk
lemma m2fm : M 1 3 2 0 2 0 0 1 0 0 4 := P (by decide)
lemma m2fn : M 3 3 2 1 1 1 1 1 0 0 4 := I 1 0 1 m2fm (N 1 1 0 4 (V ob))
lemma m2fo : M 3 3 3 0 3 2 2 1 0 0 6 := I 3 0 0 mn0 (N 1 1 0 6 og)
lemma m2fp : M 3 3 5 1 4 3 1 1 0 0 4 := K 1 1 0 m2fn m2fo
lemma m2fq : M 6 3 5 1 4 8 4 1 0 0 4 := I 4 1 0 m2fp (N 1 3 0 4 osf)
lemma m2fr : M 6 7 5 2 9 7 13 1 0 0 4 := J 7 1 1 m2fq (N 1 0 3 4 (U (V odo)))
lemma m2fs : M 6 7 9 4 14 11 11 1 0 0 0 := K 11 2 2 m2fl m2fr
lemma m2ft : M 2 1 2 0 1 0 0 1 6 0 0 := Q (by decide)
lemma m2fu : M 1 2 2 0 1 0 1 1 6 1 0 := P (by decide)
lemma m2fv : M 2 2 2 0 1 0 2 1 6 1 0 := I 1 0 0 m2fu m16
lemma m2fw : M 2 3 2 0 2 0 2 1 6 0 0 := J 0 0 0 m2ft m2fv
lemma m2fx : M 2 3 4 0 3 2 2 1 6 0 0 := K 2 0 0 m2fw (N 1 6 0 2 (V ot))
lemma m2fy : M 2 2 2 1 0 1 0 1 8 1 0 := J 1 0 1 mip (N 1 8 2 0 (U o7))
lemma m2fz : M 2 3 2 1 0 1 0 1 8 0 0 := J 1 0 1 mio m2fy
lemma m2g0 : M 2 3 4 1 2 3 0 1 8 0 0 := K 0 1 0 m2fz (N 1 8 0 2 (V (U ot)))
lemma m2g1 : M 2 1 2 0 1 0 0 1 10 0 0 := Q (by decide)
lemma m2g2 : M 2 2 2 0 1 0 2 1 10 1 0 := I 1 0 0 m1r4 m1sh
lemma m2g3 : M 2 3 2 0 2 0 2 1 10 0 0 := J 0 0 0 m2g1 m2g2
lemma m2g4 : M 2 3 4 0 3 2 2 1 10 0 0 := K 2 0 0 m2g3 (N 1 10 0 2 (V ot))
lemma m2g5 : M 4 3 4 1 2 5 2 1 8 0 0 := I 2 1 0 m2g0 m2g4
lemma m2g6 : M 6 3 4 1 2 7 4 1 6 0 0 := I 2 0 1 m2fx m2g5
lemma m2g7 : M 6 7 4 2 6 6 12 1 6 0 0 := J 6 1 1 m2g6 (N 1 6 3 0 (U (V o113)))
lemma m2g8 : M 6 7 9 4 14 16 10 1 6 0 0 := K 10 2 2 m2g7 (N 1 6 0 4 (V (U oz9)))
lemma m2g9 : M 12 7 9 8 10 27 21 1 0 0 0 := I 10 4 4 m2fs m2g8
lemma m2ga : M 1 3 4 0 3 1 0 1 0 7 0 := P (by decide)
lemma m2gb : M 3 3 4 1 2 4 1 1 0 7 0 := I 2 0 1 m2ga (N 1 1 7 0 os)
lemma m2gc : M 6 3 4 1 2 5 7 1 0 7 0 := I 2 1 0 m2gb (N 1 3 7 0 (U ofd))
lemma m2gd : M 2 2 4 1 0 1 1 1 0 10 0 := K 1 0 1 mjt (N 1 0 10 2 o8)
lemma m2ge : M 2 1 4 0 0 2 1 1 0 12 0 := Q (by decide)
lemma m2gf : M 2 2 4 0 2 2 1 1 0 12 0 := J 2 0 0 m2ge m1dj
lemma m2gg : M 2 4 4 1 2 1 2 1 0 10 0 := J 1 1 0 m2gd m2gf
lemma m2gh : M 6 4 4 1 2 5 11 1 0 10 0 := I 2 1 0 m2gg (N 1 2 10 0 o2x)
lemma m2gi : M 6 7 4 2 4 4 18 1 0 7 0 := J 4 1 1 m2gc m2gh
lemma m2gj : M 6 7 9 4 14 8 16 1 0 7 0 := K 16 2 2 m2gi (N 1 0 7 4 (V (U o2cv)))
lemma m2gk : M 12 7 9 8 10 27 25 1 0 7 0 := I 10 4 4 m2gj (N 1 6 7 0 o2cx)
lemma m2gl : M 12 14 9 16 20 19 46 1 0 0 0 := J 19 8 8 m2g9 m2gk
lemma m2gm : M 1 3 2 0 0 0 1 1 0 0 9 := P (by decide)
lemma m2gn : M 3 3 2 0 0 4 1 1 0 0 9 := I 0 0 0 m2gm (N 1 1 0 9 (V o6n))
lemma m2go : M 1 3 2 0 2 0 0 1 0 0 11 := P (by decide)
lemma m2gp : M 3 3 2 0 2 2 1 1 0 0 11 := I 2 0 0 m2go (N 1 1 0 11 (V (U ot)))
lemma m2gq : M 3 3 4 0 2 6 1 1 0 0 9 := K 1 0 0 m2gn m2gp
lemma m2gr : M 6 3 4 1 1 9 5 1 0 0 9 := I 1 0 1 m2gq (N 1 3 0 9 oj5)
lemma m2gs : M 6 7 4 2 5 8 11 1 0 0 9 := J 8 1 1 m2gr (N 1 0 3 9 (U (V (U odf))))
lemma m2gt : M 1 3 2 0 2 0 0 1 0 0 13 := P (by decide)
lemma m2gu : M 3 3 2 0 2 2 1 1 0 0 13 := I 2 0 0 m2gt (N 1 1 0 13 (V (U ot)))
lemma m2gv : M 3 3 1 0 0 2 1 1 0 0 15 := R (by decide)
lemma m2gw : M 1 3 2 0 2 0 0 1 0 0 16 := P (by decide)
lemma m2gx : M 3 3 2 0 2 2 1 1 0 0 16 := I 2 0 0 m2gw (N 1 1 0 16 (V (U ot)))
lemma m2gy : M 3 3 3 0 2 4 1 1 0 0 15 := K 1 0 0 m2gv m2gx
lemma m2gz : M 3 3 5 0 4 6 1 1 0 0 13 := K 1 0 0 m2gu m2gy
lemma m2h0 : M 6 3 5 0 4 7 7 1 0 0 13 := I 4 0 0 m2gz (N 1 3 0 13 (U oe8))
lemma m2h1 : M 6 7 5 2 13 5 11 1 0 0 13 := J 5 0 2 m2h0 (N 1 0 3 13 (U (V oaf)))
lemma m2h2 : M 6 7 9 4 18 13 9 1 0 0 9 := K 9 2 2 m2gs m2h1
lemma m2h3 : M 12 7 9 8 14 26 20 1 0 0 9 := I 14 4 4 m2h2 (N 1 6 0 9 o1tn)
lemma m2h4 : M 12 14 9 16 25 18 46 1 0 0 9 := J 18 8 8 m2h3 (N 1 0 7 9 (U (V o2cy)))
lemma m2h5 : M 12 14 18 32 45 37 30 1 0 0 0 := K 30 16 16 m2gl m2h4
lemma m2h6 : M 2 4 4 1 2 1 2 1 0 14 0 := J 1 1 0 m1dl m1tm
lemma m2h7 : M 6 4 4 1 2 6 10 1 0 14 0 := I 2 1 0 m2h6 (N 1 2 14 0 ois)
lemma m2h8 : M 6 4 8 1 6 13 10 1 0 14 0 := K 10 1 0 m2h7 (N 1 0 14 4 (U (V o11y)))
lemma m2h9 : M 1 2 2 0 0 0 0 1 0 18 0 := P (by decide)
lemma m2ha : M 2 2 2 0 0 0 2 1 0 18 0 := I 0 0 0 m2h9 (N 1 1 18 0 o1)
lemma m2hb : M 2 2 4 1 0 1 1 1 0 18 0 := K 1 0 1 m2ha (N 1 0 18 2 o8)
lemma m2hc : M 2 2 2 0 0 2 0 1 0 20 0 := I 0 0 0 m7n (N 1 1 20 0 (V o1))
lemma m2hd : M 2 2 4 0 4 2 0 1 0 20 0 := K 0 0 0 m2hc (N 1 0 20 2 (U (V o3o)))
lemma m2he : M 2 4 4 1 4 1 1 1 0 18 0 := J 1 1 0 m2hb m2hd
lemma m2hf : M 6 4 4 1 4 6 7 1 0 18 0 := I 4 1 0 m2he (N 1 2 18 0 o112)
lemma m2hg : M 6 4 8 1 10 13 7 1 0 18 0 := K 7 1 0 m2hf (N 1 0 18 4 (U (V o2cz)))
lemma m2hh : M 6 8 8 2 16 12 17 1 0 14 0 := J 12 1 1 m2h8 m2hg
lemma m2hi : M 12 8 8 8 10 24 29 1 0 14 0 := I 10 2 6 m2hh (N 1 6 14 0 o2d1)
lemma m2hj : M 1 2 2 0 0 0 0 1 0 22 0 := P (by decide)
lemma m2hk : M 3 2 2 0 0 2 2 1 0 22 0 := I 0 0 0 m2hj (N 1 1 22 0 o2)
lemma m2hl : M 3 2 4 0 2 3 2 1 0 22 0 := K 2 0 0 m2hk (N 1 0 22 2 (U (V ot)))
lemma m2hm : M 3 2 2 0 0 2 2 1 0 24 0 := I 0 0 0 m1yb (N 1 1 24 0 o2)
lemma m2hn : M 3 2 4 0 2 3 2 1 0 24 0 := K 2 0 0 m2hm (N 1 0 24 2 (U (V ot)))
lemma m2ho : M 3 4 4 0 4 3 4 1 0 22 0 := J 3 0 0 m2hl m2hn
lemma m2hp : M 6 4 4 2 2 6 7 1 0 22 0 := I 2 0 2 m2ho (N 1 3 22 0 o1y5)
lemma m2hq : M 6 4 8 3 6 13 6 1 0 22 0 := K 6 2 1 m2hp (N 1 0 22 4 (U (V o113)))
lemma m2hr : M 1 2 2 0 0 0 0 1 0 26 0 := P (by decide)
lemma m2hs : M 2 2 2 0 0 0 2 1 0 26 0 := I 0 0 0 m2hr (N 1 1 26 0 o1)
lemma m2ht : M 2 2 4 1 0 1 1 1 0 26 0 := K 1 0 1 m2hs (N 1 0 26 2 o8)
lemma m2hu : M 1 2 2 0 0 0 0 1 0 28 0 := P (by decide)
lemma m2hv : M 2 2 2 0 0 2 0 1 0 28 0 := I 0 0 0 m2hu (N 1 1 28 0 (V o1))
lemma m2hw : M 2 2 4 0 4 2 0 1 0 28 0 := K 0 0 0 m2hv (N 1 0 28 2 (U (V o3o)))
lemma m2hx : M 2 4 4 1 4 1 1 1 0 26 0 := J 1 1 0 m2ht m2hw
lemma m2hy : M 6 4 4 1 4 6 7 1 0 26 0 := I 4 1 0 m2hx (N 1 2 26 0 o112)
lemma m2hz : M 6 4 8 2 8 14 6 1 0 26 0 := K 6 1 1 m2hy (N 1 0 26 4 (U (V (U o113))))
lemma m2i0 : M 6 8 8 5 14 11 12 1 0 22 0 := J 11 3 2 m2hq m2hz
lemma m2i1 : M 12 8 8 10 9 22 26 1 0 22 0 := I 9 5 5 m2i0 (N 1 6 22 0 o18r)
lemma m2i2 : M 12 16 8 18 19 14 55 1 0 14 0 := J 14 8 10 m2hi m2i1
lemma m2i3 : M 12 16 18 37 53 32 36 1 0 14 0 := K 36 18 19 m2i2 (N 1 0 14 8 (V (U o2de)))
lemma m2i4 : M 12 30 18 69 98 0 66 1 0 0 0 := J 0 32 37 m2h5 m2i3
lemma m2i5 : M 6 3 1 1 0 0 8 1 0 0 18 := R (by decide)
lemma m2i6 : M 6 1 3 0 0 3 4 1 0 0 19 := Q (by decide)
lemma m2i7 : M 2 2 1 0 1 0 1 1 0 1 20 := R (by decide)
lemma m2i8 : M 2 2 1 0 0 1 1 1 0 1 21 := R (by decide)
lemma m2i9 : M 2 2 2 0 1 1 1 1 0 1 20 := K 1 0 0 m2i7 m2i8
lemma m2ia : M 2 2 3 0 2 1 1 1 0 1 19 := K 1 0 0 m1ob m2i9
lemma m2ib : M 6 2 3 0 2 3 5 1 0 1 19 := I 2 0 0 m2ia (N 1 2 1 19 (U (V o27)))
lemma m2ic : M 6 3 3 0 2 3 9 1 0 0 19 := J 3 0 0 m2i6 m2ib
lemma m2id : M 6 3 4 1 2 3 8 1 0 0 18 := K 8 1 0 m2i5 m2ic
lemma m2ie : M 6 7 4 2 10 2 14 1 0 0 18 := J 2 1 1 m2id (N 1 0 3 18 (U (V o2dg)))
lemma m2if : M 1 3 2 0 0 0 1 1 0 0 22 := P (by decide)
lemma m2ig : M 3 3 2 0 0 4 1 1 0 0 22 := I 0 0 0 m2if (N 1 1 0 22 (V o6n))
lemma m2ih : M 1 3 2 0 2 0 0 1 0 0 24 := P (by decide)
lemma m2ii : M 3 3 2 0 2 2 1 1 0 0 24 := I 2 0 0 m2ih (N 1 1 0 24 (V (U ot)))
lemma m2ij : M 3 3 4 0 2 6 1 1 0 0 22 := K 1 0 0 m2ig m2ii
lemma m2ik : M 6 3 4 1 1 9 5 1 0 0 22 := I 1 0 1 m2ij (N 1 3 0 22 oj5)
lemma m2il : M 6 7 4 2 3 8 14 1 0 0 22 := J 8 1 1 m2ik (N 1 0 3 22 (U (V ohs)))
lemma m2im : M 6 7 8 4 13 10 12 1 0 0 18 := K 12 2 2 m2ie m2il
lemma m2in : M 12 7 8 7 10 23 25 1 0 0 18 := I 10 4 3 m2im (N 1 6 0 18 o2dh)
lemma m2io : M 12 15 8 15 22 15 55 1 0 0 18 := J 15 7 8 m2in (N 1 0 7 18 (U (V o2dj)))
lemma m2ip : M 6 3 1 1 0 0 8 1 0 0 26 := R (by decide)
lemma m2iq : M 6 1 3 0 0 3 4 1 0 0 27 := Q (by decide)
lemma m2ir : M 2 2 1 0 1 0 1 1 0 1 27 := R (by decide)
lemma m2is : M 2 2 2 0 1 1 1 1 0 1 28 := K 1 0 0 m14u m1uw
lemma m2it : M 2 2 3 0 2 1 1 1 0 1 27 := K 1 0 0 m2ir m2is
lemma m2iu : M 6 2 3 0 2 3 5 1 0 1 27 := I 2 0 0 m2it (N 1 2 1 27 (U (V o27)))
lemma m2iv : M 6 3 3 0 2 3 9 1 0 0 27 := J 3 0 0 m2iq m2iu
lemma m2iw : M 6 3 4 1 2 3 8 1 0 0 26 := K 8 1 0 m2ip m2iv
lemma m2ix : M 6 7 4 2 8 2 17 1 0 0 26 := J 2 1 1 m2iw (N 1 0 3 26 (U (V o238)))
lemma m2iy : M 1 3 2 0 2 0 0 1 0 0 30 := P (by decide)
lemma m2iz : M 3 3 2 1 1 1 1 1 0 0 30 := I 1 0 1 m2iy (N 1 1 0 30 (V ob))
lemma m2j0 : M 1 3 3 0 3 0 0 1 0 0 32 := P (by decide)
lemma m2j1 : M 3 3 3 0 3 2 2 1 0 0 32 := I 3 0 0 m2j0 (N 1 1 0 32 og)
lemma m2j2 : M 3 3 5 1 4 3 1 1 0 0 30 := K 1 1 0 m2iz m2j1
lemma m2j3 : M 6 3 5 1 4 8 4 1 0 0 30 := I 4 1 0 m2j2 (N 1 3 0 30 osf)
lemma m2j4 : M 6 7 5 3 5 6 16 1 0 0 30 := J 6 1 2 m2j3 (N 1 0 3 30 (U (V oel)))
lemma m2j5 : M 6 7 9 5 13 8 14 1 0 0 26 := K 14 2 3 m2ix m2j4
lemma m2j6 : M 12 7 9 9 9 27 23 1 0 0 26 := I 9 5 4 m2j5 (N 1 6 0 26 o2cx)
lemma m2j7 : M 12 15 9 18 21 18 52 1 0 0 26 := J 18 9 9 m2j6 (N 1 0 7 26 (U (V o2dm)))
lemma m2j8 : M 12 15 17 33 43 33 37 1 0 0 18 := K 37 15 18 m2io m2j7
lemma m2j9 : M 12 30 17 66 96 0 69 1 0 0 18 := J 0 33 33 m2j8 (N 1 0 15 18 o2e6)
lemma m2ja : M 12 30 35 135 194 0 0 1 0 0 0 := K 0 69 66 m2i4 m2j9
lemma m2jb : M 2 3 2 0 2 0 1 0 0 0 0 := J 0 0 0 mlq (N 0 0 2 0 (U (V o1)))
lemma m2jc : M 2 3 4 0 4 2 1 0 0 0 0 := K 1 0 0 m2jb (N 0 0 0 2 (V (U ot)))
lemma m2jd : M 2 1 2 0 1 0 0 0 2 0 0 := Q (by decide)
lemma m2je : M 2 2 2 0 1 0 2 0 2 1 0 := I 1 0 0 m9w ma1
lemma m2jf : M 2 3 2 0 2 0 2 0 2 0 0 := J 0 0 0 m2jd m2je
lemma m2jg : M 2 3 4 1 3 1 1 0 2 0 0 := K 1 0 1 m2jf (N 0 2 0 2 (V ob))
lemma m2jh : M 4 3 4 1 3 3 2 0 0 0 0 := I 3 0 1 m2jc m2jg
lemma m2ji : M 4 7 4 1 6 3 11 0 0 0 0 := J 3 1 0 m2jh (N 0 0 3 0 o2x)
lemma m2jj : M 4 7 8 2 18 4 10 0 0 0 0 := K 10 1 1 m2ji (N 0 0 0 4 (V (U o1yr)))
lemma m2jk : M 4 3 1 0 1 0 4 0 4 0 0 := R (by decide)
lemma m2jl : M 2 2 1 0 0 0 2 0 4 1 1 := R (by decide)
lemma m2jm : M 2 2 3 1 0 1 1 0 4 1 1 := K 1 0 1 m2jl (N 0 4 1 2 o8)
lemma m2jn : M 2 2 1 0 1 0 0 0 6 1 1 := R (by decide)
lemma m2jo : M 2 2 3 0 1 4 0 0 6 1 1 := K 0 0 0 m2jn (N 0 6 1 2 (V o3o))
lemma m2jp : M 4 2 3 1 0 5 1 0 4 1 1 := I 0 1 0 m2jm m2jo
lemma m2jq : M 4 3 3 1 0 5 3 0 4 0 1 := J 5 0 1 (N 0 4 0 1 (U (V o1a))) m2jp
lemma m2jr : M 4 3 4 1 1 5 3 0 4 0 0 := K 3 0 1 m2jk m2jq
lemma m2js : M 4 7 4 1 8 5 6 0 4 0 0 := J 5 1 0 m2jr (N 0 4 3 0 (U (V (U o8p))))
lemma m2jt : M 4 7 8 2 18 10 5 0 4 0 0 := K 5 1 1 m2js (N 0 4 0 4 (V (U o22o)))
lemma m2ju : M 8 7 8 4 16 14 15 0 0 0 0 := I 16 2 2 m2jj m2jt
lemma m2jv : M 8 15 8 8 35 10 35 0 0 0 0 := J 10 4 4 m2ju (N 0 0 7 0 (U o2ec))
lemma m2jw : M 8 15 17 24 59 21 19 0 0 0 0 := K 19 8 16 m2jv (N 0 0 0 8 (V o2el))
lemma m2jx : M 1 3 4 1 4 0 0 0 8 0 0 := P (by decide)
lemma m2jy : M 1 3 2 0 2 0 1 0 9 0 0 := P (by decide)
lemma m2jz : M 2 1 2 0 1 0 0 0 10 0 0 := Q (by decide)
lemma m2k0 : M 1 2 2 0 1 0 1 0 11 1 0 := P (by decide)
lemma m2k1 : M 2 2 2 0 1 0 2 0 10 1 0 := I 1 0 0 mam m2k0
lemma m2k2 : M 2 3 2 0 2 0 2 0 10 0 0 := J 0 0 0 m2jz m2k1
lemma m2k3 : M 3 3 2 0 2 0 3 0 9 0 0 := I 2 0 0 m2jy m2k2
lemma m2k4 : M 3 3 4 0 5 1 3 0 9 0 0 := K 3 0 0 m2k3 (N 0 9 0 2 (U (V (U o4t))))
lemma m2k5 : M 4 3 4 1 4 1 3 0 8 0 0 := I 4 1 0 m2jx m2k4
lemma m2k6 : M 4 7 4 1 12 1 9 0 8 0 0 := J 1 1 0 m2k5 (N 0 8 3 0 (U (V olz)))
lemma m2k7 : M 4 7 8 2 19 6 8 0 8 0 0 := K 8 1 1 m2k6 (N 0 8 0 4 (V o1z7))
lemma m2k8 : M 5 7 4 2 7 5 8 0 12 0 0 := J 5 1 1 m210 (N 0 12 3 0 (U (V (U o2l))))
lemma m2k9 : M 5 7 8 3 18 10 7 0 12 0 0 := K 7 2 1 m2k8 (N 0 12 0 4 (V (U o1j6)))
lemma m2ka : M 9 7 8 5 16 16 15 0 8 0 0 := I 16 2 3 m2k7 m2k9
lemma m2kb : M 9 15 8 10 29 11 42 0 8 0 0 := J 11 5 5 m2ka (N 0 8 7 0 (U (V o2eq)))
lemma m2kc : M 9 15 17 22 61 24 30 0 8 0 0 := K 30 10 12 m2kb (N 0 8 0 8 (V o2f0))
lemma m2kd : M 17 15 17 46 37 45 49 0 0 0 0 := I 37 24 22 m2jw m2kc
lemma m2ke : M 17 30 17 91 73 0 103 0 0 0 0 := J 0 46 45 m2kd (N 0 0 15 0 (U o2g5))
lemma m2kf : M 17 30 35 194 135 0 0 0 0 0 0 := K 0 91 103 m2ke (N 0 0 0 17 (V o2i0))
lemma leaf118 : Aug 29 30 35 331 0 0 0 := (combine (by decide) m2ja m2kf)

/-- A checked endpoint remembers the exact complex tangent statement. -/
structure Entry where
  a : ℕ
  b : ℕ
  c : ℕ
  r : ℕ
  spans : CriticalTensor.Spans a b c r
  guard : 3 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ r = a*b*c ⌈/⌉ (a+b+c-2)

def entries : List Entry := [
  ⟨19,23,37,210, zero_iff_spans.mp leaf77, by decide⟩,
  ⟨19,26,39,235, zero_iff_spans.mp leaf82, by decide⟩,
  ⟨19,30,42,269, zero_iff_spans.mp leaf84, by decide⟩,
  ⟨20,25,40,241, zero_iff_spans.mp leaf86, by decide⟩,
  ⟨20,26,38,241, zero_iff_spans.mp leaf88, by decide⟩,
  ⟨21,26,34,235, zero_iff_spans.mp leaf91, by decide⟩,
  ⟨21,28,35,251, zero_iff_spans.mp leaf92, by decide⟩,
  ⟨22,23,41,247, zero_iff_spans.mp leaf95, by decide⟩,
  ⟨22,26,37,255, zero_iff_spans.mp leaf96, by decide⟩,
  ⟨22,28,33,251, zero_iff_spans.mp leaf98, by decide⟩,
  ⟨23,26,26,213, zero_iff_spans.mp leaf100, by decide⟩,
  ⟨23,26,30,233, zero_iff_spans.mp leaf101, by decide⟩,
  ⟨25,25,41,288, zero_iff_spans.mp leaf106, by decide⟩,
  ⟨26,26,36,283, zero_iff_spans.mp leaf108, by decide⟩,
  ⟨26,29,36,305, zero_iff_spans.mp leaf110, by decide⟩,
  ⟨27,28,50,367, zero_iff_spans.mp leaf114, by decide⟩,
  ⟨29,30,35,331, zero_iff_spans.mp leaf118, by decide⟩]

def formats : List (ℕ × ℕ × ℕ × ℕ) := entries.map fun p => (p.a,p.b,p.c,p.r)

theorem spans_of_mem {a b c r : ℕ} (m : (a,b,c,r) ∈ formats) : CriticalTensor.Spans a b c r := by
  obtain ⟨⟨a',b',c',r',h,_⟩,_,eq⟩ := List.mem_map.mp m
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact h

theorem rank_of_mem {a b c r : ℕ} (m : (a,b,c,r) ∈ formats) :
    Arxiv.«0805.3777».IsGenericRank [a,b,c] r := by
  obtain ⟨⟨a',b',c',r',h,ha,hab,hbc,hr⟩,_,eq⟩ := List.mem_map.mp m
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness ha hab hbc hr h

end AOPRecords

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R3.H3 := by
  intro a b c r m
  exact AOPRecords.spans_of_mem m
