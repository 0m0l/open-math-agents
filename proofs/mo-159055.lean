import OMAStatements.S_mo_159055

namespace OMA.S_mo_159055.Proof

open OMA.S_mo_159055

/-! ## Section 1: Explicit Walk Basis Model and Path Algebra Isomorphism -/

/-- A directed walk in `Q` bundled with its source, target, and validity proof. -/
structure QWalk (Q : FinQuiver) where
  u : Q.V
  v : Q.V
  w : List Q.A
  hw : Q.IsWalk u v w

lemma QWalk.ext {Q : FinQuiver} {p q : QWalk Q}
    (hu : p.u = q.u) (hv : p.v = q.v) (hw : p.w = q.w) : p = q := by
  cases p; cases q; simp only at hu hv hw; subst hu; subst hv; subst hw; rfl

instance (Q : FinQuiver) : DecidableEq (QWalk Q) := fun p q =>
  if h : p.u = q.u ∧ p.v = q.v ∧ p.w = q.w then
    isTrue (QWalk.ext h.1 h.2.1 h.2.2)
  else
    isFalse (fun heq => h (by subst heq; exact ⟨rfl, rfl, rfl⟩))

lemma isWalk_append {Q : FinQuiver} {u v x : Q.V} {w₁ w₂ : List Q.A}
    (h₁ : Q.IsWalk u v w₁) (h₂ : Q.IsWalk v x w₂) : Q.IsWalk u x (w₁ ++ w₂) := by
  induction w₁ generalizing u with
  | nil =>
    simp only [FinQuiver.IsWalk] at h₁
    subst h₁
    exact h₂
  | cons a as ih =>
    exact ⟨h₁.1, ih h₁.2⟩

lemma isWalk_append_iff {Q : FinQuiver} {u x : Q.V} {w₁ w₂ : List Q.A} :
    Q.IsWalk u x (w₁ ++ w₂) ↔ ∃ v : Q.V, Q.IsWalk u v w₁ ∧ Q.IsWalk v x w₂ := by
  induction w₁ generalizing u with
  | nil =>
    simp only [List.nil_append, FinQuiver.IsWalk]
    exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨v, hv, h⟩ => hv ▸ h⟩
  | cons a as ih =>
    simp only [List.cons_append, FinQuiver.IsWalk]
    constructor
    · rintro ⟨ha, hrest⟩
      obtain ⟨v, hv₁, hv₂⟩ := ih.mp hrest
      exact ⟨v, ⟨ha, hv₁⟩, hv₂⟩
    · rintro ⟨v, ⟨ha, hv₁⟩, hv₂⟩
      exact ⟨ha, ih.mpr ⟨v, hv₁, hv₂⟩⟩

lemma isWalk_unique_tgt {Q : FinQuiver} {u v₁ v₂ : Q.V} {w : List Q.A}
    (h₁ : Q.IsWalk u v₁ w) (h₂ : Q.IsWalk u v₂ w) : v₁ = v₂ := by
  induction w generalizing u with
  | nil => exact h₁.symm.trans h₂
  | cons a as ih => exact ih h₁.2 h₂.2

lemma isWalk_unique_src {Q : FinQuiver} {u₁ u₂ v : Q.V} {w : List Q.A}
    (hw : w ≠ []) (h₁ : Q.IsWalk u₁ v w) (h₂ : Q.IsWalk u₂ v w) : u₁ = u₂ := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a as => exact h₁.1.symm.trans h₂.1

def QWalk.nil {Q : FinQuiver} (v : Q.V) : QWalk Q := ⟨v, v, [], rfl⟩

def QWalk.arrow {Q : FinQuiver} (a : Q.A) : QWalk Q :=
  ⟨Q.src a, Q.tgt a, [a], ⟨rfl, rfl⟩⟩

def QWalk.comp {Q : FinQuiver} (p q : QWalk Q) (h : p.v = q.u) : QWalk Q :=
  ⟨p.u, q.v, p.w ++ q.w, isWalk_append p.hw (h ▸ q.hw)⟩

@[simp] lemma QWalk.comp_u {Q : FinQuiver} (p q : QWalk Q) (h : p.v = q.u) :
    (p.comp q h).u = p.u := rfl

@[simp] lemma QWalk.comp_v {Q : FinQuiver} (p q : QWalk Q) (h : p.v = q.u) :
    (p.comp q h).v = q.v := rfl

@[simp] lemma QWalk.comp_w {Q : FinQuiver} (p q : QWalk Q) (h : p.v = q.u) :
    (p.comp q h).w = p.w ++ q.w := rfl

/-- Explicit `K`-vector space model `QWalk Q →₀ K` for the path algebra `KQ`. -/
abbrev Model (K : Type) [Field K] (Q : FinQuiver) : Type := QWalk Q →₀ K

namespace Model

variable {K : Type} [Field K] {Q : FinQuiver}

noncomputable def single (p : QWalk Q) (c : K) : Model K Q := Finsupp.single p c

lemma single_zero (p : QWalk Q) : (single p (0 : K) : Model K Q) = 0 := Finsupp.single_zero p

lemma single_add (p : QWalk Q) (a b : K) :
    (single p (a + b) : Model K Q) = single p a + single p b := Finsupp.single_add p a b

noncomputable def mulWalk (p q : QWalk Q) (c : K) : Model K Q :=
  if h : p.v = q.u then single (p.comp q h) c else 0

lemma mulWalk_zero (p q : QWalk Q) : (mulWalk p q (0 : K) : Model K Q) = 0 := by
  simp only [mulWalk, single_zero, dite_eq_ite, ite_self]

lemma mulWalk_add (p q : QWalk Q) (a b : K) :
    (mulWalk p q (a + b) : Model K Q) = mulWalk p q a + mulWalk p q b := by
  unfold mulWalk
  split_ifs with h
  · exact single_add _ a b
  · simp

noncomputable instance : Mul (Model K Q) where
  mul x y := Finsupp.sum x fun p c => Finsupp.sum y fun q d => mulWalk p q (c * d)

noncomputable instance : One (Model K Q) where
  one := ∑ v : Q.V, single (QWalk.nil v) (1 : K)

lemma mul_def (x y : Model K Q) :
    x * y = Finsupp.sum x fun p c => Finsupp.sum y fun q d => mulWalk p q (c * d) := rfl

lemma single_mul_single (p q : QWalk Q) (c d : K) :
    (single p c : Model K Q) * single q d = mulWalk p q (c * d) := by
  rw [mul_def, single, single]
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]
    rw [mul_zero, mulWalk_zero]
  · rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro r _
    rw [zero_mul, mulWalk_zero]

lemma zero_mul' (x : Model K Q) : (0 : Model K Q) * x = 0 := by
  rw [mul_def, Finsupp.sum_zero_index]

lemma mul_zero' (x : Model K Q) : x * (0 : Model K Q) = 0 := by
  rw [mul_def]
  change Finsupp.sum x (fun p c => (0 : Model K Q)) = 0
  simp [Finsupp.sum]

lemma add_mul' (x y z : Model K Q) : (x + y) * z = x * z + y * z := by
  rw [mul_def, mul_def, mul_def]
  apply Finsupp.sum_add_index'
  · intro p
    change Finsupp.sum z (fun q d => mulWalk p q (0 * d)) = 0
    simp [mulWalk_zero, Finsupp.sum]
  · intro p c₁ c₂
    rw [← Finsupp.sum_add]
    congr 1
    ext q d
    rw [add_mul, mulWalk_add]

lemma mul_add' (x y z : Model K Q) : x * (y + z) = x * y + x * z := by
  rw [mul_def, mul_def, mul_def, ← Finsupp.sum_add]
  congr 1
  funext p c
  exact Finsupp.sum_add_index'
    (fun q => by rw [mul_zero, mulWalk_zero])
    (fun q d₁ d₂ => by rw [mul_add, mulWalk_add])

lemma smul_mul' (r : K) (x y : Model K Q) : (r • x) * y = r • (x * y) := by
  have hsingle : ∀ (p : QWalk Q) (c : K) (y : Model K Q),
      (r • single p c) * y = r • (single p c * y) := by
    intro p c y
    induction y using Finsupp.induction with
    | zero => simp [mul_zero']
    | single_add q d y _ _ ihy =>
      rw [mul_add', mul_add', smul_add, ihy]
      congr 1
      change (r • single p c : Model K Q) * single q d =
        r • ((single p c : Model K Q) * single q d)
      have hsm : (r • single p c : Model K Q) = single p (r * c) := by
        change r • Finsupp.single p c = Finsupp.single p (r * c)
        rw [Finsupp.smul_single, smul_eq_mul]
      rw [hsm, single_mul_single, single_mul_single]
      unfold mulWalk
      split_ifs with h
      · change Finsupp.single _ (r * c * d) = r • Finsupp.single _ (c * d)
        rw [Finsupp.smul_single, smul_eq_mul, mul_assoc]
      · simp
  induction x using Finsupp.induction with
  | zero => simp [zero_mul']
  | single_add p c x _ _ ih =>
    rw [smul_add, add_mul', add_mul', smul_add, ih]
    congr 1
    exact hsingle p c y

lemma mul_smul' (r : K) (x y : Model K Q) : x * (r • y) = r • (x * y) := by
  have hsingle : ∀ (p : QWalk Q) (c : K) (y : Model K Q),
      single p c * (r • y) = r • (single p c * y) := by
    intro p c y
    induction y using Finsupp.induction with
    | zero => simp [mul_zero']
    | single_add q d y _ _ ihy =>
      rw [smul_add, mul_add', mul_add', smul_add, ihy]
      congr 1
      change (single p c : Model K Q) * (r • single q d) =
        r • ((single p c : Model K Q) * single q d)
      have hsm : (r • single q d : Model K Q) = single q (r * d) := by
        change r • Finsupp.single q d = Finsupp.single q (r * d)
        rw [Finsupp.smul_single, smul_eq_mul]
      rw [hsm, single_mul_single, single_mul_single]
      unfold mulWalk
      split_ifs with h
      · change Finsupp.single _ (c * (r * d)) = r • Finsupp.single _ (c * d)
        rw [Finsupp.smul_single, smul_eq_mul]; ring_nf
      · simp
  induction x using Finsupp.induction with
  | zero => simp [zero_mul']
  | single_add p c x _ _ ih =>
    rw [add_mul', add_mul', smul_add, ih]
    congr 1
    exact hsingle p c y

lemma mul_assoc_single (p q r : QWalk Q) (a b c : K) :
    ((single p a : Model K Q) * single q b) * single r c =
      single p a * (single q b * single r c) := by
  rw [single_mul_single, single_mul_single]
  unfold mulWalk
  split_ifs with h₁ h₂
  · rw [single_mul_single, single_mul_single]
    unfold mulWalk
    simp only [QWalk.comp_v, QWalk.comp_u, h₂, h₁, ↓reduceDIte]
    congr 1
    · exact QWalk.ext rfl rfl (List.append_assoc p.w q.w r.w)
    · exact mul_assoc a b c
  · rw [single_mul_single, mul_zero']
    unfold mulWalk
    simp only [QWalk.comp_v, h₂, ↓reduceDIte]
  · rw [zero_mul', single_mul_single]
    unfold mulWalk
    simp only [QWalk.comp_u, h₁, ↓reduceDIte]
  · rw [zero_mul', mul_zero']

lemma mul_assoc_single_left (p : QWalk Q) (a : K) (y z : Model K Q) :
    (single p a * y) * z = single p a * (y * z) := by
  have hsq : ∀ (q : QWalk Q) (b : K) (z : Model K Q),
      (single p a * single q b) * z = single p a * (single q b * z) := by
    intro q b z
    induction z using Finsupp.induction with
    | zero => simp [mul_zero']
    | single_add r c z _ _ ihz =>
      rw [mul_add', mul_add', mul_add', ihz]
      congr 1
      exact mul_assoc_single p q r a b c
  induction y using Finsupp.induction with
  | zero => simp [zero_mul', mul_zero']
  | single_add q b y _ _ ihy =>
    rw [mul_add', add_mul', add_mul', mul_add', ihy]
    congr 1
    exact hsq q b z

lemma mul_assoc' (x y z : Model K Q) : (x * y) * z = x * (y * z) := by
  induction x using Finsupp.induction with
  | zero => simp [zero_mul']
  | single_add p a x _ _ ihx =>
    rw [add_mul', add_mul', add_mul', ihx]
    congr 1
    exact mul_assoc_single_left p a y z

lemma one_mul_single (p : QWalk Q) (c : K) : (1 : Model K Q) * single p c = single p c := by
  change (∑ v : Q.V, single (QWalk.nil v) (1 : K)) * single p c = single p c
  have hsum : ∀ (s : Finset Q.V),
      (∑ v ∈ s, (single (QWalk.nil v) (1 : K) : Model K Q)) * single p c =
        ∑ v ∈ s, (single (QWalk.nil v) (1 : K) : Model K Q) * single p c := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [zero_mul']
    | insert v s hv ih => rw [Finset.sum_insert hv, add_mul', ih, Finset.sum_insert hv]
  rw [hsum, Finset.sum_eq_single p.u]
  · rw [single_mul_single]
    unfold mulWalk
    simp only [QWalk.nil, ↓reduceDIte, one_mul]
    congr 1
  · intro v _ hne
    rw [single_mul_single]
    unfold mulWalk
    simp [QWalk.nil, hne]
  · intro h; exact absurd (Finset.mem_univ p.u) h

lemma mul_one_single (p : QWalk Q) (c : K) : (single p c : Model K Q) * 1 = single p c := by
  change (single p c : Model K Q) * (∑ v : Q.V, single (QWalk.nil v) (1 : K)) = single p c
  have hsum : ∀ (s : Finset Q.V),
      (single p c : Model K Q) * (∑ v ∈ s, (single (QWalk.nil v) (1 : K) : Model K Q)) =
        ∑ v ∈ s, (single p c : Model K Q) * single (QWalk.nil v) (1 : K) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mul_zero']
    | insert v s hv ih => rw [Finset.sum_insert hv, mul_add', ih, Finset.sum_insert hv]
  rw [hsum, Finset.sum_eq_single p.v]
  · rw [single_mul_single]
    unfold mulWalk
    simp only [QWalk.nil, ↓reduceDIte, mul_one]
    congr 1
    exact QWalk.ext rfl rfl (List.append_nil p.w)
  · intro v _ hne
    rw [single_mul_single]
    unfold mulWalk
    simp [QWalk.nil, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ p.v) h

lemma one_mul' (x : Model K Q) : (1 : Model K Q) * x = x := by
  induction x using Finsupp.induction with
  | zero => exact mul_zero' 1
  | single_add p c x _ _ ih =>
    rw [mul_add', ih]
    change (1 : Model K Q) * single p c + x = single p c + x
    rw [one_mul_single]

lemma mul_one' (x : Model K Q) : x * (1 : Model K Q) = x := by
  induction x using Finsupp.induction with
  | zero => exact zero_mul' 1
  | single_add p c x _ _ ih =>
    rw [add_mul', ih]
    change (single p c : Model K Q) * 1 + x = single p c + x
    rw [mul_one_single]

noncomputable instance : Ring (Model K Q) where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := mul_add'
  right_distrib := add_mul'
  zero_mul := zero_mul'
  mul_zero := mul_zero'

noncomputable instance : Algebra K (Model K Q) :=
  Algebra.ofModule smul_mul' mul_smul'

lemma apply_single_eq (p q : QWalk Q) (c : K) :
    (single p c : Model K Q) q = if p = q then c else 0 :=
  Finsupp.single_apply

end Model

/-- Product of arrows in `PathAlgebra K Q` along a walk `p`. -/
def walkElem (K : Type) [Field K] (Q : FinQuiver) (p : QWalk Q) : PathAlgebra K Q :=
  vertexElem K Q p.u * (p.w.map (arrowElem K Q)).prod

lemma vertexElem_sum (K : Type) [Field K] (Q : FinQuiver) :
    ∑ v : Q.V, vertexElem K Q v = (1 : PathAlgebra K Q) := by
  have h := RingQuot.mkAlgHom_rel K (PathRel.sum_idem (K := K) (Q := Q))
  simpa only [vertexElem, map_sum, map_one] using h

lemma vertexElem_mul_self (K : Type) [Field K] (Q : FinQuiver) (v : Q.V) :
    vertexElem K Q v * vertexElem K Q v = vertexElem K Q v := by
  have h := RingQuot.mkAlgHom_rel K (PathRel.idem_mul_self (K := K) (Q := Q) v)
  simpa only [vertexElem, map_mul] using h

lemma vertexElem_mul_ne (K : Type) [Field K] (Q : FinQuiver) {u v : Q.V} (hne : u ≠ v) :
    vertexElem K Q u * vertexElem K Q v = 0 := by
  have h := RingQuot.mkAlgHom_rel K (PathRel.idem_mul_ne (K := K) (Q := Q) u v hne)
  simpa only [vertexElem, map_mul, map_zero] using h

lemma vertexElem_src_mul_arrow (K : Type) [Field K] (Q : FinQuiver) (a : Q.A) :
    vertexElem K Q (Q.src a) * arrowElem K Q a = arrowElem K Q a := by
  have h := RingQuot.mkAlgHom_rel K (PathRel.src_mul_arrow (K := K) (Q := Q) a)
  simpa only [vertexElem, arrowElem, map_mul] using h

lemma arrow_mul_vertexElem_tgt (K : Type) [Field K] (Q : FinQuiver) (a : Q.A) :
    arrowElem K Q a * vertexElem K Q (Q.tgt a) = arrowElem K Q a := by
  have h := RingQuot.mkAlgHom_rel K (PathRel.arrow_mul_tgt (K := K) (Q := Q) a)
  simpa only [vertexElem, arrowElem, map_mul] using h

lemma walkElem_nil (K : Type) [Field K] (Q : FinQuiver) (v : Q.V) :
    walkElem K Q (QWalk.nil v) = vertexElem K Q v := by
  simp [walkElem, QWalk.nil]

lemma walkElem_arrow (K : Type) [Field K] (Q : FinQuiver) (a : Q.A) :
    walkElem K Q (QWalk.arrow a) = arrowElem K Q a := by
  simp [walkElem, QWalk.arrow, vertexElem_src_mul_arrow]

lemma walkElem_mul_tgt (K : Type) [Field K] (Q : FinQuiver) (p : QWalk Q) :
    walkElem K Q p * vertexElem K Q p.v = walkElem K Q p := by
  rcases p with ⟨u, v, w, hw⟩
  induction w generalizing u with
  | nil =>
    simp only [FinQuiver.IsWalk] at hw
    subst hw
    simp [walkElem, vertexElem_mul_self]
  | cons a as ih =>
    simp only [walkElem, List.map_cons, List.prod_cons]
    have h1 := ih (Q.tgt a) hw.2
    simp only [walkElem] at h1
    rw [← hw.1, ← mul_assoc, vertexElem_src_mul_arrow, ← arrow_mul_vertexElem_tgt K Q a]
    calc arrowElem K Q a * vertexElem K Q (Q.tgt a) * (as.map (arrowElem K Q)).prod *
          vertexElem K Q v
        = arrowElem K Q a * (vertexElem K Q (Q.tgt a) * (as.map (arrowElem K Q)).prod *
          vertexElem K Q v) := by simp only [mul_assoc]
      _ = arrowElem K Q a * (vertexElem K Q (Q.tgt a) * (as.map (arrowElem K Q)).prod) := by rw [h1]
      _ = arrowElem K Q a * vertexElem K Q (Q.tgt a) * (as.map (arrowElem K Q)).prod := by
          simp only [mul_assoc]

lemma walkElem_mul_walkElem (K : Type) [Field K] (Q : FinQuiver) (p q : QWalk Q) :
    walkElem K Q p * walkElem K Q q =
      if h : p.v = q.u then walkElem K Q (p.comp q h) else 0 := by
  split_ifs with h
  · have h1 := walkElem_mul_tgt K Q p
    rw [← h1]
    simp only [walkElem, QWalk.comp_u, QWalk.comp_w, List.map_append, List.prod_append]
    rw [mul_assoc, ← mul_assoc (vertexElem K Q p.v), h, vertexElem_mul_self]
    have h2 : vertexElem K Q p.u * (p.w.map (arrowElem K Q)).prod * vertexElem K Q q.u =
        vertexElem K Q p.u * (p.w.map (arrowElem K Q)).prod := h ▸ h1
    rw [← mul_assoc (vertexElem K Q p.u * (p.w.map (arrowElem K Q)).prod), h2, mul_assoc]
  · have h1 := walkElem_mul_tgt K Q p
    have hq : walkElem K Q q = vertexElem K Q q.u * (q.w.map (arrowElem K Q)).prod := rfl
    rw [← h1, hq]
    calc walkElem K Q p * vertexElem K Q p.v *
          (vertexElem K Q q.u * (q.w.map (arrowElem K Q)).prod)
        = walkElem K Q p * (vertexElem K Q p.v * vertexElem K Q q.u) *
          (q.w.map (arrowElem K Q)).prod := by simp only [mul_assoc]
      _ = 0 := by rw [vertexElem_mul_ne K Q h, mul_zero, zero_mul]

/-- `K`-algebra homomorphism `PathAlgebra K Q →ₐ[K] Model K Q`. -/
noncomputable def toModel (K : Type) [Field K] (Q : FinQuiver) :
    PathAlgebra K Q →ₐ[K] Model K Q :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (Sum.elim
    (fun v => Model.single (QWalk.nil v) (1 : K))
    (fun a => Model.single (QWalk.arrow a) (1 : K))), by
    intro x y hrel
    cases hrel with
    | sum_idem =>
      simp only [map_sum, FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_one]; rfl
    | idem_mul_self v =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Model.single_mul_single]
      unfold Model.mulWalk
      simp only [QWalk.nil, ↓reduceDIte, mul_one]
      rfl
    | idem_mul_ne u v hne =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Model.single_mul_single, map_zero]
      unfold Model.mulWalk
      simp [QWalk.nil, hne]
    | src_mul_arrow a =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
        Model.single_mul_single]
      unfold Model.mulWalk
      simp only [QWalk.nil, QWalk.arrow, ↓reduceDIte, one_mul]
      rfl
    | arrow_mul_tgt a =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
        Model.single_mul_single]
      unfold Model.mulWalk
      simp only [QWalk.nil, QWalk.arrow, ↓reduceDIte, mul_one]
      rfl⟩

@[simp] lemma toModel_vertexElem (K : Type) [Field K] (Q : FinQuiver) (v : Q.V) :
    toModel K Q (vertexElem K Q v) = Model.single (QWalk.nil v) 1 := by
  simp [toModel, vertexElem]

@[simp] lemma toModel_arrowElem (K : Type) [Field K] (Q : FinQuiver) (a : Q.A) :
    toModel K Q (arrowElem K Q a) = Model.single (QWalk.arrow a) 1 := by
  simp [toModel, arrowElem]

@[simp] lemma toModel_walkElem (K : Type) [Field K] (Q : FinQuiver) (p : QWalk Q) :
    toModel K Q (walkElem K Q p) = Model.single p 1 := by
  rcases p with ⟨u, v, w, hw⟩
  induction w generalizing u with
  | nil =>
    simp only [FinQuiver.IsWalk] at hw
    subst hw
    change toModel K Q (walkElem K Q (QWalk.nil u)) = Model.single (QWalk.nil u) 1
    rw [walkElem_nil, toModel_vertexElem]
  | cons a as ih =>
    have hcomp : (⟨u, v, a :: as, hw⟩ : QWalk Q) =
        (QWalk.arrow a).comp ⟨Q.tgt a, v, as, hw.2⟩ rfl :=
      QWalk.ext hw.1.symm rfl rfl
    have hwe : walkElem K Q ⟨u, v, a :: as, hw⟩ =
        arrowElem K Q a * walkElem K Q ⟨Q.tgt a, v, as, hw.2⟩ := by
      have hm := walkElem_mul_walkElem K Q (QWalk.arrow a) ⟨Q.tgt a, v, as, hw.2⟩
      rw [walkElem_arrow] at hm
      have hsrc : (QWalk.arrow a).v = (⟨Q.tgt a, v, as, hw.2⟩ : QWalk Q).u := rfl
      rw [dif_pos hsrc] at hm
      rw [hcomp, ← hm]
    rw [hwe, map_mul, toModel_arrowElem, ih (Q.tgt a) hw.2, Model.single_mul_single]
    unfold Model.mulWalk
    simp only [QWalk.arrow, ↓reduceDIte, one_mul, hcomp]

/-- `K`-algebra homomorphism `Model K Q →ₐ[K] PathAlgebra K Q`. -/
noncomputable def fromModel (K : Type) [Field K] (Q : FinQuiver) :
    Model K Q →ₐ[K] PathAlgebra K Q :=
  AlgHom.ofLinearMap
    (Finsupp.linearCombination K (walkElem K Q))
    (by
      change Finsupp.linearCombination K (walkElem K Q)
        (∑ v : Q.V, Finsupp.single (QWalk.nil v) (1 : K)) = 1
      simp only [map_sum, Finsupp.linearCombination_single, one_smul, walkElem_nil, vertexElem_sum])
    (by
      intro x y
      have hsingle : ∀ (p : QWalk Q) (a : K) (y : Model K Q),
          Finsupp.linearCombination K (walkElem K Q) (Model.single p a * y) =
            Finsupp.linearCombination K (walkElem K Q) (Model.single p a) *
              Finsupp.linearCombination K (walkElem K Q) y := by
        intro p a y
        induction y using Finsupp.induction with
        | zero =>
          change Finsupp.linearCombination K (walkElem K Q) (Model.single p a * (0 : Model K Q)) =
            Finsupp.linearCombination K (walkElem K Q) (Model.single p a) *
              Finsupp.linearCombination K (walkElem K Q) (0 : Model K Q)
          rw [Model.mul_zero', map_zero, mul_zero]
        | single_add q b y _ _ ihy =>
          change Finsupp.linearCombination K (walkElem K Q)
              (Model.single p a * (Model.single q b + y)) =
            Finsupp.linearCombination K (walkElem K Q) (Model.single p a) *
              Finsupp.linearCombination K (walkElem K Q) (Model.single q b + y)
          rw [Model.mul_add', map_add, map_add, mul_add, ihy]
          congr 1
          change Finsupp.linearCombination K (walkElem K Q)
              ((Model.single p a : Model K Q) * Model.single q b) =
            (Finsupp.linearCombination K (walkElem K Q) (Finsupp.single p a)) *
              (Finsupp.linearCombination K (walkElem K Q) (Finsupp.single q b))
          rw [Model.single_mul_single, Finsupp.linearCombination_single,
            Finsupp.linearCombination_single, smul_mul_smul_comm, walkElem_mul_walkElem]
          unfold Model.mulWalk
          split_ifs with h
          · exact Finsupp.linearCombination_single K (a * b) (p.comp q h)
          · simp
      induction x using Finsupp.induction with
      | zero =>
        change Finsupp.linearCombination K (walkElem K Q) ((0 : Model K Q) * y) =
          Finsupp.linearCombination K (walkElem K Q) (0 : Model K Q) *
            Finsupp.linearCombination K (walkElem K Q) y
        rw [Model.zero_mul', map_zero, zero_mul]
      | single_add p a x _ _ ihx =>
        change Finsupp.linearCombination K (walkElem K Q) ((Model.single p a + x) * y) =
          Finsupp.linearCombination K (walkElem K Q) (Model.single p a + x) *
            Finsupp.linearCombination K (walkElem K Q) y
        rw [Model.add_mul', map_add, map_add, add_mul, ihx]
        congr 1
        exact hsingle p a y)

@[simp] lemma fromModel_single (K : Type) [Field K] (Q : FinQuiver) (p : QWalk Q) (c : K) :
    fromModel K Q (Model.single p c) = c • walkElem K Q p := by
  simp [fromModel, Model.single]

/-- Canonical `K`-algebra equivalence between `PathAlgebra K Q` and the walk model `Model K Q`. -/
noncomputable def pathAlgEquiv (K : Type) [Field K] (Q : FinQuiver) :
    PathAlgebra K Q ≃ₐ[K] Model K Q :=
  AlgEquiv.ofAlgHom (toModel K Q) (fromModel K Q)
    (by
      apply AlgHom.ext; intro x
      induction x using Finsupp.induction with
      | zero => simp
      | single_add p c x _ _ ih =>
        change toModel K Q (fromModel K Q (Model.single p c + x)) = Model.single p c + x
        rw [map_add, map_add, fromModel_single, map_smul, toModel_walkElem]
        have hih : toModel K Q (fromModel K Q x) = x := ih
        rw [hih]
        change c • Finsupp.single p (1 : K) + x = Finsupp.single p c + x
        rw [Finsupp.smul_single, smul_eq_mul, mul_one])
    (by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext s
      cases s with
      | inl v =>
        change fromModel K Q (toModel K Q (vertexElem K Q v)) = vertexElem K Q v
        rw [toModel_vertexElem, fromModel_single, one_smul, walkElem_nil]
      | inr a =>
        change fromModel K Q (toModel K Q (arrowElem K Q a)) = arrowElem K Q a
        rw [toModel_arrowElem, fromModel_single, one_smul, walkElem_arrow])

/-- Coefficient of a walk `p` in `x : PathAlgebra K Q`. -/
noncomputable def coeff (K : Type) [Field K] (Q : FinQuiver) (p : QWalk Q)
    (x : PathAlgebra K Q) : K :=
  (pathAlgEquiv K Q x) p

lemma coeff_linear (K : Type) [Field K] (Q : FinQuiver) (p : QWalk Q) :
    ∃ f : PathAlgebra K Q →ₗ[K] K, ∀ x, f x = coeff K Q p x :=
  ⟨(Finsupp.lapply p).comp (pathAlgEquiv K Q).toLinearMap, fun _ => rfl⟩

@[simp] lemma coeff_zero (K : Type) [Field K] (Q : FinQuiver) (p : QWalk Q) :
    coeff K Q p 0 = 0 := by simp [coeff]

@[simp] lemma coeff_add (K : Type) [Field K] (Q : FinQuiver) (p : QWalk Q)
    (x y : PathAlgebra K Q) : coeff K Q p (x + y) = coeff K Q p x + coeff K Q p y := by
  simp [coeff]

@[simp] lemma coeff_sub (K : Type) [Field K] (Q : FinQuiver) (p : QWalk Q)
    (x y : PathAlgebra K Q) : coeff K Q p (x - y) = coeff K Q p x - coeff K Q p y := by
  simp [coeff]

@[simp] lemma coeff_neg (K : Type) [Field K] (Q : FinQuiver) (p : QWalk Q)
    (x : PathAlgebra K Q) : coeff K Q p (-x) = -coeff K Q p x := by
  simp [coeff]

@[simp] lemma coeff_smul (K : Type) [Field K] (Q : FinQuiver) (p : QWalk Q)
    (c : K) (x : PathAlgebra K Q) : coeff K Q p (c • x) = c * coeff K Q p x := by
  simp [coeff]

@[simp] lemma coeff_walkElem (K : Type) [Field K] (Q : FinQuiver) (p q : QWalk Q) :
    coeff K Q p (walkElem K Q q) = if q = p then 1 else 0 := by
  change (toModel K Q (walkElem K Q q)) p = _
  rw [toModel_walkElem]
  exact Model.apply_single_eq q p 1

lemma eq_iff_coeff_eq {K : Type} [Field K] {Q : FinQuiver} {x y : PathAlgebra K Q} :
    x = y ↔ ∀ p : QWalk Q, coeff K Q p x = coeff K Q p y := by
  constructor
  · rintro rfl _; rfl
  · intro h
    apply (pathAlgEquiv K Q).injective
    exact Finsupp.ext h

lemma eq_sum_coeff_walkElem {K : Type} [Field K] {Q : FinQuiver} (x : PathAlgebra K Q) :
    x = ∑ p ∈ (pathAlgEquiv K Q x).support, coeff K Q p x • walkElem K Q p := by
  have h1 : pathAlgEquiv K Q x =
      ∑ p ∈ (pathAlgEquiv K Q x).support, Model.single p (coeff K Q p x) := by
    exact (Finsupp.sum_single (pathAlgEquiv K Q x)).symm
  have h2 := congr_arg (pathAlgEquiv K Q).symm h1
  simp only [AlgEquiv.symm_apply_apply, map_sum] at h2
  refine h2.trans (Finset.sum_congr rfl fun p _ => ?_)
  exact fromModel_single K Q p (coeff K Q p x)

lemma coeff_mul_eq_zero_of_lt {K : Type} [Field K] {Q : FinQuiver} {m n : ℕ}
    {x y : PathAlgebra K Q}
    (hx : ∀ p : QWalk Q, p.w.length < m → coeff K Q p x = 0)
    (hy : ∀ q : QWalk Q, q.w.length < n → coeff K Q q y = 0) :
    ∀ r : QWalk Q, r.w.length < m + n → coeff K Q r (x * y) = 0 := by
  intro r hr
  rw [eq_sum_coeff_walkElem x, eq_sum_coeff_walkElem y, Finset.sum_mul]
  rw [show coeff K Q r _ = ∑ p ∈ (pathAlgEquiv K Q x).support,
    coeff K Q r ((coeff K Q p x • walkElem K Q p) *
      ∑ q ∈ (pathAlgEquiv K Q y).support, coeff K Q q y • walkElem K Q q) by
    obtain ⟨f, hf⟩ := coeff_linear K Q r
    simp_rw [← hf, map_sum]]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mul_sum]
  rw [show coeff K Q r _ = ∑ q ∈ (pathAlgEquiv K Q y).support,
    coeff K Q r ((coeff K Q p x • walkElem K Q p) * (coeff K Q q y • walkElem K Q q)) by
    obtain ⟨f, hf⟩ := coeff_linear K Q r
    simp_rw [← hf, map_sum]]
  apply Finset.sum_eq_zero
  intro q hq
  have hp_len : m ≤ p.w.length := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hp) (hx p (Nat.lt_of_not_ge hlt))
  have hq_len : n ≤ q.w.length := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hq) (hy q (Nat.lt_of_not_ge hlt))
  rw [smul_mul_smul_comm, coeff_smul, walkElem_mul_walkElem]
  split_ifs with hcomp
  · rw [coeff_walkElem]
    split_ifs with heq
    · subst heq
      change (p.w ++ q.w).length < m + n at hr
      rw [List.length_append] at hr
      omega
    · ring
  · rw [coeff_zero, mul_zero]

lemma twoSidedIdeal_sum_mem {R : Type*} [NonUnitalNonAssocRing R] {ι : Type*}
    (I : TwoSidedIdeal R) (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ I) :
    ∑ i ∈ s, f i ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact TwoSidedIdeal.add_mem _ (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma walkElem_mem_arrowIdealPow {K : Type} [Field K] {Q : FinQuiver} :
    ∀ (m : ℕ) (p : QWalk Q), m ≤ p.w.length → walkElem K Q p ∈ arrowIdealPow K Q m
  | 0, _, _ => trivial
  | m + 1, p, hp => by
    rcases p with ⟨u, v, w, hw⟩
    dsimp only at hp
    have hne : w ≠ [] := by intro h; simp [h] at hp
    have hsplit : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hw' : Q.IsWalk u v (w.dropLast ++ [w.getLast hne]) := hsplit ▸ hw
    obtain ⟨z, hz₁, hz₂⟩ := isWalk_append_iff.mp hw'
    let p₁ : QWalk Q := ⟨u, z, w.dropLast, hz₁⟩
    let a : Q.A := w.getLast hne
    have ha_src : Q.src a = z := hz₂.1
    have ha_tgt : Q.tgt a = v := by
      have := hz₂.2; simp only [FinQuiver.IsWalk] at this; exact this
    have hp₁_len : m ≤ p₁.w.length := by
      change m ≤ w.dropLast.length
      rw [List.length_dropLast]; omega
    have hmul : walkElem K Q ⟨u, v, w, hw⟩ = walkElem K Q p₁ * arrowElem K Q a := by
      have hm := walkElem_mul_walkElem K Q p₁ (QWalk.arrow a)
      rw [walkElem_arrow] at hm
      have hsrc : p₁.v = (QWalk.arrow a).u := ha_src.symm
      rw [dif_pos hsrc] at hm
      rw [hm]
      congr 1
      exact QWalk.ext rfl ha_tgt.symm hsplit
    rw [hmul]
    refine TwoSidedIdeal.subset_span ⟨walkElem K Q p₁,
      walkElem_mem_arrowIdealPow m p₁ hp₁_len, arrowElem K Q a,
      TwoSidedIdeal.subset_span ⟨a, rfl⟩, rfl⟩

lemma mem_arrowIdeal_iff {K : Type} [Field K] {Q : FinQuiver} {x : PathAlgebra K Q} :
    x ∈ arrowIdeal K Q ↔ ∀ v : Q.V, coeff K Q (QWalk.nil v) x = 0 := by
  constructor
  · intro hx
    let J : TwoSidedIdeal (PathAlgebra K Q) := TwoSidedIdeal.mk'
      { y | ∀ v : Q.V, coeff K Q (QWalk.nil v) y = 0 }
      (by intro v; exact coeff_zero K Q _)
      (by intro a b ha hb v; rw [coeff_add, ha v, hb v, add_zero])
      (by intro a ha v; rw [coeff_neg, ha v, neg_zero])
      (by
        intro a b hb v
        exact coeff_mul_eq_zero_of_lt (m := 0) (n := 1) (x := a) (y := b)
          (fun _ h => by omega)
          (fun q hq => by
            rcases q with ⟨u, w, l, hl⟩
            dsimp only at hq
            have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; simp only [FinQuiver.IsWalk] at hl; subst hl
            exact hb u)
          (QWalk.nil v) (by simp [QWalk.nil]))
      (by
        intro a b ha v
        exact coeff_mul_eq_zero_of_lt (m := 1) (n := 0) (x := a) (y := b)
          (fun q hq => by
            rcases q with ⟨u, w, l, hl⟩
            dsimp only at hq
            have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; simp only [FinQuiver.IsWalk] at hl; subst hl
            exact ha u)
          (fun _ h => by omega)
          (QWalk.nil v) (by simp [QWalk.nil]))
    have hle : arrowIdeal K Q ≤ J := by
      rw [arrowIdeal, TwoSidedIdeal.span_le]
      rintro _ ⟨a, rfl⟩
      change arrowElem K Q a ∈ J
      rw [TwoSidedIdeal.mem_mk']
      intro v
      rw [← walkElem_arrow, coeff_walkElem]
      have hne : QWalk.arrow a ≠ QWalk.nil v := by
        intro h; have := congr_arg QWalk.w h; simp [QWalk.arrow, QWalk.nil] at this
      simp [hne]
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mp (hle hx)
  · intro hx
    rw [eq_sum_coeff_walkElem x]
    apply twoSidedIdeal_sum_mem
    intro p hp
    have hlen : 1 ≤ p.w.length := by
      by_contra hlt
      rcases p with ⟨u, v, w, hw⟩
      dsimp only at hlt
      have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp only [FinQuiver.IsWalk] at hw; subst hw
      exact (Finsupp.mem_support_iff.mp hp) (hx u)
    have hmem : walkElem K Q p ∈ arrowIdealPow K Q 1 := walkElem_mem_arrowIdealPow 1 p hlen
    have h1 : arrowIdealPow K Q 1 ≤ arrowIdeal K Q := by
      rw [arrowIdealPow, TwoSidedIdeal.span_le]
      rintro _ ⟨a, _, b, hb, rfl⟩
      exact TwoSidedIdeal.mul_mem_left _ _ _ hb
    have hsm : coeff K Q p x • walkElem K Q p =
        algebraMap K (PathAlgebra K Q) (coeff K Q p x) * walkElem K Q p :=
      Algebra.smul_def _ _
    rw [hsm]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (h1 hmem)

lemma mem_arrowIdealPow_iff {K : Type} [Field K] {Q : FinQuiver} {m : ℕ} {x : PathAlgebra K Q} :
    x ∈ arrowIdealPow K Q m ↔ ∀ p : QWalk Q, p.w.length < m → coeff K Q p x = 0 := by
  constructor
  · intro hx
    induction m generalizing x with
    | zero => intro p hp; omega
    | succ m ih =>
      let J : TwoSidedIdeal (PathAlgebra K Q) := TwoSidedIdeal.mk'
        { y | ∀ p : QWalk Q, p.w.length < m + 1 → coeff K Q p y = 0 }
        (by intro p _; exact coeff_zero K Q _)
        (by intro a b ha hb p hp; rw [coeff_add, ha p hp, hb p hp, add_zero])
        (by intro a ha p hp; rw [coeff_neg, ha p hp, neg_zero])
        (by
          intro a b hb p hp
          exact coeff_mul_eq_zero_of_lt (m := 0) (n := m + 1)
            (fun _ h => by omega) hb p (by omega))
        (by
          intro a b ha p hp
          exact coeff_mul_eq_zero_of_lt (m := m + 1) (n := 0)
            ha (fun _ h => by omega) p (by omega))
      have hle : arrowIdealPow K Q (m + 1) ≤ J := by
        rw [arrowIdealPow, TwoSidedIdeal.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change a * b ∈ J
        rw [TwoSidedIdeal.mem_mk']
        exact coeff_mul_eq_zero_of_lt (m := m) (n := 1) (ih ha)
          (fun q hq => by
            rcases q with ⟨u, v, w, hw⟩
            dsimp only at hq
            have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; simp only [FinQuiver.IsWalk] at hw; subst hw
            exact mem_arrowIdeal_iff.mp hb u)
      exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mp (hle hx)
  · intro hx
    rw [eq_sum_coeff_walkElem x]
    apply twoSidedIdeal_sum_mem
    intro p hp
    have hlen : m ≤ p.w.length := by
      by_contra hlt
      exact (Finsupp.mem_support_iff.mp hp) (hx p (Nat.lt_of_not_ge hlt))
    have hsm : coeff K Q p x • walkElem K Q p =
        algebraMap K (PathAlgebra K Q) (coeff K Q p x) * walkElem K Q p :=
      Algebra.smul_def _ _
    rw [hsm]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (walkElem_mem_arrowIdealPow m p hlen)

lemma arrowIdealPow_one (K : Type) [Field K] (Q : FinQuiver) :
    arrowIdealPow K Q 1 = arrowIdeal K Q := by
  ext x
  rw [mem_arrowIdealPow_iff, mem_arrowIdeal_iff]
  constructor
  · intro h v; exact h (QWalk.nil v) (by simp [QWalk.nil])
  · intro h p hp
    rcases p with ⟨u, v, w, hw⟩
    dsimp only at hp
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp only [FinQuiver.IsWalk] at hw; subst hw
    exact h u

lemma arrowIdealPow_antitone (K : Type) [Field K] (Q : FinQuiver) {m n : ℕ} (h : m ≤ n) :
    arrowIdealPow K Q n ≤ arrowIdealPow K Q m := by
  intro x hx
  rw [mem_arrowIdealPow_iff] at hx ⊢
  intro p hp
  exact hx p (lt_of_lt_of_le hp h)

lemma mul_mem_arrowIdealPow {K : Type} [Field K] {Q : FinQuiver} {m n : ℕ}
    {x y : PathAlgebra K Q} (hx : x ∈ arrowIdealPow K Q m) (hy : y ∈ arrowIdealPow K Q n) :
    x * y ∈ arrowIdealPow K Q (m + n) := by
  rw [mem_arrowIdealPow_iff] at hx hy ⊢
  exact coeff_mul_eq_zero_of_lt hx hy

lemma pow_mem_arrowIdealPow {K : Type} [Field K] {Q : FinQuiver} {m : ℕ}
    {x : PathAlgebra K Q} (hx : x ∈ arrowIdeal K Q) :
    x ^ m ∈ arrowIdealPow K Q m := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [pow_succ]
    exact mul_mem_arrowIdealPow ih (arrowIdealPow_one K Q ▸ hx)

lemma coeff_vertex_mul_mul_vertex {K : Type} [Field K] {Q : FinQuiver}
    (u v : Q.V) (p : QWalk Q) (x : PathAlgebra K Q) :
    coeff K Q p (vertexElem K Q u * x * vertexElem K Q v) =
      if p.u = u ∧ p.v = v then coeff K Q p x else 0 := by
  have hwalk : ∀ q : QWalk Q,
      vertexElem K Q u * walkElem K Q q * vertexElem K Q v =
        if q.u = u ∧ q.v = v then walkElem K Q q else 0 := by
    intro q
    rw [← walkElem_nil K Q u, ← walkElem_nil K Q v, walkElem_mul_walkElem]
    by_cases h1 : (QWalk.nil u).v = q.u
    · rw [dif_pos h1, walkElem_mul_walkElem]
      by_cases h2 : ((QWalk.nil u).comp q h1).v = (QWalk.nil v).u
      · rw [dif_pos h2]
        have hqeq : ((QWalk.nil u).comp q h1).comp (QWalk.nil v) h2 = q :=
          QWalk.ext (h1 : u = q.u) (h2 : q.v = v).symm (by simp [QWalk.nil])
        rw [hqeq, if_pos ⟨h1.symm, h2⟩]
      · rw [dif_neg h2]
        have hne : ¬ (q.u = u ∧ q.v = v) := fun h => h2 h.2
        rw [if_neg hne]
    · rw [dif_neg h1]
      have hne : ¬ (q.u = u ∧ q.v = v) := fun h => h1 h.1.symm
      rw [zero_mul, if_neg hne]
  conv_lhs => rw [eq_sum_coeff_walkElem x]
  rw [Finset.mul_sum, Finset.sum_mul]
  obtain ⟨f, hf⟩ := coeff_linear K Q p
  simp_rw [← hf, map_sum, hf, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, coeff_smul, hwalk]
  have hterm : ∀ q : QWalk Q,
      coeff K Q q x * coeff K Q p (if q.u = u ∧ q.v = v then walkElem K Q q else 0) =
        if q = p ∧ p.u = u ∧ p.v = v then coeff K Q q x else 0 := by
    intro q
    by_cases h1 : q.u = u ∧ q.v = v
    · rw [if_pos h1, coeff_walkElem]
      by_cases hqp : q = p
      · subst hqp; simp [h1]
      · simp [hqp]
    · rw [if_neg h1, coeff_zero, mul_zero]
      have h2 : ¬ (q = p ∧ p.u = u ∧ p.v = v) := fun h =>
        h1 ⟨h.1.symm ▸ h.2.1, h.1.symm ▸ h.2.2⟩
      rw [if_neg h2]
  simp_rw [hterm]
  split_ifs with huv
  · by_cases hmem : p ∈ (pathAlgEquiv K Q x).support
    · rw [Finset.sum_eq_single p]
      · simp [huv]
      · intro q _ hne; simp [hne]
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hmem).symm
      · intro q hq; have hne : q ≠ p := fun h => hmem (h ▸ hq); simp [hne]
  · apply Finset.sum_eq_zero; intro q _; simp [huv]

lemma corner_sum {K : Type} [Field K] {Q : FinQuiver} (x : PathAlgebra K Q) :
    ∑ u : Q.V, ∑ v : Q.V, vertexElem K Q u * x * vertexElem K Q v = x := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, vertexElem_sum, one_mul, mul_one]

/-- Quotient map `KQ →ₐ[K] BoundQuiverAlg K Q I`. -/
def mkBound (K : Type) [Field K] (Q : FinQuiver) (I : TwoSidedIdeal (PathAlgebra K Q)) :
    PathAlgebra K Q →ₐ[K] BoundQuiverAlg K Q I :=
  RingQuot.mkAlgHom K (fun x y : PathAlgebra K Q => x - y ∈ I)

lemma mkBound_surjective (K : Type) [Field K] (Q : FinQuiver)
    (I : TwoSidedIdeal (PathAlgebra K Q)) : Function.Surjective (mkBound K Q I) :=
  RingQuot.mkAlgHom_surjective K _

lemma mkBound_eq_iff {K : Type} [Field K] {Q : FinQuiver}
    {I : TwoSidedIdeal (PathAlgebra K Q)} {x y : PathAlgebra K Q} :
    mkBound K Q I x = mkBound K Q I y ↔ x - y ∈ I := by
  constructor
  · intro h
    let f : BoundQuiverAlg K Q I →+* I.ringCon.Quotient :=
      RingQuot.lift ⟨I.ringCon.mk', fun a b hab =>
        Quotient.sound (show I.ringCon a b from (I.rel_iff a b).mpr hab)⟩
    have hf : ∀ z, f (mkBound K Q I z) = I.ringCon.mk' z := fun z => by
      have hmk : mkBound K Q I z =
          RingQuot.mkRingHom (fun x y : PathAlgebra K Q => x - y ∈ I) z := by
        simp [mkBound, RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def]
      rw [hmk]
      exact RingQuot.lift_mkRingHom_apply I.ringCon.mk' _ z
    have hq : I.ringCon.mk' x = I.ringCon.mk' y := by
      rw [← hf x, ← hf y, h]
    exact (I.rel_iff x y).mp (Quotient.exact hq)
  · intro h
    exact RingQuot.mkAlgHom_rel K h

lemma mkBound_eq_zero_iff {K : Type} [Field K] {Q : FinQuiver}
    {I : TwoSidedIdeal (PathAlgebra K Q)} {x : PathAlgebra K Q} :
    mkBound K Q I x = 0 ↔ x ∈ I := by
  rw [← map_zero (mkBound K Q I), mkBound_eq_iff, sub_zero]

/-- Lift a `K`-algebra hom `f : KQ →ₐ[K] B` killing `I` to `BoundQuiverAlg K Q I →ₐ[K] B`. -/
def liftBound {K : Type} [Field K] {Q : FinQuiver} {B : Type*} [Semiring B] [Algebra K B]
    (I : TwoSidedIdeal (PathAlgebra K Q)) (f : PathAlgebra K Q →ₐ[K] B)
    (hf : ∀ x ∈ I, f x = 0) : BoundQuiverAlg K Q I →ₐ[K] B :=
  RingQuot.liftAlgHom K ⟨f, fun x y hxy => by
    have h1 : f x = f ((x - y) + y) := by rw [sub_add_cancel]
    rw [map_add, hf (x - y) hxy, zero_add] at h1
    exact h1⟩

@[simp] lemma liftBound_mkBound {K : Type} [Field K] {Q : FinQuiver} {B : Type*}
    [Semiring B] [Algebra K B] (I : TwoSidedIdeal (PathAlgebra K Q))
    (f : PathAlgebra K Q →ₐ[K] B) (hf : ∀ x ∈ I, f x = 0) (x : PathAlgebra K Q) :
    liftBound I f hf (mkBound K Q I x) = f x :=
  RingQuot.liftAlgHom_mkAlgHom_apply K f _ x

lemma mkBound_sub {K : Type} [Field K] {Q : FinQuiver}
    {I : TwoSidedIdeal (PathAlgebra K Q)} (x y : PathAlgebra K Q) :
    mkBound K Q I (x - y) = mkBound K Q I x - mkBound K Q I y := by
  simp [mkBound, RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def, RingQuot.sub_quot]

lemma bound_sub_add_cancel {K : Type} [Field K] {Q : FinQuiver}
    {I : TwoSidedIdeal (PathAlgebra K Q)} (a b : BoundQuiverAlg K Q I) :
    a - b + b = a := by
  obtain ⟨x, rfl⟩ := mkBound_surjective K Q I a
  obtain ⟨y, rfl⟩ := mkBound_surjective K Q I b
  rw [← mkBound_sub, ← map_add, sub_add_cancel]

lemma bound_eq_sub_of_add_eq {K : Type} [Field K] {Q : FinQuiver}
    {I : TwoSidedIdeal (PathAlgebra K Q)} {a b c : BoundQuiverAlg K Q I} (h : a + b = c) :
    a = c - b := by
  obtain ⟨x, rfl⟩ := mkBound_surjective K Q I a
  obtain ⟨y, rfl⟩ := mkBound_surjective K Q I b
  obtain ⟨z, rfl⟩ := mkBound_surjective K Q I c
  rw [← map_add, mkBound_eq_iff] at h
  rw [← mkBound_sub, mkBound_eq_iff]
  have heq : x - (z - y) = x + y - z := by abel
  rw [heq]; exact h

lemma bound_mul_sub {K : Type} [Field K] {Q : FinQuiver}
    {I : TwoSidedIdeal (PathAlgebra K Q)} (a b c : BoundQuiverAlg K Q I) :
    a * (b - c) = a * b - a * c := by
  obtain ⟨x, rfl⟩ := mkBound_surjective K Q I a
  obtain ⟨y, rfl⟩ := mkBound_surjective K Q I b
  obtain ⟨z, rfl⟩ := mkBound_surjective K Q I c
  rw [← mkBound_sub, ← map_mul, ← map_mul, ← map_mul, ← mkBound_sub, mul_sub]

lemma bound_sub_mul {K : Type} [Field K] {Q : FinQuiver}
    {I : TwoSidedIdeal (PathAlgebra K Q)} (a b c : BoundQuiverAlg K Q I) :
    (a - b) * c = a * c - b * c := by
  obtain ⟨x, rfl⟩ := mkBound_surjective K Q I a
  obtain ⟨y, rfl⟩ := mkBound_surjective K Q I b
  obtain ⟨z, rfl⟩ := mkBound_surjective K Q I c
  rw [← mkBound_sub, ← map_mul, ← map_mul, ← map_mul, ← mkBound_sub, sub_mul]

lemma boundAlgHom_map_sub {K : Type} [Field K] {Q : FinQuiver}
    {I : TwoSidedIdeal (PathAlgebra K Q)} {B : Type*} [Ring B] [Algebra K B]
    (f : BoundQuiverAlg K Q I →ₐ[K] B) (a b : BoundQuiverAlg K Q I) :
    f (a - b) = f a - f b := by
  apply eq_sub_of_add_eq
  rw [← map_add, bound_sub_add_cancel]

lemma boundAlgHom_bound_map_sub {K : Type} [Field K] {Q : FinQuiver}
    {I J : TwoSidedIdeal (PathAlgebra K Q)}
    (f : BoundQuiverAlg K Q I →ₐ[K] BoundQuiverAlg K Q J) (a b : BoundQuiverAlg K Q I) :
    f (a - b) = f a - f b := by
  apply bound_eq_sub_of_add_eq
  rw [← map_add, bound_sub_add_cancel]

lemma boundAlgEquiv_map_sub {K : Type} [Field K] {Q : FinQuiver}
    {I J : TwoSidedIdeal (PathAlgebra K Q)}
    (e : BoundQuiverAlg K Q I ≃ₐ[K] BoundQuiverAlg K Q J) (a b : BoundQuiverAlg K Q I) :
    e (a - b) = e a - e b :=
  boundAlgHom_bound_map_sub e.toAlgHom a b

/-- Finite-dimensionality of `KQ / R_Q^m` (walks of length `< m` form a finite spanning set). -/
lemma finiteDimensional_boundQuiverAlg_arrowIdealPow (K : Type) [Field K] (Q : FinQuiver)
    (m : ℕ) : FiniteDimensional K (BoundQuiverAlg K Q (arrowIdealPow K Q m)) := by
  classical
  let S : Set (BoundQuiverAlg K Q (arrowIdealPow K Q m)) :=
    Set.range (fun (t : Q.V × Q.V × Σ k : Fin m, Fin k.1 → Q.A) =>
      if h : Q.IsWalk t.1 t.2.1 (List.ofFn t.2.2.2) then
        mkBound K Q (arrowIdealPow K Q m) (walkElem K Q ⟨t.1, t.2.1, List.ofFn t.2.2.2, h⟩)
      else 0)
  have hfin : S.Finite := Set.finite_range _
  have hspan : Submodule.span K S = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := mkBound_surjective K Q (arrowIdealPow K Q m) y
    rw [eq_sum_coeff_walkElem x, map_sum]
    apply Submodule.sum_mem
    intro p _
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases hlt : p.w.length < m
    · apply Submodule.subset_span
      refine ⟨⟨p.u, p.v, ⟨p.w.length, hlt⟩, fun i => p.w.get i⟩, ?_⟩
      have hl : List.ofFn (fun i : Fin p.w.length => p.w.get i) = p.w := List.ofFn_get p.w
      have hw : Q.IsWalk p.u p.v (List.ofFn (fun i : Fin p.w.length => p.w.get i)) :=
        hl.symm ▸ p.hw
      dsimp only
      rw [dif_pos hw]
      congr 2
      exact QWalk.ext rfl rfl hl
    · have hm : mkBound K Q (arrowIdealPow K Q m) (walkElem K Q p) = 0 :=
        mkBound_eq_zero_iff.mpr (walkElem_mem_arrowIdealPow m p (Nat.le_of_not_lt hlt))
      rw [hm]
      exact Submodule.zero_mem _
  exact Module.finite_def.mpr (hspan ▸ Submodule.fg_span hfin)

/-! ## Section 2: Question 1 — Explicit Orbit Machinery -/

/-- Projection `KQ →ₐ[K] (Q.V → K)` onto the degree-0 vertex coordinates. -/
noncomputable def degZeroProj (K : Type) [Field K] (Q : FinQuiver) :
    PathAlgebra K Q →ₐ[K] (Q.V → K) :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (Sum.elim
    (fun v => Pi.single v (1 : K))
    (fun _ => 0)), by
    intro x y hrel
    cases hrel with
    | sum_idem =>
      simp only [map_sum, FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_one]
      ext w
      simp [Finset.sum_apply, Pi.single_apply]
    | idem_mul_self v =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
      ext w; simp [Pi.single_apply]
    | idem_mul_ne u v hne =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_zero]
      ext w; simp only [Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hne
      · simp
      · simp
      · simp
    | src_mul_arrow a => simp
    | arrow_mul_tgt a => simp⟩

lemma degZeroProj_apply (K : Type) [Field K] (Q : FinQuiver) (x : PathAlgebra K Q) (v : Q.V) :
    degZeroProj K Q x v = coeff K Q (QWalk.nil v) x := by
  conv_lhs => rw [eq_sum_coeff_walkElem x]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hwe : ∀ p : QWalk Q,
      degZeroProj K Q (walkElem K Q p) v = if p = QWalk.nil v then 1 else 0 := by
    intro p
    rcases p with ⟨u, w, l, hl⟩
    cases l with
    | nil =>
      simp only [FinQuiver.IsWalk] at hl; subst hl
      have h1 : degZeroProj K Q (vertexElem K Q u) v = if u = v then 1 else 0 := by
        simp [degZeroProj, vertexElem, Pi.single_apply, eq_comm]
      change degZeroProj K Q (walkElem K Q (QWalk.nil u)) v =
        if QWalk.nil u = QWalk.nil v then 1 else 0
      rw [walkElem_nil, h1]
      by_cases h : u = v
      · subst h; simp [QWalk.nil]
      · have hne : QWalk.nil u ≠ QWalk.nil v := fun heq => h (congr_arg QWalk.u heq)
        simp [h, hne]
    | cons a as =>
      have ha : degZeroProj K Q (arrowElem K Q a) = 0 := by simp [degZeroProj, arrowElem]
      have h0 : degZeroProj K Q (walkElem K Q ⟨u, w, a :: as, hl⟩) v = 0 := by
        simp only [walkElem, List.map_cons, List.prod_cons, map_mul, ha, zero_mul, mul_zero,
          Pi.zero_apply]
      rw [h0]
      have hne : (⟨u, w, a :: as, hl⟩ : QWalk Q) ≠ QWalk.nil v := by
        intro h; have := congr_arg QWalk.w h; simp [QWalk.nil] at this
      simp [hne]
  simp_rw [hwe]
  by_cases hmem : QWalk.nil v ∈ (pathAlgEquiv K Q x).support
  · rw [Finset.sum_eq_single (QWalk.nil v)]
    · simp
    · intro q _ hne; simp [hne]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · intro q hq; have hne : q ≠ QWalk.nil v := fun h => hmem (h ▸ hq); simp [hne]

lemma degZeroProj_eq_zero_iff {K : Type} [Field K] {Q : FinQuiver} {x : PathAlgebra K Q} :
    degZeroProj K Q x = 0 ↔ x ∈ arrowIdeal K Q := by
  rw [funext_iff, mem_arrowIdeal_iff]
  simp [degZeroProj_apply]

/-- Every `K`-algebra automorphism of `Q.V → K` is induced by a permutation of `Q.V`. -/
lemma algEquiv_pi_field_perm {K : Type} [Field K] {V : Type} [Fintype V] [DecidableEq V]
    (e : (V → K) ≃ₐ[K] (V → K)) :
    ∃ σ : Equiv.Perm V, ∀ v : V, e (Pi.single v (1 : K)) = Pi.single (σ v) (1 : K) := by
  -- For each v, e (Pi.single v 1) is a nonzero idempotent, hence takes values in {0, 1}.
  have hidem : ∀ (f : V → K), f * f = f → ∀ w, f w = 0 ∨ f w = 1 := by
    intro f hf w
    have hw : f w * f w = f w := congr_fun hf w
    have : f w * (f w - 1) = 0 := by linear_combination hw
    rcases mul_eq_zero.mp this with h0 | h1
    · left; exact h0
    · right; exact sub_eq_zero.mp h1
  -- Show for every v there is a unique w with e (Pi.single v 1) w = 1
  have hsingle : ∀ (e' : (V → K) ≃ₐ[K] (V → K)) (v : V),
      ∃ w : V, e' (Pi.single v (1 : K)) = Pi.single w (1 : K) := by
    intro e' v
    let f := e' (Pi.single v (1 : K))
    have hf_idem : f * f = f := by
      dsimp [f]; rw [← map_mul]; congr 1; ext x; simp only [Pi.mul_apply, Pi.single_apply]
      split_ifs <;> simp
    have hf_ne : f ≠ 0 := by
      intro h0
      have := e'.injective (h0.trans (map_zero e').symm)
      have h1 : (Pi.single v (1 : K) : V → K) v = 0 := congr_fun this v
      simp at h1
    obtain ⟨w, hw_ne⟩ : ∃ w, f w ≠ 0 := by
      by_contra hall; push Not at hall; exact hf_ne (funext hall)
    have hw1 : f w = 1 := (hidem f hf_idem w).resolve_left hw_ne
    refine ⟨w, funext fun z => ?_⟩
    by_cases hzw : z = w
    · subst hzw; rw [Pi.single_eq_same]; exact hw1
    · simp only [Pi.single_apply, hzw, ↓reduceIte]
      by_contra hfz
      have hfz1 : f z = 1 := (hidem f hf_idem z).resolve_left hfz
      let g₁ := e'.symm (Pi.single w (1 : K))
      let g₂ := e'.symm (Pi.single z (1 : K))
      have hg1_mul : g₁ * Pi.single v 1 = g₁ := by
        apply e'.injective; simp only [map_mul, AlgEquiv.apply_symm_apply, g₁]
        ext x; simp only [Pi.mul_apply, Pi.single_apply]
        split_ifs with hxw
        · subst hxw; simp [f, hw1]
        · simp
      have hg2_mul : g₂ * Pi.single v 1 = g₂ := by
        apply e'.injective; simp only [map_mul, AlgEquiv.apply_symm_apply, g₂]
        ext x; simp only [Pi.mul_apply, Pi.single_apply]
        split_ifs with hxz
        · subst hxz; simp [f, hfz1]
        · simp
      have hg12 : g₁ * g₂ = 0 := by
        apply e'.injective; simp only [map_mul, AlgEquiv.apply_symm_apply, map_zero, g₁, g₂]
        ext x; simp only [Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
        split_ifs with h1 h2
        · exact absurd (h2.symm.trans h1) hzw
        · simp
        · simp
        · simp
      have hg1_ne : g₁ v ≠ 0 := by
        intro hv0
        have : g₁ = 0 := funext fun x => by
          have := congr_fun hg1_mul x
          simp only [Pi.mul_apply, Pi.single_apply] at this
          split_ifs at this with hxv
          · subst hxv; exact hv0
          · exact this.symm.trans (mul_zero _)
        have := e'.symm.injective (this.trans (map_zero e'.symm).symm)
        have h1 := congr_fun this w; simp at h1
      have hg2_ne : g₂ v ≠ 0 := by
        intro hv0
        have : g₂ = 0 := funext fun x => by
          have := congr_fun hg2_mul x
          simp only [Pi.mul_apply, Pi.single_apply] at this
          split_ifs at this with hxv
          · subst hxv; exact hv0
          · exact this.symm.trans (mul_zero _)
        have := e'.symm.injective (this.trans (map_zero e'.symm).symm)
        have h1 := congr_fun this z; simp at h1
      exact mul_ne_zero hg1_ne hg2_ne (congr_fun hg12 v)
  choose σ hσ using hsingle e
  choose τ hτ using hsingle e.symm
  have hστ : ∀ v, σ (τ v) = v := by
    intro v
    have h1 : (Pi.single (σ (τ v)) (1 : K) : V → K) = Pi.single v 1 := by
      rw [← hσ (τ v), ← hτ v, AlgEquiv.apply_symm_apply]
    by_contra hne
    have := congr_fun h1 v
    simp [Ne.symm hne] at this
  have hτσ : ∀ v, τ (σ v) = v := by
    intro v
    have h1 : (Pi.single (τ (σ v)) (1 : K) : V → K) = Pi.single v 1 := by
      rw [← hτ (σ v), ← hσ v, AlgEquiv.symm_apply_apply]
    by_contra hne
    have := congr_fun h1 v
    simp [Ne.symm hne] at this
  exact ⟨⟨σ, τ, hτσ, hστ⟩, hσ⟩

/-- Any `K`-algebra isomorphism `ψ : KQ/I ≃ₐ[K] KQ/J` between admissible bound quiver algebras
preserves the image of `R_Q^k` for every `k`. -/
lemma admIso_maps_arrowIdealPow {K : Type} [Field K] {Q : FinQuiver} {I J : Adm K Q}
    (ψ : BoundQuiverAlg K Q I.1 ≃ₐ[K] BoundQuiverAlg K Q J.1) :
    ∀ (k : ℕ) (x : PathAlgebra K Q), x ∈ arrowIdealPow K Q k →
      ∃ y ∈ arrowIdealPow K Q k, ψ (mkBound K Q I.1 x) = mkBound K Q J.1 y := by
  -- First prove k = 1 via degZeroProj
  have hk1 : ∀ x ∈ arrowIdeal K Q,
      ∃ y ∈ arrowIdeal K Q, ψ (mkBound K Q I.1 x) = mkBound K Q J.1 y := by
    intro x hx
    obtain ⟨m, _, hm⟩ := I.2.2
    obtain ⟨y, hy⟩ := mkBound_surjective K Q J.1 (ψ (mkBound K Q I.1 x))
    refine ⟨y, ?_, hy.symm⟩
    have hxm : mkBound K Q I.1 (x ^ m) = 0 :=
      mkBound_eq_zero_iff.mpr (hm (pow_mem_arrowIdealPow hx))
    have hym : mkBound K Q J.1 (y ^ m) = 0 := by
      rw [map_pow, hy, ← map_pow, ← map_pow, hxm, map_zero]
    have hyJ : y ^ m ∈ J.1 := mkBound_eq_zero_iff.mp hym
    have hyR : y ^ m ∈ arrowIdeal K Q :=
      arrowIdealPow_one K Q ▸ arrowIdealPow_antitone K Q (by omega : 1 ≤ 2) (J.2.1 hyJ)
    rw [← degZeroProj_eq_zero_iff] at hyR ⊢
    ext v
    have hv : (degZeroProj K Q y v) ^ m = 0 := by
      have := congr_fun hyR v
      simpa only [map_pow, Pi.pow_apply, Pi.zero_apply] using this
    exact eq_zero_of_pow_eq_zero hv
  intro k
  induction k with
  | zero =>
    intro x _
    obtain ⟨y, hy⟩ := mkBound_surjective K Q J.1 (ψ (mkBound K Q I.1 x))
    exact ⟨y, trivial, hy.symm⟩
  | succ k ih =>
    intro x hx
    let S : TwoSidedIdeal (PathAlgebra K Q) := TwoSidedIdeal.mk'
      { z | ∃ y ∈ arrowIdealPow K Q (k + 1), ψ (mkBound K Q I.1 z) = mkBound K Q J.1 y }
      ⟨0, TwoSidedIdeal.zero_mem _, by simp⟩
      (by
        rintro a b ⟨ya, hya, ha⟩ ⟨yb, hyb, hb⟩
        exact ⟨ya + yb, TwoSidedIdeal.add_mem _ hya hyb, by rw [map_add, map_add, ha, hb, map_add]⟩)
      (by
        rintro a ⟨ya, hya, ha⟩
        exact ⟨-ya, TwoSidedIdeal.neg_mem _ hya, by rw [map_neg, map_neg, ha, map_neg]⟩)
      (by
        rintro a b ⟨yb, hyb, hb⟩
        obtain ⟨ya, hya⟩ := mkBound_surjective K Q J.1 (ψ (mkBound K Q I.1 a))
        exact ⟨ya * yb, TwoSidedIdeal.mul_mem_left _ _ _ hyb, by
          rw [map_mul, map_mul, ← hya, hb, map_mul]⟩)
      (by
        rintro a b ⟨ya, hya, ha⟩
        obtain ⟨yb, hyb⟩ := mkBound_surjective K Q J.1 (ψ (mkBound K Q I.1 b))
        exact ⟨ya * yb, TwoSidedIdeal.mul_mem_right _ _ _ hya, by
          rw [map_mul, map_mul, ha, ← hyb, map_mul]⟩)
    have hle : arrowIdealPow K Q (k + 1) ≤ S := by
      rw [arrowIdealPow, TwoSidedIdeal.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change a * b ∈ S
      rw [TwoSidedIdeal.mem_mk']
      obtain ⟨ya, hya, hpa⟩ := ih a ha
      obtain ⟨yb, hyb, hpb⟩ := hk1 b hb
      exact ⟨ya * yb, TwoSidedIdeal.subset_span ⟨ya, hya, yb, hyb, rfl⟩, by
        rw [map_mul, map_mul, hpa, hpb, map_mul]⟩
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mp (hle hx)

/-- Forward direction of Question 1: `AdmIso K Q I J` yields a standard quiver endomorphism `Φ`
with `comap Φ J = I`. -/
lemma exists_stdEndo_of_admIso {K : Type} [Field K] {Q : FinQuiver} {I J : Adm K Q}
    (hiso : AdmIso K Q I J) :
    ∃ Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q,
      IsStdQuiverEndo K Q Φ ∧ TwoSidedIdeal.comap Φ J.1 = I.1 := by
  obtain ⟨ψ⟩ := hiso
  -- Step 1: Induced automorphism on Q.V → K gives σ : Equiv.Perm Q.V
  let πI : BoundQuiverAlg K Q I.1 →ₐ[K] (Q.V → K) :=
    liftBound I.1 (degZeroProj K Q) fun x hx =>
      degZeroProj_eq_zero_iff.mpr
        (arrowIdealPow_one K Q ▸ arrowIdealPow_antitone K Q (by omega : 1 ≤ 2) (I.2.1 hx))
  let πJ : BoundQuiverAlg K Q J.1 →ₐ[K] (Q.V → K) :=
    liftBound J.1 (degZeroProj K Q) fun x hx =>
      degZeroProj_eq_zero_iff.mpr
        (arrowIdealPow_one K Q ▸ arrowIdealPow_antitone K Q (by omega : 1 ≤ 2) (J.2.1 hx))
  let secI : (Q.V → K) →ₐ[K] BoundQuiverAlg K Q I.1 :=
    { toFun := fun f => ∑ v : Q.V, f v • mkBound K Q I.1 (vertexElem K Q v)
      map_one' := by
        simp only [Pi.one_apply, one_smul, ← map_sum, vertexElem_sum, map_one]
      map_mul' := fun f g => by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← map_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single u]
        · rw [vertexElem_mul_self]; rfl
        · intro v _ hne; rw [vertexElem_mul_ne K Q (Ne.symm hne), map_zero, smul_zero]
        · intro h; exact absurd (Finset.mem_univ u) h
      map_zero' := by simp
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one, ← Finset.smul_sum, ← map_sum, vertexElem_sum, map_one] }
  let secJ : (Q.V → K) →ₐ[K] BoundQuiverAlg K Q J.1 :=
    { toFun := fun f => ∑ v : Q.V, f v • mkBound K Q J.1 (vertexElem K Q v)
      map_one' := by
        simp only [Pi.one_apply, one_smul, ← map_sum, vertexElem_sum, map_one]
      map_mul' := fun f g => by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← map_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single u]
        · rw [vertexElem_mul_self]; rfl
        · intro v _ hne; rw [vertexElem_mul_ne K Q (Ne.symm hne), map_zero, smul_zero]
        · intro h; exact absurd (Finset.mem_univ u) h
      map_zero' := by simp
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one, ← Finset.smul_sum, ← map_sum, vertexElem_sum, map_one] }
  have hπI_sec : ∀ f, πI (secI f) = f := by
    intro f; ext w
    simp only [πI, secI, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      map_sum, map_smul, liftBound_mkBound, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      degZeroProj_apply, ← walkElem_nil, coeff_walkElem]
    rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hne
      have : QWalk.nil u ≠ QWalk.nil w := fun h => hne (congr_arg QWalk.u h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ w) h
  have hπJ_sec : ∀ f, πJ (secJ f) = f := by
    intro f; ext w
    simp only [πJ, secJ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      map_sum, map_smul, liftBound_mkBound, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      degZeroProj_apply, ← walkElem_nil, coeff_walkElem]
    rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hne
      have : QWalk.nil u ≠ QWalk.nil w := fun h => hne (congr_arg QWalk.u h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ w) h
  have hkerI : ∀ b, πI b = 0 ↔ ∃ x ∈ arrowIdeal K Q, mkBound K Q I.1 x = b := by
    intro b
    obtain ⟨x, rfl⟩ := mkBound_surjective K Q I.1 b
    simp only [πI, liftBound_mkBound, degZeroProj_eq_zero_iff]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, heq⟩
      have hsub : x - y ∈ I.1 := mkBound_eq_iff.mp heq.symm
      have hR : x - y ∈ arrowIdeal K Q :=
        arrowIdealPow_one K Q ▸ arrowIdealPow_antitone K Q (by omega : 1 ≤ 2) (I.2.1 hsub)
      have := TwoSidedIdeal.add_mem _ hR hy
      simpa using this
  have hkerJ : ∀ b, πJ b = 0 ↔ ∃ x ∈ arrowIdeal K Q, mkBound K Q J.1 x = b := by
    intro b
    obtain ⟨x, rfl⟩ := mkBound_surjective K Q J.1 b
    simp only [πJ, liftBound_mkBound, degZeroProj_eq_zero_iff]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, heq⟩
      have hsub : x - y ∈ J.1 := mkBound_eq_iff.mp heq.symm
      have hR : x - y ∈ arrowIdeal K Q :=
        arrowIdealPow_one K Q ▸ arrowIdealPow_antitone K Q (by omega : 1 ≤ 2) (J.2.1 hsub)
      have := TwoSidedIdeal.add_mem _ hR hy
      simpa using this
  let e0 : (Q.V → K) ≃ₐ[K] (Q.V → K) :=
    AlgEquiv.ofAlgHom (πJ.comp (ψ.toAlgHom.comp secI)) (πI.comp (ψ.symm.toAlgHom.comp secJ))
      (by
        apply AlgHom.ext; intro f
        change πJ (ψ (secI (πI (ψ.symm (secJ f))))) = f
        have hdiff : πI (secI (πI (ψ.symm (secJ f))) - ψ.symm (secJ f)) = 0 := by
          rw [boundAlgHom_map_sub, hπI_sec, sub_self]
        obtain ⟨x, hx, hxe⟩ := (hkerI _).mp hdiff
        obtain ⟨y, hy, hye⟩ := admIso_maps_arrowIdealPow ψ 1 x (arrowIdealPow_one K Q ▸ hx)
        have hψ : ψ (secI (πI (ψ.symm (secJ f)))) - secJ f = mkBound K Q J.1 y := by
          rw [← hye, hxe, boundAlgEquiv_map_sub ψ, AlgEquiv.apply_symm_apply]
        have h0 : πJ (ψ (secI (πI (ψ.symm (secJ f)))) - secJ f) = 0 := by
          rw [hψ]; exact (hkerJ _).mpr ⟨y, arrowIdealPow_one K Q ▸ hy, rfl⟩
        rw [boundAlgHom_map_sub, hπJ_sec, sub_eq_zero] at h0
        exact h0)
      (by
        apply AlgHom.ext; intro f
        change πI (ψ.symm (secJ (πJ (ψ (secI f))))) = f
        have hdiff : πJ (secJ (πJ (ψ (secI f))) - ψ (secI f)) = 0 := by
          rw [boundAlgHom_map_sub, hπJ_sec, sub_self]
        obtain ⟨x, hx, hxe⟩ := (hkerJ _).mp hdiff
        obtain ⟨y, hy, hye⟩ := admIso_maps_arrowIdealPow ψ.symm 1 x (arrowIdealPow_one K Q ▸ hx)
        have hψ : ψ.symm (secJ (πJ (ψ (secI f)))) - secI f = mkBound K Q I.1 y := by
          rw [← hye, hxe, boundAlgEquiv_map_sub ψ.symm, AlgEquiv.symm_apply_apply]
        have h0 : πI (ψ.symm (secJ (πJ (ψ (secI f)))) - secI f) = 0 := by
          rw [hψ]; exact (hkerI _).mpr ⟨y, arrowIdealPow_one K Q ▸ hy, rfl⟩
        rw [boundAlgHom_map_sub, hπI_sec, sub_eq_zero] at h0
        exact h0)
  obtain ⟨σ, hσ⟩ := algEquiv_pi_field_perm e0
  -- Step 2: Conjugate ψ by u = ∑ v, g v * f v so ψ'(e_v) = e_{σ v}!
  let f : Q.V → BoundQuiverAlg K Q J.1 := fun v => ψ (mkBound K Q I.1 (vertexElem K Q v))
  let g : Q.V → BoundQuiverAlg K Q J.1 := fun v => mkBound K Q J.1 (vertexElem K Q (σ v))
  have hf_sum : ∑ v : Q.V, f v = 1 := by
    simp only [f, ← map_sum, vertexElem_sum, map_one]
  have hg_sum : ∑ v : Q.V, g v = 1 := by
    simp only [g, ← map_sum]
    have : ∑ v : Q.V, vertexElem K Q (σ v) = ∑ v : Q.V, vertexElem K Q v :=
      Equiv.sum_comp σ (vertexElem K Q)
    rw [this, vertexElem_sum, map_one]
  have hf_orth : ∀ u v, f u * f v = if u = v then f u else 0 := by
    intro u v
    dsimp [f]
    rw [← map_mul, ← map_mul]
    split_ifs with h
    · subst h; rw [vertexElem_mul_self]
    · rw [vertexElem_mul_ne K Q h, map_zero, map_zero]
  have hg_orth : ∀ u v, g u * g v = if u = v then g u else 0 := by
    intro u v
    dsimp [g]
    rw [← map_mul]
    split_ifs with h
    · subst h; rw [vertexElem_mul_self]
    · rw [vertexElem_mul_ne K Q (σ.injective.ne h), map_zero]
  have hfg_mod : ∀ v, πJ (f v - g v) = 0 := by
    intro v
    rw [boundAlgHom_map_sub]
    have hfv : secI (Pi.single v (1 : K)) = mkBound K Q I.1 (vertexElem K Q v) := by
      simp only [secI, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ v) h
    have h1 : πJ (f v) = Pi.single (σ v) (1 : K) := by
      change πJ (ψ (mkBound K Q I.1 (vertexElem K Q v))) = _
      rw [← hfv]
      exact hσ v
    have h2 : πJ (g v) = Pi.single (σ v) (1 : K) := by
      ext w
      simp only [g, πJ, liftBound_mkBound, degZeroProj_apply, ← walkElem_nil, coeff_walkElem,
        Pi.single_apply]
      by_cases h : w = σ v
      · subst h; simp [QWalk.nil]
      · have hne : QWalk.nil (σ v) ≠ QWalk.nil w := fun heq => h (congr_arg QWalk.u heq).symm
        simp [h, hne]
    rw [h1, h2, sub_self]
  let u : BoundQuiverAlg K Q J.1 := ∑ v : Q.V, g v * f v
  have h1_sub_u : πJ (1 - u) = 0 := by
    rw [boundAlgHom_map_sub, map_one]
    have : πJ u = 1 := by
      dsimp [u]
      rw [map_sum]
      have : ∀ v, πJ (g v * f v) = πJ (g v) := by
        intro v
        have hfg : πJ (f v) = πJ (g v) := sub_eq_zero.mp (by
          rw [← boundAlgHom_map_sub]; exact hfg_mod v)
        rw [map_mul, hfg, ← map_mul, hg_orth v v, if_pos rfl]
      simp_rw [this, ← map_sum, hg_sum, map_one]
    rw [this, sub_self]
  obtain ⟨z, hzR, hzeq⟩ := (hkerJ (1 - u)).mp h1_sub_u
  obtain ⟨mJ, _, hmJ⟩ := J.2.2
  have hzm : (1 - u) ^ mJ = 0 := by
    rw [← hzeq, ← map_pow]
    exact mkBound_eq_zero_iff.mpr (hmJ (pow_mem_arrowIdealPow hzR))
  let uInv : BoundQuiverAlg K Q J.1 := ∑ k ∈ Finset.range mJ, (1 - u) ^ k
  have hcomm_u : ∀ k : ℕ, u * (1 - u) ^ k = (1 - u) ^ k * u := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      calc u * (1 - u) ^ (k + 1)
          = u * ((1 - u) ^ k * (1 - u)) := by rw [pow_succ]
        _ = (u * (1 - u) ^ k) * (1 - u) := (mul_assoc _ _ _).symm
        _ = ((1 - u) ^ k * u) * (1 - u) := by rw [ihk]
        _ = (1 - u) ^ k * (u * (1 - u)) := mul_assoc _ _ _
        _ = (1 - u) ^ k * ((1 - u) * u) := by rw [bound_mul_sub, bound_sub_mul, mul_one, one_mul]
        _ = (1 - u) ^ (k + 1) * u := by rw [← mul_assoc, ← pow_succ]
  have hcomm_uInv : u * uInv = uInv * u := by
    dsimp [uInv]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hcomm_u k
  have huInv_mul : uInv * u = 1 := by
    have h := geom_sum_mul_neg (1 - u) mJ
    have hsub : (1 : BoundQuiverAlg K Q J.1) - (1 - u) = u := by abel
    rw [hsub, hzm] at h
    exact h.trans (sub_zero (1 : BoundQuiverAlg K Q J.1))
  have hu_mul : u * uInv = 1 := hcomm_uInv.trans huInv_mul
  have hu_conj : ∀ w, u * f w = g w * u := by
    intro w
    dsimp [u]
    rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single w]
      · rw [mul_assoc, hf_orth w w, if_pos rfl, ← mul_assoc, hg_orth w w, if_pos rfl]
      · intro v _ hne; rw [← mul_assoc, hg_orth w v, if_neg (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_univ w) h
    · intro v _ hne; rw [mul_assoc, hf_orth v w, if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ w) h
  let conjU : BoundQuiverAlg K Q J.1 ≃ₐ[K] BoundQuiverAlg K Q J.1 :=
    { toFun := fun b => u * b * uInv
      invFun := fun b => uInv * b * u
      left_inv := fun b => by
        calc uInv * (u * b * uInv) * u = (uInv * u) * b * (uInv * u) := by simp only [mul_assoc]
          _ = b := by rw [huInv_mul, one_mul, mul_one]
      right_inv := fun b => by
        calc u * (uInv * b * u) * uInv = (u * uInv) * b * (u * uInv) := by simp only [mul_assoc]
          _ = b := by rw [hu_mul, one_mul, mul_one]
      map_mul' := fun a b => by
        calc u * (a * b) * uInv = u * a * (uInv * u) * b * uInv := by
              rw [huInv_mul, mul_one]; simp only [mul_assoc]
          _ = (u * a * uInv) * (u * b * uInv) := by simp only [mul_assoc]
      map_add' := fun a b => by rw [mul_add, add_mul]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hu_mul] }
  let ψ' : BoundQuiverAlg K Q I.1 ≃ₐ[K] BoundQuiverAlg K Q J.1 := ψ.trans conjU
  have hψ'_vert : ∀ v, ψ' (mkBound K Q I.1 (vertexElem K Q v)) =
      mkBound K Q J.1 (vertexElem K Q (σ v)) := by
    intro v
    change u * f v * uInv = g v
    rw [hu_conj v, mul_assoc, hu_mul, mul_one]
  -- Step 3: Lift ψ' to a K-algebra endomorphism Φ : KQ →ₐ[K] KQ!
  have hlift_arr : ∀ a : Q.A, ∃ ya ∈ arrowIdeal K Q,
      ψ' (mkBound K Q I.1 (arrowElem K Q a)) = mkBound K Q J.1 ya := fun a => by
    obtain ⟨ya, hya, hpe⟩ := admIso_maps_arrowIdealPow ψ' 1 (arrowElem K Q a)
      (arrowIdealPow_one K Q ▸ TwoSidedIdeal.subset_span ⟨a, rfl⟩)
    exact ⟨ya, arrowIdealPow_one K Q ▸ hya, hpe⟩
  choose yArr hyArrR hyArrEq using hlift_arr
  let aLift : Q.A → PathAlgebra K Q := fun a =>
    vertexElem K Q (σ (Q.src a)) * yArr a * vertexElem K Q (σ (Q.tgt a))
  have haLift_mem : ∀ a, aLift a ∈ arrowIdeal K Q := fun a =>
    TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ (hyArrR a))
  have haLift_mk : ∀ a, mkBound K Q J.1 (aLift a) = ψ' (mkBound K Q I.1 (arrowElem K Q a)) := by
    intro a
    dsimp [aLift]
    rw [map_mul, map_mul, ← hyArrEq a, ← hψ'_vert (Q.src a), ← hψ'_vert (Q.tgt a),
      ← map_mul, ← map_mul, ← map_mul, ← map_mul, vertexElem_src_mul_arrow,
      arrow_mul_vertexElem_tgt]
  let Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q :=
    RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (Sum.elim
      (fun v => vertexElem K Q (σ v))
      aLift), by
      intro x y hrel
      cases hrel with
      | sum_idem =>
        simp only [map_sum, FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_one]
        rw [Equiv.sum_comp σ (vertexElem K Q), vertexElem_sum]
      | idem_mul_self v =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, vertexElem_mul_self]
      | idem_mul_ne u v hne =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_zero]
        exact vertexElem_mul_ne K Q (σ.injective.ne hne)
      | src_mul_arrow a =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, aLift]
        rw [← mul_assoc, ← mul_assoc, vertexElem_mul_self]
      | arrow_mul_tgt a =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, aLift]
        rw [mul_assoc, vertexElem_mul_self]⟩
  have hΦ_vert : ∀ v, Φ (vertexElem K Q v) = vertexElem K Q (σ v) := fun v => by
    simp [Φ, vertexElem]
  have hΦ_arr : ∀ a, Φ (arrowElem K Q a) = aLift a := fun a => by
    simp [Φ, arrowElem]
  -- Key commutativity: mkBound J ∘ Φ = ψ' ∘ mkBound I
  have hcomm : (mkBound K Q J.1).comp Φ = ψ'.toAlgHom.comp (mkBound K Q I.1) := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext s
    cases s with
    | inl v =>
      change mkBound K Q J.1 (Φ (vertexElem K Q v)) = ψ' (mkBound K Q I.1 (vertexElem K Q v))
      rw [hΦ_vert, hψ'_vert]
    | inr a =>
      change mkBound K Q J.1 (Φ (arrowElem K Q a)) = ψ' (mkBound K Q I.1 (arrowElem K Q a))
      rw [hΦ_arr, haLift_mk]
  have hcomm_apply : ∀ x, mkBound K Q J.1 (Φ x) = ψ' (mkBound K Q I.1 x) :=
    fun x => AlgHom.congr_fun hcomm x
  refine ⟨Φ, ⟨⟨σ, hΦ_vert⟩, fun a => hΦ_arr a ▸ haLift_mem a, ?_, ?_⟩, ?_⟩
  · -- Surjectivity of Φ on R_Q / R_Q^2
    intro x hx
    obtain ⟨y, hy, hye⟩ := admIso_maps_arrowIdealPow ψ'.symm 1 x (arrowIdealPow_one K Q ▸ hx)
    refine ⟨y, arrowIdealPow_one K Q ▸ hy, ?_⟩
    have hmk : mkBound K Q J.1 (Φ y - x) = 0 := by
      rw [map_sub, hcomm_apply, ← hye, AlgEquiv.apply_symm_apply, sub_self]
    exact J.2.1 (mkBound_eq_zero_iff.mp hmk)
  · -- Injectivity of Φ on R_Q / R_Q^2
    intro y _ hΦy
    obtain ⟨z, hz, hze⟩ := admIso_maps_arrowIdealPow ψ'.symm 2 (Φ y) hΦy
    have hmk : mkBound K Q I.1 (y - z) = 0 := by
      rw [map_sub, ← hze, hcomm_apply, AlgEquiv.symm_apply_apply, sub_self]
    have hyz : y - z ∈ arrowIdealPow K Q 2 := I.2.1 (mkBound_eq_zero_iff.mp hmk)
    have := TwoSidedIdeal.add_mem _ hyz hz
    simpa using this
  · -- comap Φ J = I
    ext x
    rw [TwoSidedIdeal.mem_comap, ← mkBound_eq_zero_iff, ← mkBound_eq_zero_iff, hcomm_apply]
    exact ⟨fun h => ψ'.injective (h.trans (map_zero ψ').symm), fun h => by rw [h, map_zero]⟩

lemma stdEndo_maps_arrowIdealPow {K : Type} [Field K] {Q : FinQuiver}
    {Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q} (hΦ : IsStdQuiverEndo K Q Φ) :
    ∀ (k : ℕ) (x : PathAlgebra K Q), x ∈ arrowIdealPow K Q k → Φ x ∈ arrowIdealPow K Q k := by
  have hk1 : ∀ x ∈ arrowIdeal K Q, Φ x ∈ arrowIdeal K Q := by
    intro x hx
    have hle : arrowIdeal K Q ≤ TwoSidedIdeal.comap Φ (arrowIdeal K Q) := by
      rw [arrowIdeal, TwoSidedIdeal.span_le]
      rintro _ ⟨a, rfl⟩
      change arrowElem K Q a ∈ TwoSidedIdeal.comap Φ (arrowIdeal K Q)
      rw [TwoSidedIdeal.mem_comap]
      exact hΦ.2.1 a
    exact (TwoSidedIdeal.mem_comap (f := Φ)).mp (hle hx)
  intro k
  induction k with
  | zero => intro _ _; trivial
  | succ k ih =>
    intro x hx
    have hle : arrowIdealPow K Q (k + 1) ≤ TwoSidedIdeal.comap Φ (arrowIdealPow K Q (k + 1)) := by
      rw [arrowIdealPow, TwoSidedIdeal.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change a * b ∈ TwoSidedIdeal.comap Φ (arrowIdealPow K Q (k + 1))
      rw [TwoSidedIdeal.mem_comap, map_mul]
      exact TwoSidedIdeal.subset_span ⟨Φ a, ih a ha, Φ b, hk1 b hb, rfl⟩
    exact (TwoSidedIdeal.mem_comap (f := Φ)).mp (hle hx)

/-- Every standard quiver endomorphism `Φ` induces a `K`-algebra automorphism of `KQ / R_Q^m`. -/
noncomputable def stdEndoQuotEquiv {K : Type} [Field K] {Q : FinQuiver}
    {Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q} (hΦ : IsStdQuiverEndo K Q Φ) (m : ℕ) :
    BoundQuiverAlg K Q (arrowIdealPow K Q m) ≃ₐ[K] BoundQuiverAlg K Q (arrowIdealPow K Q m) := by
  let f : BoundQuiverAlg K Q (arrowIdealPow K Q m) →ₐ[K]
      BoundQuiverAlg K Q (arrowIdealPow K Q m) :=
    liftBound (arrowIdealPow K Q m) ((mkBound K Q (arrowIdealPow K Q m)).comp Φ)
      fun x hx => mkBound_eq_zero_iff.mpr (stdEndo_maps_arrowIdealPow hΦ m x hx)
  have hsurj_step : ∀ (k : ℕ) (x : PathAlgebra K Q), x ∈ arrowIdealPow K Q k →
      ∃ y ∈ arrowIdealPow K Q k, Φ y - x ∈ arrowIdealPow K Q (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro x _
      obtain ⟨σ, hσ⟩ := hΦ.1
      let y : PathAlgebra K Q := ∑ v : Q.V, coeff K Q (QWalk.nil v) x • vertexElem K Q (σ.symm v)
      refine ⟨y, trivial, ?_⟩
      rw [arrowIdealPow_one, mem_arrowIdeal_iff]
      intro w
      rw [coeff_sub]
      have hΦy : Φ y = ∑ v : Q.V, coeff K Q (QWalk.nil v) x • vertexElem K Q v := by
        dsimp [y]
        simp only [map_sum, map_smul, hσ, Equiv.apply_symm_apply]
      rw [hΦy]
      obtain ⟨l, hl⟩ := coeff_linear K Q (QWalk.nil w)
      simp_rw [← hl, map_sum, map_smul, hl, ← walkElem_nil, coeff_walkElem, smul_eq_mul]
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hne
        have : QWalk.nil v ≠ QWalk.nil w := fun h => hne (congr_arg QWalk.u h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ w) h
    | succ k ih =>
      intro x hx
      -- Induct on membership in `arrowIdealPow K Q (k + 1)`
      let S : TwoSidedIdeal (PathAlgebra K Q) := TwoSidedIdeal.mk'
        { z | ∃ y ∈ arrowIdealPow K Q (k + 1), Φ y - z ∈ arrowIdealPow K Q (k + 2) }
        ⟨0, TwoSidedIdeal.zero_mem _, by simp⟩
        (by
          rintro a b ⟨ya, hya, ha⟩ ⟨yb, hyb, hb⟩
          refine ⟨ya + yb, TwoSidedIdeal.add_mem _ hya hyb, ?_⟩
          have : Φ (ya + yb) - (a + b) = (Φ ya - a) + (Φ yb - b) := by rw [map_add]; abel
          rw [this]; exact TwoSidedIdeal.add_mem _ ha hb)
        (by
          rintro a ⟨ya, hya, ha⟩
          refine ⟨-ya, TwoSidedIdeal.neg_mem _ hya, ?_⟩
          have : Φ (-ya) - -a = -(Φ ya - a) := by rw [map_neg]; abel
          rw [this]; exact TwoSidedIdeal.neg_mem _ ha)
        (by
          rintro a b ⟨yb, hyb, hb⟩
          obtain ⟨σ, hσ⟩ := hΦ.1
          let a0 : PathAlgebra K Q :=
            ∑ v : Q.V, coeff K Q (QWalk.nil v) a • vertexElem K Q (σ.symm v)
          have ha0 : Φ a0 - a ∈ arrowIdealPow K Q 1 := by
            rw [arrowIdealPow_one, mem_arrowIdeal_iff]
            intro w; rw [coeff_sub]
            have hΦa0 : Φ a0 = ∑ v : Q.V, coeff K Q (QWalk.nil v) a • vertexElem K Q v := by
              dsimp [a0]; simp only [map_sum, map_smul, hσ, Equiv.apply_symm_apply]
            rw [hΦa0]
            obtain ⟨l, hl⟩ := coeff_linear K Q (QWalk.nil w)
            simp_rw [← hl, map_sum, map_smul, hl, ← walkElem_nil, coeff_walkElem, smul_eq_mul]
            rw [Finset.sum_eq_single w]
            · simp
            · intro v _ hne
              have : QWalk.nil v ≠ QWalk.nil w := fun h => hne (congr_arg QWalk.u h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ w) h
          refine ⟨a0 * yb, TwoSidedIdeal.mul_mem_left _ _ _ hyb, ?_⟩
          have hdecomp : Φ (a0 * yb) - a * b =
              (Φ a0 - a) * Φ yb + a * (Φ yb - b) := by rw [map_mul, sub_mul, mul_sub]; abel
          rw [hdecomp]
          refine TwoSidedIdeal.add_mem _ ?_ (TwoSidedIdeal.mul_mem_left _ _ _ hb)
          have h1 := mul_mem_arrowIdealPow ha0 (stdEndo_maps_arrowIdealPow hΦ (k + 1) yb hyb)
          rwa [Nat.add_comm] at h1)
        (by
          rintro a b ⟨ya, hya, ha⟩
          obtain ⟨σ, hσ⟩ := hΦ.1
          let b0 : PathAlgebra K Q :=
            ∑ v : Q.V, coeff K Q (QWalk.nil v) b • vertexElem K Q (σ.symm v)
          have hb0 : Φ b0 - b ∈ arrowIdealPow K Q 1 := by
            rw [arrowIdealPow_one, mem_arrowIdeal_iff]
            intro w; rw [coeff_sub]
            have hΦb0 : Φ b0 = ∑ v : Q.V, coeff K Q (QWalk.nil v) b • vertexElem K Q v := by
              dsimp [b0]; simp only [map_sum, map_smul, hσ, Equiv.apply_symm_apply]
            rw [hΦb0]
            obtain ⟨l, hl⟩ := coeff_linear K Q (QWalk.nil w)
            simp_rw [← hl, map_sum, map_smul, hl, ← walkElem_nil, coeff_walkElem, smul_eq_mul]
            rw [Finset.sum_eq_single w]
            · simp
            · intro v _ hne
              have : QWalk.nil v ≠ QWalk.nil w := fun h => hne (congr_arg QWalk.u h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ w) h
          refine ⟨ya * b0, TwoSidedIdeal.mul_mem_right _ _ _ hya, ?_⟩
          have hdecomp : Φ (ya * b0) - a * b =
              Φ ya * (Φ b0 - b) + (Φ ya - a) * b := by rw [map_mul, mul_sub, sub_mul]; abel
          rw [hdecomp]
          refine TwoSidedIdeal.add_mem _ ?_ (TwoSidedIdeal.mul_mem_right _ _ _ ha)
          have h1 := mul_mem_arrowIdealPow (stdEndo_maps_arrowIdealPow hΦ (k + 1) ya hya) hb0
          exact h1)
      have hle : arrowIdealPow K Q (k + 1) ≤ S := by
        rw [arrowIdealPow, TwoSidedIdeal.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change a * b ∈ S
        rw [TwoSidedIdeal.mem_mk']
        obtain ⟨ya, hya, hda⟩ := ih a ha
        obtain ⟨yb, hyb, hdb⟩ := hΦ.2.2.1 b hb
        refine ⟨ya * yb, TwoSidedIdeal.subset_span ⟨ya, hya, yb, hyb, rfl⟩, ?_⟩
        have hdecomp : Φ (ya * yb) - a * b =
            (Φ ya - a) * Φ yb + a * (Φ yb - b) := by rw [map_mul, sub_mul, mul_sub]; abel
        rw [hdecomp]
        refine TwoSidedIdeal.add_mem _ ?_ ?_
        · have hΦyb : Φ yb ∈ arrowIdealPow K Q 1 :=
            stdEndo_maps_arrowIdealPow hΦ 1 yb (by rwa [arrowIdealPow_one])
          have h1 := mul_mem_arrowIdealPow hda hΦyb
          exact h1
        · have h1 := mul_mem_arrowIdealPow ha hdb
          exact h1
      exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mp (hle hx)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := mkBound_surjective K Q (arrowIdealPow K Q m) q
    have hlift : ∀ j : ℕ, j ≤ m →
        ∃ y : PathAlgebra K Q, Φ y - x ∈ arrowIdealPow K Q j := by
      intro j
      induction j with
      | zero => intro _; exact ⟨0, trivial⟩
      | succ j ihj =>
        intro hjm
        obtain ⟨y, hy⟩ := ihj (Nat.le_of_succ_le hjm)
        obtain ⟨d, _, hd⟩ := hsurj_step j (x - Φ y) (by
          have : x - Φ y = -(Φ y - x) := by abel
          rw [this]; exact TwoSidedIdeal.neg_mem _ hy)
        refine ⟨y + d, ?_⟩
        have : Φ (y + d) - x = Φ d - (x - Φ y) := by rw [map_add]; abel
        rw [this]; exact hd
    obtain ⟨y, hy⟩ := hlift m le_rfl
    exact ⟨mkBound K Q (arrowIdealPow K Q m) y,
      (liftBound_mkBound (arrowIdealPow K Q m)
        ((mkBound K Q (arrowIdealPow K Q m)).comp Φ) _ y).trans (mkBound_eq_iff.mpr hy)⟩
  -- Prove injectivity of `f` by transporting to the finite-dimensional function space `S → K`.
  let S := { p : QWalk Q // p.w.length < m }
  have hS_inj : Function.Injective
      (fun p : S => (p.1.u, p.1.v, fun i : Fin m => p.1.w[i.1]?)) := by
    intro p q h
    have hu : p.1.u = q.1.u := congr_arg Prod.fst h
    have hv : p.1.v = q.1.v := congr_arg (fun t => t.2.1) h
    have hfun : (fun i : Fin m => p.1.w[i.1]?) = (fun i : Fin m => q.1.w[i.1]?) :=
      congr_arg (fun t => t.2.2) h
    have hw : p.1.w = q.1.w := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < m
      · exact congr_fun hfun ⟨i, hi⟩
      · rw [List.getElem?_eq_none (by have := p.2; omega),
            List.getElem?_eq_none (by have := q.2; omega)]
    exact Subtype.ext (QWalk.ext hu hv hw)
  letI : Fintype S := Fintype.ofInjective _ hS_inj
  let g : (S → K) →ₗ[K] (S → K) :=
    { toFun := fun v p => coeff K Q p.1 (Φ (∑ q : S, v q • walkElem K Q q.1))
      map_add' := fun v w => by
        ext p
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, coeff_add]
      map_smul' := fun c v => by
        ext p
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul, coeff_smul,
          RingHom.id_apply] }
  have hg_surj : Function.Surjective g := by
    intro w
    let x : PathAlgebra K Q := ∑ q : S, w q • walkElem K Q q.1
    obtain ⟨b, hb⟩ := hsurj (mkBound K Q (arrowIdealPow K Q m) x)
    obtain ⟨y, rfl⟩ := mkBound_surjective K Q (arrowIdealPow K Q m) b
    have hΦyx : Φ y - x ∈ arrowIdealPow K Q m := by
      have h1 : f (mkBound K Q (arrowIdealPow K Q m) y) =
          mkBound K Q (arrowIdealPow K Q m) (Φ y) :=
        liftBound_mkBound (arrowIdealPow K Q m)
          ((mkBound K Q (arrowIdealPow K Q m)).comp Φ) _ y
      rw [h1] at hb
      exact mkBound_eq_iff.mp hb
    let v : S → K := fun q => coeff K Q q.1 y
    have hy_diff : (∑ q : S, v q • walkElem K Q q.1) - y ∈ arrowIdealPow K Q m := by
      rw [mem_arrowIdealPow_iff]
      intro p hp
      rw [coeff_sub]
      obtain ⟨l, hl⟩ := coeff_linear K Q p
      simp_rw [← hl, map_sum, map_smul, hl, coeff_walkElem, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨p, hp⟩]
      · simp [v]
      · intro q _ hne
        have : q.1 ≠ p := fun h => hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hΦ_diff : Φ (∑ q : S, v q • walkElem K Q q.1) - x ∈ arrowIdealPow K Q m := by
      have h1 := stdEndo_maps_arrowIdealPow hΦ m _ hy_diff
      have h2 : Φ (∑ q : S, v q • walkElem K Q q.1) - x =
          Φ ((∑ q : S, v q • walkElem K Q q.1) - y) + (Φ y - x) := by rw [map_sub]; abel
      rw [h2]; exact TwoSidedIdeal.add_mem _ h1 hΦyx
    refine ⟨v, ?_⟩
    ext p
    have h0 := mem_arrowIdealPow_iff.mp hΦ_diff p.1 p.2
    rw [coeff_sub, sub_eq_zero] at h0
    have hxp : coeff K Q p.1 x = w p := by
      dsimp [x]
      obtain ⟨l, hl⟩ := coeff_linear K Q p.1
      simp_rw [← hl, map_sum, map_smul, hl, coeff_walkElem, smul_eq_mul]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hne
        have : q.1 ≠ p.1 := fun h => hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ p) h
    exact h0.trans hxp
  have hg_inj : Function.Injective g := LinearMap.injective_iff_surjective.mpr hg_surj
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨x, rfl⟩ := mkBound_surjective K Q (arrowIdealPow K Q m) a
    obtain ⟨y, rfl⟩ := mkBound_surjective K Q (arrowIdealPow K Q m) b
    have hfx : f (mkBound K Q (arrowIdealPow K Q m) x) =
        mkBound K Q (arrowIdealPow K Q m) (Φ x) :=
      liftBound_mkBound (arrowIdealPow K Q m) ((mkBound K Q (arrowIdealPow K Q m)).comp Φ) _ x
    have hfy : f (mkBound K Q (arrowIdealPow K Q m) y) =
        mkBound K Q (arrowIdealPow K Q m) (Φ y) :=
      liftBound_mkBound (arrowIdealPow K Q m) ((mkBound K Q (arrowIdealPow K Q m)).comp Φ) _ y
    rw [hfx, hfy, mkBound_eq_iff, ← map_sub] at hab
    let v : S → K := fun q => coeff K Q q.1 (x - y)
    have hdiff : (∑ q : S, v q • walkElem K Q q.1) - (x - y) ∈ arrowIdealPow K Q m := by
      rw [mem_arrowIdealPow_iff]
      intro p hp
      rw [coeff_sub]
      obtain ⟨l, hl⟩ := coeff_linear K Q p
      simp_rw [← hl, map_sum, map_smul, hl, coeff_walkElem, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨p, hp⟩]
      · simp [v]
      · intro q _ hne
        have : q.1 ≠ p := fun h => hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hgv : g v = 0 := by
      ext p
      have h1 := stdEndo_maps_arrowIdealPow hΦ m _ hdiff
      have h2 : Φ (∑ q : S, v q • walkElem K Q q.1) ∈ arrowIdealPow K Q m := by
        have heq : Φ (∑ q : S, v q • walkElem K Q q.1) =
            Φ ((∑ q : S, v q • walkElem K Q q.1) - (x - y)) + Φ (x - y) := by
          rw [map_sub]; abel
        rw [heq]; exact TwoSidedIdeal.add_mem _ h1 hab
      exact mem_arrowIdealPow_iff.mp h2 p.1 p.2
    have hv0 : v = 0 := hg_inj (hgv.trans (map_zero g).symm)
    apply mkBound_eq_iff.mpr
    rw [mem_arrowIdealPow_iff]
    intro p hp
    exact congr_fun hv0 ⟨p, hp⟩
  exact AlgEquiv.ofBijective f ⟨hinj, hsurj⟩

@[simp] lemma stdEndoQuotEquiv_mkBound {K : Type} [Field K] {Q : FinQuiver}
    {Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q} (hΦ : IsStdQuiverEndo K Q Φ) (m : ℕ)
    (x : PathAlgebra K Q) :
    stdEndoQuotEquiv hΦ m (mkBound K Q (arrowIdealPow K Q m) x) =
      mkBound K Q (arrowIdealPow K Q m) (Φ x) := by
  dsimp [stdEndoQuotEquiv]
  exact liftBound_mkBound (arrowIdealPow K Q m)
    ((mkBound K Q (arrowIdealPow K Q m)).comp Φ) _ x

/-- Converse direction of Question 1 (global `comap` form). -/
lemma admIso_of_comap_stdEndo {K : Type} [Field K] {Q : FinQuiver} {I J : Adm K Q}
    {Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q} (hΦ : IsStdQuiverEndo K Q Φ)
    (hcomap : TwoSidedIdeal.comap Φ J.1 = I.1) : AdmIso K Q I J := by
  obtain ⟨m, _, hmJ⟩ := J.2.2
  have hsurj : Function.Surjective ((mkBound K Q J.1).comp Φ) := by
    intro b
    obtain ⟨y, rfl⟩ := mkBound_surjective K Q J.1 b
    obtain ⟨q, hq⟩ := (stdEndoQuotEquiv hΦ m).surjective (mkBound K Q (arrowIdealPow K Q m) y)
    obtain ⟨x, rfl⟩ := mkBound_surjective K Q (arrowIdealPow K Q m) q
    rw [stdEndoQuotEquiv_mkBound, mkBound_eq_iff] at hq
    exact ⟨x, mkBound_eq_iff.mpr (hmJ hq)⟩
  let g : BoundQuiverAlg K Q I.1 →ₐ[K] BoundQuiverAlg K Q J.1 :=
    liftBound I.1 ((mkBound K Q J.1).comp Φ) fun x hx => by
      have : Φ x ∈ J.1 := (TwoSidedIdeal.mem_comap (f := Φ)).mp (hcomap.symm ▸ hx)
      exact mkBound_eq_zero_iff.mpr this
  have hg_surj : Function.Surjective g := by
    intro b; obtain ⟨x, hx⟩ := hsurj b
    exact ⟨mkBound K Q I.1 x,
      (liftBound_mkBound I.1 ((mkBound K Q J.1).comp Φ) _ x).trans hx⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    obtain ⟨x, rfl⟩ := mkBound_surjective K Q I.1 a
    obtain ⟨y, rfl⟩ := mkBound_surjective K Q I.1 b
    have hgx : g (mkBound K Q I.1 x) = mkBound K Q J.1 (Φ x) :=
      liftBound_mkBound I.1 ((mkBound K Q J.1).comp Φ) _ x
    have hgy : g (mkBound K Q I.1 y) = mkBound K Q J.1 (Φ y) :=
      liftBound_mkBound I.1 ((mkBound K Q J.1).comp Φ) _ y
    rw [hgx, hgy] at hab
    rw [mkBound_eq_iff, ← map_sub] at hab
    have hxy : x - y ∈ I.1 := hcomap ▸ ((TwoSidedIdeal.mem_comap (f := Φ)).mpr hab)
    exact mkBound_eq_iff.mpr hxy
  exact ⟨AlgEquiv.ofBijective g ⟨hg_inj, hg_surj⟩⟩

/-- Relationship between `comap Φ J = I` and `span (Φ '' I) ⊔ R_Q^m = J` for `R_Q^m ≤ I, J`. -/
lemma comap_eq_iff_span_sup_eq {K : Type} [Field K] {Q : FinQuiver}
    {I J : TwoSidedIdeal (PathAlgebra K Q)} {m : ℕ}
    {Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q} (hΦ : IsStdQuiverEndo K Q Φ)
    (hmI : arrowIdealPow K Q m ≤ I) (hmJ : arrowIdealPow K Q m ≤ J) :
    TwoSidedIdeal.comap Φ J = I ↔
      TwoSidedIdeal.span (Φ '' (I : Set (PathAlgebra K Q))) ⊔ arrowIdealPow K Q m = J := by
  constructor
  · intro hcomap
    apply le_antisymm
    · refine sup_le ?_ hmJ
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact (TwoSidedIdeal.mem_comap (f := Φ)).mp (hcomap.symm ▸ hx)
    · intro y hy
      obtain ⟨q, hq⟩ := (stdEndoQuotEquiv hΦ m).surjective (mkBound K Q (arrowIdealPow K Q m) y)
      obtain ⟨x, rfl⟩ := mkBound_surjective K Q (arrowIdealPow K Q m) q
      rw [stdEndoQuotEquiv_mkBound, mkBound_eq_iff] at hq
      have hΦx : Φ x ∈ J := by
        have := TwoSidedIdeal.add_mem _ (hmJ hq) hy; simpa using this
      have hxI : x ∈ I := hcomap ▸ ((TwoSidedIdeal.mem_comap (f := Φ)).mpr hΦx)
      have h1 : Φ x ∈ TwoSidedIdeal.span (Φ '' (I : Set (PathAlgebra K Q))) ⊔
          arrowIdealPow K Q m :=
        (le_sup_left : TwoSidedIdeal.span (Φ '' (I : Set (PathAlgebra K Q))) ≤ _)
          (TwoSidedIdeal.subset_span ⟨x, hxI, rfl⟩)
      have h2 : y - Φ x ∈ TwoSidedIdeal.span (Φ '' (I : Set (PathAlgebra K Q))) ⊔
          arrowIdealPow K Q m := by
        have : y - Φ x = -(Φ x - y) := by abel
        rw [this]
        exact (le_sup_right : arrowIdealPow K Q m ≤ _) (TwoSidedIdeal.neg_mem _ hq)
      have := TwoSidedIdeal.add_mem _ h1 h2; simpa using this
  · intro hspan
    ext x
    rw [TwoSidedIdeal.mem_comap]
    constructor
    · intro hΦx
      have hmem : ∀ w ∈ TwoSidedIdeal.span (Φ '' (I : Set (PathAlgebra K Q))) ⊔
          arrowIdealPow K Q m, ∃ z ∈ I, Φ z - w ∈ arrowIdealPow K Q m := by
        intro w hw
        let S : TwoSidedIdeal (PathAlgebra K Q) := TwoSidedIdeal.mk'
          { u | ∃ z ∈ I, Φ z - u ∈ arrowIdealPow K Q m }
          ⟨0, TwoSidedIdeal.zero_mem _, by simp⟩
          (by
            rintro a b ⟨za, hza, ha⟩ ⟨zb, hzb, hb⟩
            refine ⟨za + zb, TwoSidedIdeal.add_mem _ hza hzb, ?_⟩
            have : Φ (za + zb) - (a + b) = (Φ za - a) + (Φ zb - b) := by rw [map_add]; abel
            rw [this]; exact TwoSidedIdeal.add_mem _ ha hb)
          (by
            rintro a ⟨za, hza, ha⟩
            refine ⟨-za, TwoSidedIdeal.neg_mem _ hza, ?_⟩
            have : Φ (-za) - -a = -(Φ za - a) := by rw [map_neg]; abel
            rw [this]; exact TwoSidedIdeal.neg_mem _ ha)
          (by
            rintro a b ⟨zb, hzb, hb⟩
            obtain ⟨q, hq⟩ := (stdEndoQuotEquiv hΦ m).surjective
              (mkBound K Q (arrowIdealPow K Q m) a)
            obtain ⟨za, rfl⟩ := mkBound_surjective K Q (arrowIdealPow K Q m) q
            rw [stdEndoQuotEquiv_mkBound, mkBound_eq_iff] at hq
            refine ⟨za * zb, TwoSidedIdeal.mul_mem_left _ _ _ hzb, ?_⟩
            have hdecomp : Φ (za * zb) - a * b =
                (Φ za - a) * Φ zb + a * (Φ zb - b) := by rw [map_mul, sub_mul, mul_sub]; abel
            rw [hdecomp]
            exact TwoSidedIdeal.add_mem _
              (TwoSidedIdeal.mul_mem_right _ _ _ hq) (TwoSidedIdeal.mul_mem_left _ _ _ hb))
          (by
            rintro a b ⟨za, hza, ha⟩
            obtain ⟨q, hq⟩ := (stdEndoQuotEquiv hΦ m).surjective
              (mkBound K Q (arrowIdealPow K Q m) b)
            obtain ⟨zb, rfl⟩ := mkBound_surjective K Q (arrowIdealPow K Q m) q
            rw [stdEndoQuotEquiv_mkBound, mkBound_eq_iff] at hq
            refine ⟨za * zb, TwoSidedIdeal.mul_mem_right _ _ _ hza, ?_⟩
            have hdecomp : Φ (za * zb) - a * b =
                Φ za * (Φ zb - b) + (Φ za - a) * b := by rw [map_mul, mul_sub, sub_mul]; abel
            rw [hdecomp]
            exact TwoSidedIdeal.add_mem _
              (TwoSidedIdeal.mul_mem_left _ _ _ hq) (TwoSidedIdeal.mul_mem_right _ _ _ ha))
        have hle : TwoSidedIdeal.span (Φ '' (I : Set (PathAlgebra K Q))) ⊔
            arrowIdealPow K Q m ≤ S := by
          refine sup_le ?_ ?_
          · rw [TwoSidedIdeal.span_le]
            rintro _ ⟨z, hz, rfl⟩
            change Φ z ∈ S
            rw [TwoSidedIdeal.mem_mk']
            exact ⟨z, hz, by rw [sub_self]; exact TwoSidedIdeal.zero_mem _⟩
          · intro u hu
            rw [TwoSidedIdeal.mem_mk']
            exact ⟨0, TwoSidedIdeal.zero_mem _, by
              rw [map_zero, zero_sub]; exact TwoSidedIdeal.neg_mem _ hu⟩
        exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ w).mp (hle hw)
      obtain ⟨z, hzI, hdz⟩ := hmem (Φ x) (hspan.symm ▸ hΦx)
      have hmk : stdEndoQuotEquiv hΦ m (mkBound K Q (arrowIdealPow K Q m) z) =
          stdEndoQuotEquiv hΦ m (mkBound K Q (arrowIdealPow K Q m) x) := by
        simp only [stdEndoQuotEquiv_mkBound]
        exact mkBound_eq_iff.mpr hdz
      have hzx : z - x ∈ arrowIdealPow K Q m :=
        mkBound_eq_iff.mp ((stdEndoQuotEquiv hΦ m).injective hmk)
      have := TwoSidedIdeal.sub_mem _ hzI (hmI hzx)
      simpa using this
    · intro hxI
      rw [← hspan]
      exact (le_sup_left : TwoSidedIdeal.span (Φ '' (I : Set (PathAlgebra K Q))) ≤ _)
        (TwoSidedIdeal.subset_span ⟨x, hxI, rfl⟩)

/-- Complete proof of Question 1 (Part 1 of `main`). -/
theorem part1 (K : Type) [Field K] (Q : FinQuiver) (I J : Adm K Q) :
    (AdmIso K Q I J ↔
      ∃ Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q,
        IsStdQuiverEndo K Q Φ ∧ TwoSidedIdeal.comap Φ J.1 = I.1) ∧
    (∀ m : ℕ, 2 ≤ m → arrowIdealPow K Q m ≤ I.1 →
      (AdmIso K Q I J ↔
        arrowIdealPow K Q m ≤ J.1 ∧
        ∃ Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q,
          IsStdQuiverEndo K Q Φ ∧
          TwoSidedIdeal.span (Φ '' (I.1 : Set (PathAlgebra K Q))) ⊔
            arrowIdealPow K Q m = J.1)) := by
  have h1 : AdmIso K Q I J ↔
      ∃ Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q,
        IsStdQuiverEndo K Q Φ ∧ TwoSidedIdeal.comap Φ J.1 = I.1 :=
    ⟨exists_stdEndo_of_admIso, fun ⟨_, hΦ, hc⟩ => admIso_of_comap_stdEndo hΦ hc⟩
  refine ⟨h1, fun m _ hmI => ?_⟩
  constructor
  · intro hiso
    obtain ⟨ψ⟩ := hiso
    have hmJ : arrowIdealPow K Q m ≤ J.1 := by
      intro y hy
      obtain ⟨x, hx, hxe⟩ := admIso_maps_arrowIdealPow ψ.symm m y hy
      have h0 : mkBound K Q J.1 y = 0 := by
        have h1 : mkBound K Q I.1 x = 0 := mkBound_eq_zero_iff.mpr (hmI hx)
        rw [← AlgEquiv.apply_symm_apply ψ (mkBound K Q J.1 y), hxe, h1, map_zero]
      exact mkBound_eq_zero_iff.mp h0
    obtain ⟨Φ, hΦ, hcomap⟩ := h1.mp ⟨ψ⟩
    exact ⟨hmJ, Φ, hΦ, (comap_eq_iff_span_sup_eq hΦ hmI hmJ).mp hcomap⟩
  · rintro ⟨hmJ, Φ, hΦ, hspan⟩
    exact admIso_of_comap_stdEndo hΦ ((comap_eq_iff_span_sup_eq hΦ hmI hmJ).mpr hspan)

end OMA.S_mo_159055.Proof
/-! ## Section 3: Pure Combinatorics of Finite Quivers -/

namespace OMA.S_mo_159055.Proof

open OMA.S_mo_159055

/-- Concatenate `k` copies of a list `c`. -/
def repeatList {α : Type*} : ℕ → List α → List α
  | 0, _ => []
  | k + 1, c => c ++ repeatList k c

@[simp] lemma repeatList_zero {α : Type*} (c : List α) : repeatList 0 c = [] := rfl

lemma repeatList_succ {α : Type*} (k : ℕ) (c : List α) :
    repeatList (k + 1) c = c ++ repeatList k c := rfl

lemma repeatList_succ_right {α : Type*} (k : ℕ) (c : List α) :
    repeatList (k + 1) c = repeatList k c ++ c := by
  induction k with
  | zero => simp [repeatList]
  | succ k ih => rw [repeatList_succ, ih, ← List.append_assoc, ← repeatList_succ, ih]

lemma repeatList_add {α : Type*} (j k : ℕ) (c : List α) :
    repeatList (j + k) c = repeatList j c ++ repeatList k c := by
  induction j with
  | zero => simp [repeatList]
  | succ j ih => rw [Nat.succ_add, repeatList_succ, ih, ← List.append_assoc, ← repeatList_succ]

@[simp] lemma repeatList_length {α : Type*} (k : ℕ) (c : List α) :
    (repeatList k c).length = k * c.length := by
  induction k with
  | zero => simp [repeatList]
  | succ k ih => simp [repeatList, ih, Nat.succ_mul, Nat.add_comm]

lemma isWalk_repeatList {Q : FinQuiver} {u : Q.V} {c : List Q.A}
    (hc : Q.IsWalk u u c) : ∀ k : ℕ, Q.IsWalk u u (repeatList k c)
  | 0 => rfl
  | k + 1 => isWalk_append hc (isWalk_repeatList hc k)

lemma walkVertices_ne_nil (Q : FinQuiver) (u : Q.V) (w : List Q.A) :
    Q.walkVertices u w ≠ [] := by
  cases w <;> simp [FinQuiver.walkVertices]

@[simp] lemma walkVertices_length (Q : FinQuiver) (u : Q.V) (w : List Q.A) :
    (Q.walkVertices u w).length = w.length + 1 := by
  induction w generalizing u with
  | nil => simp [FinQuiver.walkVertices]
  | cons a as ih => simp [FinQuiver.walkVertices, ih]

lemma mem_walkVertices_start (Q : FinQuiver) (u : Q.V) (w : List Q.A) :
    u ∈ Q.walkVertices u w := by
  cases w <;> simp [FinQuiver.walkVertices]

lemma mem_walkVertices_end {Q : FinQuiver} {u v : Q.V} {w : List Q.A}
    (hw : Q.IsWalk u v w) : v ∈ Q.walkVertices u w := by
  induction w generalizing u with
  | nil => simp only [FinQuiver.IsWalk] at hw; subst hw; simp [FinQuiver.walkVertices]
  | cons a as ih =>
    simp only [FinQuiver.walkVertices, List.mem_cons]
    right; exact ih hw.2

lemma walkVertices_getLast {Q : FinQuiver} {u v : Q.V} {w : List Q.A}
    (hw : Q.IsWalk u v w) :
    (Q.walkVertices u w).getLast (walkVertices_ne_nil Q u w) = v := by
  induction w generalizing u with
  | nil => simp only [FinQuiver.IsWalk] at hw; subst hw; rfl
  | cons a as ih =>
    simp only [FinQuiver.walkVertices]
    rw [List.getLast_cons (walkVertices_ne_nil Q (Q.tgt a) as)]
    exact ih hw.2

lemma walkVertices_append {Q : FinQuiver} {u v : Q.V} {w₁ w₂ : List Q.A}
    (h₁ : Q.IsWalk u v w₁) :
    Q.walkVertices u (w₁ ++ w₂) = (Q.walkVertices u w₁).dropLast ++ Q.walkVertices v w₂ := by
  induction w₁ generalizing u with
  | nil =>
    simp only [FinQuiver.IsWalk] at h₁; subst h₁
    simp [FinQuiver.walkVertices]
  | cons a as ih =>
    simp only [List.cons_append, FinQuiver.walkVertices]
    rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt a) as), List.cons_append,
      ih h₁.2]

lemma walkVertices_dropLast_append {Q : FinQuiver} {u v : Q.V} {w₁ w₂ : List Q.A}
    (h₁ : Q.IsWalk u v w₁) :
    (Q.walkVertices u (w₁ ++ w₂)).dropLast =
      (Q.walkVertices u w₁).dropLast ++ (Q.walkVertices v w₂).dropLast := by
  rw [walkVertices_append h₁, List.dropLast_append_of_ne_nil (walkVertices_ne_nil Q v w₂)]

lemma mem_walkVertices_iff {Q : FinQuiver} {u v x : Q.V} {w : List Q.A}
    (hw : Q.IsWalk u v w) :
    x ∈ Q.walkVertices u w ↔
      ∃ w₁ w₂ : List Q.A, w = w₁ ++ w₂ ∧ Q.IsWalk u x w₁ ∧ Q.IsWalk x v w₂ := by
  induction w generalizing u with
  | nil =>
    simp only [FinQuiver.IsWalk] at hw; subst hw
    simp only [FinQuiver.walkVertices, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl, rfl⟩
    · rintro ⟨w₁, w₂, heq, h₁, _⟩
      have : w₁ = [] := (List.append_eq_nil_iff.mp heq.symm).1
      subst this; exact h₁.symm
  | cons a as ih =>
    simp only [FinQuiver.walkVertices, List.mem_cons]
    constructor
    · rintro (rfl | hx)
      · exact ⟨[], a :: as, rfl, rfl, hw⟩
      · obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := (ih hw.2).mp hx
        exact ⟨a :: w₁, w₂, rfl, ⟨hw.1, h₁⟩, h₂⟩
    · rintro ⟨w₁, w₂, heq, h₁, h₂⟩
      cases w₁ with
      | nil =>
        simp only [FinQuiver.IsWalk] at h₁
        left; exact h₁.symm
      | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        right; exact (ih hw.2).mpr ⟨bs, w₂, rfl, h₁.2, h₂⟩

lemma mem_walkVertices_dropLast_iff {Q : FinQuiver} {u v x : Q.V} {w : List Q.A}
    (hw : Q.IsWalk u v w) :
    x ∈ (Q.walkVertices u w).dropLast ↔
      ∃ w₁ w₂ : List Q.A, w = w₁ ++ w₂ ∧ w₂ ≠ [] ∧ Q.IsWalk u x w₁ ∧ Q.IsWalk x v w₂ := by
  induction w generalizing u with
  | nil =>
    simp only [FinQuiver.IsWalk] at hw; subst hw
    simp only [FinQuiver.walkVertices, List.dropLast_singleton, List.not_mem_nil, false_iff,
      not_exists, not_and]
    intro w₁ w₂ heq hne _ _
    exact hne (List.append_eq_nil_iff.mp heq.symm).2
  | cons a as ih =>
    simp only [FinQuiver.walkVertices]
    rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt a) as), List.mem_cons]
    constructor
    · rintro (rfl | hx)
      · exact ⟨[], a :: as, rfl, List.cons_ne_nil _ _, rfl, hw⟩
      · obtain ⟨w₁, w₂, rfl, hne, h₁, h₂⟩ := (ih hw.2).mp hx
        exact ⟨a :: w₁, w₂, rfl, hne, ⟨hw.1, h₁⟩, h₂⟩
    · rintro ⟨w₁, w₂, heq, hne, h₁, h₂⟩
      cases w₁ with
      | nil =>
        simp only [FinQuiver.IsWalk] at h₁
        left; exact h₁.symm
      | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        right; exact (ih hw.2).mpr ⟨bs, w₂, rfl, hne, h₁.2, h₂⟩

lemma src_mem_walkVertices_dropLast {Q : FinQuiver} {u v : Q.V} {w : List Q.A} {a : Q.A}
    (hw : Q.IsWalk u v w) (ha : a ∈ w) : Q.src a ∈ (Q.walkVertices u w).dropLast := by
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem ha
  obtain ⟨x, hx₁, hx₂⟩ := isWalk_append_iff.mp hw
  rw [mem_walkVertices_dropLast_iff hw]
  exact ⟨w₁, a :: w₂, rfl, List.cons_ne_nil _ _, hx₂.1.symm ▸ hx₁, hx₂.1.symm ▸ hx₂⟩

lemma tgt_mem_walkVertices {Q : FinQuiver} {u v : Q.V} {w : List Q.A} {a : Q.A}
    (hw : Q.IsWalk u v w) (ha : a ∈ w) : Q.tgt a ∈ Q.walkVertices u w := by
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem ha
  obtain ⟨x, hx₁, hx₂⟩ := isWalk_append_iff.mp hw
  rw [mem_walkVertices_iff hw]
  exact ⟨w₁ ++ [a], w₂, by simp, isWalk_append hx₁ ⟨hx₂.1, rfl⟩, hx₂.2⟩

lemma mem_walkVertices_dropLast_of_mem {Q : FinQuiver} {u : Q.V} {w : List Q.A} {x : Q.V}
    (h : x ∈ (Q.walkVertices u w).dropLast) : x ∈ Q.walkVertices u w :=
  List.mem_of_mem_dropLast h

lemma isSimpleCycle_mem_dropLast_iff {Q : FinQuiver} {u x : Q.V} {c : List Q.A}
    (hc : Q.IsSimpleCycle u c) :
    x ∈ (Q.walkVertices u c).dropLast ↔ x ∈ Q.walkVertices u c := by
  constructor
  · exact List.mem_of_mem_dropLast
  · intro hx
    have hsplit : Q.walkVertices u c = (Q.walkVertices u c).dropLast ++ [u] := by
      have hne := walkVertices_ne_nil Q u c
      have := List.dropLast_append_getLast hne
      rw [walkVertices_getLast hc.2.1] at this
      exact this.symm
    rw [hsplit, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact h
    · rw [mem_walkVertices_dropLast_iff hc.2.1]
      exact ⟨[], c, rfl, hc.1, rfl, hc.2.1⟩

lemma isActiveArrow_iff {Q : FinQuiver} {a : Q.A} :
    Q.IsActiveArrow a ↔
      Q.src a = Q.tgt a ∨ (∃ b : Q.A, Q.tgt b = Q.src a) ∨ (∃ b : Q.A, Q.src b = Q.tgt a) := by
  constructor
  · rintro ⟨u, v, w, hlen, hw, ha⟩
    obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem ha
    obtain ⟨x, hx₁, hx₂⟩ := isWalk_append_iff.mp hw
    cases w₁ with
    | nil =>
      cases w₂ with
      | nil => simp at hlen
      | cons b bs =>
        right; right; exact ⟨b, hx₂.2.1⟩
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      let last := (b :: bs).getLast hne
      have hsp := (List.dropLast_append_getLast hne).symm
      have hx₁' : Q.IsWalk u x ((b :: bs).dropLast ++ [last]) := hsp ▸ hx₁
      obtain ⟨z, _, hz₂⟩ := isWalk_append_iff.mp hx₁'
      right; left; exact ⟨last, by
        have ht : Q.tgt last = x := by
          have := hz₂.2; simp only [FinQuiver.IsWalk] at this; exact this
        exact ht.trans hx₂.1.symm⟩
  · rintro (heq | ⟨b, hb⟩ | ⟨b, hb⟩)
    · exact ⟨Q.src a, Q.tgt a, [a, a], by simp, ⟨rfl, heq, rfl⟩, by simp⟩
    · exact ⟨Q.src b, Q.tgt a, [b, a], by simp, ⟨rfl, hb.symm, rfl⟩, by simp⟩
    · exact ⟨Q.src a, Q.tgt b, [a, b], by simp, ⟨rfl, hb, rfl⟩, by simp⟩

lemma isActiveArrow_of_walk_len_ge_two {Q : FinQuiver} {u v : Q.V} {w : List Q.A} {a : Q.A}
    (hlen : 2 ≤ w.length) (hw : Q.IsWalk u v w) (ha : a ∈ w) : Q.IsActiveArrow a :=
  ⟨u, v, w, hlen, hw, ha⟩

lemma isActiveArrow_of_mem_cycle {Q : FinQuiver} {u : Q.V} {c : List Q.A} {a : Q.A}
    (hc : Q.IsSimpleCycle u c) (ha : a ∈ c) : Q.IsActiveArrow a := by
  have hlen : 1 ≤ c.length := List.length_pos_of_ne_nil hc.1
  exact ⟨u, u, c ++ c, by simp; omega, isWalk_append hc.2.1 hc.2.1, List.mem_append_left c ha⟩

lemma exists_cycle_of_not_nodup {Q : FinQuiver} {u v : Q.V} {w : List Q.A}
    (hw : Q.IsWalk u v w) (hnd : ¬ (Q.walkVertices u w).Nodup) :
    ∃ x w₁ w₂ w₃, w = w₁ ++ w₂ ++ w₃ ∧ w₂ ≠ [] ∧
      Q.IsWalk u x w₁ ∧ Q.IsWalk x x w₂ ∧ Q.IsWalk x v w₃ := by
  induction w generalizing u with
  | nil => simp [FinQuiver.walkVertices] at hnd
  | cons a as iha =>
    simp only [FinQuiver.walkVertices, List.nodup_cons] at hnd
    by_cases hu : u ∈ Q.walkVertices (Q.tgt a) as
    · obtain ⟨w₂, w₃, rfl, h2, h3⟩ := (mem_walkVertices_iff hw.2).mp hu
      exact ⟨u, [], a :: w₂, w₃, rfl, List.cons_ne_nil _ _, rfl, ⟨hw.1, h2⟩, h3⟩
    · have hnd' : ¬ (Q.walkVertices (Q.tgt a) as).Nodup := fun h => hnd ⟨hu, h⟩
      obtain ⟨x, w₁, w₂, w₃, rfl, hne, h1, h2, h3⟩ := iha hw.2 hnd'
      exact ⟨x, a :: w₁, w₂, w₃, rfl, hne, ⟨hw.1, h1⟩, h2, h3⟩

/-- If `w` is a walk `u → v` with `u ≠ v`, it contains a simple path `u → v` using only arrows
of `w`. -/
lemma exists_simplePath_of_walk {Q : FinQuiver} {u v : Q.V} {w : List Q.A}
    (hw : Q.IsWalk u v w) (huv : u ≠ v) :
    ∃ p : List Q.A, Q.IsSimplePath u v p ∧ p.length ≤ w.length ∧ ∀ a ∈ p, a ∈ w := by
  suffices ∀ (n : ℕ) (w : List Q.A), w.length ≤ n → Q.IsWalk u v w →
      ∃ p : List Q.A, Q.IsSimplePath u v p ∧ p.length ≤ w.length ∧ ∀ a ∈ p, a ∈ w from
    this w.length w le_rfl hw
  intro n
  induction n with
  | zero =>
    intro w hlen hw
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact absurd hw huv
  | succ n ih =>
    intro w hlen hw
    by_cases hnd : (Q.walkVertices u w).Nodup
    · have hne : w ≠ [] := by rintro rfl; exact huv hw
      exact ⟨w, ⟨hne, hw, hnd⟩, le_rfl, fun _ h => h⟩
    · obtain ⟨x, w₁, w₂, w₃, rfl, hne, h1, _, h3⟩ := exists_cycle_of_not_nodup hw hnd
      have hpos : 1 ≤ w₂.length := List.length_pos_of_ne_nil hne
      have hlen' : (w₁ ++ w₃).length ≤ n := by
        simp only [List.length_append] at hlen ⊢; omega
      obtain ⟨p, hp, hplen, hsub⟩ := ih (w₁ ++ w₃) hlen' (isWalk_append h1 h3)
      refine ⟨p, hp, le_trans hplen (by simp only [List.length_append]; omega), fun a ha => ?_⟩
      rcases List.mem_append.mp (hsub a ha) with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h

/-- Every nonempty closed walk `u → u` contains a simple cycle based at `u` using only arrows
of `w`. -/
lemma exists_simpleCycle_at_of_closed_walk {Q : FinQuiver} {u : Q.V} {w : List Q.A}
    (hne : w ≠ []) (hw : Q.IsWalk u u w) :
    ∃ c : List Q.A, Q.IsSimpleCycle u c ∧ ∀ a ∈ c, a ∈ w := by
  suffices ∀ (n : ℕ) (w : List Q.A), w.length ≤ n → w ≠ [] → Q.IsWalk u u w →
      ∃ c : List Q.A, Q.IsSimpleCycle u c ∧ ∀ a ∈ c, a ∈ w from this w.length w le_rfl hne hw
  intro n
  induction n with
  | zero =>
    intro w hlen hne _
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | succ n ih =>
    intro w hlen hne hw
    by_cases hnd : (Q.walkVertices u w).dropLast.Nodup
    · exact ⟨w, ⟨hne, hw, hnd⟩, fun _ h => h⟩
    · -- Duplicate vertex in dropLast (walkVertices u w)
      have hdup : ∃ x w₁ w₂ w₃, w = w₁ ++ w₂ ++ w₃ ∧ w₂ ≠ [] ∧ w₃ ≠ [] ∧
          Q.IsWalk u x w₁ ∧ Q.IsWalk x x w₂ ∧ Q.IsWalk x u w₃ := by
        clear ih hlen hne
        suffices ∀ (u0 v0 : Q.V) (l : List Q.A), Q.IsWalk u0 v0 l →
            ¬ (Q.walkVertices u0 l).dropLast.Nodup →
            ∃ x w₁ w₂ w₃, l = w₁ ++ w₂ ++ w₃ ∧ w₂ ≠ [] ∧ w₃ ≠ [] ∧
              Q.IsWalk u0 x w₁ ∧ Q.IsWalk x x w₂ ∧ Q.IsWalk x v0 w₃ from this u u w hw hnd
        intro u0 v0 l hl hndl
        induction l generalizing u0 with
        | nil => simp [FinQuiver.walkVertices] at hndl
        | cons a as iha =>
          simp only [FinQuiver.walkVertices] at hndl
          rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt a) as),
            List.nodup_cons] at hndl
          by_cases hu : u0 ∈ (Q.walkVertices (Q.tgt a) as).dropLast
          · obtain ⟨w₂, w₃, rfl, h3ne, h2, h3⟩ := (mem_walkVertices_dropLast_iff hl.2).mp hu
            exact ⟨u0, [], a :: w₂, w₃, rfl, List.cons_ne_nil _ _, h3ne, rfl, ⟨hl.1, h2⟩, h3⟩
          · have hnd' : ¬ (Q.walkVertices (Q.tgt a) as).dropLast.Nodup := fun h => hndl ⟨hu, h⟩
            obtain ⟨x, w₁, w₂, w₃, rfl, h2ne, h3ne, h1, h2, h3⟩ := iha (Q.tgt a) hl.2 hnd'
            exact ⟨x, a :: w₁, w₂, w₃, rfl, h2ne, h3ne, ⟨hl.1, h1⟩, h2, h3⟩
      obtain ⟨x, w₁, w₂, w₃, rfl, h2ne, h3ne, h1, h2, h3⟩ := hdup
      by_cases hw1 : w₁ = []
      · subst hw1
        simp only [FinQuiver.IsWalk] at h1; subst h1
        have hlen' : w₂.length ≤ n := by
          have hpos : 1 ≤ w₃.length := List.length_pos_of_ne_nil h3ne
          simp only [List.nil_append, List.length_append] at hlen; omega
        obtain ⟨c, hc, hsub⟩ := ih w₂ hlen' h2ne h2
        exact ⟨c, hc, fun a ha => List.mem_append_left _ (List.mem_append_right _ (hsub a ha))⟩
      · have hlen' : (w₁ ++ w₃).length ≤ n := by
          have hpos : 1 ≤ w₂.length := List.length_pos_of_ne_nil h2ne
          simp only [List.length_append] at hlen ⊢; omega
        have hne' : w₁ ++ w₃ ≠ [] := fun h => hw1 (List.append_eq_nil_iff.mp h).1
        obtain ⟨c, hc, hsub⟩ := ih (w₁ ++ w₃) hlen' hne' (isWalk_append h1 h3)
        refine ⟨c, hc, fun a ha => ?_⟩
        rcases List.mem_append.mp (hsub a ha) with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ h

/-- Rotating a simple cycle `c` at `u` to start at any vertex `v ∈ walkVertices u c`. -/
lemma rotate_simpleCycle {Q : FinQuiver} {u v : Q.V} {c : List Q.A}
    (hc : Q.IsSimpleCycle u c) (hv : v ∈ Q.walkVertices u c) :
    ∃ c₁ c₂ : List Q.A, c = c₁ ++ c₂ ∧ Q.IsWalk u v c₁ ∧ Q.IsWalk v u c₂ ∧
      Q.IsSimpleCycle v (c₂ ++ c₁) ∧
      (∀ z, z ∈ Q.walkVertices v (c₂ ++ c₁) ↔ z ∈ Q.walkVertices u c) := by
  have hvd : v ∈ (Q.walkVertices u c).dropLast := (isSimpleCycle_mem_dropLast_iff hc).mpr hv
  obtain ⟨c₁, c₂, hceq, hc2ne, h1, h2⟩ := (mem_walkVertices_dropLast_iff hc.2.1).mp hvd
  refine ⟨c₁, c₂, hceq, h1, h2, ?_, ?_⟩
  · refine ⟨fun h => hc2ne (List.append_eq_nil_iff.mp h).1, isWalk_append h2 h1, ?_⟩
    rw [walkVertices_dropLast_append h2]
    have hnd : ((Q.walkVertices u c₁).dropLast ++ (Q.walkVertices v c₂).dropLast).Nodup := by
      have := walkVertices_dropLast_append (w₂ := c₂) h1
      rw [← hceq] at this
      rw [← this]; exact hc.2.2
    exact List.nodup_append_comm.mp hnd
  · intro z
    have hrot : Q.IsSimpleCycle v (c₂ ++ c₁) := by
      refine ⟨fun h => hc2ne (List.append_eq_nil_iff.mp h).1, isWalk_append h2 h1, ?_⟩
      rw [walkVertices_dropLast_append h2]
      have hnd : ((Q.walkVertices u c₁).dropLast ++ (Q.walkVertices v c₂).dropLast).Nodup := by
        have := walkVertices_dropLast_append (w₂ := c₂) h1
        rw [← hceq] at this
        rw [← this]; exact hc.2.2
      exact List.nodup_append_comm.mp hnd
    rw [← isSimpleCycle_mem_dropLast_iff hrot, ← isSimpleCycle_mem_dropLast_iff hc,
      walkVertices_dropLast_append h2, hceq, walkVertices_dropLast_append h1]
    simp [List.mem_append, or_comm]

lemma onCycle_of_mem_simpleCycle {Q : FinQuiver} {u v : Q.V} {c : List Q.A}
    (hc : Q.IsSimpleCycle u c) (hv : v ∈ Q.walkVertices u c) : Q.OnCycle v := by
  obtain ⟨c₁, c₂, _, _, _, hrot, _⟩ := rotate_simpleCycle hc hv
  exact ⟨c₂ ++ c₁, hrot⟩

/-- Under `CondC2`, every closed walk at a cycle vertex `u` is a repetition of its unique simple
cycle `c`. -/
lemma walk_on_cycle_self {Q : FinQuiver} (hC2 : Q.CondC2) {u : Q.V} {c : List Q.A}
    (hc : Q.IsSimpleCycle u c) :
    ∀ (w : List Q.A), Q.IsWalk u u w → ∃ k : ℕ, w = repeatList k c := by
  suffices ∀ (n : ℕ) (w : List Q.A), w.length ≤ n → Q.IsWalk u u w →
      ∃ k : ℕ, w = repeatList k c from fun w hw => this w.length w le_rfl hw
  intro n
  induction n with
  | zero =>
    intro w hlen _
    exact ⟨0, List.eq_nil_of_length_eq_zero (by omega)⟩
  | succ n ih =>
    intro w hlen hw
    cases w with
    | nil => exact ⟨0, rfl⟩
    | cons a as =>
      -- Split at the FIRST return to `u` after step 0: `a :: as = w₁ ++ w₂` with `w₁ ≠ []`,
      -- `IsWalk u u w₁`, and `u ∉ (walkVertices (Q.tgt a) w₁.tail).dropLast`.
      have hfirst : ∃ w₁ w₂ : List Q.A, a :: as = w₁ ++ w₂ ∧ w₁ ≠ [] ∧
          Q.IsWalk u u w₁ ∧ Q.IsWalk u u w₂ ∧
          ∀ (p₁ p₂ : List Q.A), w₁ = p₁ ++ p₂ → p₁ ≠ [] → p₂ ≠ [] → ¬ Q.IsWalk u u p₁ := by
        -- Find first index of `u` in `walkVertices (Q.tgt a) as`
        have hu_mem : u ∈ Q.walkVertices (Q.tgt a) as := mem_walkVertices_end hw.2
        suffices ∀ (x : Q.V) (l : List Q.A), Q.IsWalk x u l →
            ∃ l₁ l₂, l = l₁ ++ l₂ ∧ Q.IsWalk x u l₁ ∧ Q.IsWalk u u l₂ ∧
              ∀ q₁ q₂, l₁ = q₁ ++ q₂ → q₂ ≠ [] → ¬ Q.IsWalk x u q₁ by
          obtain ⟨l₁, l₂, hleq, h1, h2, hmin⟩ := this (Q.tgt a) as hw.2
          refine ⟨a :: l₁, l₂, by rw [hleq]; rfl, List.cons_ne_nil _ _, ⟨hw.1, h1⟩, h2, ?_⟩
          intro p₁ p₂ hp hp1ne hp2ne hp1w
          cases p₁ with
          | nil => exact hp1ne rfl
          | cons b bs =>
            simp only [List.cons_append, List.cons.injEq] at hp
            rcases hp with ⟨rfl, rfl⟩
            exact hmin bs p₂ rfl hp2ne hp1w.2
        intro x l
        induction l generalizing x with
        | nil =>
          intro hl; exact ⟨[], [], rfl, hl, rfl, fun _ q₂ heq hq2 _ =>
            hq2 (List.append_eq_nil_iff.mp heq.symm).2⟩
        | cons b bs ihl =>
          intro hl
          by_cases hxu : x = u
          · subst hxu
            exact ⟨[], b :: bs, rfl, rfl, hl, fun _ q₂ heq hq2 _ =>
              hq2 (List.append_eq_nil_iff.mp heq.symm).2⟩
          · obtain ⟨l₁, l₂, rfl, h1, h2, hmin⟩ := ihl (Q.tgt b) hl.2
            refine ⟨b :: l₁, l₂, rfl, ⟨hl.1, h1⟩, h2, ?_⟩
            intro q₁ q₂ hq hq2ne hq1w
            cases q₁ with
            | nil => exact hxu hq1w
            | cons d ds =>
              simp only [List.cons_append, List.cons.injEq] at hq
              rcases hq with ⟨rfl, rfl⟩
              exact hmin ds q₂ rfl hq2ne hq1w.2
      obtain ⟨w₁, w₂, hsplit, hw1ne, hw1, hw2, hmin⟩ := hfirst
      -- Prove `w₁` is a simple cycle at `u`!
      have hw1_cyc : Q.IsSimpleCycle u w₁ := by
        refine ⟨hw1ne, hw1, ?_⟩
        by_contra hnd
        -- Find a duplicate vertex in `(walkVertices u w₁).dropLast`
        have hdup : ∃ x p₁ p₂ p₃, w₁ = p₁ ++ p₂ ++ p₃ ∧ p₂ ≠ [] ∧ p₃ ≠ [] ∧
            Q.IsWalk u x p₁ ∧ Q.IsWalk x x p₂ ∧ Q.IsWalk x u p₃ := by
          suffices ∀ (u0 v0 : Q.V) (l : List Q.A), Q.IsWalk u0 v0 l →
              ¬ (Q.walkVertices u0 l).dropLast.Nodup →
              ∃ x p₁ p₂ p₃, l = p₁ ++ p₂ ++ p₃ ∧ p₂ ≠ [] ∧ p₃ ≠ [] ∧
                Q.IsWalk u0 x p₁ ∧ Q.IsWalk x x p₂ ∧ Q.IsWalk x v0 p₃ from this u u w₁ hw1 hnd
          intro u0 v0 l hl hndl
          induction l generalizing u0 with
          | nil => simp [FinQuiver.walkVertices] at hndl
          | cons b bs iha =>
            simp only [FinQuiver.walkVertices] at hndl
            rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt b) bs),
              List.nodup_cons] at hndl
            by_cases hu0 : u0 ∈ (Q.walkVertices (Q.tgt b) bs).dropLast
            · obtain ⟨p₂, p₃, rfl, h3ne, h2, h3⟩ := (mem_walkVertices_dropLast_iff hl.2).mp hu0
              exact ⟨u0, [], b :: p₂, p₃, rfl, List.cons_ne_nil _ _, h3ne, rfl, ⟨hl.1, h2⟩, h3⟩
            · have hnd' : ¬ (Q.walkVertices (Q.tgt b) bs).dropLast.Nodup := fun h => hndl ⟨hu0, h⟩
              obtain ⟨x, p₁, p₂, p₃, rfl, h2ne, h3ne, h1, h2, h3⟩ := iha (Q.tgt b) hl.2 hnd'
              exact ⟨x, b :: p₁, p₂, p₃, rfl, h2ne, h3ne, ⟨hl.1, h1⟩, h2, h3⟩
        obtain ⟨x, p₁, p₂, p₃, hw1eq, hp2ne, hp3ne, hp1, hp2, hp3⟩ := hdup
        by_cases hp1nil : p₁ = []
        · subst hp1nil
          simp only [FinQuiver.IsWalk] at hp1; subst hp1
          exact hmin p₂ p₃ (by simpa using hw1eq) hp2ne hp3ne hp2
        · -- `p₂` is a closed walk at `x` not visiting `u`, while `p₁ ++ p₃` gives a simple
          -- cycle at `u` visiting `x`!
          have hxu : x ≠ u := fun h => hmin p₁ (p₂ ++ p₃) (by rw [hw1eq, List.append_assoc])
            hp1nil (fun h' => hp2ne (List.append_eq_nil_iff.mp h').1) (h ▸ hp1)
          obtain ⟨cx, hcx, hcx_sub⟩ := exists_simpleCycle_at_of_closed_walk hp2ne hp2
          have hu_not_cx : u ∉ Q.walkVertices x cx := by
            intro hu_in
            have hdro : u ∈ (Q.walkVertices x cx).dropLast :=
              (isSimpleCycle_mem_dropLast_iff hcx).mpr hu_in
            obtain ⟨t₁, t₂, ht_eq, ht2ne, _, ht2⟩ := (mem_walkVertices_dropLast_iff hcx.2.1).mp hdro
            obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil ht2ne
            have hb_mem : b ∈ p₂ := hcx_sub b (by rw [ht_eq]; simp)
            have hu_p2 : u ∈ (Q.walkVertices x p₂).dropLast :=
              ht2.1 ▸ src_mem_walkVertices_dropLast hp2 hb_mem
            obtain ⟨r₁, r₂, hr_eq, hr2ne, hr1, hr2⟩ :=
              (mem_walkVertices_dropLast_iff hp2).mp hu_p2
            exact hmin (p₁ ++ r₁) (r₂ ++ p₃)
              (by rw [hw1eq, hr_eq]; simp [List.append_assoc])
              (fun h => hp1nil (List.append_eq_nil_iff.mp h).1)
              (fun h => hr2ne (List.append_eq_nil_iff.mp h).1)
              (isWalk_append hp1 hr1)
          have hmem_of_mutual : ∀ (k : ℕ) (z x0 : Q.V) (cx0 s₁ s₂ : List Q.A),
              s₁.length ≤ k → Q.IsSimpleCycle x0 cx0 →
              Q.IsWalk z x0 s₁ → Q.IsWalk x0 z s₂ → z ∈ Q.walkVertices x0 cx0 := by
            intro k
            induction k with
            | zero =>
              intro z x0 cx0 s₁ _ hlen _ hs₁ _
              have : s₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst this; simp only [FinQuiver.IsWalk] at hs₁; subst hs₁
              exact mem_walkVertices_start Q z cx0
            | succ k ihk =>
              intro z x0 cx0 s₁ s₂ hlen hcx0 hs₁ hs₂
              by_cases hzx : z = x0
              · subst hzx; exact mem_walkVertices_start Q z cx0
              · obtain ⟨r₁, hr₁, hr₁_len, _⟩ := exists_simplePath_of_walk hs₁ hzx
                obtain ⟨r₂, hr₂, _, _⟩ := exists_simplePath_of_walk hs₂ (Ne.symm hzx)
                obtain ⟨b, bs, hr2eq⟩ := List.exists_cons_of_ne_nil hr₂.1
                have hfirst_y : ∀ (v0 : Q.V) (l : List Q.A), Q.IsWalk v0 z l →
                    ∃ y l₁ l₂, l = l₁ ++ l₂ ∧ Q.IsWalk v0 y l₁ ∧ Q.IsWalk y z l₂ ∧
                      y ∈ Q.walkVertices z r₁ ∧
                      ∀ w ∈ (Q.walkVertices v0 l₁).dropLast, w ∉ Q.walkVertices z r₁ := by
                  intro v0 l
                  induction l generalizing v0 with
                  | nil =>
                    intro hl; simp only [FinQuiver.IsWalk] at hl; subst hl
                    exact ⟨v0, [], [], rfl, rfl, rfl, mem_walkVertices_start Q v0 r₁,
                      by simp [FinQuiver.walkVertices]⟩
                  | cons d ds ihl =>
                    intro hl
                    by_cases hv0 : v0 ∈ Q.walkVertices z r₁
                    · exact ⟨v0, [], d :: ds, rfl, rfl, hl, hv0, by simp [FinQuiver.walkVertices]⟩
                    · obtain ⟨y, l₁, l₂, rfl, h1, h2, hy, hdisj⟩ := ihl (Q.tgt d) hl.2
                      refine ⟨y, d :: l₁, l₂, rfl, ⟨hl.1, h1⟩, h2, hy, ?_⟩
                      intro w hw
                      simp only [FinQuiver.walkVertices] at hw
                      rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt d) l₁),
                        List.mem_cons] at hw
                      rcases hw with rfl | hw'
                      · exact hv0
                      · exact hdisj w hw'
                rw [hr2eq] at hr₂
                obtain ⟨y, l₁, l₂, hbseq, hl1, hl2, hy_r1, hdisj⟩ :=
                  hfirst_y (Q.tgt b) bs hr₂.2.1.2
                obtain ⟨t₁, t₂, hr1eq, ht1, ht2⟩ := (mem_walkVertices_iff hr₁.2.1).mp hy_r1
                have hbl1 : Q.IsWalk x0 y (b :: l₁) := ⟨hr₂.2.1.1, hl1⟩
                have hcyc_x : Q.IsSimpleCycle x0 ((b :: l₁) ++ t₂) := by
                  refine ⟨List.cons_ne_nil _ _, isWalk_append hbl1 ht2, ?_⟩
                  rw [walkVertices_dropLast_append (w₂ := t₂) hbl1]
                  have hnd_r2 : (Q.walkVertices x0 (b :: l₁)).dropLast.Nodup := by
                    have hsub : Q.walkVertices x0 (b :: bs) =
                        (Q.walkVertices x0 (b :: l₁)).dropLast ++ Q.walkVertices y l₂ := by
                      rw [hbseq]; exact walkVertices_append hbl1
                    have hnd2 := hr₂.2.2
                    rw [hsub, List.nodup_append] at hnd2
                    exact hnd2.1
                  have hnd_t2 : (Q.walkVertices y t₂).dropLast.Nodup := by
                    have hsub : Q.walkVertices z r₁ =
                        (Q.walkVertices z t₁).dropLast ++ Q.walkVertices y t₂ := by
                      rw [hr1eq]; exact walkVertices_append ht1
                    have hnd1 := hr₁.2.2
                    rw [hsub, List.nodup_append] at hnd1
                    exact hnd1.2.1.sublist (List.dropLast_sublist _)
                  rw [List.nodup_append]
                  refine ⟨hnd_r2, hnd_t2, ?_⟩
                  intro w hw1 w' hw2 heqw
                  subst w'
                  simp only [FinQuiver.walkVertices] at hw1
                  rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt b) l₁),
                    List.mem_cons] at hw1
                  have hw_in_r1 : w ∈ Q.walkVertices z r₁ := by
                    rw [hr1eq, walkVertices_append ht1, List.mem_append]
                    right; exact List.mem_of_mem_dropLast hw2
                  rcases hw1 with rfl | hw1'
                  · have hsub : Q.walkVertices z r₁ =
                        (Q.walkVertices z t₁).dropLast ++
                          (Q.walkVertices y t₂).dropLast ++ [w] := by
                      rw [hr1eq, walkVertices_append ht1, List.append_assoc]
                      congr 1
                      have := (List.dropLast_append_getLast (walkVertices_ne_nil Q y t₂)).symm
                      rwa [walkVertices_getLast ht2] at this
                    have hnd1 := hr₁.2.2
                    rw [hsub, List.nodup_append] at hnd1
                    exact hnd1.2.2 w (List.mem_append_right _ hw2) w
                      (List.mem_singleton.mpr rfl) rfl
                  · exact hdisj w hw1' hw_in_r1
                have heq_cx : (b :: l₁) ++ t₂ = cx0 := hC2 x0 _ cx0 hcyc_x hcx0
                have hy_cx : y ∈ Q.walkVertices x0 cx0 := by
                  rw [← heq_cx, walkVertices_append hbl1, List.mem_append]
                  right; exact mem_walkVertices_start Q y t₂
                have hyx : y ≠ x0 := by
                  intro h; subst y
                  have hsub : Q.walkVertices x0 (b :: bs) = x0 :: Q.walkVertices (Q.tgt b) bs := rfl
                  have hnd2 := hr₂.2.2
                  rw [hsub, List.nodup_cons] at hnd2
                  exact hnd2.1 (hbseq ▸ (mem_walkVertices_iff (isWalk_append hl1 hl2)).mpr
                    ⟨l₁, l₂, rfl, hl1, hl2⟩)
                have ht2ne : t₂ ≠ [] := by rintro rfl; exact hyx ht2
                have ht1_len : t₁.length ≤ k := by
                  have hpos : 1 ≤ t₂.length := List.length_pos_of_ne_nil ht2ne
                  have := congr_arg List.length hr1eq
                  rw [List.length_append] at this
                  omega
                obtain ⟨d₁, d₂, _, _, _, hrot, hmem_rot⟩ := rotate_simpleCycle hcx0 hy_cx
                exact (hmem_rot z).mp (ihk z y (d₂ ++ d₁) t₁ l₂ ht1_len hrot ht1 hl2)
          exact hu_not_cx (hmem_of_mutual p₁.length u x cx p₁ p₃ le_rfl hcx hp1 hp3)
      have hw1_eq : w₁ = c := hC2 u w₁ c hw1_cyc hc
      subst w₁
      have hlen2 : w₂.length ≤ n := by
        have hpos : 1 ≤ c.length := List.length_pos_of_ne_nil hc.1
        have := congr_arg List.length hsplit
        simp only [List.length_cons, List.length_append] at this hlen
        omega
      obtain ⟨k, rfl⟩ := ih w₂ hlen2 hw2
      exact ⟨k + 1, hsplit⟩

/-- Under `CondC2 ∧ CondC3`, a walk whose endpoints do not lie on cycles visits no cycle vertex
and is a simple path (when nonempty). -/
lemma walk_no_cycle_is_simple {Q : FinQuiver} (hC3 : Q.CondC3) {u v : Q.V} {w : List Q.A}
    (hw : Q.IsWalk u v w) (hne : w ≠ []) (hu : ¬ Q.OnCycle u) (hv : ¬ Q.OnCycle v) :
    Q.IsSimplePath u v w ∧ ∀ x ∈ Q.walkVertices u w, ¬ Q.OnCycle x := by
  have hno_cyc : ∀ x ∈ Q.walkVertices u w, ¬ Q.OnCycle x := by
    intro x hx ⟨c, hc⟩
    -- Since `u ∉ walkVertices x c` and `x ∈ walkVertices x c`, find an entering arrow in `w`
    have hu_not : u ∉ Q.walkVertices x c := fun h => hu (onCycle_of_mem_simpleCycle hc h)
    have hv_not : v ∉ Q.walkVertices x c := fun h => hv (onCycle_of_mem_simpleCycle hc h)
    obtain ⟨w₁, w₂, rfl, h1, h2⟩ := (mem_walkVertices_iff hw).mp hx
    have hex_in : ∀ (z : Q.V) (l : List Q.A), Q.IsWalk z x l → z ∉ Q.walkVertices x c →
        ∃ a : Q.A, Q.src a ∉ Q.walkVertices x c ∧ Q.tgt a ∈ Q.walkVertices x c := by
      intro z l
      induction l generalizing z with
      | nil =>
        intro hl hz; simp only [FinQuiver.IsWalk] at hl; subst hl
        exact absurd (mem_walkVertices_start Q z c) hz
      | cons a as ih =>
        intro hl hz
        by_cases ht : Q.tgt a ∈ Q.walkVertices x c
        · exact ⟨a, hl.1.symm ▸ hz, ht⟩
        · exact ih (Q.tgt a) hl.2 ht
    have hex_out : ∀ (z : Q.V) (l : List Q.A), Q.IsWalk z v l → z ∈ Q.walkVertices x c →
        ∃ b : Q.A, Q.src b ∈ Q.walkVertices x c ∧ Q.tgt b ∉ Q.walkVertices x c := by
      intro z l
      induction l generalizing z with
      | nil =>
        intro hl hz; simp only [FinQuiver.IsWalk] at hl; subst hl
        exact absurd hz hv_not
      | cons b bs ih =>
        intro hl hz
        by_cases ht : Q.tgt b ∈ Q.walkVertices x c
        · exact ih (Q.tgt b) hl.2 ht
        · exact ⟨b, hl.1.symm ▸ hz, ht⟩
    exact hC3 x c hc ⟨hex_in u w₁ h1 hu_not, hex_out x w₂ h2 (mem_walkVertices_start Q x c)⟩
  refine ⟨⟨hne, hw, ?_⟩, hno_cyc⟩
  by_contra hnd
  -- Duplicate vertex in `walkVertices u w` gives a closed walk, hence `OnCycle x`!
  have hdup : ∃ x w₁ w₂ w₃, w = w₁ ++ w₂ ++ w₃ ∧ w₂ ≠ [] ∧
      Q.IsWalk u x w₁ ∧ Q.IsWalk x x w₂ ∧ Q.IsWalk x v w₃ := by
    clear hno_cyc hne hu hv
    induction w generalizing u with
    | nil => simp [FinQuiver.walkVertices] at hnd
    | cons a as iha =>
      simp only [FinQuiver.walkVertices, List.nodup_cons] at hnd
      by_cases hu0 : u ∈ Q.walkVertices (Q.tgt a) as
      · obtain ⟨w₂, w₃, rfl, h2, h3⟩ := (mem_walkVertices_iff hw.2).mp hu0
        exact ⟨u, [], a :: w₂, w₃, rfl, List.cons_ne_nil _ _, rfl, ⟨hw.1, h2⟩, h3⟩
      · have hnd' : ¬ (Q.walkVertices (Q.tgt a) as).Nodup := fun h => hnd ⟨hu0, h⟩
        obtain ⟨x, w₁, w₂, w₃, rfl, h2ne, h1, h2, h3⟩ := iha hw.2 hnd'
        exact ⟨x, a :: w₁, w₂, w₃, rfl, h2ne, ⟨hw.1, h1⟩, h2, h3⟩
  obtain ⟨x, w₁, w₂, w₃, hweq, hw2ne, h1, h2, h3⟩ := hdup
  obtain ⟨c, hc, _⟩ := exists_simpleCycle_at_of_closed_walk hw2ne h2
  have hx_mem : x ∈ Q.walkVertices u w :=
    (mem_walkVertices_iff hw).mpr ⟨w₁, w₂ ++ w₃, by rw [hweq, List.append_assoc],
      h1, isWalk_append h2 h3⟩
  exact hno_cyc x hx_mem ⟨c, hc⟩

/-- Under `CondC2 ∧ CondC4`, any walk starting at a cycle vertex `u` decomposes as
`repeatList k c ++ p` where `p` is empty (if `u = v`) or a simple path `u → v`. -/
lemma walk_from_cycle_decomp {Q : FinQuiver} (hC2 : Q.CondC2) (hC4 : Q.CondC4)
    {u v : Q.V} {c w : List Q.A} (hc : Q.IsSimpleCycle u c) (hw : Q.IsWalk u v w) :
    ∃ (k : ℕ) (p : List Q.A), w = repeatList k c ++ p ∧
      ((p = [] ∧ u = v) ∨ Q.IsSimplePath u v p) := by
  by_cases huv : u = v
  · subst huv
    obtain ⟨k, hk⟩ := walk_on_cycle_self hC2 hc w hw
    exact ⟨k, [], by simpa using hk, Or.inl ⟨rfl, rfl⟩⟩
  · -- Split `w` at the LAST visit to `u`!
    have hlast : ∀ (l : List Q.A), Q.IsWalk u v l →
        ∃ l₁ l₂ : List Q.A, l = l₁ ++ l₂ ∧ Q.IsWalk u u l₁ ∧ Q.IsWalk u v l₂ ∧
          ∀ q₁ q₂ : List Q.A, l₂ = q₁ ++ q₂ → q₁ ≠ [] → ¬ Q.IsWalk u u q₁ := by
      intro l
      suffices ∀ (n : ℕ) (l : List Q.A), l.length ≤ n → Q.IsWalk u v l →
          ∃ l₁ l₂ : List Q.A, l = l₁ ++ l₂ ∧ Q.IsWalk u u l₁ ∧ Q.IsWalk u v l₂ ∧
            ∀ q₁ q₂ : List Q.A, l₂ = q₁ ++ q₂ → q₁ ≠ [] → ¬ Q.IsWalk u u q₁ from
        this l.length l le_rfl
      intro n
      induction n with
      | zero =>
        intro l hlen hl
        have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; exact absurd hl huv
      | succ n ihn =>
        intro l hlen hl
        by_cases hret : ∃ q₁ q₂ : List Q.A, l = q₁ ++ q₂ ∧ q₁ ≠ [] ∧ Q.IsWalk u u q₁
        · obtain ⟨q₁, q₂, rfl, hq1ne, hq1⟩ := hret
          obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hl
          have hzu : z = u := isWalk_unique_tgt hz1 hq1
          subst hzu
          have hlen2 : q₂.length ≤ n := by
            have hpos : 1 ≤ q₁.length := List.length_pos_of_ne_nil hq1ne
            rw [List.length_append] at hlen; omega
          obtain ⟨l₁, l₂, rfl, h1, h2, hno⟩ := ihn q₂ hlen2 hz2
          exact ⟨q₁ ++ l₁, l₂, (List.append_assoc _ _ _).symm, isWalk_append hq1 h1, h2, hno⟩
        · exact ⟨[], l, rfl, rfl, hl, fun q₁ q₂ hq hq1ne hq1 => hret ⟨q₁, q₂, hq, hq1ne, hq1⟩⟩
    obtain ⟨w₁, p, rfl, hw1, hp, hno_u⟩ := hlast w hw
    obtain ⟨k, hk⟩ := walk_on_cycle_self hC2 hc w₁ hw1
    refine ⟨k, p, by rw [hk], Or.inr ⟨?_, hp, ?_⟩⟩
    · rintro rfl; exact huv hp
    · by_contra hnd
      obtain ⟨x, p₁, p₂, p₃, hpeq, hp2ne, hp1, hp2, hp3⟩ := exists_cycle_of_not_nodup hp hnd
      obtain ⟨cx, hcx, _⟩ := exists_simpleCycle_at_of_closed_walk hp2ne hp2
      have hx_in_c : x ∈ Q.walkVertices u c := hC4 u x c cx p₁ hc hcx hp1
      obtain ⟨d₁, d₂, _, _, _, hrot, hmem_rot⟩ := rotate_simpleCycle hc hx_in_c
      have hcx_eq : cx = d₂ ++ d₁ := hC2 x cx (d₂ ++ d₁) hcx hrot
      obtain ⟨j, hj⟩ := walk_on_cycle_self hC2 hcx p₂ hp2
      have hj_pos : 1 ≤ j := by
        cases j with
        | zero => simp [repeatList] at hj; exact absurd hj hp2ne
        | succ _ => omega
      have hu_in_cx : u ∈ Q.walkVertices x cx :=
        hcx_eq ▸ (hmem_rot u).mpr (mem_walkVertices_start Q u c)
      obtain ⟨r₁, r₂, hcx_sp, hr1, hr2⟩ := (mem_walkVertices_iff hcx.2.1).mp hu_in_cx
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hp2_sp : p₂ = r₁ ++ (r₂ ++ repeatList j' cx) := by
        rw [hj, repeatList_succ, hcx_sp, List.append_assoc]
      have hne_pre : p₁ ++ r₁ ≠ [] := by
        intro h
        have hp1_nil : p₁ = [] := (List.append_eq_nil_iff.mp h).1
        have hr1_nil : r₁ = [] := (List.append_eq_nil_iff.mp h).2
        subst hp1_nil; subst hr1_nil
        simp only [FinQuiver.IsWalk] at hp1; subst hp1
        exact hno_u p₂ p₃ (by simpa using hpeq) hp2ne hp2
      exact hno_u (p₁ ++ r₁) (r₂ ++ repeatList j' cx ++ p₃)
        (by rw [hpeq, hp2_sp]; simp [List.append_assoc]) hne_pre (isWalk_append hp1 hr1)

/-- Dual decomposition: under `CondC2 ∧ CondC4`, any walk ending at a cycle vertex `v` from
`u` with `¬ OnCycle u` decomposes as `p ++ repeatList k c` with `IsSimplePath u v p`. -/
lemma walk_to_cycle_decomp {Q : FinQuiver} (hC2 : Q.CondC2) (hC4 : Q.CondC4)
    {u v : Q.V} {c w : List Q.A} (hc : Q.IsSimpleCycle v c) (hu : ¬ Q.OnCycle u)
    (hw : Q.IsWalk u v w) :
    ∃ (k : ℕ) (p : List Q.A), w = p ++ repeatList k c ∧ Q.IsSimplePath u v p := by
  have huv : u ≠ v := fun h => hu (h ▸ ⟨c, hc⟩)
  -- Split `w` at the FIRST visit to `v`!
  have hfirst : ∀ (x : Q.V) (l : List Q.A), Q.IsWalk x v l →
      ∃ l₁ l₂ : List Q.A, l = l₁ ++ l₂ ∧ Q.IsWalk x v l₁ ∧ Q.IsWalk v v l₂ ∧
        ∀ q₁ q₂ : List Q.A, l₁ = q₁ ++ q₂ → q₂ ≠ [] → ¬ Q.IsWalk x v q₁ := by
    intro x l
    induction l generalizing x with
    | nil =>
      intro hl; exact ⟨[], [], rfl, hl, rfl, fun _ q₂ h hne _ =>
        hne (List.append_eq_nil_iff.mp h.symm).2⟩
    | cons a as ih =>
      intro hl
      by_cases hxv : x = v
      · subst hxv
        exact ⟨[], a :: as, rfl, rfl, hl, fun _ q₂ h hne _ =>
          hne (List.append_eq_nil_iff.mp h.symm).2⟩
      · obtain ⟨l₁, l₂, rfl, h1, h2, hmin⟩ := ih (Q.tgt a) hl.2
        refine ⟨a :: l₁, l₂, rfl, ⟨hl.1, h1⟩, h2, ?_⟩
        intro q₁ q₂ hq hq2ne hq1
        cases q₁ with
        | nil => exact hxv hq1
        | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at hq
          rcases hq with ⟨rfl, rfl⟩
          exact hmin bs q₂ rfl hq2ne hq1.2
  obtain ⟨p, w₂, rfl, hp, hw2, hno_v⟩ := hfirst u w hw
  obtain ⟨k, hk⟩ := walk_on_cycle_self hC2 hc w₂ hw2
  refine ⟨k, p, by rw [hk], ?_, hp, ?_⟩
  · rintro rfl; exact huv hp
  · by_contra hnd
    obtain ⟨x, p₁, p₂, p₃, hpeq, hp2ne, hp1, hp2, hp3⟩ := exists_cycle_of_not_nodup hp hnd
    obtain ⟨cx, hcx, _⟩ := exists_simpleCycle_at_of_closed_walk hp2ne hp2
    have hv_in_cx : v ∈ Q.walkVertices x cx := hC4 x v cx c p₃ hcx hc hp3
    obtain ⟨j, hj⟩ := walk_on_cycle_self hC2 hcx p₂ hp2
    have hj_pos : 1 ≤ j := by
      cases j with
      | zero => simp [repeatList] at hj; exact absurd hj hp2ne
      | succ _ => omega
    obtain ⟨r₁, r₂, hcx_sp, hr1, hr2⟩ := (mem_walkVertices_iff hcx.2.1).mp hv_in_cx
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hp2_sp : p₂ = r₁ ++ (r₂ ++ repeatList j' cx) := by
      rw [hj, repeatList_succ, hcx_sp, List.append_assoc]
    have hne_suf : r₂ ++ repeatList j' cx ++ p₃ ≠ [] := by
      intro h
      have hr2_nil : r₂ = [] := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
      have hp3_nil : p₃ = [] := (List.append_eq_nil_iff.mp h).2
      subst hr2_nil; subst hp3_nil
      have hxv : x = v := hp3
      subst hxv
      exact hno_v p₁ p₂ (by simpa using hpeq) hp2ne hp1
    exact hno_v (p₁ ++ r₁) (r₂ ++ repeatList j' cx ++ p₃)
      (by rw [hpeq, hp2_sp]; simp [List.append_assoc]) hne_suf (isWalk_append hp1 hr1)

end OMA.S_mo_159055.Proof
/-! ## Section 4: Question 2 Sufficiency (`IsRigidQuiver K Q → Adm K Q → Iso K Q` injective) -/

namespace OMA.S_mo_159055.Proof

open OMA.S_mo_159055

lemma arrowElem_mem_arrowIdeal (K : Type) [Field K] (Q : FinQuiver) (a : Q.A) :
    arrowElem K Q a ∈ arrowIdeal K Q :=
  TwoSidedIdeal.subset_span ⟨a, rfl⟩

/-- A standard quiver endomorphism with vertex permutation `σ` preserves the number of arrows
between any ordered pair of vertices `(u, v) ↦ (σ u, σ v)`. -/
lemma stdEndo_arrow_card_eq {K : Type} [Field K] {Q : FinQuiver}
    {Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q} (hΦ : IsStdQuiverEndo K Q Φ)
    {σ : Equiv.Perm Q.V} (hσ : ∀ v, Φ (vertexElem K Q v) = vertexElem K Q (σ v))
    (u v : Q.V) :
    Fintype.card { a : Q.A // Q.src a = u ∧ Q.tgt a = v } =
      Fintype.card { b : Q.A // Q.src b = σ u ∧ Q.tgt b = σ v } := by
  classical
  let Auv := { a : Q.A // Q.src a = u ∧ Q.tgt a = v }
  let Buv := { b : Q.A // Q.src b = σ u ∧ Q.tgt b = σ v }
  let emb : (Auv → K) →ₗ[K] PathAlgebra K Q :=
    { toFun := fun f => ∑ a : Auv, f a • arrowElem K Q a.1
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let proj : PathAlgebra K Q →ₗ[K] (Buv → K) :=
    { toFun := fun x b => coeff K Q (QWalk.arrow b.1) x
      map_add' := fun x y => by ext b; exact coeff_add K Q (QWalk.arrow b.1) x y
      map_smul' := fun c x => by ext b; exact coeff_smul K Q (QWalk.arrow b.1) c x }
  let T : (Auv → K) →ₗ[K] (Buv → K) := (proj.comp Φ.toLinearMap).comp emb
  have hemb_mem : ∀ f : Auv → K, emb f ∈ arrowIdeal K Q := fun f =>
    twoSidedIdeal_sum_mem _ _ _ fun a _ => by
      rw [Algebra.smul_def]
      exact TwoSidedIdeal.mul_mem_left _ _ _ (arrowElem_mem_arrowIdeal K Q a.1)
  have hemb_corner : ∀ f : Auv → K,
      vertexElem K Q u * emb f * vertexElem K Q v = emb f := fun f => by
    dsimp [emb]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    congr 1
    have h1 : Q.src a.1 = u := a.2.1
    have h2 : Q.tgt a.1 = v := a.2.2
    generalize a.1 = a0 at h1 h2 ⊢
    rw [← h1, vertexElem_src_mul_arrow, ← h2, arrow_mul_vertexElem_tgt]
  have hcoeff_emb : ∀ (f : Auv → K) (a : Auv),
      coeff K Q (QWalk.arrow a.1) (emb f) = f a := fun f a => by
    dsimp [emb]
    obtain ⟨l, hl⟩ := coeff_linear K Q (QWalk.arrow a.1)
    simp_rw [← hl, map_sum, map_smul, hl, ← walkElem_arrow, coeff_walkElem, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne
      have : QWalk.arrow a'.1 ≠ QWalk.arrow a.1 := fun h => by
        have h1 : [a'.1] = [a.1] := congr_arg QWalk.w h
        exact hne (Subtype.ext (List.cons.inj h1).1)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hΦ_corner : Φ (emb f) =
        vertexElem K Q (σ u) * Φ (emb f) * vertexElem K Q (σ v) := by
      have h1 := congr_arg Φ (hemb_corner f)
      simp only [map_mul, hσ] at h1
      exact h1.symm
    have hΦ_mem : Φ (emb f) ∈ arrowIdeal K Q := by
      have h1 := stdEndo_maps_arrowIdealPow hΦ 1 (emb f)
        (by rw [arrowIdealPow_one]; exact hemb_mem f)
      rwa [arrowIdealPow_one] at h1
    have hΦ_sq : Φ (emb f) ∈ arrowIdealPow K Q 2 := by
      rw [mem_arrowIdealPow_iff]
      intro p hp
      rcases p with ⟨pu, pv, pw, hpw⟩
      cases pw with
      | nil =>
        simp only [FinQuiver.IsWalk] at hpw; subst hpw
        exact mem_arrowIdeal_iff.mp hΦ_mem pu
      | cons b bs =>
        cases bs with
        | nil =>
          have hsrc : Q.src b = pu := hpw.1
          have htgt : Q.tgt b = pv := hpw.2
          have hpeq : (⟨pu, pv, [b], hpw⟩ : QWalk Q) = QWalk.arrow b :=
            QWalk.ext hsrc.symm htgt.symm rfl
          rw [hpeq, hΦ_corner, coeff_vertex_mul_mul_vertex]
          split_ifs with hb
          · exact congr_fun hf ⟨b, hb.1, hb.2⟩
          · rfl
        | cons _ _ => simp at hp
    have hsq : emb f ∈ arrowIdealPow K Q 2 := hΦ.2.2.2 (emb f) (hemb_mem f) hΦ_sq
    ext a
    rw [← hcoeff_emb f a]
    exact mem_arrowIdealPow_iff.mp hsq (QWalk.arrow a.1) (by simp [QWalk.arrow])
  have hT_surj : Function.Surjective T := by
    intro g
    let x : PathAlgebra K Q := ∑ b : Buv, g b • arrowElem K Q b.1
    have hx_mem : x ∈ arrowIdeal K Q :=
      twoSidedIdeal_sum_mem _ _ _ fun b _ => by
        rw [Algebra.smul_def]
        exact TwoSidedIdeal.mul_mem_left _ _ _ (arrowElem_mem_arrowIdeal K Q b.1)
    have hx_corner : vertexElem K Q (σ u) * x * vertexElem K Q (σ v) = x := by
      dsimp [x]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      congr 1
      have h1 : Q.src b.1 = σ u := b.2.1
      have h2 : Q.tgt b.1 = σ v := b.2.2
      generalize b.1 = b0 at h1 h2 ⊢
      rw [← h1, vertexElem_src_mul_arrow, ← h2, arrow_mul_vertexElem_tgt]
    have hcoeff_x : ∀ b : Buv, coeff K Q (QWalk.arrow b.1) x = g b := fun b => by
      dsimp [x]
      obtain ⟨l, hl⟩ := coeff_linear K Q (QWalk.arrow b.1)
      simp_rw [← hl, map_sum, map_smul, hl, ← walkElem_arrow, coeff_walkElem, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hne
        have : QWalk.arrow b'.1 ≠ QWalk.arrow b.1 := fun h => by
          have h1 : [b'.1] = [b.1] := congr_arg QWalk.w h
          exact hne (Subtype.ext (List.cons.inj h1).1)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ b) h
    obtain ⟨y, hyR, hΦy⟩ := hΦ.2.2.1 x hx_mem
    let y' : PathAlgebra K Q := vertexElem K Q u * y * vertexElem K Q v
    have hy'R : y' ∈ arrowIdeal K Q :=
      TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hyR)
    let f : Auv → K := fun a => coeff K Q (QWalk.arrow a.1) y'
    have hdiff : emb f - y' ∈ arrowIdealPow K Q 2 := by
      rw [mem_arrowIdealPow_iff]
      intro p hp
      rw [coeff_sub]
      rcases p with ⟨pu, pv, pw, hpw⟩
      cases pw with
      | nil =>
        simp only [FinQuiver.IsWalk] at hpw; subst hpw
        change coeff K Q (QWalk.nil pu) (emb f) - coeff K Q (QWalk.nil pu) y' = 0
        rw [mem_arrowIdeal_iff.mp (hemb_mem f) pu, mem_arrowIdeal_iff.mp hy'R pu, sub_self]
      | cons a as =>
        cases as with
        | nil =>
          have hpeq : (⟨pu, pv, [a], hpw⟩ : QWalk Q) = QWalk.arrow a :=
            QWalk.ext hpw.1.symm hpw.2.symm rfl
          rw [hpeq]
          by_cases ha : Q.src a = u ∧ Q.tgt a = v
          · rw [hcoeff_emb f ⟨a, ha⟩]; exact sub_self _
          · rw [← hemb_corner f, coeff_vertex_mul_mul_vertex]
            change (if Q.src a = u ∧ Q.tgt a = v then coeff K Q (QWalk.arrow a) (emb f) else 0) -
              coeff K Q (QWalk.arrow a) y' = 0
            rw [if_neg ha]
            dsimp [y']
            rw [coeff_vertex_mul_mul_vertex]
            change 0 - (if Q.src a = u ∧ Q.tgt a = v then coeff K Q (QWalk.arrow a) y else 0) = 0
            rw [if_neg ha, sub_self]
        | cons _ _ => simp at hp
    have hΦdiff : Φ (emb f) - x ∈ arrowIdealPow K Q 2 := by
      have h1 : Φ (emb f - y') ∈ arrowIdealPow K Q 2 :=
        stdEndo_maps_arrowIdealPow hΦ 2 (emb f - y') hdiff
      have h2 : Φ y' - x ∈ arrowIdealPow K Q 2 := by
        have heq : Φ y' - x =
            vertexElem K Q (σ u) * (Φ y - x) * vertexElem K Q (σ v) := by
          dsimp [y']
          rw [map_mul, map_mul, hσ, hσ, mul_sub, sub_mul, hx_corner]
        rw [heq]
        exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hΦy)
      have h3 : Φ (emb f) - x = Φ (emb f - y') + (Φ y' - x) := by
        rw [map_sub]; abel
      rw [h3]
      exact TwoSidedIdeal.add_mem _ h1 h2
    refine ⟨f, ?_⟩
    ext b
    have h0 := mem_arrowIdealPow_iff.mp hΦdiff (QWalk.arrow b.1) (by simp [QWalk.arrow])
    rw [coeff_sub, hcoeff_x b, sub_eq_zero] at h0
    exact h0
  let e : (Auv → K) ≃ₗ[K] (Buv → K) := LinearEquiv.ofBijective T ⟨hT_inj, hT_surj⟩
  have hfr := e.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hfr
  exact hfr

/-- Any standard quiver endomorphism's vertex permutation lifts to a `QuiverAut Q`. -/
lemma exists_quiverAut_of_stdEndo {K : Type} [Field K] {Q : FinQuiver}
    {Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q} (hΦ : IsStdQuiverEndo K Q Φ)
    {σ : Equiv.Perm Q.V} (hσ : ∀ v, Φ (vertexElem K Q v) = vertexElem K Q (σ v)) :
    ∃ τ : FinQuiver.QuiverAut Q, τ.vEquiv = σ := by
  classical
  have heq : ∀ u v : Q.V,
      Nonempty ({ a : Q.A // Q.src a = u ∧ Q.tgt a = v } ≃
        { b : Q.A // Q.src b = σ u ∧ Q.tgt b = σ v }) := fun u v =>
    ⟨Fintype.equivOfCardEq (stdEndo_arrow_card_eq hΦ hσ u v)⟩
  let e : ∀ u v : Q.V,
      { a : Q.A // Q.src a = u ∧ Q.tgt a = v } ≃
        { b : Q.A // Q.src b = σ u ∧ Q.tgt b = σ v } := fun u v => Classical.choice (heq u v)
  let fwd : Q.A → Q.A := fun a => (e (Q.src a) (Q.tgt a) ⟨a, rfl, rfl⟩).1
  let bwd : Q.A → Q.A := fun b =>
    ((e (σ.symm (Q.src b)) (σ.symm (Q.tgt b))).symm
      ⟨b, by simp, by simp⟩).1
  have hfwd_src : ∀ a, Q.src (fwd a) = σ (Q.src a) := fun a =>
    (e (Q.src a) (Q.tgt a) ⟨a, rfl, rfl⟩).2.1
  have hfwd_tgt : ∀ a, Q.tgt (fwd a) = σ (Q.tgt a) := fun a =>
    (e (Q.src a) (Q.tgt a) ⟨a, rfl, rfl⟩).2.2
  have hbwd_src : ∀ b, Q.src (bwd b) = σ.symm (Q.src b) := fun b =>
    ((e (σ.symm (Q.src b)) (σ.symm (Q.tgt b))).symm ⟨b, by simp, by simp⟩).2.1
  have hbwd_tgt : ∀ b, Q.tgt (bwd b) = σ.symm (Q.tgt b) := fun b =>
    ((e (σ.symm (Q.src b)) (σ.symm (Q.tgt b))).symm ⟨b, by simp, by simp⟩).2.2
  have hleft : Function.LeftInverse bwd fwd := by
    intro a
    dsimp [bwd, fwd]
    have hs : σ.symm (Q.src (e (Q.src a) (Q.tgt a) ⟨a, rfl, rfl⟩).1) = Q.src a := by
      rw [hfwd_src a, Equiv.symm_apply_apply]
    have ht : σ.symm (Q.tgt (e (Q.src a) (Q.tgt a) ⟨a, rfl, rfl⟩).1) = Q.tgt a := by
      rw [hfwd_tgt a, Equiv.symm_apply_apply]
    have hsub : ∀ {u₁ u₂ v₁ v₂ : Q.V} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (x : { b : Q.A // Q.src b = σ u₁ ∧ Q.tgt b = σ v₁ })
        (y : { b : Q.A // Q.src b = σ u₂ ∧ Q.tgt b = σ v₂ }),
        x.1 = y.1 → ((e u₁ v₁).symm x).1 = ((e u₂ v₂).symm y).1 := by
      rintro u _ v _ rfl rfl x y hxy
      rw [Subtype.ext hxy]
    rw [hsub hs ht _ (e (Q.src a) (Q.tgt a) ⟨a, rfl, rfl⟩) rfl, Equiv.symm_apply_apply]
  have hright : Function.RightInverse bwd fwd := by
    intro b
    dsimp [fwd, bwd]
    have hs : Q.src ((e (σ.symm (Q.src b)) (σ.symm (Q.tgt b))).symm ⟨b, by simp, by simp⟩).1 =
        σ.symm (Q.src b) := hbwd_src b
    have ht : Q.tgt ((e (σ.symm (Q.src b)) (σ.symm (Q.tgt b))).symm ⟨b, by simp, by simp⟩).1 =
        σ.symm (Q.tgt b) := hbwd_tgt b
    have hsub : ∀ {u₁ u₂ v₁ v₂ : Q.V} (hu : u₁ = u₂) (hv : v₁ = v₂)
        (x : { a : Q.A // Q.src a = u₁ ∧ Q.tgt a = v₁ })
        (y : { a : Q.A // Q.src a = u₂ ∧ Q.tgt a = v₂ }),
        x.1 = y.1 → (e u₁ v₁ x).1 = (e u₂ v₂ y).1 := by
      rintro u _ v _ rfl rfl x y hxy
      rw [Subtype.ext hxy]
    have h1 := hsub hs ht
      ⟨((e (σ.symm (Q.src b)) (σ.symm (Q.tgt b))).symm ⟨b, by simp, by simp⟩).1, rfl, rfl⟩
      ((e (σ.symm (Q.src b)) (σ.symm (Q.tgt b))).symm ⟨b, by simp, by simp⟩) rfl
    exact h1.trans (congr_arg Subtype.val (Equiv.apply_symm_apply _ _))
  exact ⟨⟨σ, ⟨fwd, bwd, hleft, hright⟩, hfwd_src, hfwd_tgt⟩, rfl⟩

/-- Under `CondC1`, any standard quiver endomorphism fixes both endpoints of every active arrow. -/
lemma stdEndo_fixes_active_endpoints {K : Type} [Field K] {Q : FinQuiver}
    (hC1 : Q.CondC1) {Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q}
    (hΦ : IsStdQuiverEndo K Q Φ) {a : Q.A} (ha : Q.IsActiveArrow a) :
    Φ (vertexElem K Q (Q.src a)) = vertexElem K Q (Q.src a) ∧
    Φ (vertexElem K Q (Q.tgt a)) = vertexElem K Q (Q.tgt a) := by
  obtain ⟨σ, hσ⟩ := hΦ.1
  obtain ⟨τ, rfl⟩ := exists_quiverAut_of_stdEndo hΦ hσ
  have hfix : τ.aEquiv a = a := hC1 τ a ha
  have hsrc : τ.vEquiv (Q.src a) = Q.src a := by rw [← τ.map_src a, hfix]
  have htgt : τ.vEquiv (Q.tgt a) = Q.tgt a := by rw [← τ.map_tgt a, hfix]
  exact ⟨by rw [hσ, hsrc], by rw [hσ, htgt]⟩

/-- Under `CondC1`, no active arrow has a distinct parallel arrow. -/
lemma no_parallel_active_arrows {Q : FinQuiver} (hC1 : Q.CondC1) {a b : Q.A}
    (ha : Q.IsActiveArrow a) (hsrc : Q.src b = Q.src a) (htgt : Q.tgt b = Q.tgt a) :
    b = a := by
  classical
  by_contra hne
  let τ : FinQuiver.QuiverAut Q :=
    { vEquiv := Equiv.refl Q.V
      aEquiv := Equiv.swap a b
      map_src := fun x => by
        by_cases h1 : x = a
        · subst h1; simp [Equiv.swap_apply_left, hsrc]
        · by_cases h2 : x = b
          · subst h2; simp [Equiv.swap_apply_right, hsrc]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      map_tgt := fun x => by
        by_cases h1 : x = a
        · subst h1; simp [Equiv.swap_apply_left, htgt]
        · by_cases h2 : x = b
          · subst h2; simp [Equiv.swap_apply_right, htgt]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2] }
  have hfix := hC1 τ a ha
  simp [τ, Equiv.swap_apply_left] at hfix
  exact hne hfix

/-- Under `CondC3`, no walk between two non-cycle vertices visits any cycle vertex. -/
lemma walk_no_cycle_vertex_between_non_cycle {Q : FinQuiver} (hC3 : Q.CondC3)
    {u v : Q.V} {w : List Q.A} (hu : ¬ Q.OnCycle u) (hv : ¬ Q.OnCycle v) (hw : Q.IsWalk u v w) :
    ∀ x ∈ Q.walkVertices u w, ¬ Q.OnCycle x := by
  intro x hx ⟨c, hc⟩
  obtain ⟨w₁, w₂, _, hw1, hw2⟩ := (mem_walkVertices_iff hw).mp hx
  have hu_out : u ∉ Q.walkVertices x c := fun h => by
    obtain ⟨_, _, _, _, _, hrot, _⟩ := rotate_simpleCycle hc h
    exact hu ⟨_, hrot⟩
  have hv_out : v ∉ Q.walkVertices x c := fun h => by
    obtain ⟨_, _, _, _, _, hrot, _⟩ := rotate_simpleCycle hc h
    exact hv ⟨_, hrot⟩
  have henter : ∃ a : Q.A, Q.src a ∉ Q.walkVertices x c ∧ Q.tgt a ∈ Q.walkVertices x c := by
    have haux : ∀ (z : Q.V) (l : List Q.A), Q.IsWalk z x l → z ∉ Q.walkVertices x c →
        ∃ a : Q.A, Q.src a ∉ Q.walkVertices x c ∧ Q.tgt a ∈ Q.walkVertices x c := by
      intro z l
      induction l generalizing z with
      | nil =>
        intro hl hz; simp only [FinQuiver.IsWalk] at hl; subst hl
        exact absurd (mem_walkVertices_start Q z c) hz
      | cons a as ih =>
        intro hl hz
        by_cases ht : Q.tgt a ∈ Q.walkVertices x c
        · exact ⟨a, hl.1.symm ▸ hz, ht⟩
        · exact ih (Q.tgt a) hl.2 ht
    exact haux u w₁ hw1 hu_out
  have hleave : ∃ b : Q.A, Q.src b ∈ Q.walkVertices x c ∧ Q.tgt b ∉ Q.walkVertices x c := by
    have haux : ∀ (z : Q.V) (l : List Q.A), Q.IsWalk x z l → z ∉ Q.walkVertices x c →
        ∃ b : Q.A, Q.src b ∈ Q.walkVertices x c ∧ Q.tgt b ∉ Q.walkVertices x c := by
      intro z l
      induction l using List.reverseRecOn generalizing z with
      | nil =>
        intro hl hz; simp only [FinQuiver.IsWalk] at hl; subst hl
        exact absurd (mem_walkVertices_start Q x c) hz
      | append_singleton as b ih =>
        intro hl hz
        obtain ⟨y, hy1, hy2⟩ := isWalk_append_iff.mp hl
        have hbs : Q.src b = y := hy2.1
        have hbt : Q.tgt b = z := hy2.2
        by_cases hy : y ∈ Q.walkVertices x c
        · exact ⟨b, hbs.symm ▸ hy, hbt.symm ▸ hz⟩
        · exact ih y hy1 hy
    exact haux v w₂ hw2 hv_out
  exact hC3 x c hc ⟨henter, hleave⟩

/-- Under `IsRigidQuiver K Q`, every active arrow `a` between two non-cycle vertices has
`Φ a = c_a • a` (with `c_a ≠ 0`, and `c_a = 1` when `|K| = 2`). -/
lemma stdEndo_active_arrow_non_cycle {K : Type} [Field K] {Q : FinQuiver}
    (hR : IsRigidQuiver K Q) {Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q}
    (hΦ : IsStdQuiverEndo K Q Φ) {a : Q.A} (ha : Q.IsActiveArrow a)
    (hu : ¬ Q.OnCycle (Q.src a)) (hv : ¬ Q.OnCycle (Q.tgt a)) :
    ∃ c : K, c ≠ 0 ∧ Φ (arrowElem K Q a) = c • arrowElem K Q a := by
  obtain ⟨hC1, _, hC3, _, hC5, hC5F2⟩ := hR
  have hfix := stdEndo_fixes_active_endpoints hC1 hΦ ha
  have hcorner : Φ (arrowElem K Q a) =
      vertexElem K Q (Q.src a) * Φ (arrowElem K Q a) * vertexElem K Q (Q.tgt a) := by
    have h1 : vertexElem K Q (Q.src a) * arrowElem K Q a * vertexElem K Q (Q.tgt a) =
        arrowElem K Q a := by
      rw [vertexElem_src_mul_arrow, arrow_mul_vertexElem_tgt]
    have h2 := congr_arg Φ h1
    simp only [map_mul, hfix.1, hfix.2] at h2
    exact h2.symm
  have hmemR : Φ (arrowElem K Q a) ∈ arrowIdeal K Q := hΦ.2.1 a
  let c : K := coeff K Q (QWalk.arrow a) (Φ (arrowElem K Q a))
  have hno_long : ∀ p : QWalk Q, p.u = Q.src a → p.v = Q.tgt a → 2 ≤ p.w.length → False := by
    intro p hpu hpv hlen
    have hpw : Q.IsWalk (Q.src a) (Q.tgt a) p.w := by have h := p.hw; rwa [hpu, hpv] at h
    have hsimp : Q.IsSimplePath (Q.src a) (Q.tgt a) p.w :=
      (walk_no_cycle_is_simple hC3 hpw (by rintro h; simp [h] at hlen) hu hv).1
    have hact : Q.IsActiveSimplePath (Q.src a) (Q.tgt a) p.w :=
      ⟨hsimp, fun b hb => isActiveArrow_of_walk_len_ge_two hlen hpw hb⟩
    by_cases hK : ∃ d : K, d ≠ 0 ∧ d ≠ 1
    · have hne_uv : Q.src a ≠ Q.tgt a := fun h =>
        hu ⟨[a], List.cons_ne_nil _ _, ⟨rfl, h.symm⟩, by simp [FinQuiver.walkVertices]⟩
      have ha_sp : Q.IsActiveSimplePath (Q.src a) (Q.tgt a) [a] :=
        ⟨⟨List.cons_ne_nil _ _, ⟨rfl, rfl⟩, by simp [FinQuiver.walkVertices, hne_uv]⟩,
          fun b hb => by simp at hb; subst hb; exact ha⟩
      have heq := hC5 hK (Q.src a) (Q.tgt a) p.w [a] hact ha_sp
      simp [heq] at hlen
    · have hF2 : ∀ d : K, d = 0 ∨ d = 1 := by
        intro d; by_contra h; push Not at h; exact hK ⟨d, h.1, h.2⟩
      have hlt := (hC5F2 hF2).1 a p.w ha hact
      omega
  have heq : Φ (arrowElem K Q a) = c • arrowElem K Q a := by
    apply eq_iff_coeff_eq.mpr
    intro p
    rw [coeff_smul]
    conv_rhs => rw [← walkElem_arrow, coeff_walkElem]
    by_cases hp : p = QWalk.arrow a
    · subst hp
      change c = c * if QWalk.arrow a = QWalk.arrow a then 1 else 0
      simp
    · rw [if_neg (Ne.symm hp), mul_zero]
      rw [hcorner, coeff_vertex_mul_mul_vertex]
      split_ifs with huv
      · rcases p with ⟨pu, pv, pw, hpw⟩
        cases pw with
        | nil =>
          simp only [FinQuiver.IsWalk] at hpw; subst hpw
          exact mem_arrowIdeal_iff.mp hmemR pu
        | cons b bs =>
          cases bs with
          | nil =>
            have hsrc : Q.src b = Q.src a := hpw.1.trans huv.1
            have htgt : Q.tgt b = Q.tgt a := hpw.2.trans huv.2
            have hba : b = a := no_parallel_active_arrows hC1 ha hsrc htgt
            subst b
            exact False.elim (hp (QWalk.ext huv.1 huv.2 rfl))
          | cons _ _ => exact False.elim (hno_long ⟨pu, pv, _, hpw⟩ huv.1 huv.2 (by simp))
      · rfl
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0 : Φ (arrowElem K Q a) = 0 := by rw [heq, hc0, zero_smul]
    have hmem2 : arrowElem K Q a ∈ arrowIdealPow K Q 2 :=
      hΦ.2.2.2 (arrowElem K Q a) (arrowElem_mem_arrowIdeal K Q a)
        (by rw [h0]; exact TwoSidedIdeal.zero_mem _)
    have h1 := mem_arrowIdealPow_iff.mp hmem2 (QWalk.arrow a) (by simp [QWalk.arrow])
    rw [← walkElem_arrow, coeff_walkElem, if_pos rfl] at h1
    exact one_ne_zero h1
  exact ⟨c, hc_ne, heq⟩

/-- Repeated cycle walk element `C^k` as a `walkElem`. -/
lemma walkElem_repeatList {K : Type} [Field K] {Q : FinQuiver} {u : Q.V} {c : List Q.A}
    (hc : Q.IsWalk u u c) (k : ℕ) :
    walkElem K Q ⟨u, u, repeatList k c, isWalk_repeatList hc k⟩ =
      vertexElem K Q u * (walkElem K Q ⟨u, u, c, hc⟩) ^ k := by
  induction k with
  | zero =>
    simp [repeatList, walkElem]
  | succ k ih =>
    have hmul := walkElem_mul_walkElem K Q ⟨u, u, c, hc⟩
      ⟨u, u, repeatList k c, isWalk_repeatList hc k⟩
    rw [dif_pos rfl] at hmul
    have heq : (⟨u, u, repeatList (k + 1) c, isWalk_repeatList hc (k + 1)⟩ : QWalk Q) =
        (⟨u, u, c, hc⟩ : QWalk Q).comp ⟨u, u, repeatList k c, isWalk_repeatList hc k⟩ rfl :=
      QWalk.ext rfl rfl rfl
    rw [heq, ← hmul, ih, pow_succ']
    have hleft : walkElem K Q ⟨u, u, c, hc⟩ * vertexElem K Q u =
        walkElem K Q ⟨u, u, c, hc⟩ := walkElem_mul_tgt K Q ⟨u, u, c, hc⟩
    have hsrc : vertexElem K Q u * walkElem K Q ⟨u, u, c, hc⟩ =
        walkElem K Q ⟨u, u, c, hc⟩ := by
      simp only [walkElem, ← mul_assoc, vertexElem_mul_self]
    calc walkElem K Q ⟨u, u, c, hc⟩ * (vertexElem K Q u * walkElem K Q ⟨u, u, c, hc⟩ ^ k)
        = (walkElem K Q ⟨u, u, c, hc⟩ * vertexElem K Q u) * walkElem K Q ⟨u, u, c, hc⟩ ^ k :=
            (mul_assoc _ _ _).symm
      _ = walkElem K Q ⟨u, u, c, hc⟩ * walkElem K Q ⟨u, u, c, hc⟩ ^ k := by rw [hleft]
      _ = vertexElem K Q u * (walkElem K Q ⟨u, u, c, hc⟩ * walkElem K Q ⟨u, u, c, hc⟩ ^ k) := by
            rw [← mul_assoc, hsrc]

/-- Left geometric-series unit lemma: if `I` contains `R_Q^m`, `C ∈ R_Q` satisfies
`e_u * C = C = C * e_u`, `e_u * P₀ = P₀`, and `y = ∑_{k ∈ s} α k • (e_u * C^k * P₀) ∈ I`
with `k₀ ∈ s` minimal and `α k₀ ≠ 0`, then `e_u * C^{k₀} * P₀ ∈ I`. -/
lemma cycle_left_monomial_mem {K : Type} [Field K] {Q : FinQuiver}
    {I : TwoSidedIdeal (PathAlgebra K Q)} {m : ℕ} (hm : arrowIdealPow K Q m ≤ I)
    {u : Q.V} {C P₀ : PathAlgebra K Q} (hCR : C ∈ arrowIdeal K Q)
    (hCe_l : vertexElem K Q u * C = C)
    (hCe_r : C * vertexElem K Q u = C)
    (s : Finset ℕ) (α : ℕ → K) (k₀ : ℕ) (hk₀_mem : k₀ ∈ s) (hk₀_min : ∀ k ∈ s, k₀ ≤ k)
    (hα₀ : α k₀ ≠ 0) (hy : (∑ k ∈ s, α k • (vertexElem K Q u * C ^ k * P₀)) ∈ I) :
    vertexElem K Q u * C ^ k₀ * P₀ ∈ I := by
  classical
  have hCe_pow_l : ∀ j : ℕ, 1 ≤ j → vertexElem K Q u * C ^ j = C ^ j := by
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ', ← mul_assoc, hCe_l]
  have hCe_pow_r : ∀ j : ℕ, 1 ≤ j → C ^ j * vertexElem K Q u = C ^ j := by
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ, mul_assoc, hCe_r]
  let W : PathAlgebra K Q := vertexElem K Q u * C ^ k₀ * P₀
  let r : PathAlgebra K Q :=
    ∑ k ∈ s.erase k₀, ((α k₀)⁻¹ * α k) • C ^ (k - k₀)
  have hrR : r ∈ arrowIdeal K Q := by
    refine twoSidedIdeal_sum_mem _ _ _ fun k hk => ?_
    have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    have hk_in : k ∈ s := (Finset.mem_erase.mp hk).2
    have hpos : 1 ≤ k - k₀ := by have := hk₀_min k hk_in; omega
    obtain ⟨d, hd⟩ : ∃ d, k - k₀ = d + 1 := ⟨k - k₀ - 1, by omega⟩
    rw [hd, pow_succ, Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hCR)
  have hy_eq : (α k₀)⁻¹ • (∑ k ∈ s, α k • (vertexElem K Q u * C ^ k * P₀)) = (1 + r) * W := by
    rw [Finset.smul_sum, ← Finset.add_sum_erase s _ hk₀_mem, add_mul, one_mul, Finset.sum_mul]
    congr 1
    · rw [smul_smul, inv_mul_cancel₀ hα₀, one_smul]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      have hk_in : k ∈ s := (Finset.mem_erase.mp hk).2
      have hle : k₀ ≤ k := hk₀_min k hk_in
      have hpos : 1 ≤ k - k₀ := by omega
      rw [smul_smul, Algebra.smul_mul_assoc]
      congr 1
      dsimp [W]
      rw [← mul_assoc (C ^ (k - k₀)), ← mul_assoc (C ^ (k - k₀)),
        hCe_pow_r (k - k₀) hpos, ← pow_add, Nat.sub_add_cancel hle,
        hCe_pow_l k (by omega)]
  have hgeom : (∑ t ∈ Finset.range m, (-r) ^ t) * (1 + r) = 1 - (-r) ^ m := by
    have h := geom_sum_mul_neg (-r) m
    have h1 : (1 : PathAlgebra K Q) - (-r) = 1 + r := by abel
    rwa [h1] at h
  have hrm : (-r) ^ m ∈ I := by
    apply hm
    have hpow : ∀ n : ℕ, (-r) ^ n ∈ arrowIdealPow K Q n := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact trivial
      | succ n ihn =>
        rw [pow_succ]
        have h1 : -r ∈ arrowIdeal K Q := TwoSidedIdeal.neg_mem _ hrR
        exact TwoSidedIdeal.subset_span ⟨(-r) ^ n, ihn, -r, h1, rfl⟩
    exact hpow m
  have h1 : (∑ t ∈ Finset.range m, (-r) ^ t) * ((1 + r) * W) ∈ I := by
    rw [← hy_eq, Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hy)
  have h2 : W = (∑ t ∈ Finset.range m, (-r) ^ t) * ((1 + r) * W) + (-r) ^ m * W := by
    rw [← mul_assoc, hgeom, sub_mul, one_mul]; abel
  change W ∈ I
  rw [h2]
  exact TwoSidedIdeal.add_mem _ h1 (TwoSidedIdeal.mul_mem_right _ _ _ hrm)

/-- Right geometric-series unit lemma (symmetric dual of `cycle_left_monomial_mem`). -/
lemma cycle_right_monomial_mem {K : Type} [Field K] {Q : FinQuiver}
    {I : TwoSidedIdeal (PathAlgebra K Q)} {m : ℕ} (hm : arrowIdealPow K Q m ≤ I)
    {v : Q.V} {C P₀ : PathAlgebra K Q} (hCR : C ∈ arrowIdeal K Q)
    (hCe_l : vertexElem K Q v * C = C)
    (hCe_r : C * vertexElem K Q v = C)
    (s : Finset ℕ) (α : ℕ → K) (k₀ : ℕ) (hk₀_mem : k₀ ∈ s) (hk₀_min : ∀ k ∈ s, k₀ ≤ k)
    (hα₀ : α k₀ ≠ 0) (hy : (∑ k ∈ s, α k • (P₀ * (vertexElem K Q v * C ^ k))) ∈ I) :
    P₀ * (vertexElem K Q v * C ^ k₀) ∈ I := by
  classical
  have hCe_pow_l : ∀ j : ℕ, 1 ≤ j → vertexElem K Q v * C ^ j = C ^ j := by
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ', ← mul_assoc, hCe_l]
  have hCe_pow_r : ∀ j : ℕ, 1 ≤ j → C ^ j * vertexElem K Q v = C ^ j := by
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ, mul_assoc, hCe_r]
  let W : PathAlgebra K Q := P₀ * (vertexElem K Q v * C ^ k₀)
  let r : PathAlgebra K Q :=
    ∑ k ∈ s.erase k₀, ((α k₀)⁻¹ * α k) • C ^ (k - k₀)
  have hrR : r ∈ arrowIdeal K Q := by
    refine twoSidedIdeal_sum_mem _ _ _ fun k hk => ?_
    have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    have hk_in : k ∈ s := (Finset.mem_erase.mp hk).2
    have hpos : 1 ≤ k - k₀ := by have := hk₀_min k hk_in; omega
    obtain ⟨d, hd⟩ : ∃ d, k - k₀ = d + 1 := ⟨k - k₀ - 1, by omega⟩
    rw [hd, pow_succ, Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hCR)
  have hy_eq : (α k₀)⁻¹ • (∑ k ∈ s, α k • (P₀ * (vertexElem K Q v * C ^ k))) = W * (1 + r) := by
    rw [Finset.smul_sum, ← Finset.add_sum_erase s _ hk₀_mem, mul_add, mul_one, Finset.mul_sum]
    congr 1
    · rw [smul_smul, inv_mul_cancel₀ hα₀, one_smul]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      have hk_in : k ∈ s := (Finset.mem_erase.mp hk).2
      have hle : k₀ ≤ k := hk₀_min k hk_in
      have hpos : 1 ≤ k - k₀ := by omega
      rw [smul_smul, Algebra.mul_smul_comm]
      congr 1
      dsimp [W]
      rw [mul_assoc P₀, mul_assoc (vertexElem K Q v), ← pow_add,
        Nat.add_sub_cancel' hle]
  have hcomm_r : ∀ t : ℕ, (1 + r) * (-r) ^ t = (-r) ^ t * (1 + r) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      calc (1 + r) * (-r) ^ (t + 1)
          = ((1 + r) * (-r) ^ t) * (-r) := by rw [pow_succ, mul_assoc]
        _ = ((-r) ^ t * (1 + r)) * (-r) := by rw [iht]
        _ = (-r) ^ t * ((1 + r) * (-r)) := mul_assoc _ _ _
        _ = (-r) ^ t * ((-r) * (1 + r)) := by
              have h1 : (1 + r) * (-r) = (-r) * (1 + r) := by
                rw [add_mul, mul_add, one_mul, mul_one]
                congr 1
                have hl : r * (-r) = -(r * r) := eq_neg_of_add_eq_zero_left
                  (by rw [← mul_add, neg_add_cancel, mul_zero])
                have hr : (-r) * r = -(r * r) := eq_neg_of_add_eq_zero_left
                  (by rw [← add_mul, neg_add_cancel, zero_mul])
                rw [hl, hr]
              rw [h1]
        _ = (-r) ^ (t + 1) * (1 + r) := by rw [← mul_assoc, ← pow_succ]
  have hgeom : (1 + r) * (∑ t ∈ Finset.range m, (-r) ^ t) = 1 - (-r) ^ m := by
    have hcomm : (1 + r) * (∑ t ∈ Finset.range m, (-r) ^ t) =
        (∑ t ∈ Finset.range m, (-r) ^ t) * (1 + r) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => hcomm_r t
    rw [hcomm]
    have h := geom_sum_mul_neg (-r) m
    have h1 : (1 : PathAlgebra K Q) - (-r) = 1 + r := by abel
    rwa [h1] at h
  have hrm : (-r) ^ m ∈ I := by
    apply hm
    have hpow : ∀ n : ℕ, (-r) ^ n ∈ arrowIdealPow K Q n := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact trivial
      | succ n ihn =>
        rw [pow_succ]
        have h1 : -r ∈ arrowIdeal K Q := TwoSidedIdeal.neg_mem _ hrR
        exact TwoSidedIdeal.subset_span ⟨(-r) ^ n, ihn, -r, h1, rfl⟩
    exact hpow m
  have h1 : (W * (1 + r)) * (∑ t ∈ Finset.range m, (-r) ^ t) ∈ I := by
    rw [← hy_eq, Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hy)
  have h2 : W = (W * (1 + r)) * (∑ t ∈ Finset.range m, (-r) ^ t) + W * (-r) ^ m := by
    rw [mul_assoc, hgeom, mul_sub, mul_one]; abel
  change W ∈ I
  rw [h2]
  exact TwoSidedIdeal.add_mem _ h1 (TwoSidedIdeal.mul_mem_left _ _ _ hrm)

/-- Under `IsRigidQuiver K Q`, every standard quiver endomorphism maps every admissible ideal
into itself. -/
lemma stdEndo_maps_adm_to_self {K : Type} [Field K] {Q : FinQuiver} (hR : IsRigidQuiver K Q)
    (I : Adm K Q) {Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q} (hΦ : IsStdQuiverEndo K Q Φ) :
    ∀ x ∈ I.1, Φ x ∈ I.1 := by
  classical
  have ⟨hC1, hC2, hC3, hC4, hC5, hC5F2⟩ := hR
  obtain ⟨hI_le, m, _, hmI⟩ := I.2
  have hcorner_mem : ∀ (u v : Q.V) (y : PathAlgebra K Q),
      y ∈ I.1 → y = vertexElem K Q u * y * vertexElem K Q v → Φ y ∈ I.1 := by
    intro u v y hyI hy_corner
    by_cases hy0 : y = 0
    · rw [hy0, map_zero]; exact TwoSidedIdeal.zero_mem _
    have hsupp_ne : ((pathAlgEquiv K Q y).support).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hy0
      apply eq_iff_coeff_eq.mpr; intro p
      rw [coeff_zero]
      have : p ∉ (pathAlgEquiv K Q y).support := hemp ▸ Finset.notMem_empty p
      exact Finsupp.notMem_support_iff.mp this
    have hsupp_props : ∀ p ∈ (pathAlgEquiv K Q y).support,
        p.u = u ∧ p.v = v ∧ 2 ≤ p.w.length := by
      intro p hp
      have hne : coeff K Q p y ≠ 0 := Finsupp.mem_support_iff.mp hp
      have huv : p.u = u ∧ p.v = v := by
        by_contra h
        have h0 : coeff K Q p y = 0 := by
          rw [hy_corner, coeff_vertex_mul_mul_vertex, if_neg h]
        exact hne h0
      have hlen : 2 ≤ p.w.length := by
        by_contra hlt
        exact hne (mem_arrowIdealPow_iff.mp (hI_le hyI) p (Nat.lt_of_not_ge hlt))
      exact ⟨huv.1, huv.2, hlen⟩
    -- Obtain a witness walk `p_wit` of length ≥ 2 from `u` to `v`, fixing `e_u` and `e_v`.
    have ⟨p_wit, hp_wit⟩ := hsupp_ne
    obtain ⟨hwit_u, hwit_v, hwit_len⟩ := hsupp_props p_wit hp_wit
    have hfix_u : Φ (vertexElem K Q u) = vertexElem K Q u := by
      rcases p_wit with ⟨pu, pv, pw, hpw⟩
      cases pw with
      | nil => simp at hwit_len
      | cons a as =>
        have ha : Q.IsActiveArrow a :=
          isActiveArrow_of_walk_len_ge_two hwit_len hpw (List.mem_cons_self ..)
        have hsrc : Q.src a = u := hpw.1.trans hwit_u
        rw [← hsrc]
        exact (stdEndo_fixes_active_endpoints hC1 hΦ ha).1
    have hfix_v : Φ (vertexElem K Q v) = vertexElem K Q v := by
      rcases p_wit with ⟨pu, pv, pw, hpw⟩
      have hne : pw ≠ [] := by rintro rfl; simp at hwit_len
      rcases List.eq_nil_or_concat pw with rfl | ⟨init, a, rfl⟩
      · exact absurd rfl hne
      have hpw' : Q.IsWalk pu pv (init ++ [a]) := by rwa [List.concat_eq_append] at hpw
      have hlen' : 2 ≤ (init ++ [a]).length := by simpa [List.concat_eq_append] using hwit_len
      have ha : Q.IsActiveArrow a :=
        isActiveArrow_of_walk_len_ge_two hlen' hpw' (List.mem_append_right _ (by simp))
      obtain ⟨z, _, hza⟩ := isWalk_append_iff.mp hpw'
      have htgt : Q.tgt a = v := hza.2.trans hwit_v
      rw [← htgt]
      exact (stdEndo_fixes_active_endpoints hC1 hΦ ha).2
    -- Helper: uniqueness of active simple paths when `OnCycle u ∨ OnCycle v` or `|K| ≥ 3`.
    have huniq_cyc : (Q.OnCycle u ∨ Q.OnCycle v) → ∀ w₁ w₂ : List Q.A,
        Q.IsActiveSimplePath u v w₁ → Q.IsActiveSimplePath u v w₂ → w₁ = w₂ := by
      intro hcyc w₁ w₂ h1 h2
      by_cases hK : ∃ c : K, c ≠ 0 ∧ c ≠ 1
      · exact hC5 hK u v w₁ w₂ h1 h2
      · have hF2 : ∀ c : K, c = 0 ∨ c = 1 := by
          intro c; by_contra h; push Not at h; exact hK ⟨c, h.1, h.2⟩
        exact (hC5F2 hF2).2 u v w₁ w₂ hcyc h1 h2
    -- Case split on `OnCycle u` and `OnCycle v`.
    by_cases hcu : Q.OnCycle u
    · -- Case 2: `OnCycle u`.
      obtain ⟨c, hc⟩ := hcu
      let C : PathAlgebra K Q := walkElem K Q ⟨u, u, c, hc.2.1⟩
      have hCR : C ∈ arrowIdeal K Q := by
        rw [← arrowIdealPow_one]
        exact walkElem_mem_arrowIdealPow 1 ⟨u, u, c, hc.2.1⟩ (List.length_pos_of_ne_nil hc.1)
      have hCe_l : vertexElem K Q u * C = C := by
        simp only [C, walkElem, ← mul_assoc, vertexElem_mul_self]
      have hCe_r : C * vertexElem K Q u = C := walkElem_mul_tgt K Q ⟨u, u, c, hc.2.1⟩
      have hCe_pow_l : ∀ j : ℕ, 1 ≤ j → vertexElem K Q u * C ^ j = C ^ j := by
        intro j hj
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ', ← mul_assoc, hCe_l]
      have hCe_pow_r : ∀ j : ℕ, 1 ≤ j → C ^ j * vertexElem K Q u = C ^ j := by
        intro j hj
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ, mul_assoc, hCe_r]
      -- Find the unique tail `p₀` (either `[]` when `u = v`, or the unique active simple path).
      have htail : ∃ (p₀ : List Q.A) (hp₀ : Q.IsWalk u v p₀),
          ∀ (w : List Q.A), Q.IsWalk u v w → (u = v → w ≠ []) →
            ∃ k : ℕ, w = repeatList k c ++ p₀ := by
        by_cases huv : u = v
        · subst huv
          refine ⟨[], rfl, fun w hw _ => ?_⟩
          obtain ⟨k, hk⟩ := walk_on_cycle_self hC2 hc w hw
          exact ⟨k, by simpa using hk⟩
        · obtain ⟨_, p₀, _, hsp⟩ :=
            walk_from_cycle_decomp hC2 hC4 hc (hwit_u ▸ hwit_v ▸ p_wit.hw)
          have hp₀_sp : Q.IsSimplePath u v p₀ := by
            rcases hsp with ⟨_, h⟩ | h
            · exact absurd h huv
            · exact h
          have hp₀_act : Q.IsActiveSimplePath u v p₀ :=
            ⟨hp₀_sp, fun a ha => isActiveArrow_of_walk_len_ge_two
              (by rw [List.length_append]; have := List.length_pos_of_ne_nil hc.1;
                  have := List.length_pos_of_ne_nil hp₀_sp.1; omega)
              (isWalk_append hc.2.1 hp₀_sp.2.1) (List.mem_append_right _ ha)⟩
          refine ⟨p₀, hp₀_sp.2.1, fun w hw _ => ?_⟩
          obtain ⟨k, q, hqeq, hq⟩ := walk_from_cycle_decomp hC2 hC4 hc hw
          have hq_sp : Q.IsSimplePath u v q := by
            rcases hq with ⟨_, h⟩ | h
            · exact absurd h huv
            · exact h
          have hq_act : Q.IsActiveSimplePath u v q :=
            ⟨hq_sp, fun a ha => isActiveArrow_of_walk_len_ge_two
              (by rw [List.length_append]; have := List.length_pos_of_ne_nil hc.1;
                  have := List.length_pos_of_ne_nil hq_sp.1; omega)
              (isWalk_append hc.2.1 hq_sp.2.1) (List.mem_append_right _ ha)⟩
          have heq : q = p₀ := huniq_cyc (Or.inl ⟨c, hc⟩) q p₀ hq_act hp₀_act
          exact ⟨k, heq ▸ hqeq⟩
      obtain ⟨p₀, hp₀, hwalk_form⟩ := htail
      let P₀ : PathAlgebra K Q := walkElem K Q ⟨u, v, p₀, hp₀⟩
      have heP : vertexElem K Q u * P₀ = P₀ := by
        simp only [P₀, walkElem, ← mul_assoc, vertexElem_mul_self]
      have hwalk_eq : ∀ (k : ℕ),
          walkElem K Q ⟨u, v, repeatList k c ++ p₀,
            isWalk_append (isWalk_repeatList hc.2.1 k) hp₀⟩ =
            vertexElem K Q u * C ^ k * P₀ := by
        intro k
        have hm := walkElem_mul_walkElem K Q
          ⟨u, u, repeatList k c, isWalk_repeatList hc.2.1 k⟩ ⟨u, v, p₀, hp₀⟩
        rw [dif_pos rfl] at hm
        have heq : (⟨u, v, repeatList k c ++ p₀,
            isWalk_append (isWalk_repeatList hc.2.1 k) hp₀⟩ : QWalk Q) =
            (⟨u, u, repeatList k c, isWalk_repeatList hc.2.1 k⟩ : QWalk Q).comp
              ⟨u, v, p₀, hp₀⟩ rfl := QWalk.ext rfl rfl rfl
        rw [heq, ← hm, walkElem_repeatList hc.2.1 k]
      -- Express `Φ C = A * C` with `A * C = C * A` and `e_u * A = A = A * e_u`.
      have hΦC_form : ∃ A : PathAlgebra K Q, Φ C = A * C ∧ A * C = C * A := by
        have hΦCR : Φ C ∈ arrowIdeal K Q := by
          have h1 := stdEndo_maps_arrowIdealPow hΦ 1 C (by rw [arrowIdealPow_one]; exact hCR)
          rwa [arrowIdealPow_one] at h1
        have hΦC_corner : Φ C = vertexElem K Q u * Φ C * vertexElem K Q u := by
          have h1 : vertexElem K Q u * C * vertexElem K Q u = C := by rw [hCe_l, hCe_r]
          have h2 := congr_arg Φ h1
          simp only [map_mul, hfix_u] at h2
          exact h2.symm
        let f : QWalk Q → ℕ := fun p => p.w.length / c.length
        let sC : Finset ℕ := ((pathAlgEquiv K Q (Φ C)).support).image f
        have hterm : ∀ p ∈ (pathAlgEquiv K Q (Φ C)).support,
            ∃ j : ℕ, 1 ≤ j ∧ p = ⟨u, u, repeatList j c, isWalk_repeatList hc.2.1 j⟩ := by
          intro p hp
          have hne : coeff K Q p (Φ C) ≠ 0 := Finsupp.mem_support_iff.mp hp
          have huv : p.u = u ∧ p.v = u := by
            by_contra h
            exact hne (by rw [hΦC_corner, coeff_vertex_mul_mul_vertex, if_neg h])
          have hpw : Q.IsWalk u u p.w := by have h := p.hw; rwa [huv.1, huv.2] at h
          obtain ⟨j, hj⟩ := walk_on_cycle_self hC2 hc p.w hpw
          have hj_pos : 1 ≤ j := by
            cases j with
            | zero =>
              simp only [repeatList] at hj
              have hpeq : p = QWalk.nil u := QWalk.ext huv.1 huv.2 hj
              rw [hpeq] at hne
              exact absurd (mem_arrowIdeal_iff.mp hΦCR u) hne
            | succ _ => omega
          exact ⟨j, hj_pos, QWalk.ext huv.1 huv.2 hj⟩
        let A : PathAlgebra K Q :=
          ∑ p ∈ (pathAlgEquiv K Q (Φ C)).support,
            coeff K Q p (Φ C) • (vertexElem K Q u * C ^ (p.w.length / c.length - 1))
        have hAC_comm : A * C = C * A := by
          dsimp [A]
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
          congr 1
          rw [mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, hCe_l, ← mul_assoc, hCe_r]
        have hΦC_eq : Φ C = A * C := by
          conv_lhs => rw [eq_sum_coeff_walkElem (Φ C)]
          dsimp [A]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨j, hj_pos, hpeq⟩ := hterm p hp
          have hdiv : p.w.length / c.length = j := by
            rw [hpeq, repeatList_length]
            exact Nat.mul_div_cancel j (List.length_pos_of_ne_nil hc.1)
          rw [hdiv, Algebra.smul_mul_assoc]
          congr 1
          rw [hpeq, walkElem_repeatList hc.2.1 j]
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          change vertexElem K Q u * C ^ (j' + 1) = vertexElem K Q u * C ^ (j' + 1 - 1) * C
          simp only [Nat.add_sub_cancel, mul_assoc, pow_succ]
        exact ⟨A, hΦC_eq, hAC_comm⟩
      obtain ⟨A, hΦC_eq, hAC_comm⟩ := hΦC_form
      -- Express `Φ P₀ = B * P₀` with `B * C = C * B` and `B * e_u = B`.
      have hΦP_form : ∃ B : PathAlgebra K Q, Φ P₀ = B * P₀ ∧ B * C = C * B := by
        by_cases hp0_nil : p₀ = []
        · have hP0_eq : P₀ = vertexElem K Q u := by
            simp only [P₀, walkElem, hp0_nil, List.map_nil, List.prod_nil, mul_one]
          refine ⟨vertexElem K Q u, ?_, by rw [hCe_l, hCe_r]⟩
          rw [hP0_eq, hfix_u, vertexElem_mul_self]
        · have hP0R : P₀ ∈ arrowIdeal K Q := by
            rw [← arrowIdealPow_one]
            exact walkElem_mem_arrowIdealPow 1 ⟨u, v, p₀, hp₀⟩
              (List.length_pos_of_ne_nil hp0_nil)
          have hΦP0R : Φ P₀ ∈ arrowIdeal K Q := by
            have h1 := stdEndo_maps_arrowIdealPow hΦ 1 P₀ (by rw [arrowIdealPow_one]; exact hP0R)
            rwa [arrowIdealPow_one] at h1
          have hΦP0_corner : Φ P₀ = vertexElem K Q u * Φ P₀ * vertexElem K Q v := by
            have h1 : vertexElem K Q u * P₀ * vertexElem K Q v = P₀ := by
              rw [heP, walkElem_mul_tgt]
            have h2 := congr_arg Φ h1
            simp only [map_mul, hfix_u, hfix_v] at h2
            exact h2.symm
          have hterm : ∀ p ∈ (pathAlgEquiv K Q (Φ P₀)).support,
              ∃ j : ℕ, p = ⟨u, v, repeatList j c ++ p₀,
                isWalk_append (isWalk_repeatList hc.2.1 j) hp₀⟩ := by
            intro p hp
            have hne : coeff K Q p (Φ P₀) ≠ 0 := Finsupp.mem_support_iff.mp hp
            have huv : p.u = u ∧ p.v = v := by
              by_contra h
              exact hne (by rw [hΦP0_corner, coeff_vertex_mul_mul_vertex, if_neg h])
            have hpw : Q.IsWalk u v p.w := huv.1 ▸ huv.2 ▸ p.hw
            have hpw_ne : u = v → p.w ≠ [] := fun h he => by
              have hpeq : p = QWalk.nil u := QWalk.ext huv.1 (huv.2.trans h.symm) he
              rw [hpeq] at hne
              exact hne (mem_arrowIdeal_iff.mp hΦP0R u)
            obtain ⟨j, hj⟩ := hwalk_form p.w hpw hpw_ne
            exact ⟨j, QWalk.ext huv.1 huv.2 hj⟩
          let B : PathAlgebra K Q :=
            ∑ p ∈ (pathAlgEquiv K Q (Φ P₀)).support,
              coeff K Q p (Φ P₀) •
                (vertexElem K Q u * C ^ ((p.w.length - p₀.length) / c.length))
          have hBC_comm : B * C = C * B := by
            dsimp [B]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
            congr 1
            rw [mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, hCe_l, ← mul_assoc, hCe_r]
          have hΦP0_eq : Φ P₀ = B * P₀ := by
            conv_lhs => rw [eq_sum_coeff_walkElem (Φ P₀)]
            dsimp [B]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            obtain ⟨j, hpeq⟩ := hterm p hp
            have hdiv : (p.w.length - p₀.length) / c.length = j := by
              rw [hpeq, List.length_append, repeatList_length, Nat.add_sub_cancel]
              exact Nat.mul_div_cancel j (List.length_pos_of_ne_nil hc.1)
            rw [hdiv, Algebra.smul_mul_assoc]
            congr 1
            rw [hpeq, hwalk_eq j]
          exact ⟨B, hΦP0_eq, hBC_comm⟩
      obtain ⟨B, hΦP0_eq, hBC_comm⟩ := hΦP_form
      -- Express `y` as a sum over `k ∈ s` of `α k • (e_u * C^k * P₀)`.
      let wk : ℕ → QWalk Q := fun k =>
        ⟨u, v, repeatList k c ++ p₀, isWalk_append (isWalk_repeatList hc.2.1 k) hp₀⟩
      have hwk_inj : Function.Injective wk := by
        intro j k hjk
        have hlen : (wk j).w.length = (wk k).w.length := congr_arg (fun q => q.w.length) hjk
        simp only [wk, List.length_append, repeatList_length] at hlen
        have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
        have hmul : j * c.length = k * c.length := Nat.add_right_cancel hlen
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      let ks : Finset ℕ :=
        ((pathAlgEquiv K Q y).support).image (fun p => (p.w.length - p₀.length) / c.length)
      have hy_supp_wk : ∀ p ∈ (pathAlgEquiv K Q y).support,
          ∃ k : ℕ, p = wk k := by
        intro p hp
        obtain ⟨hpu, hpv, hplen⟩ := hsupp_props p hp
        have hpw : Q.IsWalk u v p.w := hpu ▸ hpv ▸ p.hw
        obtain ⟨k, hk⟩ := hwalk_form p.w hpw (fun _ h => by simp [h] at hplen)
        exact ⟨k, QWalk.ext hpu hpv hk⟩
      have hy_sum : y = ∑ k ∈ ks, coeff K Q (wk k) y • (vertexElem K Q u * C ^ k * P₀) := by
        conv_lhs => rw [eq_sum_coeff_walkElem y]
        symm
        refine Finset.sum_bij (fun k _ => wk k) ?_ ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
          obtain ⟨j, hpeq⟩ := hy_supp_wk p hp
          have hdiv : (p.w.length - p₀.length) / c.length = j := by
            rw [hpeq]; simp only [wk, List.length_append, repeatList_length, Nat.add_sub_cancel]
            exact Nat.mul_div_cancel j (List.length_pos_of_ne_nil hc.1)
          rw [hdiv, ← hpeq]; exact hp
        · intro j _ k _ h; exact hwk_inj h
        · intro p hp
          obtain ⟨k, hpeq⟩ := hy_supp_wk p hp
          refine ⟨k, Finset.mem_image.mpr ⟨p, hp, ?_⟩, hpeq.symm⟩
          rw [hpeq]; simp only [wk, List.length_append, repeatList_length, Nat.add_sub_cancel]
          exact Nat.mul_div_cancel k (List.length_pos_of_ne_nil hc.1)
        · intro k _; rw [hwalk_eq k]
      have hks_ne : ks.Nonempty := Finset.Nonempty.image hsupp_ne _
      let k₀ : ℕ := ks.min' hks_ne
      have hk₀_mem : k₀ ∈ ks := Finset.min'_mem ks hks_ne
      have hk₀_min : ∀ k ∈ ks, k₀ ≤ k := fun k hk => Finset.min'_le ks k hk
      have hα₀ : coeff K Q (wk k₀) y ≠ 0 := by
        rcases Finset.mem_image.mp hk₀_mem with ⟨p, hp, hdiv⟩
        obtain ⟨j, hpeq⟩ := hy_supp_wk p hp
        have hj : (p.w.length - p₀.length) / c.length = j := by
          rw [hpeq]; simp only [wk, List.length_append, repeatList_length, Nat.add_sub_cancel]
          exact Nat.mul_div_cancel j (List.length_pos_of_ne_nil hc.1)
        have : k₀ = j := hdiv.symm.trans hj
        rw [this, ← hpeq]
        exact Finsupp.mem_support_iff.mp hp
      have hW_mem : vertexElem K Q u * C ^ k₀ * P₀ ∈ I.1 :=
        cycle_left_monomial_mem hmI hCR hCe_l hCe_r ks (fun k => coeff K Q (wk k) y)
          k₀ hk₀_mem hk₀_min hα₀ (hy_sum ▸ hyI)
      -- Now show every term `Φ (e_u * C^k * P₀)` for `k ≥ k₀` is a left multiple of `W`.
      have hΦC_pow : ∀ k : ℕ, (Φ C) ^ k = A ^ k * C ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hC_comm_Ak : ∀ t : ℕ, C * A ^ t = A ^ t * C := by
            intro t
            induction t with
            | zero => simp
            | succ t iht =>
              rw [pow_succ', ← mul_assoc, ← hAC_comm, mul_assoc, iht, ← mul_assoc]
          rw [pow_succ', ih, hΦC_eq, pow_succ', pow_succ']
          calc A * C * (A ^ k * C ^ k)
              = A * (C * A ^ k) * C ^ k := by simp only [mul_assoc]
            _ = A * (A ^ k * C) * C ^ k := by rw [hC_comm_Ak k]
            _ = A * A ^ k * (C * C ^ k) := by simp only [mul_assoc]
      have hBC_pow : ∀ k : ℕ, C ^ k * B = B * C ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_assoc, ih, ← mul_assoc, ← hBC_comm, mul_assoc]
      rw [hy_sum, map_sum]
      refine twoSidedIdeal_sum_mem _ _ _ fun k hk => ?_
      have hle : k₀ ≤ k := hk₀_min k hk
      rw [map_smul, map_mul, map_mul, map_pow, hfix_u, hΦC_pow k, hΦP0_eq, Algebra.smul_def]
      have hterm_eq : vertexElem K Q u * (A ^ k * C ^ k) * (B * P₀) =
          (vertexElem K Q u * A ^ k * B * C ^ (k - k₀)) *
            (vertexElem K Q u * C ^ k₀ * P₀) := by
        have hCk_split : C ^ k * P₀ = C ^ (k - k₀) * (vertexElem K Q u * C ^ k₀ * P₀) := by
          by_cases hkk : k = k₀
          · subst hkk
            simp only [Nat.sub_self, pow_zero, one_mul]
            cases k₀ with
            | zero => simp [heP]
            | succ k' => rw [hCe_pow_l (k' + 1) (by omega)]
          · have hpos : 1 ≤ k - k₀ := by omega
            rw [← mul_assoc (C ^ (k - k₀)), ← mul_assoc (C ^ (k - k₀)),
              hCe_pow_r (k - k₀) hpos, ← pow_add, Nat.sub_add_cancel hle]
        calc vertexElem K Q u * (A ^ k * C ^ k) * (B * P₀)
            = vertexElem K Q u * A ^ k * (C ^ k * B) * P₀ := by simp only [mul_assoc]
          _ = vertexElem K Q u * A ^ k * (B * C ^ k) * P₀ := by rw [hBC_pow k]
          _ = vertexElem K Q u * A ^ k * B * (C ^ k * P₀) := by simp only [mul_assoc]
          _ = vertexElem K Q u * A ^ k * B *
                (C ^ (k - k₀) * (vertexElem K Q u * C ^ k₀ * P₀)) := by rw [hCk_split]
          _ = (vertexElem K Q u * A ^ k * B * C ^ (k - k₀)) *
                (vertexElem K Q u * C ^ k₀ * P₀) := by simp only [mul_assoc]
      rw [hterm_eq]
      exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hW_mem)
    · by_cases hcv : Q.OnCycle v
      · -- Case 3: `¬ OnCycle u ∧ OnCycle v` (exact right-hand dual!).
        obtain ⟨c, hc⟩ := hcv
        let C : PathAlgebra K Q := walkElem K Q ⟨v, v, c, hc.2.1⟩
        have hCR : C ∈ arrowIdeal K Q := by
          rw [← arrowIdealPow_one]
          exact walkElem_mem_arrowIdealPow 1 ⟨v, v, c, hc.2.1⟩ (List.length_pos_of_ne_nil hc.1)
        have hCe_l : vertexElem K Q v * C = C := by
          simp only [C, walkElem, ← mul_assoc, vertexElem_mul_self]
        have hCe_r : C * vertexElem K Q v = C := walkElem_mul_tgt K Q ⟨v, v, c, hc.2.1⟩
        have hCe_pow_l : ∀ j : ℕ, 1 ≤ j → vertexElem K Q v * C ^ j = C ^ j := by
          intro j hj
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [pow_succ', ← mul_assoc, hCe_l]
        have hCe_pow_r : ∀ j : ℕ, 1 ≤ j → C ^ j * vertexElem K Q v = C ^ j := by
          intro j hj
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [pow_succ, mul_assoc, hCe_r]
        -- Unique prefix `p₀ : u → v` (simple path, active since `p₀ ++ c` has len ≥ 2).
        obtain ⟨_, p₀, _, hp₀_sp⟩ :=
          walk_to_cycle_decomp hC2 hC4 hc hcu (hwit_u ▸ hwit_v ▸ p_wit.hw)
        have hp₀_act : Q.IsActiveSimplePath u v p₀ :=
          ⟨hp₀_sp, fun a ha => isActiveArrow_of_walk_len_ge_two
            (by rw [List.length_append]; have := List.length_pos_of_ne_nil hc.1;
                have := List.length_pos_of_ne_nil hp₀_sp.1; omega)
            (isWalk_append hp₀_sp.2.1 hc.2.1) (List.mem_append_left _ ha)⟩
        have hwalk_form : ∀ (w : List Q.A), Q.IsWalk u v w →
            ∃ k : ℕ, w = p₀ ++ repeatList k c := by
          intro w hw
          obtain ⟨k, q, hqeq, hq_sp⟩ := walk_to_cycle_decomp hC2 hC4 hc hcu hw
          have hq_act : Q.IsActiveSimplePath u v q :=
            ⟨hq_sp, fun a ha => isActiveArrow_of_walk_len_ge_two
              (by rw [List.length_append]; have := List.length_pos_of_ne_nil hc.1;
                  have := List.length_pos_of_ne_nil hq_sp.1; omega)
              (isWalk_append hq_sp.2.1 hc.2.1) (List.mem_append_left _ ha)⟩
          have heq : q = p₀ := huniq_cyc (Or.inr ⟨c, hc⟩) q p₀ hq_act hp₀_act
          exact ⟨k, heq ▸ hqeq⟩
        let P₀ : PathAlgebra K Q := walkElem K Q ⟨u, v, p₀, hp₀_sp.2.1⟩
        have hPe : P₀ * vertexElem K Q v = P₀ := walkElem_mul_tgt K Q ⟨u, v, p₀, hp₀_sp.2.1⟩
        have hwalk_eq : ∀ (k : ℕ),
            walkElem K Q ⟨u, v, p₀ ++ repeatList k c,
              isWalk_append hp₀_sp.2.1 (isWalk_repeatList hc.2.1 k)⟩ =
              P₀ * (vertexElem K Q v * C ^ k) := by
          intro k
          have hm := walkElem_mul_walkElem K Q
            ⟨u, v, p₀, hp₀_sp.2.1⟩ ⟨v, v, repeatList k c, isWalk_repeatList hc.2.1 k⟩
          rw [dif_pos rfl] at hm
          have heq : (⟨u, v, p₀ ++ repeatList k c,
              isWalk_append hp₀_sp.2.1 (isWalk_repeatList hc.2.1 k)⟩ : QWalk Q) =
              (⟨u, v, p₀, hp₀_sp.2.1⟩ : QWalk Q).comp
                ⟨v, v, repeatList k c, isWalk_repeatList hc.2.1 k⟩ rfl := QWalk.ext rfl rfl rfl
          rw [heq, ← hm, walkElem_repeatList hc.2.1 k]
        -- `Φ C = C * A` with `A * C = C * A`.
        have hΦC_form : ∃ A : PathAlgebra K Q, Φ C = C * A ∧ A * C = C * A := by
          have hΦCR : Φ C ∈ arrowIdeal K Q := by
            have h1 := stdEndo_maps_arrowIdealPow hΦ 1 C (by rw [arrowIdealPow_one]; exact hCR)
            rwa [arrowIdealPow_one] at h1
          have hΦC_corner : Φ C = vertexElem K Q v * Φ C * vertexElem K Q v := by
            have h1 : vertexElem K Q v * C * vertexElem K Q v = C := by rw [hCe_l, hCe_r]
            have h2 := congr_arg Φ h1
            simp only [map_mul, hfix_v] at h2
            exact h2.symm
          have hterm : ∀ p ∈ (pathAlgEquiv K Q (Φ C)).support,
              ∃ j : ℕ, 1 ≤ j ∧ p = ⟨v, v, repeatList j c, isWalk_repeatList hc.2.1 j⟩ := by
            intro p hp
            have hne : coeff K Q p (Φ C) ≠ 0 := Finsupp.mem_support_iff.mp hp
            have hvv : p.u = v ∧ p.v = v := by
              by_contra h
              exact hne (by rw [hΦC_corner, coeff_vertex_mul_mul_vertex, if_neg h])
            have hpw : Q.IsWalk v v p.w := by have h := p.hw; rwa [hvv.1, hvv.2] at h
            obtain ⟨j, hj⟩ := walk_on_cycle_self hC2 hc p.w hpw
            have hj_pos : 1 ≤ j := by
              cases j with
              | zero =>
                simp only [repeatList] at hj
                have hpeq : p = QWalk.nil v := QWalk.ext hvv.1 hvv.2 hj
                rw [hpeq] at hne
                exact absurd (mem_arrowIdeal_iff.mp hΦCR v) hne
              | succ _ => omega
            exact ⟨j, hj_pos, QWalk.ext hvv.1 hvv.2 hj⟩
          let A : PathAlgebra K Q :=
            ∑ p ∈ (pathAlgEquiv K Q (Φ C)).support,
              coeff K Q p (Φ C) • (vertexElem K Q v * C ^ (p.w.length / c.length - 1))
          have hAC_comm : A * C = C * A := by
            dsimp [A]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
            congr 1
            rw [mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, hCe_l, ← mul_assoc, hCe_r]
          have hΦC_eq : Φ C = C * A := by
            conv_lhs => rw [eq_sum_coeff_walkElem (Φ C)]
            dsimp [A]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            obtain ⟨j, hj_pos, hpeq⟩ := hterm p hp
            have hdiv : p.w.length / c.length = j := by
              rw [hpeq, repeatList_length]
              exact Nat.mul_div_cancel j (List.length_pos_of_ne_nil hc.1)
            rw [hdiv, Algebra.mul_smul_comm]
            congr 1
            rw [hpeq, walkElem_repeatList hc.2.1 j]
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            change vertexElem K Q v * C ^ (j' + 1) = C * (vertexElem K Q v * C ^ (j' + 1 - 1))
            simp only [Nat.add_sub_cancel, ← mul_assoc, hCe_r, pow_succ', hCe_l]
          exact ⟨A, hΦC_eq, hAC_comm⟩
        obtain ⟨A, hΦC_eq, hAC_comm⟩ := hΦC_form
        -- `Φ P₀ = P₀ * B` with `B * C = C * B` and `B * e_v = B`.
        have hΦP_form : ∃ B : PathAlgebra K Q,
            Φ P₀ = P₀ * B ∧ B * C = C * B ∧ B * vertexElem K Q v = B := by
          have hΦP0_corner : Φ P₀ = vertexElem K Q u * Φ P₀ * vertexElem K Q v := by
            have h1 : vertexElem K Q u * P₀ * vertexElem K Q v = P₀ := by
              have hsrc : vertexElem K Q u * P₀ = P₀ := by
                simp only [P₀, walkElem, ← mul_assoc, vertexElem_mul_self]
              rw [hsrc, hPe]
            have h2 := congr_arg Φ h1
            simp only [map_mul, hfix_u, hfix_v] at h2
            exact h2.symm
          have hterm : ∀ p ∈ (pathAlgEquiv K Q (Φ P₀)).support,
              ∃ j : ℕ, p = ⟨u, v, p₀ ++ repeatList j c,
                isWalk_append hp₀_sp.2.1 (isWalk_repeatList hc.2.1 j)⟩ := by
            intro p hp
            have hne : coeff K Q p (Φ P₀) ≠ 0 := Finsupp.mem_support_iff.mp hp
            have huv : p.u = u ∧ p.v = v := by
              by_contra h
              exact hne (by rw [hΦP0_corner, coeff_vertex_mul_mul_vertex, if_neg h])
            obtain ⟨j, hj⟩ := hwalk_form p.w (huv.1 ▸ huv.2 ▸ p.hw)
            exact ⟨j, QWalk.ext huv.1 huv.2 hj⟩
          let B : PathAlgebra K Q :=
            ∑ p ∈ (pathAlgEquiv K Q (Φ P₀)).support,
              coeff K Q p (Φ P₀) •
                (vertexElem K Q v * C ^ ((p.w.length - p₀.length) / c.length))
          have hBC_comm : B * C = C * B := by
            dsimp [B]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
            congr 1
            rw [mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, hCe_l, ← mul_assoc, hCe_r]
          have hΦP0_eq : Φ P₀ = P₀ * B := by
            conv_lhs => rw [eq_sum_coeff_walkElem (Φ P₀)]
            dsimp [B]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            obtain ⟨j, hpeq⟩ := hterm p hp
            have hdiv : (p.w.length - p₀.length) / c.length = j := by
              rw [hpeq, List.length_append, repeatList_length, Nat.add_sub_cancel_left]
              exact Nat.mul_div_cancel j (List.length_pos_of_ne_nil hc.1)
            rw [hdiv, Algebra.mul_smul_comm]
            congr 1
            rw [hpeq, hwalk_eq j]
          have hBe : B * vertexElem K Q v = B := by
            dsimp [B]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Algebra.smul_mul_assoc]
            congr 1
            cases ((p.w.length - p₀.length) / c.length) with
            | zero => simp [vertexElem_mul_self]
            | succ j => rw [mul_assoc, hCe_pow_r (j + 1) (by omega)]
          exact ⟨B, hΦP0_eq, hBC_comm, hBe⟩
        obtain ⟨B, hΦP0_eq, hBC_comm, hBe⟩ := hΦP_form
        let wk : ℕ → QWalk Q := fun k =>
          ⟨u, v, p₀ ++ repeatList k c, isWalk_append hp₀_sp.2.1 (isWalk_repeatList hc.2.1 k)⟩
        have hwk_inj : Function.Injective wk := by
          intro j k hjk
          have hlen : (wk j).w.length = (wk k).w.length := congr_arg (fun q => q.w.length) hjk
          simp only [wk, List.length_append, repeatList_length] at hlen
          have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
          exact Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel hlen)
        let ks : Finset ℕ :=
          ((pathAlgEquiv K Q y).support).image (fun p => (p.w.length - p₀.length) / c.length)
        have hy_supp_wk : ∀ p ∈ (pathAlgEquiv K Q y).support, ∃ k : ℕ, p = wk k := by
          intro p hp
          obtain ⟨hpu, hpv, _⟩ := hsupp_props p hp
          obtain ⟨k, hk⟩ := hwalk_form p.w (hpu ▸ hpv ▸ p.hw)
          exact ⟨k, QWalk.ext hpu hpv hk⟩
        have hy_sum : y = ∑ k ∈ ks, coeff K Q (wk k) y • (P₀ * (vertexElem K Q v * C ^ k)) := by
          conv_lhs => rw [eq_sum_coeff_walkElem y]
          symm
          refine Finset.sum_bij (fun k _ => wk k) ?_ ?_ ?_ ?_
          · intro k hk
            rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
            obtain ⟨j, hpeq⟩ := hy_supp_wk p hp
            have hdiv : (p.w.length - p₀.length) / c.length = j := by
              rw [hpeq]; simp only [wk, List.length_append, repeatList_length,
                Nat.add_sub_cancel_left]
              exact Nat.mul_div_cancel j (List.length_pos_of_ne_nil hc.1)
            rw [hdiv, ← hpeq]; exact hp
          · intro j _ k _ h; exact hwk_inj h
          · intro p hp
            obtain ⟨k, hpeq⟩ := hy_supp_wk p hp
            refine ⟨k, Finset.mem_image.mpr ⟨p, hp, ?_⟩, hpeq.symm⟩
            rw [hpeq]; simp only [wk, List.length_append, repeatList_length,
              Nat.add_sub_cancel_left]
            exact Nat.mul_div_cancel k (List.length_pos_of_ne_nil hc.1)
          · intro k _; rw [hwalk_eq k]
        have hks_ne : ks.Nonempty := Finset.Nonempty.image hsupp_ne _
        let k₀ : ℕ := ks.min' hks_ne
        have hk₀_mem : k₀ ∈ ks := Finset.min'_mem ks hks_ne
        have hk₀_min : ∀ k ∈ ks, k₀ ≤ k := fun k hk => Finset.min'_le ks k hk
        have hα₀ : coeff K Q (wk k₀) y ≠ 0 := by
          rcases Finset.mem_image.mp hk₀_mem with ⟨p, hp, hdiv⟩
          obtain ⟨j, hpeq⟩ := hy_supp_wk p hp
          have hj : (p.w.length - p₀.length) / c.length = j := by
            rw [hpeq]; simp only [wk, List.length_append, repeatList_length,
              Nat.add_sub_cancel_left]
            exact Nat.mul_div_cancel j (List.length_pos_of_ne_nil hc.1)
          have : k₀ = j := hdiv.symm.trans hj
          rw [this, ← hpeq]
          exact Finsupp.mem_support_iff.mp hp
        have hW_mem : P₀ * (vertexElem K Q v * C ^ k₀) ∈ I.1 :=
          cycle_right_monomial_mem hmI hCR hCe_l hCe_r ks (fun k => coeff K Q (wk k) y)
            k₀ hk₀_mem hk₀_min hα₀ (hy_sum ▸ hyI)
        have hΦC_pow : ∀ k : ℕ, (Φ C) ^ k = C ^ k * A ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hA_comm_Ck : ∀ t : ℕ, A * C ^ t = C ^ t * A := by
              intro t
              induction t with
              | zero => simp
              | succ t iht =>
                rw [pow_succ', ← mul_assoc, hAC_comm, mul_assoc, iht, ← mul_assoc]
            rw [pow_succ', ih, hΦC_eq, pow_succ', pow_succ']
            calc C * A * (C ^ k * A ^ k)
                = C * (A * C ^ k) * A ^ k := by simp only [mul_assoc]
              _ = C * (C ^ k * A) * A ^ k := by rw [hA_comm_Ck k]
              _ = C * C ^ k * (A * A ^ k) := by simp only [mul_assoc]
        have hBC_pow : ∀ k : ℕ, B * C ^ k = C ^ k * B := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', ← mul_assoc, hBC_comm, mul_assoc, ih, ← mul_assoc]
        rw [hy_sum, map_sum]
        refine twoSidedIdeal_sum_mem _ _ _ fun k hk => ?_
        have hle : k₀ ≤ k := hk₀_min k hk
        rw [map_smul, map_mul, map_mul, map_pow, hfix_v, hΦC_pow k, hΦP0_eq, Algebra.smul_def]
        have hterm_eq : P₀ * B * (vertexElem K Q v * (C ^ k * A ^ k)) =
            (P₀ * (vertexElem K Q v * C ^ k₀)) *
              (C ^ (k - k₀) * B * A ^ k) := by
          have hCk_split : P₀ * (vertexElem K Q v * C ^ k₀) * C ^ (k - k₀) = P₀ * C ^ k := by
            by_cases hkk : k = k₀
            · subst hkk
              simp only [Nat.sub_self, pow_zero, mul_one]
              cases k₀ with
              | zero => simp [hPe]
              | succ k' => rw [hCe_pow_l (k' + 1) (by omega)]
            · have hpos : 1 ≤ k - k₀ := by omega
              rw [mul_assoc P₀, mul_assoc (vertexElem K Q v), ← pow_add,
                Nat.add_sub_cancel' hle, hCe_pow_l k (by omega)]
          calc P₀ * B * (vertexElem K Q v * (C ^ k * A ^ k))
              = P₀ * (B * vertexElem K Q v) * C ^ k * A ^ k := by simp only [mul_assoc]
            _ = P₀ * B * C ^ k * A ^ k := by rw [hBe]
            _ = P₀ * (B * C ^ k) * A ^ k := by simp only [mul_assoc]
            _ = P₀ * (C ^ k * B) * A ^ k := by rw [hBC_pow k]
            _ = (P₀ * C ^ k) * (B * A ^ k) := by simp only [mul_assoc]
            _ = (P₀ * (vertexElem K Q v * C ^ k₀) * C ^ (k - k₀)) * (B * A ^ k) := by
                  rw [hCk_split]
            _ = (P₀ * (vertexElem K Q v * C ^ k₀)) * (C ^ (k - k₀) * B * A ^ k) := by
                  simp only [mul_assoc]
        rw [hterm_eq]
        exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mul_mem_right _ _ _ hW_mem)
      · -- Case 1: `¬ OnCycle u ∧ ¬ OnCycle v`.
        have hΦ_walk : ∀ p ∈ (pathAlgEquiv K Q y).support,
            ∃ c : K, Φ (walkElem K Q p) = c • walkElem K Q p ∧
              ((∀ d : K, d = 0 ∨ d = 1) → c = 1) := by
          intro p hp
          obtain ⟨hpu, hpv, hplen⟩ := hsupp_props p hp
          have hno_cyc := walk_no_cycle_vertex_between_non_cycle hC3 hcu hcv (hpu ▸ hpv ▸ p.hw)
          have hprod : ∀ (l : List Q.A),
              (∀ a ∈ l, Q.IsActiveArrow a ∧ ¬ Q.OnCycle (Q.src a) ∧ ¬ Q.OnCycle (Q.tgt a)) →
              ∃ c : K, Φ (l.map (arrowElem K Q)).prod = c • (l.map (arrowElem K Q)).prod ∧
                ((∀ d : K, d = 0 ∨ d = 1) → c = 1) := by
            intro l
            induction l with
            | nil => intro _; exact ⟨1, by simp, fun _ => rfl⟩
            | cons a as ih =>
              intro hl
              obtain ⟨ha, hsrc, htgt⟩ := hl a (List.mem_cons_self ..)
              obtain ⟨ca, hca_ne, hΦa⟩ := stdEndo_active_arrow_non_cycle hR hΦ ha hsrc htgt
              obtain ⟨cas, hΦas, hF2as⟩ := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
              refine ⟨ca * cas, ?_, fun hF2 => ?_⟩
              · simp only [List.map_cons, List.prod_cons, map_mul, hΦa, hΦas,
                  smul_mul_smul_comm]
              · have hca1 : ca = 1 := (hF2 ca).resolve_left hca_ne
                rw [hca1, hF2as hF2, mul_one]
          have hall : ∀ a ∈ p.w,
              Q.IsActiveArrow a ∧ ¬ Q.OnCycle (Q.src a) ∧ ¬ Q.OnCycle (Q.tgt a) := by
            intro a ha
            have hact := isActiveArrow_of_walk_len_ge_two hplen p.hw ha
            have hsrc_in : Q.src a ∈ Q.walkVertices u p.w :=
              List.mem_of_mem_dropLast (src_mem_walkVertices_dropLast (hpu ▸ hpv ▸ p.hw) ha)
            have htgt_in : Q.tgt a ∈ Q.walkVertices u p.w :=
              tgt_mem_walkVertices (hpu ▸ hpv ▸ p.hw) ha
            exact ⟨hact, hno_cyc (Q.src a) hsrc_in, hno_cyc (Q.tgt a) htgt_in⟩
          obtain ⟨c, hΦprod, hF2⟩ := hprod p.w hall
          refine ⟨c, ?_, hF2⟩
          simp only [walkElem, map_mul, hpu, hfix_u, hΦprod, Algebra.mul_smul_comm]
        by_cases hK : ∃ c : K, c ≠ 0 ∧ c ≠ 1
        · -- `|K| ≥ 3`: all walks in `support y` equal `p_wit` by `CondC5`!
          have hall_eq : ∀ p ∈ (pathAlgEquiv K Q y).support, p = p_wit := by
            intro p hp
            obtain ⟨hpu, hpv, hplen⟩ := hsupp_props p hp
            have hpw : Q.IsWalk u v p.w := by have h := p.hw; rwa [hpu, hpv] at h
            have hwit_w : Q.IsWalk u v p_wit.w := by have h := p_wit.hw; rwa [hwit_u, hwit_v] at h
            have h1 : Q.IsActiveSimplePath u v p.w :=
              ⟨(walk_no_cycle_is_simple hC3 hpw (by rintro h; simp [h] at hplen) hcu hcv).1,
                fun a ha => isActiveArrow_of_walk_len_ge_two hplen hpw ha⟩
            have h2 : Q.IsActiveSimplePath u v p_wit.w :=
              ⟨(walk_no_cycle_is_simple hC3 hwit_w (by rintro h; simp [h] at hwit_len) hcu hcv).1,
                fun a ha => isActiveArrow_of_walk_len_ge_two hwit_len hwit_w ha⟩
            have hweq := hC5 hK u v p.w p_wit.w h1 h2
            exact QWalk.ext (hpu.trans hwit_u.symm) (hpv.trans hwit_v.symm) hweq
          have hy_single : y = coeff K Q p_wit y • walkElem K Q p_wit := by
            conv_lhs => rw [eq_sum_coeff_walkElem y]
            rw [Finset.sum_eq_single p_wit]
            · intro p hp hne; exact absurd (hall_eq p hp) hne
            · intro h; exact absurd hp_wit h
          obtain ⟨c, hΦw, _⟩ := hΦ_walk p_wit hp_wit
          have hΦy : Φ y = c • y := by
            conv_lhs => rw [hy_single, map_smul, hΦw, smul_comm]
            rw [← hy_single]
          rw [hΦy, Algebra.smul_def]
          exact TwoSidedIdeal.mul_mem_left _ _ _ hyI
        · -- `|K| = 2`: `Φ y = y ∈ I.1`!
          have hF2 : ∀ c : K, c = 0 ∨ c = 1 := by
            intro c; by_contra h; push Not at h; exact hK ⟨c, h.1, h.2⟩
          have hΦy : Φ y = y := by
            conv_lhs => rw [eq_sum_coeff_walkElem y, map_sum]
            conv_rhs => rw [eq_sum_coeff_walkElem y]
            refine Finset.sum_congr rfl fun p hp => ?_
            obtain ⟨c, hΦw, hc1⟩ := hΦ_walk p hp
            rw [map_smul, hΦw, hc1 hF2, one_smul]
          rw [hΦy]; exact hyI
  intro x hxI
  rw [← corner_sum x, map_sum]
  refine twoSidedIdeal_sum_mem _ _ _ fun u _ => ?_
  rw [map_sum]
  refine twoSidedIdeal_sum_mem _ _ _ fun v _ => ?_
  have hyI : vertexElem K Q u * x * vertexElem K Q v ∈ I.1 :=
    TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hxI)
  have hy_corner : vertexElem K Q u * x * vertexElem K Q v =
      vertexElem K Q u * (vertexElem K Q u * x * vertexElem K Q v) * vertexElem K Q v := by
    calc vertexElem K Q u * x * vertexElem K Q v
        = (vertexElem K Q u * vertexElem K Q u) * x * (vertexElem K Q v * vertexElem K Q v) := by
            rw [vertexElem_mul_self, vertexElem_mul_self]
      _ = vertexElem K Q u * (vertexElem K Q u * x * vertexElem K Q v) * vertexElem K Q v := by
            simp only [mul_assoc]
  exact hcorner_mem u v _ hyI hy_corner

/-- Question 2 Sufficiency: if `IsRigidQuiver K Q`, then `AdmIso K Q I J → I = J`. -/
lemma part2_suff {K : Type} [Field K] {Q : FinQuiver} (hR : IsRigidQuiver K Q)
    (I J : Adm K Q) (hiso : AdmIso K Q I J) : I = J := by
  have hle : ∀ (A B : Adm K Q), AdmIso K Q A B → B.1 ≤ A.1 := by
    intro A B hAB
    obtain ⟨_, m, hm2, hmA⟩ := A.2
    obtain ⟨_, Φ, hΦ, hspan⟩ := ((part1 K Q A B).2 m hm2 hmA).mp hAB
    rw [← hspan]
    refine sup_le ?_ hmA
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨x, hxA, rfl⟩
    exact stdEndo_maps_adm_to_self hR A hΦ x hxA
  exact Subtype.ext (le_antisymm (hle J I ⟨(Classical.choice hiso).symm⟩) (hle I J hiso))

end OMA.S_mo_159055.Proof
/-! ## Section 5: Question 2 Necessity (`Adm → Iso` injective `→ IsRigidQuiver K Q`) -/

namespace OMA.S_mo_159055.Proof

open OMA.S_mo_159055

/-- General contradiction harness: if `I : Adm K Q` has `R_Q^m ≤ I.1` (`2 ≤ m`),
`Φ` is a standard quiver endomorphism, and `x ∈ I.1` satisfies `Φ x ∉ I.1`, then `Adm → Iso`
is not injective. -/
lemma not_inj_of_witness {K : Type} [Field K] {Q : FinQuiver}
    (hinj : ∀ I J : Adm K Q, AdmIso K Q I J → I = J)
    (I : Adm K Q) {m : ℕ} (hm2 : 2 ≤ m) (hmI : arrowIdealPow K Q m ≤ I.1)
    {Φ : PathAlgebra K Q →ₐ[K] PathAlgebra K Q} (hΦ : IsStdQuiverEndo K Q Φ)
    {x : PathAlgebra K Q} (hx : x ∈ I.1) (hΦx : Φ x ∉ I.1) : False := by
  let J0 : TwoSidedIdeal (PathAlgebra K Q) :=
    TwoSidedIdeal.span (Φ '' (I.1 : Set (PathAlgebra K Q))) ⊔ arrowIdealPow K Q m
  have hJ_adm : IsAdmissible K Q J0 := by
    refine ⟨sup_le ?_ (arrowIdealPow_antitone K Q hm2), m, hm2, le_sup_right⟩
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact stdEndo_maps_arrowIdealPow hΦ 2 y (I.2.1 hy)
  let J : Adm K Q := ⟨J0, hJ_adm⟩
  have hiso : AdmIso K Q I J :=
    ((part1 K Q I J).2 m hm2 hmI).mpr ⟨le_sup_right, Φ, hΦ, rfl⟩
  have heq : I = J := hinj I J hiso
  have hmemJ : Φ x ∈ J.1 :=
    (le_sup_left : _ ≤ J0) (TwoSidedIdeal.subset_span ⟨x, hx, rfl⟩)
  rw [← heq] at hmemJ
  exact hΦx hmemJ

/-- Functional separation lemma for principal admissible ideals `span {g} ⊔ R_Q^m`. -/
lemma not_mem_span_singleton_sup_pow {K : Type} [Field K] {Q : FinQuiver}
    {g z : PathAlgebra K Q} {m : ℕ} (F : PathAlgebra K Q →ₗ[K] K)
    (hg : ∀ p q : QWalk Q, F (walkElem K Q p * g * walkElem K Q q) = 0)
    (hm : ∀ p : QWalk Q, m ≤ p.w.length → F (walkElem K Q p) = 0)
    (hz : F z ≠ 0) :
    z ∉ TwoSidedIdeal.span ({g} : Set (PathAlgebra K Q)) ⊔ arrowIdealPow K Q m := by
  let KF : TwoSidedIdeal (PathAlgebra K Q) :=
    TwoSidedIdeal.mk' { x | ∀ a b : PathAlgebra K Q, F (a * x * b) = 0 }
      (by intro a b; simp)
      (by
        intro x y hx hy a b
        have h : a * (x + y) * b = a * x * b + a * y * b := by rw [mul_add, add_mul]
        rw [h, map_add, hx a b, hy a b, add_zero])
      (by
        intro x hx a b
        have h : a * (-x) * b = -(a * x * b) := eq_neg_of_add_eq_zero_left
          (by rw [← add_mul, ← mul_add, neg_add_cancel, mul_zero, zero_mul])
        rw [h, map_neg, hx a b, neg_zero])
      (by
        intro c x hx a b
        have h : a * (c * x) * b = (a * c) * x * b := by simp only [mul_assoc]
        rw [h]; exact hx (a * c) b)
      (by
        intro x c hx a b
        have h : a * (x * c) * b = a * x * (c * b) := by simp only [mul_assoc]
        rw [h]; exact hx a (c * b))
  have hg_mem : g ∈ KF := by
    rw [TwoSidedIdeal.mem_mk']
    intro a b
    conv_lhs => rw [eq_sum_coeff_walkElem a, eq_sum_coeff_walkElem b]
    rw [Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, map_smul,
      hg p q, smul_zero, smul_zero]
  have hm_le : arrowIdealPow K Q m ≤ KF := by
    intro x hx
    rw [TwoSidedIdeal.mem_mk']
    intro a b
    have hab : a * x * b ∈ arrowIdealPow K Q m :=
      TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hx)
    conv_lhs => rw [eq_sum_coeff_walkElem (a * x * b)]
    rw [map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hlen : m ≤ p.w.length := by
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hp (mem_arrowIdealPow_iff.mp hab p (Nat.lt_of_not_ge hlt))
    rw [map_smul, hm p hlen, smul_zero]
  have hle : TwoSidedIdeal.span ({g} : Set (PathAlgebra K Q)) ⊔ arrowIdealPow K Q m ≤ KF :=
    sup_le (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hg_mem)) hm_le
  intro hmem
  have h0 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z).mp (hle hmem) 1 1
  rw [one_mul, mul_one] at h0
  exact hz h0

/-- Helper: principal admissible ideal `span {g} ⊔ R_Q^m` for `g ∈ R_Q^2` and `2 ≤ m`. -/
def mkPrincipalAdm {K : Type} [Field K] {Q : FinQuiver} {g : PathAlgebra K Q} {m : ℕ}
    (hg : g ∈ arrowIdealPow K Q 2) (hm2 : 2 ≤ m) : Adm K Q :=
  ⟨TwoSidedIdeal.span ({g} : Set (PathAlgebra K Q)) ⊔ arrowIdealPow K Q m,
    ⟨sup_le (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hg))
      (arrowIdealPow_antitone K Q hm2), m, hm2, le_sup_right⟩⟩

/-- Coefficient linear functional `coeff K Q w` packaged as a `LinearMap`. -/
noncomputable def coeffLM (K : Type) [Field K] (Q : FinQuiver) (w : QWalk Q) :
    PathAlgebra K Q →ₗ[K] K :=
  { toFun := coeff K Q w
    map_add' := coeff_add K Q w
    map_smul' := coeff_smul K Q w }

@[simp] lemma coeffLM_apply (K : Type) [Field K] (Q : FinQuiver) (w : QWalk Q)
    (x : PathAlgebra K Q) : coeffLM K Q w x = coeff K Q w x := rfl

/-- Monomial non-infix criterion: if `w₀.w` is not a contiguous sublist of `w_tgt.w`, then
`coeff w_tgt (walkElem p * walkElem w₀ * walkElem q) = 0` for all walks `p, q`. -/
lemma coeff_mul_walkElem_mul_eq_zero {K : Type} [Field K] {Q : FinQuiver}
    {w₀ w_tgt : QWalk Q} (hn : ∀ l r : List Q.A, w_tgt.w ≠ l ++ w₀.w ++ r)
    (p q : QWalk Q) :
    coeff K Q w_tgt (walkElem K Q p * walkElem K Q w₀ * walkElem K Q q) = 0 := by
  rw [walkElem_mul_walkElem]
  split_ifs with h1
  · rw [walkElem_mul_walkElem]
    split_ifs with h2
    · rw [coeff_walkElem]
      split_ifs with heq
      · exact False.elim (hn p.w q.w (congr_arg QWalk.w heq).symm)
      · rfl
    · exact coeff_zero K Q w_tgt
  · rw [zero_mul]; exact coeff_zero K Q w_tgt

lemma list_getElem_congr {α : Type*} {l₁ l₂ : List α} {i j : ℕ}
    (hl : l₁ = l₂) (hij : i = j) (h₁ : i < l₁.length) (h₂ : j < l₂.length) :
    l₁[i]'h₁ = l₂[j]'h₂ := by
  subst hl; subst hij; rfl

lemma walkElem_mul_eq {K : Type} [Field K] {Q : FinQuiver} (p q : QWalk Q) (h : p.v = q.u) :
    walkElem K Q p * walkElem K Q q = walkElem K Q (p.comp q h) := by
  rw [walkElem_mul_walkElem, dif_pos h]

/-- Exact characterization of when `coeff w_tgt (walkElem p * walkElem w₀ * walkElem q)` is `1`. -/
lemma coeff_mul_walkElem_mul_apply {K : Type} [Field K] {Q : FinQuiver}
    (w_tgt p w₀ q : QWalk Q) :
    coeff K Q w_tgt (walkElem K Q p * walkElem K Q w₀ * walkElem K Q q) =
      if p.v = w₀.u ∧ w₀.v = q.u ∧ p.u = w_tgt.u ∧ q.v = w_tgt.v ∧
          p.w ++ w₀.w ++ q.w = w_tgt.w then 1 else 0 := by
  rw [walkElem_mul_walkElem]
  by_cases h1 : p.v = w₀.u
  · rw [dif_pos h1, walkElem_mul_walkElem]
    by_cases h2 : (p.comp w₀ h1).v = q.u
    · rw [dif_pos h2, coeff_walkElem]
      have h2' : w₀.v = q.u := h2
      by_cases heq : (p.comp w₀ h1).comp q h2 = w_tgt
      · have hu : ((p.comp w₀ h1).comp q h2).u = w_tgt.u := congr_arg QWalk.u heq
        have hv : ((p.comp w₀ h1).comp q h2).v = w_tgt.v := congr_arg QWalk.v heq
        have hw : ((p.comp w₀ h1).comp q h2).w = w_tgt.w := congr_arg QWalk.w heq
        rw [if_pos heq, if_pos ⟨h1, h2', hu, hv, hw⟩]
      · rw [if_neg heq, if_neg]
        rintro ⟨_, _, hu, hv, hw⟩
        exact heq (QWalk.ext hu hv hw)
    · rw [dif_neg h2, coeff_zero, if_neg]
      rintro ⟨_, h2', _⟩; exact h2 h2'
  · rw [dif_neg h1, zero_mul, coeff_zero, if_neg]
    rintro ⟨h1', _⟩; exact h1 h1'

/-- Construct a `K`-algebra endomorphism of `PathAlgebra K Q` from a vertex permutation `σ` and
arrow images `fA : Q.A → PathAlgebra K Q` satisfying
`e_{σ (src a)} * fA a = fA a = fA a * e_{σ (tgt a)}`. -/
def mkQuiverEndo {K : Type} [Field K] {Q : FinQuiver} (σ : Equiv.Perm Q.V)
    (fA : Q.A → PathAlgebra K Q)
    (hsrc : ∀ a, vertexElem K Q (σ (Q.src a)) * fA a = fA a)
    (htgt : ∀ a, fA a * vertexElem K Q (σ (Q.tgt a)) = fA a) :
    PathAlgebra K Q →ₐ[K] PathAlgebra K Q :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (Sum.elim (fun v => vertexElem K Q (σ v)) fA), by
    intro x y hrel
    cases hrel with
    | sum_idem =>
      simp only [map_sum, FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_one]
      rw [Equiv.sum_comp σ (vertexElem K Q), vertexElem_sum]
    | idem_mul_self v =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, vertexElem_mul_self]
    | idem_mul_ne u v hne =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_zero]
      exact vertexElem_mul_ne K Q (fun h => hne (σ.injective h))
    | src_mul_arrow a =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, hsrc]
    | arrow_mul_tgt a =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, htgt]⟩

@[simp] lemma mkQuiverEndo_vertex {K : Type} [Field K] {Q : FinQuiver} (σ : Equiv.Perm Q.V)
    (fA : Q.A → PathAlgebra K Q) (hsrc htgt) (v : Q.V) :
    mkQuiverEndo σ fA hsrc htgt (vertexElem K Q v) = vertexElem K Q (σ v) := by
  simp [mkQuiverEndo, vertexElem]

@[simp] lemma mkQuiverEndo_arrow {K : Type} [Field K] {Q : FinQuiver} (σ : Equiv.Perm Q.V)
    (fA : Q.A → PathAlgebra K Q) (hsrc htgt) (a : Q.A) :
    mkQuiverEndo σ fA hsrc htgt (arrowElem K Q a) = fA a := by
  simp [mkQuiverEndo, arrowElem]

/-- Standard quiver endomorphism induced by a quiver automorphism `τ`. -/
def mkQuiverAutEndo (K : Type) [Field K] {Q : FinQuiver} (τ : FinQuiver.QuiverAut Q) :
    PathAlgebra K Q →ₐ[K] PathAlgebra K Q :=
  mkQuiverEndo τ.vEquiv (fun a => arrowElem K Q (τ.aEquiv a))
    (fun a => by rw [← τ.map_src, vertexElem_src_mul_arrow])
    (fun a => by rw [← τ.map_tgt, arrow_mul_vertexElem_tgt])

lemma isStdQuiverEndo_mkQuiverAutEndo (K : Type) [Field K] {Q : FinQuiver}
    (τ : FinQuiver.QuiverAut Q) : IsStdQuiverEndo K Q (mkQuiverAutEndo K τ) := by
  let Φ := mkQuiverAutEndo K τ
  let τinv : FinQuiver.QuiverAut Q :=
    { vEquiv := τ.vEquiv.symm
      aEquiv := τ.aEquiv.symm
      map_src := fun a => by
        apply τ.vEquiv.injective
        rw [Equiv.apply_symm_apply, ← τ.map_src, Equiv.apply_symm_apply]
      map_tgt := fun a => by
        apply τ.vEquiv.injective
        rw [Equiv.apply_symm_apply, ← τ.map_tgt, Equiv.apply_symm_apply] }
  let Ψ := mkQuiverAutEndo K τinv
  have hcomp_l : Ψ.comp Φ = AlgHom.id K (PathAlgebra K Q) := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext s
    cases s with
    | inl v =>
      change Ψ (Φ (vertexElem K Q v)) = vertexElem K Q v
      simp [Φ, Ψ, mkQuiverAutEndo, τinv]
    | inr a =>
      change Ψ (Φ (arrowElem K Q a)) = arrowElem K Q a
      simp [Φ, Ψ, mkQuiverAutEndo, τinv]
  have hcomp_r : Φ.comp Ψ = AlgHom.id K (PathAlgebra K Q) := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext s
    cases s with
    | inl v =>
      change Φ (Ψ (vertexElem K Q v)) = vertexElem K Q v
      simp [Φ, Ψ, mkQuiverAutEndo, τinv]
    | inr a =>
      change Φ (Ψ (arrowElem K Q a)) = arrowElem K Q a
      simp [Φ, Ψ, mkQuiverAutEndo, τinv]
  have hΨ_R : ∀ x ∈ arrowIdeal K Q, Ψ x ∈ arrowIdeal K Q := by
    intro x hx
    have hle : arrowIdeal K Q ≤ TwoSidedIdeal.comap Ψ (arrowIdeal K Q) := by
      rw [arrowIdeal, TwoSidedIdeal.span_le]
      rintro _ ⟨a, rfl⟩
      apply (TwoSidedIdeal.mem_comap (f := Ψ)).mpr
      change Ψ (arrowElem K Q a) ∈ arrowIdeal K Q
      simp only [Ψ, mkQuiverAutEndo, mkQuiverEndo_arrow]
      exact arrowElem_mem_arrowIdeal K Q (τinv.aEquiv a)
    exact (TwoSidedIdeal.mem_comap (f := Ψ)).mp (hle hx)
  have hΨ_R2 : ∀ x ∈ arrowIdealPow K Q 2, Ψ x ∈ arrowIdealPow K Q 2 := by
    intro x hx
    have hle : arrowIdealPow K Q 2 ≤ TwoSidedIdeal.comap Ψ (arrowIdealPow K Q 2) := by
      rw [arrowIdealPow, TwoSidedIdeal.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      apply (TwoSidedIdeal.mem_comap (f := Ψ)).mpr
      rw [map_mul]
      exact TwoSidedIdeal.subset_span ⟨Ψ a, by rw [arrowIdealPow_one] at ha ⊢; exact hΨ_R a ha,
        Ψ b, hΨ_R b hb, rfl⟩
    exact (TwoSidedIdeal.mem_comap (f := Ψ)).mp (hle hx)
  refine ⟨⟨τ.vEquiv, fun v => mkQuiverEndo_vertex ..⟩,
    fun a => by simp [mkQuiverAutEndo, arrowElem_mem_arrowIdeal], ?_, ?_⟩
  · intro x hx
    refine ⟨Ψ x, hΨ_R x hx, ?_⟩
    have h1 : Φ (Ψ x) = x := AlgHom.congr_fun hcomp_r x
    rw [h1, sub_self]; exact TwoSidedIdeal.zero_mem _
  · intro y _ hΦy
    have h1 : Ψ (Φ y) = y := AlgHom.congr_fun hcomp_l y
    rw [← h1]; exact hΨ_R2 (Φ y) hΦy

/-- Shift endomorphism sending a single arrow `a₀ ↦ a₀ + δ` (with `δ ∈ e_{src a₀} R_Q^2 e_{tgt a₀}`)
and fixing all vertices and all other arrows. -/
def mkShiftEndo {K : Type} [Field K] {Q : FinQuiver} (a₀ : Q.A) (δ : PathAlgebra K Q)
    (hsrc : vertexElem K Q (Q.src a₀) * δ = δ)
    (htgt : δ * vertexElem K Q (Q.tgt a₀) = δ) :
    PathAlgebra K Q →ₐ[K] PathAlgebra K Q :=
  mkQuiverEndo (Equiv.refl Q.V)
    (fun a => if a = a₀ then arrowElem K Q a₀ + δ else arrowElem K Q a)
    (fun a => by
      split_ifs with h
      · subst h; simp only [Equiv.refl_apply, mul_add, vertexElem_src_mul_arrow, hsrc]
      · simp only [Equiv.refl_apply, vertexElem_src_mul_arrow])
    (fun a => by
      split_ifs with h
      · subst h; simp only [Equiv.refl_apply, add_mul, arrow_mul_vertexElem_tgt, htgt]
      · simp only [Equiv.refl_apply, arrow_mul_vertexElem_tgt])

lemma mkShiftEndo_fixes_walk {K : Type} [Field K] {Q : FinQuiver} {a₀ : Q.A}
    {δ : PathAlgebra K Q} (hsrc : vertexElem K Q (Q.src a₀) * δ = δ)
    (htgt : δ * vertexElem K Q (Q.tgt a₀) = δ) {p : QWalk Q} (hnot : a₀ ∉ p.w) :
    mkShiftEndo a₀ δ hsrc htgt (walkElem K Q p) = walkElem K Q p := by
  have hprod : ∀ l : List Q.A, a₀ ∉ l →
      mkShiftEndo a₀ δ hsrc htgt (l.map (arrowElem K Q)).prod = (l.map (arrowElem K Q)).prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro h
      have ha : a ≠ a₀ := fun heq => h (heq ▸ List.mem_cons_self ..)
      have has : a₀ ∉ as := fun hmem => h (List.mem_cons_of_mem a hmem)
      simp only [List.map_cons, List.prod_cons, map_mul, ih has]
      congr 1
      simp [mkShiftEndo, if_neg ha]
  simp only [walkElem, map_mul, mkShiftEndo, mkQuiverEndo_vertex, Equiv.refl_apply]
  congr 1
  exact hprod p.w hnot

lemma isStdQuiverEndo_mkShiftEndo {K : Type} [Field K] {Q : FinQuiver} (a₀ : Q.A)
    (δ : PathAlgebra K Q) (hsrc : vertexElem K Q (Q.src a₀) * δ = δ)
    (htgt : δ * vertexElem K Q (Q.tgt a₀) = δ) (hδ : δ ∈ arrowIdealPow K Q 2) :
    IsStdQuiverEndo K Q (mkShiftEndo a₀ δ hsrc htgt) := by
  let Φ := mkShiftEndo a₀ δ hsrc htgt
  have hΦ_sub : ∀ z : PathAlgebra K Q, Φ z - z ∈ arrowIdealPow K Q 2 := by
    have hprod : ∀ l : List Q.A,
        Φ (l.map (arrowElem K Q)).prod - (l.map (arrowElem K Q)).prod ∈ arrowIdealPow K Q 2 := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        have hdecomp : Φ (arrowElem K Q a) * Φ (as.map (arrowElem K Q)).prod -
            arrowElem K Q a * (as.map (arrowElem K Q)).prod =
            (Φ (arrowElem K Q a) - arrowElem K Q a) * Φ (as.map (arrowElem K Q)).prod +
            arrowElem K Q a * (Φ (as.map (arrowElem K Q)).prod -
              (as.map (arrowElem K Q)).prod) := by rw [sub_mul, mul_sub]; abel
        rw [hdecomp]
        refine TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_right _ _ _ ?_)
          (TwoSidedIdeal.mul_mem_left _ _ _ ih)
        dsimp [Φ, mkShiftEndo]
        rw [mkQuiverEndo_arrow]
        split_ifs with h
        · subst h; have : arrowElem K Q a + δ - arrowElem K Q a = δ := by abel
          rw [this]; exact hδ
        · rw [sub_self]; exact TwoSidedIdeal.zero_mem _
    intro z
    have hz := eq_sum_coeff_walkElem z
    have hsub : Φ z - z = ∑ p ∈ (pathAlgEquiv K Q z).support,
        (Φ (coeff K Q p z • walkElem K Q p) - coeff K Q p z • walkElem K Q p) := by
      conv_lhs => rw [hz, map_sum, ← Finset.sum_sub_distrib]
    rw [hsub]
    refine twoSidedIdeal_sum_mem _ _ _ fun p _ => ?_
    rw [map_smul, Algebra.smul_def, Algebra.smul_def, ← mul_sub]
    refine TwoSidedIdeal.mul_mem_left _ _ _ ?_
    simp only [walkElem, map_mul, Φ, mkShiftEndo, mkQuiverEndo_vertex, Equiv.refl_apply,
      ← mul_sub]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (hprod p.w)
  refine ⟨⟨Equiv.refl Q.V, fun v => mkQuiverEndo_vertex ..⟩, ?_, ?_, ?_⟩
  · intro a
    dsimp [Φ, mkShiftEndo]; rw [mkQuiverEndo_arrow]
    split_ifs with h
    · subst h
      have hδ1 : δ ∈ arrowIdeal K Q := by
        rw [← arrowIdealPow_one]
        exact arrowIdealPow_antitone K Q (by omega : 1 ≤ 2) hδ
      exact TwoSidedIdeal.add_mem _ (arrowElem_mem_arrowIdeal K Q a) hδ1
    · exact arrowElem_mem_arrowIdeal K Q a
  · intro x hx; exact ⟨x, hx, hΦ_sub x⟩
  · intro y _ hΦy
    have heq : y = Φ y - (Φ y - y) := by abel
    rw [heq]
    exact TwoSidedIdeal.sub_mem _ hΦy (hΦ_sub y)

/-- Scaling endomorphism sending a single arrow `a₀ ↦ c • a₀` (`c ≠ 0`) and fixing all vertices
and all other arrows. -/
def mkScaleEndo {K : Type} [Field K] {Q : FinQuiver} (a₀ : Q.A) (c : K) :
    PathAlgebra K Q →ₐ[K] PathAlgebra K Q :=
  mkQuiverEndo (Equiv.refl Q.V)
    (fun a => if a = a₀ then c • arrowElem K Q a₀ else arrowElem K Q a)
    (fun a => by
      split_ifs with h
      · subst h; simp only [Equiv.refl_apply, Algebra.mul_smul_comm, vertexElem_src_mul_arrow]
      · simp only [Equiv.refl_apply, vertexElem_src_mul_arrow])
    (fun a => by
      split_ifs with h
      · subst h; simp only [Equiv.refl_apply, Algebra.smul_mul_assoc, arrow_mul_vertexElem_tgt]
      · simp only [Equiv.refl_apply, arrow_mul_vertexElem_tgt])

lemma mkScaleEndo_fixes_walk {K : Type} [Field K] {Q : FinQuiver} {a₀ : Q.A} {c : K}
    {p : QWalk Q} (hnot : a₀ ∉ p.w) :
    mkScaleEndo a₀ c (walkElem K Q p) = walkElem K Q p := by
  have hprod : ∀ l : List Q.A, a₀ ∉ l →
      mkScaleEndo a₀ c (l.map (arrowElem K Q)).prod = (l.map (arrowElem K Q)).prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro h
      have ha : a ≠ a₀ := fun heq => h (heq ▸ List.mem_cons_self ..)
      have has : a₀ ∉ as := fun hmem => h (List.mem_cons_of_mem a hmem)
      simp only [List.map_cons, List.prod_cons, map_mul, ih has]
      congr 1
      simp [mkScaleEndo, if_neg ha]
  simp only [walkElem, map_mul, mkScaleEndo, mkQuiverEndo_vertex, Equiv.refl_apply]
  congr 1
  exact hprod p.w hnot

lemma isStdQuiverEndo_mkScaleEndo {K : Type} [Field K] {Q : FinQuiver} (a₀ : Q.A)
    {c : K} (hc : c ≠ 0) : IsStdQuiverEndo K Q (mkScaleEndo a₀ c) := by
  let Φ := mkScaleEndo a₀ c
  let Ψ := mkScaleEndo a₀ c⁻¹
  have hcomp_l : Ψ.comp Φ = AlgHom.id K (PathAlgebra K Q) := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext s
    cases s with
    | inl v =>
      change Ψ (Φ (vertexElem K Q v)) = vertexElem K Q v
      simp [Φ, Ψ, mkScaleEndo]
    | inr a =>
      change Ψ (Φ (arrowElem K Q a)) = arrowElem K Q a
      dsimp [Φ, Ψ, mkScaleEndo]
      rw [mkQuiverEndo_arrow]
      split_ifs with h
      · subst h; rw [map_smul, mkQuiverEndo_arrow, if_pos rfl, smul_smul, mul_inv_cancel₀ hc,
          one_smul]
      · rw [mkQuiverEndo_arrow, if_neg h]
  have hcomp_r : Φ.comp Ψ = AlgHom.id K (PathAlgebra K Q) := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext s
    cases s with
    | inl v =>
      change Φ (Ψ (vertexElem K Q v)) = vertexElem K Q v
      simp [Φ, Ψ, mkScaleEndo]
    | inr a =>
      change Φ (Ψ (arrowElem K Q a)) = arrowElem K Q a
      dsimp [Φ, Ψ, mkScaleEndo]
      rw [mkQuiverEndo_arrow]
      split_ifs with h
      · subst h; rw [map_smul, mkQuiverEndo_arrow, if_pos rfl, smul_smul, inv_mul_cancel₀ hc,
          one_smul]
      · rw [mkQuiverEndo_arrow, if_neg h]
  have hΨ_R : ∀ x ∈ arrowIdeal K Q, Ψ x ∈ arrowIdeal K Q := by
    intro x hx
    have hle : arrowIdeal K Q ≤ TwoSidedIdeal.comap Ψ (arrowIdeal K Q) := by
      rw [arrowIdeal, TwoSidedIdeal.span_le]
      rintro _ ⟨a, rfl⟩
      apply (TwoSidedIdeal.mem_comap (f := Ψ)).mpr
      dsimp [Ψ, mkScaleEndo]; rw [mkQuiverEndo_arrow]
      split_ifs with h
      · subst h; rw [Algebra.smul_def]
        exact TwoSidedIdeal.mul_mem_left _ _ _ (arrowElem_mem_arrowIdeal K Q a)
      · exact arrowElem_mem_arrowIdeal K Q a
    exact (TwoSidedIdeal.mem_comap (f := Ψ)).mp (hle hx)
  have hΨ_R2 : ∀ x ∈ arrowIdealPow K Q 2, Ψ x ∈ arrowIdealPow K Q 2 := by
    intro x hx
    have hle : arrowIdealPow K Q 2 ≤ TwoSidedIdeal.comap Ψ (arrowIdealPow K Q 2) := by
      rw [arrowIdealPow, TwoSidedIdeal.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      apply (TwoSidedIdeal.mem_comap (f := Ψ)).mpr
      rw [map_mul]
      exact TwoSidedIdeal.subset_span ⟨Ψ a, by rw [arrowIdealPow_one] at ha ⊢; exact hΨ_R a ha,
        Ψ b, hΨ_R b hb, rfl⟩
    exact (TwoSidedIdeal.mem_comap (f := Ψ)).mp (hle hx)
  refine ⟨⟨Equiv.refl Q.V, fun v => mkQuiverEndo_vertex ..⟩, ?_, ?_, ?_⟩
  · intro a
    dsimp [Φ, mkScaleEndo]; rw [mkQuiverEndo_arrow]
    split_ifs with h
    · subst h; rw [Algebra.smul_def]
      exact TwoSidedIdeal.mul_mem_left _ _ _ (arrowElem_mem_arrowIdeal K Q a)
    · exact arrowElem_mem_arrowIdeal K Q a
  · intro x hx
    refine ⟨Ψ x, hΨ_R x hx, ?_⟩
    have h1 : Φ (Ψ x) = x := AlgHom.congr_fun hcomp_r x
    rw [h1, sub_self]; exact TwoSidedIdeal.zero_mem _
  · intro y _ hΦy
    have h1 : Ψ (Φ y) = y := AlgHom.congr_fun hcomp_l y
    rw [← h1]; exact hΨ_R2 (Φ y) hΦy

/-- In a simple cycle `a :: s` based at `x`, the first arrow `a` does not appear in `s`. -/
lemma simpleCycle_head_not_mem_tail {Q : FinQuiver} {x : Q.V} {a : Q.A} {s : List Q.A}
    (hc : Q.IsSimpleCycle x (a :: s)) : a ∉ s := by
  intro hmem
  have hsrc : Q.src a ∈ (Q.walkVertices (Q.tgt a) s).dropLast :=
    src_mem_walkVertices_dropLast hc.2.1.2 hmem
  have hnd := hc.2.2
  simp only [FinQuiver.walkVertices] at hnd
  rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt a) s), List.nodup_cons] at hnd
  exact hnd.1 (hc.2.1.1 ▸ hsrc)

/-- In a simple cycle `d` based at `x`, any arrow `b` with `Q.src b = x` and `b ≠ d.head` cannot
appear anywhere in `d`. -/
lemma arrow_src_not_mem_simpleCycle {Q : FinQuiver} {x : Q.V} {a b : Q.A} {s : List Q.A}
    (hc : Q.IsSimpleCycle x (a :: s)) (hb : Q.src b = x) (hne : b ≠ a) : b ∉ a :: s := by
  intro hmem
  rcases List.mem_cons.mp hmem with rfl | hs
  · exact hne rfl
  · have hsrc : x ∈ (Q.walkVertices (Q.tgt a) s).dropLast :=
      hb ▸ src_mem_walkVertices_dropLast hc.2.1.2 hs
    have hnd := hc.2.2
    simp only [FinQuiver.walkVertices] at hnd
    rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt a) s), List.nodup_cons] at hnd
    exact hnd.1 hsrc

/-- Necessity of `CondC1`. -/
lemma nec_C1 {K : Type} [Field K] {Q : FinQuiver}
    (hinj : ∀ I J : Adm K Q, AdmIso K Q I J → I = J) : Q.CondC1 := by
  intro τ a ha
  by_contra hne
  obtain ⟨u, v, w, hlen, hw, haw⟩ := ha
  have hwτ : Q.IsWalk (τ.vEquiv u) (τ.vEquiv v) (w.map τ.aEquiv) := by
    clear hlen haw
    induction w generalizing u with
    | nil => simp only [FinQuiver.IsWalk] at hw ⊢; exact congr_arg τ.vEquiv hw
    | cons b bs ih =>
      exact ⟨by rw [τ.map_src, hw.1], by rw [τ.map_tgt]; exact ih (Q.tgt b) hw.2⟩
  let pw : QWalk Q := ⟨u, v, w, hw⟩
  let pwτ : QWalk Q := ⟨τ.vEquiv u, τ.vEquiv v, w.map τ.aEquiv, hwτ⟩
  have hΦw : mkQuiverAutEndo K τ (walkElem K Q pw) = walkElem K Q pwτ := by
    have hprod : ∀ l : List Q.A,
        mkQuiverAutEndo K τ (l.map (arrowElem K Q)).prod =
          ((l.map τ.aEquiv).map (arrowElem K Q)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, ih]
        congr 1
        simp [mkQuiverAutEndo]
    simp only [walkElem, map_mul, pw, pwτ, hprod]
    congr 1
    simp [mkQuiverAutEndo]
  have hw_ne : w.map τ.aEquiv ≠ w := by
    intro heq
    -- Find the index of `a` in `w`, or prove by induction that `w.map f = w → ∀ b ∈ w, f b = b`.
    have hfix : ∀ (l : List Q.A), l.map τ.aEquiv = l → ∀ b ∈ l, τ.aEquiv b = b := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons b bs ih =>
        intro hl x hx
        simp only [List.map_cons, List.cons.injEq] at hl
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact hl.1
        · exact ih hl.2 x hxs
    exact hne (hfix w heq a haw)
  let m : ℕ := w.length + 1
  have hm2 : 2 ≤ m := by omega
  let I : Adm K Q := mkPrincipalAdm (walkElem_mem_arrowIdealPow 2 pw hlen) hm2
  refine not_inj_of_witness hinj I hm2 le_sup_right (isStdQuiverEndo_mkQuiverAutEndo K τ)
    ((le_sup_left : _ ≤ I.1) (TwoSidedIdeal.subset_span rfl)) ?_
  apply not_mem_span_singleton_sup_pow (coeffLM K Q pwτ)
  · intro p q
    apply coeff_mul_walkElem_mul_eq_zero
    intro l r heq
    have hlen_eq : (w.map τ.aEquiv).length = (l ++ w ++ r).length := congr_arg List.length heq
    simp only [List.length_map, List.length_append] at hlen_eq
    have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl0; subst hr0
    simp only [List.nil_append, List.append_nil] at heq
    exact hw_ne heq
  · intro p hp
    rw [coeffLM_apply, coeff_walkElem, if_neg]
    intro heq; have := congr_arg (fun q => q.w.length) heq
    simp only [pwτ, List.length_map] at this; omega
  · rw [coeffLM_apply, hΦw, coeff_walkElem, if_pos rfl]
    exact one_ne_zero

/-- Necessity of `CondC2`. -/
lemma nec_C2 {K : Type} [Field K] {Q : FinQuiver}
    (hinj : ∀ I J : Adm K Q, AdmIso K Q I J → I = J) : Q.CondC2 := by
  intro u c₁ c₂ hc₁ hc₂
  by_contra hne
  -- Find the longest common prefix of `c₁` and `c₂` to get first divergence vertex `x`.
  have hdiv2 : ∀ (v : Q.V) (l₁ l₂ : List Q.A),
      l₁ ≠ [] → l₂ ≠ [] → l₁ ≠ l₂ → Q.IsWalk v u l₁ → Q.IsWalk v u l₂ →
      u ∉ (Q.walkVertices v l₁).dropLast.tail → u ∉ (Q.walkVertices v l₂).dropLast.tail →
      ∃ (x : Q.V) (p : List Q.A) (a₁ a₂ : Q.A) (r₁ r₂ : List Q.A),
        l₁ = p ++ a₁ :: r₁ ∧ l₂ = p ++ a₂ :: r₂ ∧ a₁ ≠ a₂ ∧ Q.IsWalk v x p := by
    intro v l₁
    induction l₁ generalizing v with
    | nil => intro _ h1; exact absurd rfl h1
    | cons a₁ r₁ ih =>
      intro l₂ _ hl2 hlne h1 h2 hnu1 hnu2
      cases l₂ with
      | nil => exact absurd rfl hl2
      | cons a₂ r₂ =>
        by_cases ha : a₁ = a₂
        · subst ha
          have hrne : r₁ ≠ r₂ := fun h => hlne (by rw [h])
          have hr1_ne : r₁ ≠ [] := by
            rintro rfl
            have htu : Q.tgt a₁ = u := h1.2
            cases r₂ with
            | nil => exact hrne rfl
            | cons b bs =>
              apply hnu2
              have hne_tail : Q.walkVertices (Q.tgt a₁) (b :: bs) ≠ [] :=
                walkVertices_ne_nil Q (Q.tgt a₁) (b :: bs)
              have hdrop : (Q.walkVertices v (a₁ :: b :: bs)).dropLast =
                  v :: (Q.walkVertices (Q.tgt a₁) (b :: bs)).dropLast :=
                List.dropLast_cons_of_ne_nil hne_tail
              rw [hdrop, List.tail_cons]
              simp only [FinQuiver.walkVertices, htu]
              rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt b) bs)]
              exact List.mem_cons_self ..
          have hr2_ne : r₂ ≠ [] := by
            rintro rfl
            have htu : Q.tgt a₁ = u := h2.2
            cases r₁ with
            | nil => exact hrne rfl
            | cons b bs =>
              apply hnu1
              have hne_tail : Q.walkVertices (Q.tgt a₁) (b :: bs) ≠ [] :=
                walkVertices_ne_nil Q (Q.tgt a₁) (b :: bs)
              have hdrop : (Q.walkVertices v (a₁ :: b :: bs)).dropLast =
                  v :: (Q.walkVertices (Q.tgt a₁) (b :: bs)).dropLast :=
                List.dropLast_cons_of_ne_nil hne_tail
              rw [hdrop, List.tail_cons]
              simp only [FinQuiver.walkVertices, htu]
              rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt b) bs)]
              exact List.mem_cons_self ..
          have hnu1' : u ∉ (Q.walkVertices (Q.tgt a₁) r₁).dropLast.tail := by
            intro hm; apply hnu1
            simp only [FinQuiver.walkVertices]
            rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt a₁) r₁), List.tail_cons]
            exact List.mem_of_mem_tail hm
          have hnu2' : u ∉ (Q.walkVertices (Q.tgt a₁) r₂).dropLast.tail := by
            intro hm; apply hnu2
            simp only [FinQuiver.walkVertices]
            rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt a₁) r₂), List.tail_cons]
            exact List.mem_of_mem_tail hm
          obtain ⟨x, p, b₁, b₂, s₁, s₂, he1, he2, hbne, hp⟩ :=
            ih (Q.tgt a₁) r₂ hr1_ne hr2_ne hrne h1.2 h2.2 hnu1' hnu2'
          exact ⟨x, a₁ :: p, b₁, b₂, s₁, s₂, by rw [he1]; rfl, by rw [he2]; rfl, hbne,
            ⟨h1.1, hp⟩⟩
        · exact ⟨v, [], a₁, a₂, r₁, r₂, rfl, rfl, ha, rfl⟩
  have hnu_cyc : ∀ {c : List Q.A}, Q.IsSimpleCycle u c →
      u ∉ (Q.walkVertices u c).dropLast.tail := by
    intro c hc
    cases c with
    | nil => exact absurd rfl hc.1
    | cons a as =>
      have hnd := hc.2.2
      simp only [FinQuiver.walkVertices] at hnd ⊢
      rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt a) as), List.nodup_cons] at hnd
      rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt a) as), List.tail_cons]
      exact hnd.1
  obtain ⟨x, p, a₁, a₂, r₁, r₂, hc1eq, hc2eq, hane, hp⟩ :=
    hdiv2 u c₁ c₂ hc₁.1 hc₂.1 hne hc₁.2.1 hc₂.2.1 (hnu_cyc hc₁) (hnu_cyc hc₂)
  -- Rotate `c₁` and `c₂` to `x` to get simple cycles `d₁ = a₁ :: s₁` and `d₂ = a₂ :: s₂` at `x`.
  have hrot_eq : ∀ {c r : List Q.A} {a : Q.A}, Q.IsSimpleCycle u c → c = p ++ a :: r →
      Q.IsSimpleCycle x (a :: (r ++ p)) := by
    intro c r a hc hceq
    have hw : Q.IsWalk u u (p ++ a :: r) := hceq ▸ hc.2.1
    obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hw
    have hzx : z = x := isWalk_unique_tgt hz1 hp
    subst z
    refine ⟨List.cons_ne_nil _ _, isWalk_append hz2 hp, ?_⟩
    have hnd : ((Q.walkVertices u p).dropLast ++ (Q.walkVertices x (a :: r)).dropLast).Nodup := by
      have := walkVertices_dropLast_append (w₂ := a :: r) hp
      rw [← hceq] at this; rw [← this]; exact hc.2.2
    have hnd' := List.nodup_append_comm.mp hnd
    have hda := walkVertices_dropLast_append (w₂ := p) hz2
    simpa [List.cons_append] using hda.symm ▸ hnd'
  let s₁ : List Q.A := r₁ ++ p
  let s₂ : List Q.A := r₂ ++ p
  let d₁ : List Q.A := a₁ :: s₁
  let d₂ : List Q.A := a₂ :: s₂
  have hd₁ : Q.IsSimpleCycle x d₁ := hrot_eq hc₁ hc1eq
  have hd₂ : Q.IsSimpleCycle x d₂ := hrot_eq hc₂ hc2eq
  have ha₁_not_s₁ : a₁ ∉ s₁ := simpleCycle_head_not_mem_tail hd₁
  have ha₁_not_d₂ : a₁ ∉ d₂ := arrow_src_not_mem_simpleCycle hd₂ hd₁.2.1.1 hane
  let wd₁ : QWalk Q := ⟨x, x, d₁, hd₁.2.1⟩
  let wd₂ : QWalk Q := ⟨x, x, d₂, hd₂.2.1⟩
  let ws₁ : QWalk Q := ⟨Q.tgt a₁, x, s₁, hd₁.2.1.2⟩
  let δ : PathAlgebra K Q := walkElem K Q wd₂ * arrowElem K Q a₁
  have hδ_src : vertexElem K Q (Q.src a₁) * δ = δ := by
    dsimp [δ]; rw [hd₁.2.1.1, ← mul_assoc]; simp [walkElem, wd₂, ← mul_assoc, vertexElem_mul_self]
  have hδ_tgt : δ * vertexElem K Q (Q.tgt a₁) = δ := by
    dsimp [δ]; rw [mul_assoc, arrow_mul_vertexElem_tgt]
  have hδ_R2 : δ ∈ arrowIdealPow K Q 2 := by
    have hm := walkElem_mul_walkElem K Q wd₂ (QWalk.arrow a₁)
    rw [walkElem_arrow] at hm
    have hsrc : wd₂.v = (QWalk.arrow a₁).u := hd₁.2.1.1.symm
    rw [dif_pos hsrc] at hm
    change walkElem K Q wd₂ * arrowElem K Q a₁ ∈ arrowIdealPow K Q 2
    rw [hm]
    exact walkElem_mem_arrowIdealPow 2 _ (by simp [wd₂, d₂, QWalk.arrow])
  let Φ := mkShiftEndo a₁ δ hδ_src hδ_tgt
  have hΦ : IsStdQuiverEndo K Q Φ := isStdQuiverEndo_mkShiftEndo a₁ δ hδ_src hδ_tgt hδ_R2
  -- Compute `Φ (walkElem wd₁) = walkElem wd₁ + walkElem wd₂ * walkElem wd₁`.
  have hwd₁_eq : walkElem K Q wd₁ = arrowElem K Q a₁ * walkElem K Q ws₁ := by
    have hm := walkElem_mul_eq (K := K) (QWalk.arrow a₁) ws₁ rfl
    rw [walkElem_arrow] at hm
    have heq : (QWalk.arrow a₁).comp ws₁ rfl = wd₁ := QWalk.ext hd₁.2.1.1 rfl rfl
    rw [← heq, ← hm]
  have hΦd₁ : Φ (walkElem K Q wd₁) = walkElem K Q wd₁ + walkElem K Q wd₂ * walkElem K Q wd₁ := by
    rw [hwd₁_eq, map_mul, mkShiftEndo_fixes_walk hδ_src hδ_tgt ha₁_not_s₁]
    dsimp [Φ, mkShiftEndo]; rw [mkQuiverEndo_arrow, if_pos rfl, add_mul]
    congr 1; dsimp [δ]; rw [mul_assoc]
  -- Define `w₀ = d₁ ++ d₁`, `w_tgt = d₁ ++ d₂ ++ d₁`, `m = 2|d₁| + |d₂| + 1`.
  let w₀ : QWalk Q := ⟨x, x, d₁ ++ d₁, isWalk_append hd₁.2.1 hd₁.2.1⟩
  let w_tgt : QWalk Q := ⟨x, x, d₁ ++ d₂ ++ d₁,
    isWalk_append (isWalk_append hd₁.2.1 hd₂.2.1) hd₁.2.1⟩
  have hw₀_eq : walkElem K Q w₀ = walkElem K Q wd₁ * walkElem K Q wd₁ := by
    have hm := walkElem_mul_eq (K := K) wd₁ wd₁ rfl
    have : wd₁.comp wd₁ rfl = w₀ := QWalk.ext rfl rfl rfl
    rw [← this, ← hm]
  have hw_tgt_eq : walkElem K Q w_tgt =
      walkElem K Q wd₁ * walkElem K Q wd₂ * walkElem K Q wd₁ := by
    have hm1 := walkElem_mul_eq (K := K) wd₁ wd₂ rfl
    have hm2 := walkElem_mul_eq (K := K) (wd₁.comp wd₂ rfl) wd₁ rfl
    have : (wd₁.comp wd₂ rfl).comp wd₁ rfl = w_tgt := QWalk.ext rfl rfl rfl
    rw [← this, ← hm2, ← hm1]
  let m : ℕ := 2 * d₁.length + d₂.length + 1
  have hm2 : 2 ≤ m := by simp [m, d₁, d₂]; omega
  let I : Adm K Q := mkPrincipalAdm
    (walkElem_mem_arrowIdealPow 2 w₀ (by simp [w₀, d₁]; omega)) hm2
  refine not_inj_of_witness hinj I hm2 le_sup_right hΦ
    ((le_sup_left : _ ≤ I.1) (TwoSidedIdeal.subset_span rfl)) ?_
  apply not_mem_span_singleton_sup_pow (coeffLM K Q w_tgt)
  · intro p q
    apply coeff_mul_walkElem_mul_eq_zero
    intro l r heq
    -- `a₁` appears in `d₁ ++ d₂ ++ d₁` ONLY at indices `0` and `d₁.length + d₂.length`!
    have hget_only : ∀ (i : ℕ) (hi : i < (d₁ ++ d₂ ++ d₁).length),
        (d₁ ++ d₂ ++ d₁)[i]'hi = a₁ → i = 0 ∨ i = d₁.length + d₂.length := by
      intro i hi hval
      by_cases h1 : i < d₁.length
      · rw [List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_left h1] at hval
        cases i with
        | zero => left; rfl
        | succ j =>
          have hmem : a₁ ∈ s₁ := hval ▸ List.getElem_mem (by simp [d₁] at h1; omega)
          exact absurd hmem ha₁_not_s₁
      · by_cases h2 : i < d₁.length + d₂.length
        · rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_right (by omega)] at hval
          have hmem : a₁ ∈ d₂ := hval ▸ List.getElem_mem _
          exact absurd hmem ha₁_not_d₂
        · rw [List.getElem_append_right (by rw [List.length_append]; omega)] at hval
          have hsub : i - (d₁ ++ d₂).length < d₁.length := by
            simp only [List.length_append] at hi ⊢; omega
          cases hk : i - (d₁ ++ d₂).length with
          | zero => right; rw [List.length_append] at hk; omega
          | succ j =>
            have hmem : a₁ ∈ s₁ := by
              have hjlt : j + 1 < d₁.length := by omega
              have hval' : d₁[j + 1]'hjlt = a₁ :=
                (list_getElem_congr rfl hk hsub hjlt).symm.trans hval
              have hjs : j < s₁.length := by simp only [d₁, List.length_cons] at hjlt; omega
              exact hval' ▸ List.getElem_mem hjs
            exact absurd hmem ha₁_not_s₁
    have hlen_eq : (d₁ ++ d₂ ++ d₁).length = (l ++ (d₁ ++ d₁) ++ r).length :=
      congr_arg List.length heq
    have hi1 : l.length < (d₁ ++ d₂ ++ d₁).length := by
      rw [hlen_eq]; simp only [List.length_append, d₁, List.length_cons]; omega
    have hi2 : l.length + d₁.length < (d₁ ++ d₂ ++ d₁).length := by
      rw [hlen_eq]; simp only [List.length_append, d₁, List.length_cons]; omega
    have hval1 : (d₁ ++ d₂ ++ d₁)[l.length]'hi1 = a₁ := by
      have hlt1 : l.length < (l ++ (d₁ ++ d₁)).length := by
        simp only [List.length_append, d₁, List.length_cons]; omega
      have hL : (l ++ (d₁ ++ d₁) ++ r)[l.length]'(by rw [← hlen_eq]; exact hi1) = a₁ := by
        rw [List.getElem_append_left hlt1, List.getElem_append_right (le_refl _)]
        have hidx := list_getElem_congr (l₁ := d₁ ++ d₁) (l₂ := d₁ ++ d₁)
          rfl (Nat.sub_self l.length) (by simp [d₁]) (by simp [d₁])
        rw [hidx, List.getElem_append_left (by simp [d₁])]; rfl
      exact (list_getElem_congr heq rfl hi1 (by rw [← hlen_eq]; exact hi1)).trans hL
    have hval2 : (d₁ ++ d₂ ++ d₁)[l.length + d₁.length]'hi2 = a₁ := by
      have hlt2 : l.length + d₁.length < (l ++ (d₁ ++ d₁)).length := by
        simp only [List.length_append, d₁, List.length_cons]; omega
      have hL : (l ++ (d₁ ++ d₁) ++ r)[l.length + d₁.length]'(by rw [← hlen_eq]; exact hi2) =
          a₁ := by
        rw [List.getElem_append_left hlt2, List.getElem_append_right (by omega)]
        have hidx := list_getElem_congr (l₁ := d₁ ++ d₁) (l₂ := d₁ ++ d₁)
          rfl (Nat.add_sub_cancel_left l.length d₁.length) (by simp [d₁]) (by simp [d₁])
        rw [hidx, List.getElem_append_right (le_refl _)]
        exact (list_getElem_congr rfl (Nat.sub_self d₁.length) (by simp [d₁]) (by simp [d₁])).trans
          rfl
      exact (list_getElem_congr heq rfl hi2 (by rw [← hlen_eq]; exact hi2)).trans hL
    have hd1_pos : 1 ≤ d₁.length := by simp [d₁]
    have hd2_pos : 1 ≤ d₂.length := by simp [d₂]
    rcases hget_only l.length hi1 hval1 with h0 | h1 <;>
    rcases hget_only (l.length + d₁.length) hi2 hval2 with h2 | h3 <;> omega
  · intro p hp
    rw [coeffLM_apply, coeff_walkElem, if_neg]
    intro heq; have := congr_arg (fun q => q.w.length) heq
    simp only [w_tgt, List.length_append] at this; omega
  · -- Evaluate `coeff w_tgt (Φ w₀) = 1`.
    rw [coeffLM_apply, hw₀_eq, map_mul, hΦd₁, mul_add, add_mul, add_mul,
      coeff_add, coeff_add, coeff_add]
    have h1 : coeff K Q w_tgt (walkElem K Q wd₁ * walkElem K Q wd₁) = 0 := by
      rw [← hw₀_eq, coeff_walkElem, if_neg]
      intro h; have := congr_arg (fun q => q.w.length) h
      simp only [w₀, w_tgt, List.length_append, d₂, List.length_cons] at this; omega
    have h2 : coeff K Q w_tgt (walkElem K Q wd₁ * (walkElem K Q wd₂ * walkElem K Q wd₁)) = 1 := by
      rw [← mul_assoc, ← hw_tgt_eq, coeff_walkElem, if_pos rfl]
    have h3 : coeff K Q w_tgt (walkElem K Q wd₂ * walkElem K Q wd₁ * walkElem K Q wd₁) = 0 := by
      have hm1 := walkElem_mul_eq (K := K) wd₂ wd₁ rfl
      have hm2 := walkElem_mul_eq (K := K) (wd₂.comp wd₁ rfl) wd₁ rfl
      rw [hm1, hm2, coeff_walkElem, if_neg]
      intro h
      have hw := congr_arg QWalk.w h
      simp only [QWalk.comp, wd₁, wd₂, w_tgt, d₁, d₂, List.cons_append, List.cons.injEq] at hw
      exact hane hw.1.symm
    have h4 : coeff K Q w_tgt
        (walkElem K Q wd₂ * walkElem K Q wd₁ * (walkElem K Q wd₂ * walkElem K Q wd₁)) = 0 := by
      have hm1 := walkElem_mul_eq (K := K) wd₂ wd₁ rfl
      have hm2 := walkElem_mul_eq (K := K) (wd₂.comp wd₁ rfl) (wd₂.comp wd₁ rfl) rfl
      rw [hm1, hm2, coeff_walkElem, if_neg]
      intro h; have := congr_arg (fun q => q.w.length) h
      simp only [QWalk.comp, wd₁, wd₂, w_tgt, List.length_append, d₂, List.length_cons] at this
      omega
    rw [h1, h2, h3, h4]; simp

/-- Necessity of `CondC3`. -/
lemma nec_C3 {K : Type} [Field K] {Q : FinQuiver}
    (hinj : ∀ I J : Adm K Q, AdmIso K Q I J → I = J) : Q.CondC3 := by
  intro u c hc ⟨⟨γ, hγ_src, hγ_tgt⟩, ⟨α, hα_src, hα_tgt⟩⟩
  obtain ⟨r₁, r₂, _, _, _, hcy, hmem_cy⟩ := rotate_simpleCycle hc hα_src
  let cy : List Q.A := r₂ ++ r₁
  have hγ_tgt' : Q.tgt γ ∈ Q.walkVertices (Q.src α) cy := (hmem_cy _).mpr hγ_tgt
  have hγ_src' : Q.src γ ∉ Q.walkVertices (Q.src α) cy := fun h => hγ_src ((hmem_cy _).mp h)
  have hα_tgt' : Q.tgt α ∉ Q.walkVertices (Q.src α) cy := fun h => hα_tgt ((hmem_cy _).mp h)
  obtain ⟨q₁, q₀, hcy_eq, hq1, hq0⟩ := (mem_walkVertices_iff hcy.2.1).mp hγ_tgt'
  have hα_not_cy : α ∉ cy := fun h => hα_tgt' (tgt_mem_walkVertices hcy.2.1 h)
  have hα_not_q0 : α ∉ q₀ := fun h =>
    hα_not_cy (by rw [show cy = q₁ ++ q₀ from hcy_eq]; exact List.mem_append_right _ h)
  have hγ_not_cy : γ ∉ cy := fun h =>
    hγ_src' (List.mem_of_mem_dropLast (src_mem_walkVertices_dropLast hcy.2.1 h))
  have hγ_not_q0 : γ ∉ q₀ := fun h =>
    hγ_not_cy (by rw [show cy = q₁ ++ q₀ from hcy_eq]; exact List.mem_append_right _ h)
  have hγα : γ ≠ α := fun h => hγ_src' (h ▸ mem_walkVertices_start Q (Q.src α) cy)
  let wcy : QWalk Q := ⟨Q.src α, Q.src α, cy, hcy.2.1⟩
  let δ : PathAlgebra K Q := walkElem K Q wcy * arrowElem K Q α
  have hδ_src : vertexElem K Q (Q.src α) * δ = δ := by
    dsimp [δ]; rw [← mul_assoc]; simp [walkElem, wcy, ← mul_assoc, vertexElem_mul_self]
  have hδ_tgt : δ * vertexElem K Q (Q.tgt α) = δ := by
    dsimp [δ]; rw [mul_assoc, arrow_mul_vertexElem_tgt]
  have hδ_R2 : δ ∈ arrowIdealPow K Q 2 := by
    have hm := walkElem_mul_eq (K := K) wcy (QWalk.arrow α) rfl
    rw [walkElem_arrow] at hm
    change walkElem K Q wcy * arrowElem K Q α ∈ arrowIdealPow K Q 2
    rw [hm]
    exact walkElem_mem_arrowIdealPow 2 _ (by
      have hpos : 0 < cy.length := List.length_pos_of_ne_nil hcy.1
      simp only [wcy, QWalk.arrow, QWalk.comp, List.length_append, List.length_singleton]; omega)
  let Φ := mkShiftEndo α δ hδ_src hδ_tgt
  have hΦ : IsStdQuiverEndo K Q Φ := isStdQuiverEndo_mkShiftEndo α δ hδ_src hδ_tgt hδ_R2
  let wpre : QWalk Q := ⟨Q.src γ, Q.src α, γ :: q₀, ⟨rfl, hq0⟩⟩
  let w₀ : QWalk Q := ⟨Q.src γ, Q.tgt α, (γ :: q₀) ++ [α],
    isWalk_append ⟨rfl, hq0⟩ ⟨rfl, rfl⟩⟩
  let w_tgt : QWalk Q := ⟨Q.src γ, Q.tgt α, (γ :: q₀) ++ cy ++ [α],
    isWalk_append (isWalk_append ⟨rfl, hq0⟩ hcy.2.1) ⟨rfl, rfl⟩⟩
  have hw₀_eq : walkElem K Q w₀ = walkElem K Q wpre * arrowElem K Q α := by
    have hm := walkElem_mul_eq (K := K) wpre (QWalk.arrow α) rfl
    rw [walkElem_arrow] at hm
    have : wpre.comp (QWalk.arrow α) rfl = w₀ := QWalk.ext rfl rfl rfl
    rw [← this, ← hm]
  have hw_tgt_eq : walkElem K Q w_tgt =
      walkElem K Q wpre * (walkElem K Q wcy * arrowElem K Q α) := by
    have hm1 := walkElem_mul_eq (K := K) wpre wcy rfl
    have hm2 := walkElem_mul_eq (K := K) (wpre.comp wcy rfl) (QWalk.arrow α) rfl
    rw [walkElem_arrow] at hm2
    have : (wpre.comp wcy rfl).comp (QWalk.arrow α) rfl = w_tgt := QWalk.ext rfl rfl rfl
    rw [← this, ← hm2, ← hm1, mul_assoc]
  have hΦw₀ : Φ (walkElem K Q w₀) = walkElem K Q w₀ + walkElem K Q w_tgt := by
    have hnot : α ∉ wpre.w := by
      intro h; rcases List.mem_cons.mp h with h1 | h2
      · exact hγα h1.symm
      · exact hα_not_q0 h2
    rw [hw₀_eq, map_mul, mkShiftEndo_fixes_walk hδ_src hδ_tgt hnot]
    dsimp [Φ, mkShiftEndo]; rw [mkQuiverEndo_arrow, if_pos rfl, mul_add, ← hw₀_eq]
    congr 1; exact hw_tgt_eq.symm
  let m : ℕ := q₀.length + cy.length + 3
  have hm2 : 2 ≤ m := by omega
  let I : Adm K Q := mkPrincipalAdm
    (walkElem_mem_arrowIdealPow 2 w₀ (by simp [w₀])) hm2
  refine not_inj_of_witness hinj I hm2 le_sup_right hΦ
    ((le_sup_left : _ ≤ I.1) (TwoSidedIdeal.subset_span rfl)) ?_
  apply not_mem_span_singleton_sup_pow (coeffLM K Q w_tgt)
  · intro p q
    apply coeff_mul_walkElem_mul_eq_zero
    intro l r heq
    have heq0 : (γ :: q₀) ++ cy ++ [α] = l ++ ((γ :: q₀) ++ [α]) ++ r := heq
    -- `γ` only occurs at index `0` of `w_tgt.w`, so `l = []`!
    have hl_nil : l = [] := by
      cases l with
      | nil => rfl
      | cons e es =>
        have hγ_in : γ ∈ q₀ ++ cy ++ [α] := by
          have h1 : γ ∈ es ++ ((γ :: q₀) ++ [α]) ++ r :=
            List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
              (List.mem_cons_self ..)))
          have heq' : γ :: (q₀ ++ cy ++ [α]) = e :: (es ++ ((γ :: q₀) ++ [α]) ++ r) := by
            simpa only [List.cons_append] using heq0
          have htail := (List.cons.inj heq').2
          rw [htail]; exact h1
        rcases List.mem_append.mp hγ_in with h1 | h2
        · rcases List.mem_append.mp h1 with h3 | h4
          · exact absurd h3 hγ_not_q0
          · exact absurd h4 hγ_not_cy
        · simp at h2; exact absurd h2 hγα
    subst hl_nil
    simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq] at heq0
    have hq0_cancel := List.append_cancel_left heq0.2
    -- Now `cy ++ [α] = [α] ++ r`, impossible since `cy` is nonempty and `α ∉ cy`!
    cases hcy_c : cy with
    | nil => exact absurd hcy_c hcy.1
    | cons b bs =>
      rw [hcy_c, List.cons_append, List.cons.injEq] at hq0_cancel
      exact hα_not_cy (hcy_c ▸ hq0_cancel.1 ▸ List.mem_cons_self ..)
  · intro p hp
    rw [coeffLM_apply, coeff_walkElem, if_neg]
    intro heq; have := congr_arg (fun q => q.w.length) heq
    simp only [w_tgt, List.length_append, List.length_cons, List.length_nil] at this; omega
  · rw [coeffLM_apply, hΦw₀, coeff_add, coeff_walkElem, coeff_walkElem, if_pos rfl, if_neg]
    · simp
    · intro h; have := congr_arg (fun q => q.w.length) h
      have hpos : 0 < cy.length := List.length_pos_of_ne_nil hcy.1
      simp only [w₀, w_tgt, List.length_append, List.length_cons, List.length_nil] at this; omega

/-- Necessity of `CondC4` (given `CondC2`). -/
lemma nec_C4 {K : Type} [Field K] {Q : FinQuiver}
    (hinj : ∀ I J : Adm K Q, AdmIso K Q I J → I = J) (hC2 : Q.CondC2) : Q.CondC4 := by
  intro u v c₁ c₂ w hc₁ hc₂ hw
  by_contra hv_not_c1
  -- Under `CondC2`, `walkVertices u c₁` and `walkVertices v c₂` are disjoint.
  have hdisj : ∀ z, z ∈ Q.walkVertices u c₁ → z ∉ Q.walkVertices v c₂ := by
    intro z hz1 hz2
    obtain ⟨_, _, _, _, _, hrot1, hmem1⟩ := rotate_simpleCycle hc₁ hz1
    obtain ⟨_, _, _, _, _, hrot2, hmem2⟩ := rotate_simpleCycle hc₂ hz2
    have heq := hC2 z _ _ hrot1 hrot2
    have hv1 : v ∈ Q.walkVertices u c₁ :=
      (hmem1 v).mp (heq ▸ (hmem2 v).mpr (mem_walkVertices_start Q v c₂))
    exact hv_not_c1 hv1
  -- Step 1: Split `w : u → v` at its LAST visit to `V(c₁)`.
  have hlast_c1 : ∀ (n : ℕ) (z : Q.V) (l : List Q.A), l.length ≤ n →
      Q.IsWalk z v l → z ∈ Q.walkVertices u c₁ →
      ∃ (x : Q.V) (l₂ : List Q.A), Q.IsWalk x v l₂ ∧ x ∈ Q.walkVertices u c₁ ∧
        ∀ t ∈ (Q.walkVertices x l₂).tail, t ∉ Q.walkVertices u c₁ := by
    intro n
    induction n with
    | zero =>
      intro z l hlen hl hz
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp only [FinQuiver.IsWalk] at hl; subst hl
      exact absurd (mem_walkVertices_start Q z c₂) (hdisj z hz)
    | succ n ih =>
      intro z l hlen hl hz
      cases l with
      | nil =>
        simp only [FinQuiver.IsWalk] at hl; subst hl
        exact absurd (mem_walkVertices_start Q z c₂) (hdisj z hz)
      | cons a as =>
        by_cases hrest : ∃ t ∈ Q.walkVertices (Q.tgt a) as, t ∈ Q.walkVertices u c₁
        · obtain ⟨t, ht_mem, ht_c1⟩ := hrest
          obtain ⟨r₁, r₂, haseq, _, hr2⟩ := (mem_walkVertices_iff hl.2).mp ht_mem
          have hlen2 : r₂.length ≤ n := by
            have := congr_arg List.length haseq
            simp only [List.length_cons, List.length_append] at hlen this; omega
          exact ih t r₂ hlen2 hr2 ht_c1
        · refine ⟨z, a :: as, hl, hz, fun t ht => ?_⟩
          simp only [FinQuiver.walkVertices, List.tail_cons] at ht
          intro htc1; exact hrest ⟨t, ht, htc1⟩
  obtain ⟨x, l₂, hl₂, hx_c1, hno_c1⟩ :=
    hlast_c1 w.length u w le_rfl hw (mem_walkVertices_start Q u c₁)
  -- Step 2: Split `l₂ : x → v` at its FIRST visit to `V(c₂)`.
  have hfirst_c2 : ∀ (z : Q.V) (l : List Q.A), Q.IsWalk z v l →
      ∃ (y : Q.V) (p₀ r : List Q.A), l = p₀ ++ r ∧ Q.IsWalk z y p₀ ∧
        y ∈ Q.walkVertices v c₂ ∧
        ∀ t ∈ (Q.walkVertices z p₀).dropLast, t ∉ Q.walkVertices v c₂ := by
    intro z l
    induction l generalizing z with
    | nil =>
      intro hl; simp only [FinQuiver.IsWalk] at hl; subst hl
      exact ⟨z, [], [], rfl, rfl, mem_walkVertices_start Q z c₂, by simp [FinQuiver.walkVertices]⟩
    | cons a as ih =>
      intro hl
      by_cases hz : z ∈ Q.walkVertices v c₂
      · exact ⟨z, [], a :: as, rfl, rfl, hz, by simp [FinQuiver.walkVertices]⟩
      · obtain ⟨y, p₀, r, rfl, hp₀, hy, hdrop⟩ := ih (Q.tgt a) hl.2
        refine ⟨y, a :: p₀, r, rfl, ⟨hl.1, hp₀⟩, hy, ?_⟩
        intro t ht
        simp only [FinQuiver.walkVertices] at ht
        rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt a) p₀), List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact hz
        · exact hdrop t ht'
  obtain ⟨y, p₀, r_tail, hl2_eq, hp₀, hy_c2, hp0_no_c2⟩ := hfirst_c2 x l₂ hl₂
  -- Rotate `c₁` to `x` and `c₂` to `y`.
  obtain ⟨r1a, r1b, _, _, _, hd₁, hmem_d1⟩ := rotate_simpleCycle hc₁ hx_c1
  let d₁ : List Q.A := r1b ++ r1a
  obtain ⟨r2a, r2b, _, _, _, hd₂, hmem_d2⟩ := rotate_simpleCycle hc₂ hy_c2
  let d₂ : List Q.A := r2b ++ r2a
  have hdisj_d : ∀ z, z ∈ Q.walkVertices x d₁ → z ∉ Q.walkVertices y d₂ := fun z hz1 hz2 =>
    hdisj z ((hmem_d1 z).mp hz1) ((hmem_d2 z).mp hz2)
  have hxy : x ≠ y := fun h => hdisj_d x (mem_walkVertices_start Q x d₁)
    (h ▸ mem_walkVertices_start Q y d₂)
  have hp0_ne : p₀ ≠ [] := by rintro rfl; exact hxy hp₀
  -- Every vertex in `(walkVertices x p₀).tail` is outside `V(d₁)`.
  have hp0_tail_no_d1 : ∀ t ∈ (Q.walkVertices x p₀).tail, t ∉ Q.walkVertices x d₁ := by
    intro t ht htd1
    have ht_in_l2_tail : t ∈ (Q.walkVertices x l₂).tail := by
      cases hp0_c : p₀ with
      | nil => exact absurd hp0_c hp0_ne
      | cons e es =>
        rw [hp0_c] at ht hp₀ hl2_eq
        simp only [FinQuiver.walkVertices, List.tail_cons] at ht
        rw [hl2_eq, List.cons_append]
        simp only [FinQuiver.walkVertices, List.tail_cons]
        rw [walkVertices_append hp₀.2, List.mem_append]
        rcases List.eq_nil_or_concat (Q.walkVertices (Q.tgt e) es) with hnil | ⟨_, _, _⟩
        · exact absurd hnil (walkVertices_ne_nil Q (Q.tgt e) es)
        · have hlast : Q.walkVertices (Q.tgt e) es =
              (Q.walkVertices (Q.tgt e) es).dropLast ++ [y] := by
            have := (List.dropLast_append_getLast (walkVertices_ne_nil Q (Q.tgt e) es)).symm
            rwa [walkVertices_getLast hp₀.2] at this
          rw [hlast, List.mem_append, List.mem_singleton] at ht
          rcases ht with ht1 | ht2
          · left; exact ht1
          · subst t; right; exact mem_walkVertices_start Q y r_tail
    exact hno_c1 t ht_in_l2_tail ((hmem_d1 t).mp htd1)
  have hp0_drop_no_d2 : ∀ t ∈ (Q.walkVertices x p₀).dropLast, t ∉ Q.walkVertices y d₂ :=
    fun t ht htd2 => hp0_no_c2 t ht ((hmem_d2 t).mp htd2)
  -- Express `d₁ = a₁ :: s₁` and `p₀ = e₀ :: p₀'`.
  cases hd1_c : d₁ with
  | nil => exact absurd hd1_c hd₁.1
  | cons a₁ s₁ =>
  cases hp0_c : p₀ with
  | nil => exact absurd hp0_c hp0_ne
  | cons e₀ p₀' =>
  have hd₁' : Q.IsSimpleCycle x (a₁ :: s₁) := by rw [← hd1_c]; exact hd₁
  have hdisj_d' : ∀ z, z ∈ Q.walkVertices x (a₁ :: s₁) → z ∉ Q.walkVertices y d₂ := by
    rw [← hd1_c]; exact hdisj_d
  have hp0_tail_no_d1' : ∀ t ∈ (Q.walkVertices x (e₀ :: p₀')).tail,
      t ∉ Q.walkVertices x (a₁ :: s₁) := by
    rw [← hd1_c, ← hp0_c]; exact hp0_tail_no_d1
  have hp₀' : Q.IsWalk x y (e₀ :: p₀') := by rw [← hp0_c]; exact hp₀
  have ha₁_not_s₁ : a₁ ∉ s₁ := simpleCycle_head_not_mem_tail hd₁'
  have ha₁_not_p0 : a₁ ∉ e₀ :: p₀' := by
    intro hmem
    have htgt : Q.tgt a₁ ∈ Q.walkVertices x (a₁ :: s₁) :=
      tgt_mem_walkVertices hd₁'.2.1 (List.mem_cons_self ..)
    have htgt_in_tail : Q.tgt a₁ ∈ (Q.walkVertices x (e₀ :: p₀')).tail := by
      simp only [FinQuiver.walkVertices, List.tail_cons]
      rcases List.mem_cons.mp hmem with rfl | hs
      · exact mem_walkVertices_start Q (Q.tgt a₁) p₀'
      · exact tgt_mem_walkVertices hp₀'.2 hs
    exact hp0_tail_no_d1' (Q.tgt a₁) htgt_in_tail htgt
  have ha₁_not_d2 : a₁ ∉ d₂ := fun hmem =>
    hdisj_d' (Q.tgt a₁) (tgt_mem_walkVertices hd₁'.2.1 (List.mem_cons_self ..))
      (tgt_mem_walkVertices hd₂.2.1 hmem)
  -- Key uniqueness of `e₀`: `Q.src e₀ ∈ V(d₁)` and `Q.tgt e₀ ∉ V(d₁)`.
  let P_exit : Q.A → Prop := fun e =>
    Q.src e ∈ Q.walkVertices x (a₁ :: s₁) ∧ Q.tgt e ∉ Q.walkVertices x (a₁ :: s₁)
  have he0_P : P_exit e₀ := by
    refine ⟨hp₀'.1.symm ▸ mem_walkVertices_start Q x (a₁ :: s₁), ?_⟩
    apply hp0_tail_no_d1' (Q.tgt e₀)
    simp only [FinQuiver.walkVertices, List.tail_cons]
    exact mem_walkVertices_start Q (Q.tgt e₀) p₀'
  have hd1_not_P : ∀ e ∈ a₁ :: s₁, ¬ P_exit e := fun e he hP =>
    hP.2 (tgt_mem_walkVertices hd₁'.2.1 he)
  have hp0'_not_P : ∀ e ∈ p₀', ¬ P_exit e := fun e he hP => by
    apply hp0_tail_no_d1' (Q.src e)
    · simp only [FinQuiver.walkVertices, List.tail_cons]
      exact List.mem_of_mem_dropLast (src_mem_walkVertices_dropLast hp₀'.2 he)
    · exact hP.1
  have hd2_not_P : ∀ e ∈ d₂, ¬ P_exit e := fun e he hP =>
    hdisj_d' (Q.src e) hP.1 (List.mem_of_mem_dropLast (src_mem_walkVertices_dropLast hd₂.2.1 he))
  have hrep_d1_not_P : ∀ (k : ℕ) (e : Q.A), e ∈ repeatList k (a₁ :: s₁) → ¬ P_exit e := by
    intro k
    induction k with
    | zero => intro _ h; cases h
    | succ k ih =>
      intro e he; rw [repeatList_succ, List.mem_append] at he
      rcases he with h | h
      · exact hd1_not_P e h
      · exact ih e h
  have hrep_d2_not_P : ∀ (k : ℕ) (e : Q.A), e ∈ repeatList k d₂ → ¬ P_exit e := by
    intro k
    induction k with
    | zero => intro _ h; cases h
    | succ k ih =>
      intro e he; rw [repeatList_succ, List.mem_append] at he
      rcases he with h | h
      · exact hd2_not_P e h
      · exact ih e h
  -- Unique split lemma for `c₁^a ++ p₀ ++ c₂^b`!
  have hsplit_uniq : ∀ (a b : ℕ) (l r : List Q.A),
      l ++ (e₀ :: p₀') ++ r = repeatList a (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList b d₂ →
      l = repeatList a (a₁ :: s₁) ∧ r = repeatList b d₂ := by
    intro a b l r heq
    have hlen : l.length = (repeatList a (a₁ :: s₁)).length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hi : l.length <
            (repeatList a (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList b d₂).length := by
          simp only [List.length_append, List.length_cons]; omega
        have hgetL : (l ++ (e₀ :: p₀') ++ r)[l.length]'(by rw [heq]; exact hi) = e₀ := by
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons]; omega),
            List.getElem_append_right (le_refl _)]
          exact (list_getElem_congr rfl (Nat.sub_self l.length) (by simp) (by simp)).trans rfl
        have hgetR : (repeatList a (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList b d₂)[l.length]'hi ∈
            repeatList a (a₁ :: s₁) := by
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons]; omega),
            List.getElem_append_left hlt]
          exact List.getElem_mem hlt
        have he0_in : e₀ ∈ repeatList a (a₁ :: s₁) := by
          have hcongr := list_getElem_congr heq rfl (by rw [heq]; exact hi) hi
          rwa [← hcongr, hgetL] at hgetR
        exact hrep_d1_not_P a e₀ he0_in he0_P
      · have hi : l.length <
            (repeatList a (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList b d₂).length := by
          have hle := congr_arg List.length heq
          rw [← hle]; simp only [List.length_append, List.length_cons]; omega
        have hgetL : (l ++ (e₀ :: p₀') ++ r)[l.length]'(by rw [heq]; exact hi) = e₀ := by
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons]; omega),
            List.getElem_append_right (le_refl _)]
          exact (list_getElem_congr rfl (Nat.sub_self l.length) (by simp) (by simp)).trans rfl
        have hgetR :
            (repeatList a (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList b d₂)[l.length]'hi = e₀ :=
          (list_getElem_congr heq rfl (by rw [heq]; exact hi) hi).symm.trans hgetL
        have hmem_rhs : e₀ ∈ p₀' ++ repeatList b d₂ := by
          have heq_rw : repeatList a (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList b d₂ =
              (repeatList a (a₁ :: s₁) ++ [e₀]) ++ (p₀' ++ repeatList b d₂) := by
            simp [List.append_assoc]
          have hge : (repeatList a (a₁ :: s₁) ++ [e₀]).length ≤ l.length := by
            simp only [List.length_append, List.length_singleton]; omega
          have h1 : ((repeatList a (a₁ :: s₁) ++ [e₀]) ++ (p₀' ++ repeatList b d₂))[l.length]'
              (by rw [← heq_rw]; exact hi) = e₀ :=
            (list_getElem_congr heq_rw rfl hi (by rw [← heq_rw]; exact hi)).symm.trans hgetR
          rw [List.getElem_append_right hge] at h1
          exact h1 ▸ List.getElem_mem _
        rcases List.mem_append.mp hmem_rhs with h | h
        · exact hp0'_not_P e₀ h he0_P
        · exact hrep_d2_not_P b e₀ h he0_P
    have h1 := List.append_inj (by simpa [List.append_assoc] using heq) hlen
    have h2 : (e₀ :: p₀') ++ r = (e₀ :: p₀') ++ repeatList b d₂ := by
      simpa only [List.cons_append] using h1.2
    exact ⟨h1.1, List.append_cancel_left h2⟩
  -- Build walks `wd₁, wd₂, wp₀`, shift endomorphism `Φ`, generator `g`, and functional `F`.
  let wd₁ : QWalk Q := ⟨x, x, a₁ :: s₁, hd₁'.2.1⟩
  let ws₁ : QWalk Q := ⟨Q.tgt a₁, x, s₁, hd₁'.2.1.2⟩
  let wd₂ : QWalk Q := ⟨y, y, d₂, hd₂.2.1⟩
  let wp₀ : QWalk Q := ⟨x, y, e₀ :: p₀', hp₀'⟩
  let δ : PathAlgebra K Q := walkElem K Q wd₁ * arrowElem K Q a₁
  have hδ_src : vertexElem K Q (Q.src a₁) * δ = δ := by
    dsimp [δ]; rw [hd₁'.2.1.1, ← mul_assoc]; simp [walkElem, wd₁, ← mul_assoc, vertexElem_mul_self]
  have hδ_tgt : δ * vertexElem K Q (Q.tgt a₁) = δ := by
    dsimp [δ]; rw [mul_assoc, arrow_mul_vertexElem_tgt]
  have hδ_R2 : δ ∈ arrowIdealPow K Q 2 := by
    have hm := walkElem_mul_eq (K := K) wd₁ (QWalk.arrow a₁) hd₁'.2.1.1.symm
    rw [walkElem_arrow] at hm
    change walkElem K Q wd₁ * arrowElem K Q a₁ ∈ arrowIdealPow K Q 2
    rw [hm]
    exact walkElem_mem_arrowIdealPow 2 _ (by simp [wd₁, QWalk.arrow])
  let Φ := mkShiftEndo a₁ δ hδ_src hδ_tgt
  have hΦ : IsStdQuiverEndo K Q Φ := isStdQuiverEndo_mkShiftEndo a₁ δ hδ_src hδ_tgt hδ_R2
  have hwd₁_eq : walkElem K Q wd₁ = arrowElem K Q a₁ * walkElem K Q ws₁ := by
    have hm := walkElem_mul_eq (K := K) (QWalk.arrow a₁) ws₁ rfl
    rw [walkElem_arrow] at hm
    have heq : (QWalk.arrow a₁).comp ws₁ rfl = wd₁ := QWalk.ext hd₁'.2.1.1 rfl rfl
    rw [← heq, ← hm]
  have hΦd₁ : Φ (walkElem K Q wd₁) = walkElem K Q wd₁ + walkElem K Q wd₁ * walkElem K Q wd₁ := by
    rw [hwd₁_eq, map_mul, mkShiftEndo_fixes_walk hδ_src hδ_tgt ha₁_not_s₁]
    dsimp [Φ, mkShiftEndo]; rw [mkQuiverEndo_arrow, if_pos rfl, add_mul]
    congr 1; dsimp [δ]; rw [mul_assoc, ← hwd₁_eq]
  let w_10 : QWalk Q := wd₁.comp wp₀ rfl
  let w_01 : QWalk Q := wp₀.comp wd₂ rfl
  let w_20 : QWalk Q := (wd₁.comp wd₁ rfl).comp wp₀ rfl
  let w_11 : QWalk Q := (wd₁.comp wp₀ rfl).comp wd₂ rfl
  let w_02 : QWalk Q := wp₀.comp (wd₂.comp wd₂ rfl) rfl
  let g : PathAlgebra K Q := walkElem K Q w_10 - walkElem K Q w_01
  have hg_R2 : g ∈ arrowIdealPow K Q 2 :=
    TwoSidedIdeal.sub_mem _
      (walkElem_mem_arrowIdealPow 2 w_10 (by simp [w_10, wd₁, wp₀, QWalk.comp]; omega))
      (walkElem_mem_arrowIdealPow 2 w_01 (by
        have hpos : 0 < d₂.length := List.length_pos_of_ne_nil hd₂.1
        simp only [w_01, wd₂, wp₀, QWalk.comp, List.length_append, List.length_cons]; omega))
  let m : ℕ := (e₀ :: p₀').length + 2 * ((a₁ :: s₁).length + d₂.length) + 1
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  let I : Adm K Q := mkPrincipalAdm hg_R2 hm2
  let F : PathAlgebra K Q →ₗ[K] K :=
    coeffLM K Q w_20 + coeffLM K Q w_11 + coeffLM K Q w_02
  refine not_inj_of_witness hinj I hm2 le_sup_right hΦ
    ((le_sup_left : _ ≤ I.1) (TwoSidedIdeal.subset_span rfl)) ?_
  apply not_mem_span_singleton_sup_pow F
  · intro p q
    have hsub : walkElem K Q p * g * walkElem K Q q =
        walkElem K Q p * walkElem K Q w_10 * walkElem K Q q -
        walkElem K Q p * walkElem K Q w_01 * walkElem K Q q := by
      dsimp [g]; rw [mul_sub, sub_mul]
    rw [hsub, map_sub]
    simp only [F, LinearMap.add_apply, coeffLM_apply, coeff_mul_walkElem_mul_apply]
    -- Characterize when each of the 6 `if` conditions holds using `hsplit_uniq`!
    have h20_10 : (p.w ++ w_10.w ++ q.w = w_20.w) ↔ (p.w = a₁ :: s₁ ∧ q.w = []) := by
      constructor
      · intro h
        have h' : (p.w ++ (a₁ :: s₁)) ++ (e₀ :: p₀') ++ q.w =
            repeatList 2 (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList 0 d₂ := by
          simpa [w_10, w_20, wd₁, wp₀, QWalk.comp, repeatList, List.append_assoc] using h
        obtain ⟨hl, hr⟩ := hsplit_uniq 2 0 (p.w ++ (a₁ :: s₁)) q.w h'
        simp only [repeatList, List.append_nil] at hl hr
        exact ⟨List.append_cancel_right hl, hr⟩
      · rintro ⟨hp, hq⟩; simp [w_10, w_20, wd₁, wp₀, QWalk.comp, hp, hq]
    have h11_10 : (p.w ++ w_10.w ++ q.w = w_11.w) ↔ (p.w = [] ∧ q.w = d₂) := by
      constructor
      · intro h
        have h' : (p.w ++ (a₁ :: s₁)) ++ (e₀ :: p₀') ++ q.w =
            repeatList 1 (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList 1 d₂ := by
          simpa [w_10, w_11, wd₁, wd₂, wp₀, QWalk.comp, repeatList, List.append_assoc] using h
        obtain ⟨hl, hr⟩ := hsplit_uniq 1 1 (p.w ++ (a₁ :: s₁)) q.w h'
        simp only [repeatList, List.append_nil] at hl hr
        have hp_len : p.w.length = 0 := by
          have := congr_arg List.length hl; rw [List.length_append] at this; omega
        exact ⟨List.eq_nil_of_length_eq_zero hp_len, hr⟩
      · rintro ⟨hp, hq⟩; simp [w_10, w_11, wd₁, wd₂, wp₀, QWalk.comp, hp, hq]
    have h02_10 : ¬ (p.w ++ w_10.w ++ q.w = w_02.w) := by
      intro h
      have h' : (p.w ++ (a₁ :: s₁)) ++ (e₀ :: p₀') ++ q.w =
          repeatList 0 (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList 2 d₂ := by
        simpa [w_10, w_02, wd₁, wd₂, wp₀, QWalk.comp, repeatList, List.append_assoc] using h
      obtain ⟨hl, _⟩ := hsplit_uniq 0 2 (p.w ++ (a₁ :: s₁)) q.w h'
      simp [repeatList] at hl
    have h20_01 : ¬ (p.w ++ w_01.w ++ q.w = w_20.w) := by
      intro h
      have h' : p.w ++ (e₀ :: p₀') ++ (d₂ ++ q.w) =
          repeatList 2 (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList 0 d₂ := by
        simpa [w_01, w_20, wd₁, wd₂, wp₀, QWalk.comp, repeatList, List.append_assoc] using h
      obtain ⟨_, hr⟩ := hsplit_uniq 2 0 p.w (d₂ ++ q.w) h'
      simp only [repeatList] at hr
      exact hd₂.1 (show r2b ++ r2a = [] from (List.append_eq_nil_iff.mp hr).1)
    have h11_01 : (p.w ++ w_01.w ++ q.w = w_11.w) ↔ (p.w = a₁ :: s₁ ∧ q.w = []) := by
      constructor
      · intro h
        have h' : p.w ++ (e₀ :: p₀') ++ (d₂ ++ q.w) =
            repeatList 1 (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList 1 d₂ := by
          simpa [w_01, w_11, wd₁, wd₂, wp₀, QWalk.comp, repeatList, List.append_assoc] using h
        obtain ⟨hl, hr⟩ := hsplit_uniq 1 1 p.w (d₂ ++ q.w) h'
        simp only [repeatList, List.append_nil] at hl hr
        have hq_len : q.w.length = 0 := by
          have := congr_arg List.length hr; rw [List.length_append] at this; omega
        exact ⟨hl, List.eq_nil_of_length_eq_zero hq_len⟩
      · rintro ⟨hp, hq⟩; simp [w_01, w_11, wd₁, wd₂, wp₀, QWalk.comp, hp, hq]
    have h02_01 : (p.w ++ w_01.w ++ q.w = w_02.w) ↔ (p.w = [] ∧ q.w = d₂) := by
      constructor
      · intro h
        have h' : p.w ++ (e₀ :: p₀') ++ (d₂ ++ q.w) =
            repeatList 0 (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList 2 d₂ := by
          simpa [w_01, w_02, wd₁, wd₂, wp₀, QWalk.comp, repeatList, List.append_assoc] using h
        obtain ⟨hl, hr⟩ := hsplit_uniq 0 2 p.w (d₂ ++ q.w) h'
        simp only [repeatList, List.append_nil] at hl hr
        exact ⟨hl, List.append_cancel_left hr⟩
      · rintro ⟨hp, hq⟩; simp [w_01, w_02, wd₂, wp₀, QWalk.comp, hp, hq]
    simp only [h20_10, h11_10, h02_10, h20_01, h11_01, h02_01, and_false, ↓reduceIte, add_zero,
      zero_add]
    change (if p.v = x ∧ y = q.u ∧ p.u = x ∧ q.v = y ∧ p.w = a₁ :: s₁ ∧ q.w = []
        then (1 : K) else 0) +
      (if p.v = x ∧ y = q.u ∧ p.u = x ∧ q.v = y ∧ p.w = [] ∧ q.w = d₂ then 1 else 0) -
      ((if p.v = x ∧ y = q.u ∧ p.u = x ∧ q.v = y ∧ p.w = a₁ :: s₁ ∧ q.w = [] then 1 else 0) +
      (if p.v = x ∧ y = q.u ∧ p.u = x ∧ q.v = y ∧ p.w = [] ∧ q.w = d₂ then 1 else 0)) = 0
    ring
  · intro p hp
    simp only [F, LinearMap.add_apply, coeffLM_apply, coeff_walkElem]
    rw [if_neg, if_neg, if_neg]
    · simp
    · intro h; have := congr_arg (fun q => q.w.length) h
      simp only [w_02, wd₂, wp₀, QWalk.comp, List.length_append] at this; omega
    · intro h; have := congr_arg (fun q => q.w.length) h
      simp only [w_11, wd₁, wd₂, wp₀, QWalk.comp, List.length_append] at this; omega
    · intro h; have := congr_arg (fun q => q.w.length) h
      simp only [w_20, wd₁, wp₀, QWalk.comp, List.length_append] at this; omega
  · -- Compute `Φ g = w_10 + w_20 - w_01` and evaluate `F (Φ g) = 1`.
    have hw10_eq : walkElem K Q w_10 = walkElem K Q wd₁ * walkElem K Q wp₀ :=
      (walkElem_mul_eq (K := K) wd₁ wp₀ rfl).symm
    have hw01_eq : walkElem K Q w_01 = walkElem K Q wp₀ * walkElem K Q wd₂ :=
      (walkElem_mul_eq (K := K) wp₀ wd₂ rfl).symm
    have hw20_eq : walkElem K Q w_20 = walkElem K Q wd₁ * walkElem K Q wd₁ * walkElem K Q wp₀ := by
      rw [walkElem_mul_eq (K := K) wd₁ wd₁ rfl, walkElem_mul_eq (K := K) (wd₁.comp wd₁ rfl) wp₀ rfl]
    have hΦg : Φ g = walkElem K Q w_10 + walkElem K Q w_20 - walkElem K Q w_01 := by
      dsimp [g]
      rw [map_sub, hw10_eq, hw01_eq, map_mul, map_mul, hΦd₁,
        mkShiftEndo_fixes_walk hδ_src hδ_tgt ha₁_not_p0,
        mkShiftEndo_fixes_walk hδ_src hδ_tgt ha₁_not_d2, add_mul, ← hw10_eq, ← hw20_eq, ← hw01_eq]
    rw [hΦg, map_sub, map_add]
    simp only [F, LinearMap.add_apply, coeffLM_apply, coeff_walkElem]
    have hne_10_20 : w_10 ≠ w_20 := fun h => by
      have := congr_arg (fun q => q.w.length) h
      simp only [w_10, w_20, wd₁, wp₀, QWalk.comp, List.length_append, List.length_cons] at this
      omega
    have hne_10_11 : w_10 ≠ w_11 := fun h => by
      have := congr_arg (fun q => q.w.length) h
      have hpos : 0 < d₂.length := List.length_pos_of_ne_nil hd₂.1
      simp only [w_10, w_11, wd₁, wd₂, wp₀, QWalk.comp, List.length_append] at this; omega
    have hne_10_02 : w_10 ≠ w_02 := fun h => by
      have hw := congr_arg QWalk.w h
      have h' : (a₁ :: s₁) ++ (e₀ :: p₀') ++ [] =
          repeatList 0 (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList 2 d₂ := by
        simpa [w_10, w_02, wd₁, wd₂, wp₀, QWalk.comp, repeatList, List.append_assoc] using hw
      obtain ⟨hl, _⟩ := hsplit_uniq 0 2 (a₁ :: s₁) [] h'
      simp [repeatList] at hl
    have hne_20_11 : w_20 ≠ w_11 := fun h => by
      have hw := congr_arg QWalk.w h
      have h' : repeatList 2 (a₁ :: s₁) ++ (e₀ :: p₀') ++ [] =
          repeatList 1 (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList 1 d₂ := by
        simpa [w_20, w_11, wd₁, wd₂, wp₀, QWalk.comp, repeatList, List.append_assoc] using hw
      obtain ⟨_, hr⟩ := hsplit_uniq 1 1 (repeatList 2 (a₁ :: s₁)) [] h'
      simp [repeatList] at hr; exact hd₂.1 (show r2b ++ r2a = [] from hr)
    have hne_20_02 : w_20 ≠ w_02 := fun h => by
      have hw := congr_arg QWalk.w h
      have h' : repeatList 2 (a₁ :: s₁) ++ (e₀ :: p₀') ++ [] =
          repeatList 0 (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList 2 d₂ := by
        simpa [w_20, w_02, wd₁, wd₂, wp₀, QWalk.comp, repeatList, List.append_assoc] using hw
      obtain ⟨hl, _⟩ := hsplit_uniq 0 2 (repeatList 2 (a₁ :: s₁)) [] h'
      simp [repeatList] at hl
    have hne_01_20 : w_01 ≠ w_20 := fun h => by
      have hw := congr_arg QWalk.w h
      have h' : [] ++ (e₀ :: p₀') ++ d₂ =
          repeatList 2 (a₁ :: s₁) ++ (e₀ :: p₀') ++ repeatList 0 d₂ := by
        simpa [w_01, w_20, wd₁, wd₂, wp₀, QWalk.comp, repeatList, List.append_assoc] using hw
      obtain ⟨_, hr⟩ := hsplit_uniq 2 0 [] d₂ h'
      simp [repeatList] at hr; exact hd₂.1 (show r2b ++ r2a = [] from hr)
    have hne_01_11 : w_01 ≠ w_11 := fun h => by
      have := congr_arg (fun q => q.w.length) h
      simp only [w_01, w_11, wd₁, wd₂, wp₀, QWalk.comp, List.length_append,
        List.length_cons] at this
      omega
    have hne_01_02 : w_01 ≠ w_02 := fun h => by
      have := congr_arg (fun q => q.w.length) h
      have hpos : 0 < d₂.length := List.length_pos_of_ne_nil hd₂.1
      simp only [w_01, w_02, wd₂, wp₀, QWalk.comp, List.length_append] at this; omega
    simp [hne_10_20, hne_10_11, hne_10_02, hne_20_11, hne_20_02, hne_01_20, hne_01_11, hne_01_02]

/-- Shared bypass-obstruction lemma: if `a` is an active arrow and `w` is an active simple path
from `src a` to `tgt a` of length `≥ 2`, then `Adm → Iso` is not injective (over ANY field `K`). -/
lemma nec_no_bypass {K : Type} [Field K] {Q : FinQuiver}
    (hinj : ∀ I J : Adm K Q, AdmIso K Q I J → I = J)
    (a : Q.A) (w : List Q.A) (ha : Q.IsActiveArrow a)
    (hw : Q.IsActiveSimplePath (Q.src a) (Q.tgt a) w) (hlen : 2 ≤ w.length) : False := by
  have huv : Q.src a ≠ Q.tgt a := by
    intro heq
    have hnd := hw.1.2.2
    have hlast : Q.walkVertices (Q.src a) w =
        (Q.walkVertices (Q.src a) w).dropLast ++ [Q.tgt a] := by
      have := (List.dropLast_append_getLast (walkVertices_ne_nil Q (Q.src a) w)).symm
      rwa [walkVertices_getLast hw.1.2.1] at this
    cases hw_c : w with
    | nil => exact absurd hw_c hw.1.1
    | cons e es =>
      rw [hw_c] at hlast hnd
      have hstart : Q.src a ∈ (Q.walkVertices (Q.src a) (e :: es)).dropLast := by
        simp only [FinQuiver.walkVertices]
        rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt e) es)]
        exact List.mem_cons_self ..
      rw [hlast, ← heq, List.nodup_append] at hnd
      exact hnd.2.2 (Q.src a) hstart (Q.src a) (List.mem_singleton.mpr rfl) rfl
  have ha_not_w : a ∉ w := by
    intro hmem
    cases hw_c : w with
    | nil => exact absurd hw_c hw.1.1
    | cons e es =>
      rw [hw_c] at hmem hlen hw
      have hnd := hw.1.2.2
      simp only [FinQuiver.walkVertices, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hes
      · cases es with
        | nil => simp at hlen
        | cons f fs =>
          have hlast := walkVertices_getLast hw.1.2.1.2
          have hmem_end : Q.tgt a ∈ Q.walkVertices (Q.tgt f) fs := by
            have := mem_walkVertices_end hw.1.2.1.2.2
            exact this
          have hnd2 := hnd.2
          simp only [FinQuiver.walkVertices, List.nodup_cons] at hnd2
          exact hnd2.1 hmem_end
      · exact hnd.1 (List.mem_of_mem_dropLast (src_mem_walkVertices_dropLast hw.1.2.1.2 hes))
  let ww : QWalk Q := ⟨Q.src a, Q.tgt a, w, hw.1.2.1⟩
  have hδ_src : vertexElem K Q (Q.src a) * walkElem K Q ww = walkElem K Q ww := by
    simp only [walkElem, ww, ← mul_assoc, vertexElem_mul_self]
  have hδ_tgt : walkElem K Q ww * vertexElem K Q (Q.tgt a) = walkElem K Q ww :=
    walkElem_mul_tgt K Q ww
  let Φ := mkShiftEndo a (walkElem K Q ww) hδ_src hδ_tgt
  have hΦ : IsStdQuiverEndo K Q Φ :=
    isStdQuiverEndo_mkShiftEndo a (walkElem K Q ww) hδ_src hδ_tgt
      (walkElem_mem_arrowIdealPow 2 ww hlen)
  rcases isActiveArrow_iff.mp ha with hloop | ⟨γ, hγ⟩ | ⟨δ, hδ⟩
  · exact huv hloop
  · have hγα : γ ≠ a := fun h => huv (h ▸ hγ.symm)
    let w₀ : QWalk Q := ⟨Q.src γ, Q.tgt a, [γ, a], ⟨rfl, hγ.symm, rfl⟩⟩
    let w_tgt : QWalk Q := ⟨Q.src γ, Q.tgt a, γ :: w, ⟨rfl, hγ ▸ hw.1.2.1⟩⟩
    have hw₀_eq : walkElem K Q w₀ = arrowElem K Q γ * arrowElem K Q a := by
      have hm := walkElem_mul_eq (K := K) (QWalk.arrow γ) (QWalk.arrow a) hγ
      rw [walkElem_arrow, walkElem_arrow] at hm
      have : (QWalk.arrow γ).comp (QWalk.arrow a) hγ = w₀ := QWalk.ext rfl rfl rfl
      rw [← this, ← hm]
    have hw_tgt_eq : walkElem K Q w_tgt = arrowElem K Q γ * walkElem K Q ww := by
      have hm := walkElem_mul_eq (K := K) (QWalk.arrow γ) ww hγ
      rw [walkElem_arrow] at hm
      have : (QWalk.arrow γ).comp ww hγ = w_tgt := QWalk.ext rfl rfl rfl
      rw [← this, ← hm]
    have hΦw₀ : Φ (walkElem K Q w₀) = walkElem K Q w₀ + walkElem K Q w_tgt := by
      rw [hw₀_eq, map_mul]
      dsimp [Φ, mkShiftEndo]
      rw [mkQuiverEndo_arrow, mkQuiverEndo_arrow, if_neg hγα, if_pos rfl, mul_add,
        ← hw₀_eq, ← hw_tgt_eq]
    let m : ℕ := w.length + 2
    have hm2 : 2 ≤ m := by omega
    let I : Adm K Q := mkPrincipalAdm (walkElem_mem_arrowIdealPow 2 w₀ (by simp [w₀])) hm2
    refine not_inj_of_witness hinj I hm2 le_sup_right hΦ
      ((le_sup_left : _ ≤ I.1) (TwoSidedIdeal.subset_span rfl)) ?_
    apply not_mem_span_singleton_sup_pow (coeffLM K Q w_tgt)
    · intro p q
      apply coeff_mul_walkElem_mul_eq_zero
      intro l r heq
      have heq0 : γ :: w = l ++ [γ, a] ++ r := heq
      have ha_in : a ∈ γ :: w := by
        rw [heq0]; exact List.mem_append_left _ (List.mem_append_right _ (by simp))
      rcases List.mem_cons.mp ha_in with h | h
      · exact hγα h.symm
      · exact ha_not_w h
    · intro p hp
      rw [coeffLM_apply, coeff_walkElem, if_neg]
      intro h; have := congr_arg (fun q => q.w.length) h; simp [w_tgt] at this; omega
    · rw [coeffLM_apply, hΦw₀, coeff_add, coeff_walkElem, coeff_walkElem, if_pos rfl, if_neg]
      · simp
      · intro h; have := congr_arg (fun q => q.w.length) h; simp [w₀, w_tgt] at this; omega
  · have hδα : δ ≠ a := fun h => huv (h ▸ hδ)
    let w₀ : QWalk Q := ⟨Q.src a, Q.tgt δ, [a, δ], ⟨rfl, hδ, rfl⟩⟩
    let w_tgt : QWalk Q := ⟨Q.src a, Q.tgt δ, w ++ [δ], isWalk_append hw.1.2.1 ⟨hδ, rfl⟩⟩
    have hw₀_eq : walkElem K Q w₀ = arrowElem K Q a * arrowElem K Q δ := by
      have hm := walkElem_mul_eq (K := K) (QWalk.arrow a) (QWalk.arrow δ) hδ.symm
      rw [walkElem_arrow, walkElem_arrow] at hm
      have : (QWalk.arrow a).comp (QWalk.arrow δ) hδ.symm = w₀ := QWalk.ext rfl rfl rfl
      rw [← this, ← hm]
    have hw_tgt_eq : walkElem K Q w_tgt = walkElem K Q ww * arrowElem K Q δ := by
      have hm := walkElem_mul_eq (K := K) ww (QWalk.arrow δ) hδ.symm
      rw [walkElem_arrow] at hm
      have : ww.comp (QWalk.arrow δ) hδ.symm = w_tgt := QWalk.ext rfl rfl rfl
      rw [← this, ← hm]
    have hΦw₀ : Φ (walkElem K Q w₀) = walkElem K Q w₀ + walkElem K Q w_tgt := by
      rw [hw₀_eq, map_mul]
      dsimp [Φ, mkShiftEndo]
      rw [mkQuiverEndo_arrow, mkQuiverEndo_arrow, if_pos rfl, if_neg hδα, add_mul,
        ← hw₀_eq, ← hw_tgt_eq]
    let m : ℕ := w.length + 2
    have hm2 : 2 ≤ m := by omega
    let I : Adm K Q := mkPrincipalAdm (walkElem_mem_arrowIdealPow 2 w₀ (by simp [w₀])) hm2
    refine not_inj_of_witness hinj I hm2 le_sup_right hΦ
      ((le_sup_left : _ ≤ I.1) (TwoSidedIdeal.subset_span rfl)) ?_
    apply not_mem_span_singleton_sup_pow (coeffLM K Q w_tgt)
    · intro p q
      apply coeff_mul_walkElem_mul_eq_zero
      intro l r heq
      have heq0 : w ++ [δ] = l ++ [a, δ] ++ r := heq
      have ha_in : a ∈ w ++ [δ] := by
        rw [heq0]; exact List.mem_append_left _ (List.mem_append_right _ (by simp))
      rcases List.mem_append.mp ha_in with h | h
      · exact ha_not_w h
      · simp at h; exact hδα h.symm
    · intro p hp
      rw [coeffLM_apply, coeff_walkElem, if_neg]
      intro h; have := congr_arg (fun q => q.w.length) h; simp [w_tgt] at this; omega
    · rw [coeffLM_apply, hΦw₀, coeff_add, coeff_walkElem, coeff_walkElem, if_pos rfl, if_neg]
      · simp
      · intro h; have := congr_arg (fun q => q.w.length) h; simp [w₀, w_tgt] at this; omega

/-- Two distinct simple paths between the same endpoints `u → v` cannot have all arrows of `w₁`
contained in `w₂`. -/
lemma exists_arrow_not_mem_of_ne_simplePath {Q : FinQuiver} {u v : Q.V} {w₁ w₂ : List Q.A}
    (h1 : Q.IsSimplePath u v w₁) (h2 : Q.IsSimplePath u v w₂) (hne : w₁ ≠ w₂) :
    ∃ a ∈ w₁, a ∉ w₂ := by
  by_contra hall
  push Not at hall
  -- Prove by induction on `w₁` that any walk `l : x → v` with `(walkVertices x l).Nodup` and
  -- `∀ a ∈ l, a ∈ w₂` starting at `x` with `w₂ = pre ++ suf` (`suf : x → v`) must equal `suf`.
  have haux : ∀ (x : Q.V) (l suf : List Q.A),
      Q.IsWalk x v l → (Q.walkVertices x l).Nodup →
      Q.IsWalk x v suf → (Q.walkVertices x suf).Nodup →
      (∀ a ∈ l, a ∈ suf) → l = suf := by
    intro x l
    induction l generalizing x with
    | nil =>
      intro suf hl _ hsuf hnd _
      simp only [FinQuiver.IsWalk] at hl; subst hl
      cases suf with
      | nil => rfl
      | cons b bs =>
        exfalso
        simp only [FinQuiver.walkVertices, List.nodup_cons] at hnd
        exact hnd.1 (mem_walkVertices_end hsuf.2)
    | cons a as ih =>
      intro suf hl hndl hsuf hnd hsub
      cases suf with
      | nil => exact absurd (hsub a (List.mem_cons_self ..)) (List.not_mem_nil)
      | cons b bs =>
        have ha_in : a ∈ b :: bs := hsub a (List.mem_cons_self ..)
        have hab : a = b := by
          rcases List.mem_cons.mp ha_in with rfl | hbs
          · rfl
          · exfalso
            simp only [FinQuiver.walkVertices, List.nodup_cons] at hnd
            have hsrc : x ∈ (Q.walkVertices (Q.tgt b) bs).dropLast :=
              hl.1 ▸ src_mem_walkVertices_dropLast hsuf.2 hbs
            exact hnd.1 (List.mem_of_mem_dropLast hsrc)
        subst b
        congr 1
        have hndl' : (Q.walkVertices (Q.tgt a) as).Nodup := by
          simp only [FinQuiver.walkVertices, List.nodup_cons] at hndl; exact hndl.2
        have hnd' : (Q.walkVertices (Q.tgt a) bs).Nodup := by
          simp only [FinQuiver.walkVertices, List.nodup_cons] at hnd; exact hnd.2
        have hsub' : ∀ e ∈ as, e ∈ bs := by
          intro e he
          have he_in := hsub e (List.mem_cons_of_mem a he)
          rcases List.mem_cons.mp he_in with hea | hbs
          · subst e
            exfalso
            simp only [FinQuiver.walkVertices, List.nodup_cons] at hndl
            have hsrc : x ∈ (Q.walkVertices (Q.tgt a) as).dropLast :=
              hl.1 ▸ src_mem_walkVertices_dropLast hl.2 he
            exact hndl.1 (List.mem_of_mem_dropLast hsrc)
          · exact hbs
        exact ih (Q.tgt a) bs hl.2 hndl' hsuf.2 hnd' hsub'
  exact hne (haux u w₁ w₂ h1.2.1 h1.2.2 h2.2.1 h2.2.2 hall)

/-- No simple path `w₂ : u → v` can be a PROPER contiguous sublist of a simple path `w₁ : u → v`. -/
lemma simplePath_not_proper_infix {Q : FinQuiver} {u v : Q.V} {w₁ w₂ l r : List Q.A}
    (h1 : Q.IsSimplePath u v w₁) (h2 : Q.IsSimplePath u v w₂) (heq : l ++ w₂ ++ r = w₁) :
    l = [] ∧ r = [] := by
  have hl_nil : l = [] := by
    cases l with
    | nil => rfl
    | cons a as =>
      exfalso
      have hnd := h1.2.2
      rw [← heq, List.cons_append, List.cons_append] at hnd
      simp only [FinQuiver.walkVertices, List.nodup_cons] at hnd
      have hw1 : Q.IsWalk u v ((a :: as) ++ w₂ ++ r) := heq.symm ▸ h1.2.1
      have hw1' : Q.IsWalk (Q.tgt a) v (as ++ w₂ ++ r) := hw1.2
      obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp (show Q.IsWalk (Q.tgt a) v (as ++ (w₂ ++ r))
        by simpa [List.append_assoc] using hw1')
      obtain ⟨z', hz21, _⟩ := isWalk_append_iff.mp hz2
      have hzu : z = u := by
        cases hw2_c : w₂ with
        | nil => exact absurd hw2_c h2.1
        | cons e es =>
          rw [hw2_c] at hz21 h2
          exact hz21.1.symm.trans h2.2.1.1
      subst z
      have hmem : u ∈ Q.walkVertices (Q.tgt a) (as ++ w₂ ++ r) :=
        (mem_walkVertices_iff hw1').mpr
          ⟨as, w₂ ++ r, by simp [List.append_assoc], hz1, hz2⟩
      exact hnd.1 hmem
  subst hl_nil
  simp only [List.nil_append] at heq
  have hr_nil : r = [] := by
    cases r with
    | nil => rfl
    | cons b bs =>
      exfalso
      have hnd := h1.2.2
      rw [← heq, walkVertices_append h2.2.1] at hnd
      have hv_in : v ∈ Q.walkVertices v (b :: bs) := mem_walkVertices_start Q v (b :: bs)
      have hv_end : v ∈ (Q.walkVertices v (b :: bs)).tail := by
        simp only [FinQuiver.walkVertices, List.tail_cons]
        have hw1 : Q.IsWalk u v (w₂ ++ b :: bs) := heq.symm ▸ h1.2.1
        obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hw1
        have hzv : z = v := isWalk_unique_tgt hz1 h2.2.1
        subst hzv
        exact mem_walkVertices_end hz2.2
      rw [List.nodup_append] at hnd
      have hnd2 := hnd.2.1
      simp only [FinQuiver.walkVertices, List.nodup_cons] at hnd2
      exact hnd2.1 hv_end
  exact ⟨rfl, hr_nil⟩

/-- Necessity of `CondC5` when `|K| ≥ 3` (given `CondC1`). -/
lemma nec_C5 {K : Type} [Field K] {Q : FinQuiver}
    (hinj : ∀ I J : Adm K Q, AdmIso K Q I J → I = J) (hC1 : Q.CondC1)
    (hK : ∃ c : K, c ≠ 0 ∧ c ≠ 1) : Q.CondC5 := by
  obtain ⟨c, hc0, hc1⟩ := hK
  intro u v w₁ w₂ hw₁ hw₂
  by_contra hne
  -- Both `w₁` and `w₂` must have length ≥ 2 (else `no_parallel_active_arrows` or `nec_no_bypass`).
  have hlen1 : 2 ≤ w₁.length := by
    by_contra hlt
    cases hw1_c : w₁ with
    | nil => exact hw₁.1.1 hw1_c
    | cons a as =>
      cases as with
      | nil =>
        have ha : Q.IsActiveArrow a := hw₁.2 a (by rw [hw1_c]; simp)
        have hsrc : Q.src a = u := by rw [hw1_c] at hw₁; exact hw₁.1.2.1.1
        have htgt : Q.tgt a = v := by rw [hw1_c] at hw₁; exact hw₁.1.2.1.2
        have hlen2 : 2 ≤ w₂.length := by
          by_contra hlt2
          cases hw2_c : w₂ with
          | nil => exact hw₂.1.1 hw2_c
          | cons b bs =>
            cases bs with
            | nil =>
              have hb_src : Q.src b = Q.src a := by
                rw [hw2_c] at hw₂; exact hw₂.1.2.1.1.trans hsrc.symm
              have hb_tgt : Q.tgt b = Q.tgt a := by
                rw [hw2_c] at hw₂; exact hw₂.1.2.1.2.trans htgt.symm
              have hba := no_parallel_active_arrows hC1 ha hb_src hb_tgt
              exact hne (by rw [hw1_c, hw2_c, hba])
            | cons _ _ => simp [hw2_c] at hlt2
        exact nec_no_bypass hinj a w₂ ha (hsrc ▸ htgt ▸ hw₂) hlen2
      | cons _ _ => simp [hw1_c] at hlt
  have hlen2 : 2 ≤ w₂.length := by
    by_contra hlt
    cases hw2_c : w₂ with
    | nil => exact hw₂.1.1 hw2_c
    | cons b bs =>
      cases bs with
      | nil =>
        have hb : Q.IsActiveArrow b := hw₂.2 b (by rw [hw2_c]; simp)
        have hsrc : Q.src b = u := by rw [hw2_c] at hw₂; exact hw₂.1.2.1.1
        have htgt : Q.tgt b = v := by rw [hw2_c] at hw₂; exact hw₂.1.2.1.2
        exact nec_no_bypass hinj b w₁ hb (hsrc ▸ htgt ▸ hw₁) hlen1
      | cons _ _ => simp [hw2_c] at hlt
  obtain ⟨α, hα_in1, hα_not2⟩ := exists_arrow_not_mem_of_ne_simplePath hw₁.1 hw₂.1 hne
  -- Since `w₁` is a simple path, `α` appears once in `w₁` (`w₁ = s₁ ++ α :: s₂`).
  have hα_split : ∃ s₁ s₂ : List Q.A, w₁ = s₁ ++ α :: s₂ ∧ α ∉ s₁ ∧ α ∉ s₂ := by
    obtain ⟨s₁, s₂, hsp⟩ := List.append_of_mem hα_in1
    refine ⟨s₁, s₂, hsp, ?_, ?_⟩
    · intro h1
      have hw : Q.IsWalk u v (s₁ ++ α :: s₂) := hsp ▸ hw₁.1.2.1
      obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hw
      have hz_src : Q.src α = z := hz2.1
      have hsrc1 : z ∈ (Q.walkVertices u s₁).dropLast :=
        hz_src ▸ src_mem_walkVertices_dropLast hz1 h1
      have hnd := hw₁.1.2.2
      rw [hsp, walkVertices_append hz1, List.nodup_append] at hnd
      exact hnd.2.2 z hsrc1 z (mem_walkVertices_start Q z (α :: s₂)) rfl
    · intro h2
      have hw : Q.IsWalk u v (s₁ ++ α :: s₂) := hsp ▸ hw₁.1.2.1
      obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hw
      have hz_src : Q.src α = z := hz2.1
      have hsrc2 : z ∈ (Q.walkVertices (Q.tgt α) s₂).dropLast :=
        hz_src ▸ src_mem_walkVertices_dropLast hz2.2 h2
      have hnd := hw₁.1.2.2
      rw [hsp, walkVertices_append hz1, List.nodup_append] at hnd
      have hnd2 := hnd.2.1
      simp only [FinQuiver.walkVertices, List.nodup_cons] at hnd2
      exact hnd2.1 (List.mem_of_mem_dropLast hsrc2)
  obtain ⟨s₁, s₂, hw1_sp, hα_not_s1, hα_not_s2⟩ := hα_split
  let Φ := mkScaleEndo α c
  have hΦ : IsStdQuiverEndo K Q Φ := isStdQuiverEndo_mkScaleEndo α hc0
  let p₁ : QWalk Q := ⟨u, v, w₁, hw₁.1.2.1⟩
  let p₂ : QWalk Q := ⟨u, v, w₂, hw₂.1.2.1⟩
  have hΦp1 : Φ (walkElem K Q p₁) = c • walkElem K Q p₁ := by
    have hw : Q.IsWalk u v (s₁ ++ α :: s₂) := hw1_sp ▸ hw₁.1.2.1
    obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hw
    let ws1 : QWalk Q := ⟨u, z, s₁, hz1⟩
    let ws2 : QWalk Q := ⟨Q.tgt α, v, s₂, hz2.2⟩
    have hp1_eq : walkElem K Q p₁ = walkElem K Q ws1 * arrowElem K Q α * walkElem K Q ws2 := by
      have hm1 := walkElem_mul_eq (K := K) ws1 (QWalk.arrow α) hz2.1.symm
      rw [walkElem_arrow] at hm1
      have hm2 := walkElem_mul_eq (K := K) (ws1.comp (QWalk.arrow α) hz2.1.symm) ws2 rfl
      have : (ws1.comp (QWalk.arrow α) hz2.1.symm).comp ws2 rfl = p₁ :=
        QWalk.ext rfl rfl (by simp [ws1, ws2, p₁, QWalk.arrow, QWalk.comp, hw1_sp])
      rw [← this, ← hm2, ← hm1]
    rw [hp1_eq, map_mul, map_mul, mkScaleEndo_fixes_walk hα_not_s1,
      mkScaleEndo_fixes_walk hα_not_s2]
    dsimp [Φ, mkScaleEndo]; rw [mkQuiverEndo_arrow, if_pos rfl, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc]
  have hΦp2 : Φ (walkElem K Q p₂) = walkElem K Q p₂ := mkScaleEndo_fixes_walk hα_not2
  let g : PathAlgebra K Q := walkElem K Q p₁ + walkElem K Q p₂
  have hg_R2 : g ∈ arrowIdealPow K Q 2 :=
    TwoSidedIdeal.add_mem _ (walkElem_mem_arrowIdealPow 2 p₁ hlen1)
      (walkElem_mem_arrowIdealPow 2 p₂ hlen2)
  let m : ℕ := max w₁.length w₂.length + 1
  have hm2 : 2 ≤ m := by omega
  let I : Adm K Q := mkPrincipalAdm hg_R2 hm2
  let F : PathAlgebra K Q →ₗ[K] K := coeffLM K Q p₁ - coeffLM K Q p₂
  refine not_inj_of_witness hinj I hm2 le_sup_right hΦ
    ((le_sup_left : _ ≤ I.1) (TwoSidedIdeal.subset_span rfl)) ?_
  apply not_mem_span_singleton_sup_pow F
  · intro p q
    have hadd : walkElem K Q p * g * walkElem K Q q =
        walkElem K Q p * walkElem K Q p₁ * walkElem K Q q +
        walkElem K Q p * walkElem K Q p₂ * walkElem K Q q := by
      dsimp [g]; rw [mul_add, add_mul]
    rw [hadd, map_add]
    simp only [F, LinearMap.sub_apply, coeffLM_apply, coeff_mul_walkElem_mul_apply]
    have h11 : (p.w ++ w₁ ++ q.w = w₁) ↔ (p.w = [] ∧ q.w = []) := by
      constructor
      · intro h; exact simplePath_not_proper_infix hw₁.1 hw₁.1 h
      · rintro ⟨hp, hq⟩; simp [hp, hq]
    have h22 : (p.w ++ w₂ ++ q.w = w₂) ↔ (p.w = [] ∧ q.w = []) := by
      constructor
      · intro h; exact simplePath_not_proper_infix hw₂.1 hw₂.1 h
      · rintro ⟨hp, hq⟩; simp [hp, hq]
    have h12 : ¬ (p.w ++ w₁ ++ q.w = w₂) := fun h =>
      hα_not2 (h ▸ List.mem_append_left _ (List.mem_append_right _ hα_in1))
    have h21 : ¬ (p.w ++ w₂ ++ q.w = w₁) := by
      intro h
      obtain ⟨hl, hr⟩ := simplePath_not_proper_infix hw₁.1 hw₂.1 h
      rw [hl, hr, List.nil_append, List.append_nil] at h
      exact hne h.symm
    change ((if p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ w₁ ++ q.w = w₁ then (1 : K) else 0) -
      (if p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ w₁ ++ q.w = w₂ then 1 else 0)) +
      ((if p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ w₂ ++ q.w = w₁ then 1 else 0) -
      (if p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ w₂ ++ q.w = w₂ then 1 else 0)) = 0
    simp only [h11, h22, h12, h21, and_false, ↓reduceIte, sub_zero, zero_sub]
    ring
  · intro p hp
    simp only [F, LinearMap.sub_apply, coeffLM_apply, coeff_walkElem]
    rw [if_neg, if_neg]
    · simp
    · intro h; have := congr_arg (fun q => q.w.length) h; simp [p₂] at this; omega
    · intro h; have := congr_arg (fun q => q.w.length) h; simp [p₁] at this; omega
  · have hp_ne : p₁ ≠ p₂ := fun h => hne (congr_arg QWalk.w h)
    dsimp [g]
    rw [map_add, hΦp1, hΦp2, map_add, map_smul]
    simp only [F, LinearMap.sub_apply, coeffLM_apply, coeff_walkElem, smul_eq_mul,
      if_neg hp_ne, if_neg hp_ne.symm, ↓reduceIte, mul_one, sub_zero, zero_sub]
    intro h
    exact hc1 (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h))

/-- Under `CondC2`, if `Q.IsSimpleCycle u c` and `v ∈ Q.walkVertices u c`, there is at most one
simple path from `u` to `v`. -/
lemma unique_simplePath_to_same_cycle {Q : FinQuiver} (hC2 : Q.CondC2) {u v : Q.V}
    {c w₁ w₂ : List Q.A} (hc : Q.IsSimpleCycle u c) (hv : v ∈ Q.walkVertices u c)
    (h1 : Q.IsSimplePath u v w₁) (h2 : Q.IsSimplePath u v w₂) : w₁ = w₂ := by
  obtain ⟨d₁, d₂, hceq, hd1, hd2⟩ := (mem_walkVertices_iff hc.2.1).mp hv
  have huniq : ∀ w : List Q.A, Q.IsSimplePath u v w → w = d₁ := by
    intro w hw
    obtain ⟨k, hk⟩ := walk_on_cycle_self hC2 hc (w ++ d₂) (isWalk_append hw.2.1 hd2)
    cases k with
    | zero =>
      simp only [repeatList] at hk
      exact absurd (List.append_eq_nil_iff.mp hk).1 hw.1
    | succ k' =>
      cases k' with
      | zero =>
        simp only [repeatList, List.append_nil] at hk
        rw [hceq] at hk
        exact List.append_cancel_right hk
      | succ k'' =>
        -- `w ++ d₂ = c ++ c ++ ...` with `|d₂| < |c|`, so `c` is a prefix of `w`.
        exfalso
        have hd2_lt : d₂.length < c.length := by
          have hd1_ne : d₁ ≠ [] := by
            rintro rfl; simp only [FinQuiver.IsWalk] at hd1; subst hd1
            have hnd := hw.2.2
            have hlast : Q.walkVertices u w = (Q.walkVertices u w).dropLast ++ [u] := by
              have := (List.dropLast_append_getLast (walkVertices_ne_nil Q u w)).symm
              rwa [walkVertices_getLast hw.2.1] at this
            cases hw_c : w with
            | nil => exact hw.1 hw_c
            | cons e es =>
              rw [hw_c] at hlast hnd
              rw [hlast, List.nodup_append] at hnd
              have hst : u ∈ (Q.walkVertices u (e :: es)).dropLast := by
                simp only [FinQuiver.walkVertices]
                rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt e) es)]
                exact List.mem_cons_self ..
              exact hnd.2.2 u hst u (List.mem_singleton.mpr rfl) rfl
          have hpos := List.length_pos_of_ne_nil hd1_ne
          have := congr_arg List.length hceq; rw [List.length_append] at this; omega
        have hlen_w : c.length < w.length := by
          have := congr_arg List.length hk
          rw [List.length_append, repeatList_length] at this
          have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
          have hmul : 2 * c.length ≤ (k'' + 1 + 1) * c.length :=
            Nat.mul_le_mul_right c.length (by omega)
          omega
        -- Thus `w = c ++ s` for some nonempty `s`, so `u` appears twice in `walkVertices u w`!
        have hsplit : ∃ s : List Q.A, w = c ++ s := by
          have hpre : c <+: w ++ d₂ := by
            rw [hk, repeatList_succ]; exact List.prefix_append _ _
          obtain ⟨t, ht⟩ := hpre
          have hle : c.length ≤ w.length := by omega
          refine ⟨w.drop c.length, ?_⟩
          have htake : w.take c.length = c := by
            have := congr_arg (List.take c.length) ht
            rw [List.take_left, List.take_append_of_le_length hle] at this
            exact this.symm
          exact (List.take_append_drop c.length w).symm.trans (by rw [htake])
        obtain ⟨s, rfl⟩ := hsplit
        have hnd := hw.2.2
        rw [walkVertices_append hc.2.1, List.nodup_append] at hnd
        have hst : u ∈ (Q.walkVertices u c).dropLast := by
          cases hc_c : c with
          | nil => exact absurd hc_c hc.1
          | cons e es =>
            simp only [FinQuiver.walkVertices]
            rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt e) es)]
            exact List.mem_cons_self ..
        exact hnd.2.2 u hst u (mem_walkVertices_start Q u s) rfl
  exact (huniq w₁ h1).trans (huniq w₂ h2).symm

/-- Dual of `unique_simplePath_to_same_cycle`: if `Q.IsSimpleCycle v c` and
`u ∈ Q.walkVertices v c`, there is at most one simple path from `u` to `v`. -/
lemma unique_simplePath_from_same_cycle {Q : FinQuiver} (hC2 : Q.CondC2) {u v : Q.V}
    {c w₁ w₂ : List Q.A} (hc : Q.IsSimpleCycle v c) (hu : u ∈ Q.walkVertices v c)
    (h1 : Q.IsSimplePath u v w₁) (h2 : Q.IsSimplePath u v w₂) : w₁ = w₂ := by
  obtain ⟨d₁, d₂, hceq, hd1, hd2⟩ := (mem_walkVertices_iff hc.2.1).mp hu
  have huniq : ∀ w : List Q.A, Q.IsSimplePath u v w → w = d₂ := by
    intro w hw
    obtain ⟨k, hk⟩ := walk_on_cycle_self hC2 hc (d₁ ++ w) (isWalk_append hd1 hw.2.1)
    cases k with
    | zero =>
      simp only [repeatList] at hk
      exact absurd (List.append_eq_nil_iff.mp hk).2 hw.1
    | succ k' =>
      cases k' with
      | zero =>
        simp only [repeatList, List.append_nil] at hk
        rw [hceq] at hk
        exact List.append_cancel_left hk
      | succ k'' =>
        exfalso
        have hd1_lt : d₁.length < c.length := by
          have hd2_ne : d₂ ≠ [] := by
            rintro rfl; simp only [FinQuiver.IsWalk] at hd2; subst hd2
            have hnd := hw.2.2
            have hlast : Q.walkVertices u w = (Q.walkVertices u w).dropLast ++ [u] := by
              have := (List.dropLast_append_getLast (walkVertices_ne_nil Q u w)).symm
              rwa [walkVertices_getLast hw.2.1] at this
            cases hw_c : w with
            | nil => exact hw.1 hw_c
            | cons e es =>
              rw [hw_c] at hlast hnd
              rw [hlast, List.nodup_append] at hnd
              have hst : u ∈ (Q.walkVertices u (e :: es)).dropLast := by
                simp only [FinQuiver.walkVertices]
                rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt e) es)]
                exact List.mem_cons_self ..
              exact hnd.2.2 u hst u (List.mem_singleton.mpr rfl) rfl
          have hpos := List.length_pos_of_ne_nil hd2_ne
          have := congr_arg List.length hceq; rw [List.length_append] at this; omega
        have hlen_w : c.length < w.length := by
          have := congr_arg List.length hk
          rw [List.length_append, repeatList_length] at this
          have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
          have hmul : 2 * c.length ≤ (k'' + 1 + 1) * c.length :=
            Nat.mul_le_mul_right c.length (by omega)
          omega
        -- `c` is a suffix of `w` (`d₁ ++ w = repeatList (k'' + 1) c ++ c`), so `v` repeats in `w`!
        have hsplit : ∃ s : List Q.A, w = s ++ c := by
          have hk' : d₁ ++ w = repeatList (k'' + 1) c ++ c := by
            rw [hk, repeatList_succ_right]
          refine ⟨w.take (w.length - c.length), ?_⟩
          have hdrop : w.drop (w.length - c.length) = c := by
            have h1 := congr_arg (List.drop (d₁.length + (w.length - c.length))) hk'
            have hlen_eq : d₁.length + (w.length - c.length) = (repeatList (k'' + 1) c).length := by
              have := congr_arg List.length hk'
              rw [List.length_append, List.length_append] at this; omega
            rw [hlen_eq, List.drop_left] at h1
            rw [← hlen_eq, List.drop_append] at h1
            have h0 : d₁.drop (d₁.length + (w.length - c.length)) = [] :=
              List.drop_eq_nil_of_le (by omega)
            rw [h0, List.nil_append, Nat.add_sub_cancel_left] at h1
            exact h1
          exact (List.take_append_drop (w.length - c.length) w).symm.trans (by rw [hdrop])
        obtain ⟨s, rfl⟩ := hsplit
        obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hw.2.1
        have hzv : z = v := by
          cases hc_c : c with
          | nil => exact absurd hc_c hc.1
          | cons e es => rw [hc_c] at hz2 hc; exact hz2.1.symm.trans hc.2.1.1
        subst z
        have hnd := hw.2.2
        rw [walkVertices_append hz1, List.nodup_append] at hnd
        have hnd_c := hnd.2.1
        have hlast : Q.walkVertices v c = (Q.walkVertices v c).dropLast ++ [v] := by
          have := (List.dropLast_append_getLast (walkVertices_ne_nil Q v c)).symm
          rwa [walkVertices_getLast hc.2.1] at this
        cases hc_c : c with
        | nil => exact absurd hc_c hc.1
        | cons e es =>
          rw [hc_c] at hlast hnd_c
          rw [hlast, List.nodup_append] at hnd_c
          have hst : v ∈ (Q.walkVertices v (e :: es)).dropLast := by
            simp only [FinQuiver.walkVertices]
            rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt e) es)]
            exact List.mem_cons_self ..
          exact hnd_c.2.2 v hst v (List.mem_singleton.mpr rfl) rfl
  exact (huniq w₁ h1).trans (huniq w₂ h2).symm

/-- Necessity of `CondC5F2` (given `CondC1` and `CondC2`). -/
lemma nec_C5F2 {K : Type} [Field K] {Q : FinQuiver}
    (hinj : ∀ I J : Adm K Q, AdmIso K Q I J → I = J) (hC1 : Q.CondC1) (hC2 : Q.CondC2) :
    Q.CondC5F2 := by
  constructor
  · -- Part 1: no bypass of length ≥ 2.
    intro a w ha hw
    by_contra hge
    exact nec_no_bypass hinj a w ha hw (by omega)
  · -- Part 2: if `OnCycle u ∨ OnCycle v`, at most one active simple path `u → v`.
    intro u v w₁ w₂ hcyc hw₁ hw₂
    by_contra hne
    -- Both `w₁` and `w₂` have length ≥ 2 (same argument as in `nec_C5`).
    have hlen1 : 2 ≤ w₁.length := by
      by_contra hlt
      cases hw1_c : w₁ with
      | nil => exact hw₁.1.1 hw1_c
      | cons a as =>
        cases as with
        | nil =>
          have ha : Q.IsActiveArrow a := hw₁.2 a (by rw [hw1_c]; simp)
          have hsrc : Q.src a = u := by rw [hw1_c] at hw₁; exact hw₁.1.2.1.1
          have htgt : Q.tgt a = v := by rw [hw1_c] at hw₁; exact hw₁.1.2.1.2
          have hlen2 : 2 ≤ w₂.length := by
            by_contra hlt2
            cases hw2_c : w₂ with
            | nil => exact hw₂.1.1 hw2_c
            | cons b bs =>
              cases bs with
              | nil =>
                have hb_src : Q.src b = Q.src a := by
                  rw [hw2_c] at hw₂; exact hw₂.1.2.1.1.trans hsrc.symm
                have hb_tgt : Q.tgt b = Q.tgt a := by
                  rw [hw2_c] at hw₂; exact hw₂.1.2.1.2.trans htgt.symm
                have hba := no_parallel_active_arrows hC1 ha hb_src hb_tgt
                exact hne (by rw [hw1_c, hw2_c, hba])
              | cons _ _ => simp [hw2_c] at hlt2
          exact nec_no_bypass hinj a w₂ ha (hsrc ▸ htgt ▸ hw₂) hlen2
        | cons _ _ => simp [hw1_c] at hlt
    have hlen2 : 2 ≤ w₂.length := by
      by_contra hlt
      cases hw2_c : w₂ with
      | nil => exact hw₂.1.1 hw2_c
      | cons b bs =>
        cases bs with
        | nil =>
          have hb : Q.IsActiveArrow b := hw₂.2 b (by rw [hw2_c]; simp)
          have hsrc : Q.src b = u := by rw [hw2_c] at hw₂; exact hw₂.1.2.1.1
          have htgt : Q.tgt b = v := by rw [hw2_c] at hw₂; exact hw₂.1.2.1.2
          exact nec_no_bypass hinj b w₁ hb (hsrc ▸ htgt ▸ hw₁) hlen1
        | cons _ _ => simp [hw2_c] at hlt
    rcases hcyc with ⟨c, hc⟩ | ⟨c, hc⟩
    · -- Subcase `OnCycle u`: `v ∉ walkVertices u c` by `unique_simplePath_to_same_cycle`.
      have hv_not_c : v ∉ Q.walkVertices u c := fun hv =>
        hne (unique_simplePath_to_same_cycle hC2 hc hv hw₁.1 hw₂.1)
      -- Split `c = init ++ [α]` (last arrow `α` has `tgt α = u`).
      rcases List.eq_nil_or_concat c with hnil | ⟨init, α, hc_eq⟩
      · exact hc.1 hnil
      rw [List.concat_eq_append] at hc_eq
      have hα_tgt : Q.tgt α = u := by
        have hw : Q.IsWalk u u (init ++ [α]) := hc_eq ▸ hc.2.1
        obtain ⟨z, _, hz2⟩ := isWalk_append_iff.mp hw
        exact hz2.2
      have hα_not_init : α ∉ init := by
        intro hmem
        have hw : Q.IsWalk u u (init ++ [α]) := hc_eq ▸ hc.2.1
        obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hw
        have hu_in_init : u ∈ (Q.walkVertices u init).tail := by
          cases hinit_c : init with
          | nil => rw [hinit_c] at hmem; cases hmem
          | cons e es =>
            rw [hinit_c] at hmem hz1
            simp only [FinQuiver.walkVertices, List.tail_cons]
            rcases List.mem_cons.mp hmem with rfl | hes
            · rw [hα_tgt]; exact mem_walkVertices_start Q u es
            · rw [← hα_tgt]; exact tgt_mem_walkVertices hz1.2 hes
        have hnd := hc.2.2
        rw [hc_eq, walkVertices_dropLast_append hz1] at hnd
        have hnd1 := (List.nodup_append.mp hnd).1
        -- `u` appears in the tail of `(walkVertices u (init ++ [α])).dropLast`, violating `Nodup`.
        have hu_in_drop : u ∈ (Q.walkVertices u (init ++ [α])).dropLast.tail := by
          rw [walkVertices_dropLast_append hz1]
          have hinit_ne : init ≠ [] := by rintro rfl; cases hmem
          cases hinit_c : init with
          | nil => exact absurd hinit_c hinit_ne
          | cons e es =>
            rw [hinit_c] at hmem hz1
            simp only [FinQuiver.walkVertices]
            rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt e) es),
              List.cons_append, List.tail_cons, List.mem_append]
            have hlast : Q.walkVertices (Q.tgt e) es =
                (Q.walkVertices (Q.tgt e) es).dropLast ++ [z] := by
              have := (List.dropLast_append_getLast (walkVertices_ne_nil Q (Q.tgt e) es)).symm
              rwa [walkVertices_getLast hz1.2] at this
            have hu_in : u ∈ Q.walkVertices (Q.tgt e) es := by
              rcases List.mem_cons.mp hmem with rfl | hes
              · rw [hα_tgt]; exact mem_walkVertices_start Q u es
              · rw [← hα_tgt]; exact tgt_mem_walkVertices hz1.2 hes
            rw [hlast, List.mem_append, List.mem_singleton] at hu_in
            rcases hu_in with h1 | rfl
            · left; exact h1
            · right; simp
        cases hc_c : c with
        | nil => exact hc.1 hc_c
        | cons e es =>
          have hndc := hc.2.2
          rw [hc_c] at hndc
          simp only [FinQuiver.walkVertices] at hndc
          rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt e) es),
            List.nodup_cons] at hndc
          rw [← hc_eq, hc_c] at hu_in_drop
          simp only [FinQuiver.walkVertices] at hu_in_drop
          rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt e) es),
            List.tail_cons] at hu_in_drop
          exact hndc.1 hu_in_drop
      have hα_not_sp : ∀ w : List Q.A, Q.IsSimplePath u v w → α ∉ w := by
        intro w hw hmem
        cases hw_c : w with
        | nil => exact hw.1 hw_c
        | cons e es =>
          rw [hw_c] at hw hmem
          have hnd := hw.2.2
          simp only [FinQuiver.walkVertices, List.nodup_cons] at hnd
          rcases List.mem_cons.mp hmem with rfl | hes
          · exact hnd.1 (hα_tgt ▸ mem_walkVertices_start Q (Q.tgt α) es)
          · exact hnd.1 (hα_tgt ▸ tgt_mem_walkVertices hw.2.1.2 hes)
      have hα_not_w1 : α ∉ w₁ := hα_not_sp w₁ hw₁.1
      have hα_not_w2 : α ∉ w₂ := hα_not_sp w₂ hw₂.1
      -- Helper: for any simple paths `w, w' : u → v` (with `v ∉ V(c)`), if `p.v = u` and
      -- `p.w ++ w ++ q.w = repeatList a c ++ w'`, then `p.w = repeatList a c ∧ w = w' ∧ q.w = []`.
      have hmatch_u : ∀ (a : ℕ) (w w' : List Q.A) (p q : QWalk Q),
          Q.IsSimplePath u v w → Q.IsSimplePath u v w' →
          p.v = u → p.w ++ w ++ q.w = repeatList a c ++ w' →
          p.w = repeatList a c ∧ w = w' ∧ q.w = [] := by
        intro a w w' p q hw hw' hpv heq
        have hlen_p : p.w.length ≤ (repeatList a c).length := by
          by_contra hgt
          -- If `p.w.length > |c^a|`, `p.w = c^a ++ r` with `r` a nonempty prefix of `w'`.
          have hle : (repeatList a c).length ≤ p.w.length := by omega
          have hr_pre : p.w.drop (repeatList a c).length <+: w' := by
            have h1 := congr_arg (List.drop (repeatList a c).length) heq
            rw [List.drop_left] at h1
            have h2 : (p.w ++ w ++ q.w).drop (repeatList a c).length =
                p.w.drop (repeatList a c).length ++ (w ++ q.w) := by
              rw [List.append_assoc, List.drop_append_of_le_length hle]
            rw [h2] at h1
            exact ⟨w ++ q.w, h1⟩
          obtain ⟨s, hs⟩ := hr_pre
          have hr_ne : p.w.drop (repeatList a c).length ≠ [] := by
            intro h; have := congr_arg List.length h
            rw [List.length_drop, List.length_nil] at this; omega
          have hr_walk : Q.IsWalk u u (p.w.drop (repeatList a c).length) := by
            have htake : p.w.take (repeatList a c).length = repeatList a c := by
              have h1 := congr_arg (List.take (repeatList a c).length) heq
              rw [List.take_left, List.append_assoc, List.take_append_of_le_length hle] at h1
              exact h1
            have hp_sp : p.w = repeatList a c ++ p.w.drop (repeatList a c).length :=
              (List.take_append_drop (repeatList a c).length p.w).symm.trans (by rw [htake])
            have hp_w : Q.IsWalk p.u u (repeatList a c ++ p.w.drop (repeatList a c).length) := by
              rw [← hp_sp, ← hpv]; exact p.hw
            obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hp_w
            have hzu : z = u := by
              cases a with
              | zero =>
                simp only [repeatList] at hgt
                have hpu : p.u = u := by
                  have h1 : p.w.head? = w'.head? := by
                    cases hpw : p.w with
                    | nil => simp [hpw] at hgt
                    | cons e es =>
                      cases hw'c : w' with
                      | nil => exact absurd hw'c hw'.1
                      | cons f fs =>
                        rw [hpw, hw'c, repeatList_zero, List.nil_append, List.cons_append,
                          List.cons_append, List.cons.injEq] at heq
                        simp [heq.1]
                  cases hpw : p.w with
                  | nil => simp [hpw] at hgt
                  | cons e es =>
                    cases hw'c : w' with
                    | nil => exact absurd hw'c hw'.1
                    | cons f fs =>
                      rw [hpw, hw'c] at h1
                      simp only [List.head?_cons, Option.some.injEq] at h1
                      have hpe := p.hw; rw [hpw] at hpe
                      have hw'e := hw'.2.1; rw [hw'c] at hw'e
                      exact hpe.1.symm.trans (h1 ▸ hw'e.1)
                simp only [repeatList, FinQuiver.IsWalk] at hz1; exact hz1.symm.trans hpu
              | succ a' =>
                have hrep_walk := isWalk_repeatList hc.2.1 (a' + 1)
                have hpu : p.u = u := by
                  cases hc_c : c with
                  | nil => exact absurd hc_c hc.1
                  | cons e es =>
                    cases hpw : p.w with
                    | nil => simp [hpw] at hgt
                    | cons f fs =>
                      rw [hpw, repeatList_succ, hc_c, List.cons_append, List.cons_append,
                        List.cons_append, List.cons_append, List.cons.injEq] at heq
                      have hpe := p.hw; rw [hpw] at hpe
                      have hce := hc.2.1; rw [hc_c] at hce
                      exact hpe.1.symm.trans (heq.1 ▸ hce.1)
                exact isWalk_unique_tgt (hpu ▸ hz1) hrep_walk
            exact hzu ▸ hz2
          have hnd := hw'.2.2
          rw [← hs, walkVertices_append hr_walk, List.nodup_append] at hnd
          have hst : u ∈ (Q.walkVertices u (p.w.drop (repeatList a c).length)).dropLast := by
            cases hrc : p.w.drop (repeatList a c).length with
            | nil => exact absurd hrc hr_ne
            | cons e es =>
              simp only [FinQuiver.walkVertices]
              rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt e) es)]
              exact List.mem_cons_self ..
          exact hnd.2.2 u hst u (mem_walkVertices_start Q u s) rfl
        have hlen_eq : p.w.length = (repeatList a c).length := by
          by_contra hlt_ne
          have hlt : p.w.length < (repeatList a c).length := by omega
          -- Then `repeatList a c = p.w ++ rem` with `rem ≠ []`, and `w` is either a prefix of `rem`
          -- `repeatList a c = p.w ++ rem` (`rem ≠ []`): compare lengths of `rem` and `w`.
          let rem := (repeatList a c).drop p.w.length
          have hrem_ne : rem ≠ [] := by
            intro h; have := congr_arg List.length h
            rw [List.length_drop, List.length_nil] at this; omega
          have hrem_eq : p.w ++ rem = repeatList a c := by
            have htake : (repeatList a c).take p.w.length = p.w := by
              have h1 := congr_arg (List.take p.w.length) heq
              rw [List.append_assoc, List.take_left, List.take_append_of_le_length (by omega)] at h1
              exact h1.symm
            exact (by rw [htake] : p.w ++ rem =
              (repeatList a c).take p.w.length ++ (repeatList a c).drop p.w.length).trans
              (List.take_append_drop p.w.length (repeatList a c))
          have hpu : p.u = u := by
            cases hpw : p.w with
            | nil =>
              have h1 : Q.IsWalk p.u p.v [] := hpw ▸ p.hw
              exact h1.trans hpv
            | cons e es =>
              have ha_pos : 1 ≤ a := by
                cases a with | zero => simp [repeatList] at hlt | succ _ => omega
              obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
              cases hc_c : c with
              | nil => exact absurd hc_c hc.1
              | cons f fs =>
                rw [hpw, repeatList_succ, hc_c, List.cons_append, List.cons_append,
                  List.cons_append, List.cons_append, List.cons.injEq] at heq
                have hpe := p.hw; rw [hpw] at hpe
                have hce := hc.2.1; rw [hc_c] at hce
                exact hpe.1.symm.trans (heq.1 ▸ hce.1)
          have hpw_uu : Q.IsWalk u u p.w := by have h := p.hw; rwa [hpu, hpv] at h
          have hrem_walk : Q.IsWalk u u rem := by
            have hrep_w : Q.IsWalk u u (p.w ++ rem) := hrem_eq ▸ isWalk_repeatList hc.2.1 a
            obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hrep_w
            have hzu : z = u := isWalk_unique_tgt hz1 hpw_uu
            exact hzu ▸ hz2
          have htail_eq : w ++ q.w = rem ++ w' := by
            have := heq
            rw [← hrem_eq, List.append_assoc, List.append_assoc] at this
            exact List.append_cancel_left this
          by_cases hcmp : rem.length ≤ w.length
          · -- `rem` is a nonempty prefix of `w` with `IsWalk u u rem`, contradicting `w.Nodup`!
            have hw_sp : w = rem ++ w.drop rem.length := by
              have htake : w.take rem.length = rem := by
                have h1 := congr_arg (List.take rem.length) htail_eq
                rw [List.take_append_of_le_length hcmp, List.take_left] at h1
                exact h1
              exact (List.take_append_drop rem.length w).symm.trans (by rw [htake])
            have hnd := hw.2.2
            rw [hw_sp, walkVertices_append hrem_walk, List.nodup_append] at hnd
            have hst : u ∈ (Q.walkVertices u rem).dropLast := by
              cases hrc : rem with
              | nil => exact absurd hrc hrem_ne
              | cons e es =>
                simp only [FinQuiver.walkVertices]
                rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt e) es)]
                exact List.mem_cons_self ..
            exact hnd.2.2 u hst u (mem_walkVertices_start Q u (w.drop rem.length)) rfl
          · -- `w` is a prefix of `rem`, hence `v ∈ V(c)`, contradiction!
            have hrem_sp : rem = w ++ rem.drop w.length := by
              have htake : rem.take w.length = w := by
                have h1 := congr_arg (List.take w.length) htail_eq
                rw [List.take_left, List.take_append_of_le_length (by omega)] at h1
                exact h1.symm
              exact (List.take_append_drop w.length rem).symm.trans (by rw [htake])
            have hv_in_rem : v ∈ Q.walkVertices u rem := by
              have : Q.IsWalk u u (w ++ rem.drop w.length) := hrem_sp ▸ hrem_walk
              obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp this
              have hzv : z = v := isWalk_unique_tgt hz1 hw.2.1
              exact (mem_walkVertices_iff hrem_walk).mpr
                ⟨w, rem.drop w.length, hrem_sp, hw.2.1, hzv ▸ hz2⟩
            have hv_in_rep : v ∈ Q.walkVertices u (repeatList a c) := by
              rw [← hrem_eq, walkVertices_append hpw_uu, List.mem_append]
              exact Or.inr hv_in_rem
            have hrep_sub : ∀ k, ∀ z ∈ Q.walkVertices u (repeatList k c),
                z ∈ Q.walkVertices u c := by
              intro k
              induction k with
              | zero =>
                intro z hz; simp only [repeatList, FinQuiver.walkVertices, List.mem_singleton] at hz
                subst z; exact mem_walkVertices_start Q u c
              | succ k ih =>
                intro z hz
                rw [repeatList_succ, walkVertices_append hc.2.1, List.mem_append] at hz
                rcases hz with h1 | h2
                · exact List.mem_of_mem_dropLast h1
                · exact ih z h2
            exact hv_not_c (hrep_sub a v hv_in_rep)
        have h1 := List.append_inj (by simpa [List.append_assoc] using heq) hlen_eq
        obtain ⟨_, hr⟩ := simplePath_not_proper_infix hw' hw (l := []) (r := q.w)
          (by simpa only [List.nil_append] using h1.2)
        rw [hr, List.append_nil] at h1
        exact ⟨h1.1, h1.2, hr⟩
      -- Construct shift endomorphism `Φ : α ↦ α + α * c`, generator `g`, functional `F`.
      let wc : QWalk Q := ⟨u, u, c, hc.2.1⟩
      let δ : PathAlgebra K Q := arrowElem K Q α * walkElem K Q wc
      have hδ_src : vertexElem K Q (Q.src α) * δ = δ := by
        dsimp [δ]; rw [← mul_assoc, vertexElem_src_mul_arrow]
      have hδ_tgt : δ * vertexElem K Q (Q.tgt α) = δ := by
        dsimp [δ]; rw [hα_tgt, mul_assoc, walkElem_mul_tgt]
      have hδ_R2 : δ ∈ arrowIdealPow K Q 2 := by
        have hm := walkElem_mul_eq (K := K) (QWalk.arrow α) wc hα_tgt
        rw [walkElem_arrow] at hm
        change arrowElem K Q α * walkElem K Q wc ∈ arrowIdealPow K Q 2
        rw [hm]
        exact walkElem_mem_arrowIdealPow 2 _ (by
          have := List.length_pos_of_ne_nil hc.1; simp [wc, QWalk.arrow]; omega)
      let Φ := mkShiftEndo α δ hδ_src hδ_tgt
      have hΦ : IsStdQuiverEndo K Q Φ := isStdQuiverEndo_mkShiftEndo α δ hδ_src hδ_tgt hδ_R2
      have hΦc : Φ (walkElem K Q wc) = walkElem K Q wc + walkElem K Q wc * walkElem K Q wc := by
        have hw : Q.IsWalk u u (init ++ [α]) := hc_eq ▸ hc.2.1
        obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hw
        let winit : QWalk Q := ⟨u, z, init, hz1⟩
        have hwc_eq : walkElem K Q wc = walkElem K Q winit * arrowElem K Q α := by
          have hm := walkElem_mul_eq (K := K) winit (QWalk.arrow α) hz2.1.symm
          rw [walkElem_arrow] at hm
          have : winit.comp (QWalk.arrow α) hz2.1.symm = wc :=
            QWalk.ext rfl hα_tgt (by simp [winit, wc, QWalk.arrow, QWalk.comp, hc_eq])
          rw [← this, ← hm]
        rw [hwc_eq, map_mul, mkShiftEndo_fixes_walk hδ_src hδ_tgt hα_not_init]
        dsimp [Φ, mkShiftEndo]; rw [mkQuiverEndo_arrow, if_pos rfl, mul_add]
        congr 1; dsimp [δ]; rw [← mul_assoc, ← hwc_eq]
      let p₁ : QWalk Q := ⟨u, v, w₁, hw₁.1.2.1⟩
      let p₂ : QWalk Q := ⟨u, v, w₂, hw₂.1.2.1⟩
      let w_c1 : QWalk Q := wc.comp p₁ rfl
      let w_cc1 : QWalk Q := (wc.comp wc rfl).comp p₁ rfl
      let w_c2 : QWalk Q := wc.comp p₂ rfl
      let g : PathAlgebra K Q := walkElem K Q w_c1 - walkElem K Q p₂
      have hg_R2 : g ∈ arrowIdealPow K Q 2 :=
        TwoSidedIdeal.sub_mem _
          (walkElem_mem_arrowIdealPow 2 w_c1 (by simp [w_c1, p₁]; omega))
          (walkElem_mem_arrowIdealPow 2 p₂ hlen2)
      let m : ℕ := max (w₁.length + 2 * c.length) (w₂.length + c.length) + 1
      have hm2 : 2 ≤ m := by omega
      let I : Adm K Q := mkPrincipalAdm hg_R2 hm2
      let F : PathAlgebra K Q →ₗ[K] K := coeffLM K Q w_cc1 + coeffLM K Q w_c2
      refine not_inj_of_witness hinj I hm2 le_sup_right hΦ
        ((le_sup_left : _ ≤ I.1) (TwoSidedIdeal.subset_span rfl)) ?_
      apply not_mem_span_singleton_sup_pow F
      · intro p q
        have hsub : walkElem K Q p * g * walkElem K Q q =
            walkElem K Q p * walkElem K Q w_c1 * walkElem K Q q -
            walkElem K Q p * walkElem K Q p₂ * walkElem K Q q := by
          dsimp [g]; rw [mul_sub, sub_mul]
        rw [hsub, map_sub]
        simp only [F, LinearMap.add_apply, coeffLM_apply, coeff_mul_walkElem_mul_apply]
        have h1 : (p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ w_c1.w ++ q.w = w_cc1.w) ↔
            (p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w = c ∧ q.w = []) := by
          constructor
          · rintro ⟨hpv, hqu, hpu, hqv, heq⟩
            let pc : QWalk Q := p.comp wc hpv
            have hpc_eq : pc.w ++ w₁ ++ q.w = repeatList 2 c ++ w₁ := by
              simpa [pc, w_c1, w_cc1, wc, p₁, QWalk.comp, repeatList, List.append_assoc] using heq
            obtain ⟨hl, _, hr⟩ := hmatch_u 2 w₁ w₁ pc q hw₁.1 hw₁.1 rfl hpc_eq
            simp only [pc, QWalk.comp, wc, repeatList, List.append_nil] at hl
            exact ⟨hpv, hqu, hpu, hqv, List.append_cancel_right hl, hr⟩
          · rintro ⟨hpv, hqu, hpu, hqv, hp, hq⟩
            exact ⟨hpv, hqu, hpu, hqv, by simp [w_c1, w_cc1, wc, p₁, QWalk.comp, hp, hq]⟩
        have h2 : ¬ (p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ w_c1.w ++ q.w = w_c2.w) := by
          rintro ⟨hpv, _, _, _, heq⟩
          let pc : QWalk Q := p.comp wc hpv
          have hpc_eq : pc.w ++ w₁ ++ q.w = repeatList 1 c ++ w₂ := by
            simpa [pc, w_c1, w_c2, wc, p₁, p₂, QWalk.comp, repeatList, List.append_assoc] using heq
          obtain ⟨_, hw12, _⟩ := hmatch_u 1 w₁ w₂ pc q hw₁.1 hw₂.1 rfl hpc_eq
          exact hne hw12
        have h3 : ¬ (p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ p₂.w ++ q.w = w_cc1.w) := by
          rintro ⟨hpv, _, _, _, heq⟩
          have hp_eq : p.w ++ w₂ ++ q.w = repeatList 2 c ++ w₁ := by
            simpa [w_cc1, wc, p₁, p₂, QWalk.comp, repeatList, List.append_assoc] using heq
          obtain ⟨_, hw21, _⟩ := hmatch_u 2 w₂ w₁ p q hw₂.1 hw₁.1 hpv hp_eq
          exact hne hw21.symm
        have h4 : (p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ p₂.w ++ q.w = w_c2.w) ↔
            (p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w = c ∧ q.w = []) := by
          constructor
          · rintro ⟨hpv, hqu, hpu, hqv, heq⟩
            have hp_eq : p.w ++ w₂ ++ q.w = repeatList 1 c ++ w₂ := by
              simpa [w_c2, wc, p₂, QWalk.comp, repeatList, List.append_assoc] using heq
            obtain ⟨hl, _, hr⟩ := hmatch_u 1 w₂ w₂ p q hw₂.1 hw₂.1 hpv hp_eq
            simp only [repeatList, List.append_nil] at hl
            exact ⟨hpv, hqu, hpu, hqv, hl, hr⟩
          · rintro ⟨hpv, hqu, hpu, hqv, hp, hq⟩
            exact ⟨hpv, hqu, hpu, hqv, by simp [w_c2, wc, p₂, QWalk.comp, hp, hq]⟩
        change ((if p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ w_c1.w ++ q.w = w_cc1.w
            then (1 : K) else 0) +
          (if p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ w_c1.w ++ q.w = w_c2.w
            then 1 else 0)) -
          ((if p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ p₂.w ++ q.w = w_cc1.w
            then 1 else 0) +
          (if p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ p₂.w ++ q.w = w_c2.w
            then 1 else 0)) = 0
        simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, zero_add, sub_self]
      · intro p hp
        simp only [F, LinearMap.add_apply, coeffLM_apply, coeff_walkElem]
        rw [if_neg, if_neg]
        · simp
        · intro h; have := congr_arg (fun q => q.w.length) h
          simp only [w_c2, wc, p₂, QWalk.comp, List.length_append] at this; omega
        · intro h; have := congr_arg (fun q => q.w.length) h
          simp only [w_cc1, wc, p₁, QWalk.comp, List.length_append] at this; omega
      · have hwc1_eq : walkElem K Q w_c1 = walkElem K Q wc * walkElem K Q p₁ :=
          (walkElem_mul_eq (K := K) wc p₁ rfl).symm
        have hwcc1_eq : walkElem K Q w_cc1 =
            walkElem K Q wc * walkElem K Q wc * walkElem K Q p₁ := by
          rw [walkElem_mul_eq (K := K) wc wc rfl, walkElem_mul_eq (K := K) (wc.comp wc rfl) p₁ rfl]
        have hΦg : Φ g = walkElem K Q w_c1 + walkElem K Q w_cc1 - walkElem K Q p₂ := by
          dsimp [g]
          rw [map_sub, hwc1_eq, map_mul, hΦc, mkShiftEndo_fixes_walk hδ_src hδ_tgt hα_not_w1,
            mkShiftEndo_fixes_walk hδ_src hδ_tgt hα_not_w2, add_mul, ← hwc1_eq, ← hwcc1_eq]
        rw [hΦg, map_sub, map_add]
        simp only [F, LinearMap.add_apply, coeffLM_apply, coeff_walkElem]
        have hc_pos : 0 < c.length := List.length_pos_of_ne_nil hc.1
        have hne1 : w_c1 ≠ w_cc1 := fun h => by
          have := congr_arg (fun q => q.w.length) h
          simp only [w_c1, w_cc1, wc, p₁, QWalk.comp, List.length_append] at this; omega
        have hne2 : w_c1 ≠ w_c2 := fun h => by
          have := congr_arg QWalk.w h
          simp only [w_c1, w_c2, wc, p₁, p₂, QWalk.comp] at this
          exact hne (List.append_cancel_left this)
        have hne3 : w_cc1 ≠ w_c2 := fun h => by
          have hw := congr_arg QWalk.w h
          simp only [w_cc1, w_c2, wc, p₁, p₂, QWalk.comp, List.append_assoc] at hw
          have hw' := List.append_cancel_left hw
          exact hα_not_w2 (hw' ▸ List.mem_append_left _ (hc_eq ▸ List.mem_append_right _ (by simp)))
        have hne4 : p₂ ≠ w_cc1 := fun h => by
          have hw : w₂ = c ++ c ++ w₁ := by
            simpa [p₂, w_cc1, wc, p₁, QWalk.comp] using congr_arg QWalk.w h
          exact hα_not_w2 (hw ▸ List.mem_append_left _ (List.mem_append_left _
            (hc_eq ▸ List.mem_append_right _ (by simp))))
        have hne5 : p₂ ≠ w_c2 := fun h => by
          have := congr_arg (fun q => q.w.length) h
          simp only [w_c2, wc, p₂, QWalk.comp, List.length_append] at this; omega
        simp [hne1, hne2, hne3, hne4, hne5]
    · -- Subcase `OnCycle v`: exact right-hand dual!
      have hu_not_c : u ∉ Q.walkVertices v c := fun hu =>
        hne (unique_simplePath_from_same_cycle hC2 hc hu hw₁.1 hw₂.1)
      cases hc_c : c with
      | nil => exact hc.1 hc_c
      | cons α rest =>
      rw [hc_c] at hc hu_not_c
      have hα_src : Q.src α = v := hc.2.1.1
      have hα_not_rest : α ∉ rest := simpleCycle_head_not_mem_tail hc
      have hα_not_sp : ∀ w : List Q.A, Q.IsSimplePath u v w → α ∉ w := by
        intro w hw hmem
        have hlast : Q.walkVertices u w = (Q.walkVertices u w).dropLast ++ [v] := by
          have := (List.dropLast_append_getLast (walkVertices_ne_nil Q u w)).symm
          rwa [walkVertices_getLast hw.2.1] at this
        have hsrc_in : v ∈ (Q.walkVertices u w).dropLast :=
          hα_src ▸ src_mem_walkVertices_dropLast hw.2.1 hmem
        have hnd := hw.2.2
        rw [hlast, List.nodup_append] at hnd
        exact hnd.2.2 v hsrc_in v (List.mem_singleton.mpr rfl) rfl
      have hα_not_w1 : α ∉ w₁ := hα_not_sp w₁ hw₁.1
      have hα_not_w2 : α ∉ w₂ := hα_not_sp w₂ hw₂.1
      -- Dual matching lemma: if `q.u = v` and `p.w ++ w ++ q.w = w' ++ repeatList a (α :: rest)`
      -- with `u ∉ V(c)`, then `p.w = [] ∧ w = w' ∧ q.w = repeatList a (α :: rest)`.
      have hmatch_v : ∀ (a : ℕ) (w w' : List Q.A) (p q : QWalk Q),
          Q.IsSimplePath u v w → Q.IsSimplePath u v w' →
          q.u = v → p.w ++ w ++ q.w = w' ++ repeatList a (α :: rest) →
          p.w = [] ∧ w = w' ∧ q.w = repeatList a (α :: rest) := by
        intro a w w' p q hw hw' hqu heq
        have hlen_q : q.w.length ≤ (repeatList a (α :: rest)).length := by
          by_contra hgt
          have hle : (repeatList a (α :: rest)).length ≤ q.w.length := by omega
          -- `q.w = r ++ c^a` where `r ≠ []` is a suffix of `w'` starting at `v` and ending at `v`!
          have htake_eq : q.w.drop (q.w.length - (repeatList a (α :: rest)).length) =
              repeatList a (α :: rest) := by
            have htot := congr_arg List.length heq
            simp only [List.length_append] at htot
            have h1 := congr_arg (List.drop w'.length) heq
            rw [List.drop_left] at h1
            have hlen_pre : (p.w ++ w).length ≤ w'.length := by
              rw [List.length_append]; omega
            rw [List.drop_append, List.drop_eq_nil_of_le hlen_pre, List.nil_append] at h1
            have hsub_eq : w'.length - (p.w ++ w).length =
                q.w.length - (repeatList a (α :: rest)).length := by
              simp only [List.length_append] at htot ⊢; omega
            rwa [← hsub_eq]
          let r := q.w.take (q.w.length - (repeatList a (α :: rest)).length)
          have hr_ne : r ≠ [] := by
            intro h; have := congr_arg List.length h
            rw [List.length_take, List.length_nil] at this; omega
          have hq_sp : q.w = r ++ repeatList a (α :: rest) :=
            (List.take_append_drop _ q.w).symm.trans (by rw [htake_eq])
          have hw'_sp : w' = (p.w ++ w) ++ r := by
            rw [hq_sp, ← List.append_assoc] at heq
            exact (List.append_cancel_right heq).symm
          have hr_walk : Q.IsWalk v v r := by
            have hqw : Q.IsWalk v q.v (r ++ repeatList a (α :: rest)) := by
              rw [← hq_sp, ← hqu]; exact q.hw
            obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hqw
            have hzv : z = v := by
              have hw'w : Q.IsWalk u v ((p.w ++ w) ++ r) := hw'_sp ▸ hw'.2.1
              obtain ⟨z', _, hz'2⟩ := isWalk_append_iff.mp hw'w
              cases hrc : r with
              | nil => exact absurd hrc hr_ne
              | cons e es =>
                rw [hrc] at hz1 hz'2
                have hz'v : z' = v := hz'2.1.symm.trans hz1.1
                exact isWalk_unique_tgt hz1 (hz'v ▸ hz'2)
            exact hzv ▸ hz1
          have hnd := hw'.2.2
          rw [hw'_sp] at hnd
          obtain ⟨z, hz1, _⟩ := isWalk_append_iff.mp (hw'_sp ▸ hw'.2.1)
          have hzv : z = v := by
            cases hrc : r with
            | nil => exact absurd hrc hr_ne
            | cons e es =>
              obtain ⟨z', hz'1, hz'2⟩ := isWalk_append_iff.mp (hw'_sp ▸ hw'.2.1)
              have hz_eq : z = z' := isWalk_unique_tgt hz1 hz'1
              rw [hrc] at hz'2 hr_walk
              exact hz_eq.trans (hz'2.1.symm.trans hr_walk.1)
          subst z
          rw [walkVertices_append hz1, List.nodup_append] at hnd
          have hnd_r := hnd.2.1
          have hlast : Q.walkVertices v r = (Q.walkVertices v r).dropLast ++ [v] := by
            have := (List.dropLast_append_getLast (walkVertices_ne_nil Q v r)).symm
            rwa [walkVertices_getLast hr_walk] at this
          cases hrc : r with
          | nil => exact absurd hrc hr_ne
          | cons e es =>
            rw [hrc] at hlast hnd_r
            rw [hlast, List.nodup_append] at hnd_r
            have hst : v ∈ (Q.walkVertices v (e :: es)).dropLast := by
              simp only [FinQuiver.walkVertices]
              rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt e) es)]
              exact List.mem_cons_self ..
            exact hnd_r.2.2 v hst v (List.mem_singleton.mpr rfl) rfl
        have hlen_eq : q.w.length = (repeatList a (α :: rest)).length := by
          by_contra hlt_ne
          have hlt : q.w.length < (repeatList a (α :: rest)).length := by omega
          let rem :=
            (repeatList a (α :: rest)).take ((repeatList a (α :: rest)).length - q.w.length)
          have hrem_ne : rem ≠ [] := by
            intro h; have := congr_arg List.length h
            rw [List.length_take, List.length_nil] at this; omega
          have hrem_eq : rem ++ q.w = repeatList a (α :: rest) := by
            have htot := congr_arg List.length heq
            simp only [List.length_append] at htot
            have hdrop : (repeatList a (α :: rest)).drop
                ((repeatList a (α :: rest)).length - q.w.length) = q.w := by
              have h1 := congr_arg (List.drop (p.w ++ w).length) heq
              rw [List.drop_left] at h1
              have hle : w'.length ≤ (p.w ++ w).length := by
                rw [List.length_append]; omega
              rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append] at h1
              have hsub_eq : (p.w ++ w).length - w'.length =
                  (repeatList a (α :: rest)).length - q.w.length := by
                simp only [List.length_append] at htot ⊢; omega
              rw [← hsub_eq]; exact h1.symm
            exact (by rw [hdrop] : rem ++ q.w =
              (repeatList a (α :: rest)).take
                ((repeatList a (α :: rest)).length - q.w.length) ++
              (repeatList a (α :: rest)).drop
                ((repeatList a (α :: rest)).length - q.w.length)).trans
              (List.take_append_drop _ _)
          have hrem_walk : Q.IsWalk v v rem := by
            have hrep_w : Q.IsWalk v v (rem ++ q.w) := hrem_eq ▸ isWalk_repeatList hc.2.1 a
            obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp hrep_w
            have hzv : z = v := by
              cases hqw : q.w with
              | nil => simp only [hqw, FinQuiver.IsWalk] at hz2; exact hz2
              | cons e es =>
                have hqe := q.hw; rw [hqw, hqu] at hqe
                rw [hqw] at hz2
                exact hz2.1.symm.trans hqe.1
            exact hzv ▸ hz1
          have hpre_eq : p.w ++ w = w' ++ rem := by
            rw [← hrem_eq, ← List.append_assoc] at heq
            exact List.append_cancel_right heq
          by_cases hcmp : rem.length ≤ w.length
          · -- `rem` is a nonempty suffix of `w` with `IsWalk v v rem`, contradicting `w.Nodup`!
            have hw_sp : w = w.take (w.length - rem.length) ++ rem := by
              have hdrop : w.drop (w.length - rem.length) = rem := by
                have htot := congr_arg List.length hpre_eq
                simp only [List.length_append] at htot
                have h1 := congr_arg (List.drop w'.length) hpre_eq
                rw [List.drop_left] at h1
                have hle : p.w.length ≤ w'.length := by omega
                rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append] at h1
                have hsub_eq : w'.length - p.w.length = w.length - rem.length := by omega
                rwa [← hsub_eq]
              exact (List.take_append_drop (w.length - rem.length) w).symm.trans (by rw [hdrop])
            obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp (hw_sp ▸ hw.2.1)
            have hzv : z = v := by
              cases hrc : rem with
              | nil => exact absurd hrc hrem_ne
              | cons e es => rw [hrc] at hz2 hrem_walk; exact hz2.1.symm.trans hrem_walk.1
            subst z
            have hnd := hw.2.2
            rw [hw_sp, walkVertices_append hz1, List.nodup_append] at hnd
            have hnd_r := hnd.2.1
            have hlast : Q.walkVertices v rem = (Q.walkVertices v rem).dropLast ++ [v] := by
              have := (List.dropLast_append_getLast (walkVertices_ne_nil Q v rem)).symm
              rwa [walkVertices_getLast hrem_walk] at this
            cases hrc : rem with
            | nil => exact absurd hrc hrem_ne
            | cons e es =>
              rw [hrc] at hlast hnd_r
              rw [hlast, List.nodup_append] at hnd_r
              have hst : v ∈ (Q.walkVertices v (e :: es)).dropLast := by
                simp only [FinQuiver.walkVertices]
                rw [List.dropLast_cons_of_ne_nil (walkVertices_ne_nil Q (Q.tgt e) es)]
                exact List.mem_cons_self ..
              exact hnd_r.2.2 v hst v (List.mem_singleton.mpr rfl) rfl
          · -- `w` is a suffix of `rem`, hence `u ∈ V(c)`, contradiction!
            have hrem_sp : rem = rem.take (rem.length - w.length) ++ w := by
              have hdrop : rem.drop (rem.length - w.length) = w := by
                have htot := congr_arg List.length hpre_eq
                simp only [List.length_append] at htot
                have h1 := congr_arg (List.drop p.w.length) hpre_eq
                rw [List.drop_left] at h1
                have hle : w'.length ≤ p.w.length := by omega
                rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append] at h1
                have hsub_eq : p.w.length - w'.length = rem.length - w.length := by omega
                rw [← hsub_eq]; exact h1.symm
              exact (List.take_append_drop (rem.length - w.length) rem).symm.trans (by rw [hdrop])
            obtain ⟨z, hz1, hz2⟩ := isWalk_append_iff.mp (hrem_sp ▸ hrem_walk)
            have hzu : z = u := by
              cases hwc : w with
              | nil => exact absurd hwc hw.1
              | cons e es => rw [hwc] at hz2 hw; exact hz2.1.symm.trans hw.2.1.1
            subst z
            have hu_in_rem : u ∈ Q.walkVertices v rem :=
              (mem_walkVertices_iff hrem_walk).mpr ⟨_, w, hrem_sp, hz1, hw.2.1⟩
            have hu_in_rep : u ∈ Q.walkVertices v (repeatList a (α :: rest)) := by
              rw [← hrem_eq, walkVertices_append hrem_walk, List.mem_append]
              rcases List.eq_nil_or_concat (Q.walkVertices v rem) with hnil | ⟨_, _, _⟩
              · exact absurd hnil (walkVertices_ne_nil Q v rem)
              · have hlast : Q.walkVertices v rem = (Q.walkVertices v rem).dropLast ++ [v] := by
                  have := (List.dropLast_append_getLast (walkVertices_ne_nil Q v rem)).symm
                  rwa [walkVertices_getLast hrem_walk] at this
                rw [hlast, List.mem_append, List.mem_singleton] at hu_in_rem
                rcases hu_in_rem with h1 | hu_v
                · left; exact h1
                · rw [hu_v]; right; exact mem_walkVertices_start Q v q.w
            have hrep_sub : ∀ k, ∀ z ∈ Q.walkVertices v (repeatList k (α :: rest)),
                z ∈ Q.walkVertices v (α :: rest) := by
              intro k
              induction k with
              | zero =>
                intro z hz; simp only [repeatList, FinQuiver.walkVertices, List.mem_singleton] at hz
                subst z; exact mem_walkVertices_start Q v (α :: rest)
              | succ k ih =>
                intro z hz
                rw [repeatList_succ, walkVertices_append hc.2.1, List.mem_append] at hz
                rcases hz with h1 | h2
                · exact List.mem_of_mem_dropLast h1
                · exact ih z h2
            exact hu_not_c (hrep_sub a u hu_in_rep)
        have htot := congr_arg List.length heq
        simp only [List.length_append] at htot
        have hlen_pre : (p.w ++ w).length = w'.length := by simp only [List.length_append]; omega
        have h1 := List.append_inj heq hlen_pre
        obtain ⟨hl, _⟩ := simplePath_not_proper_infix hw' hw (l := p.w) (r := [])
          (by simpa only [List.append_nil] using h1.1)
        rw [hl, List.nil_append] at h1
        exact ⟨hl, h1.1, h1.2⟩
      -- Construct shift endomorphism `Φ : α ↦ α + c * α`, generator `g`, functional `F`.
      let wc : QWalk Q := ⟨v, v, α :: rest, hc.2.1⟩
      let wrest : QWalk Q := ⟨Q.tgt α, v, rest, hc.2.1.2⟩
      let δ : PathAlgebra K Q := walkElem K Q wc * arrowElem K Q α
      have hδ_src : vertexElem K Q (Q.src α) * δ = δ := by
        dsimp [δ]; rw [hα_src, ← mul_assoc]; simp [walkElem, wc, ← mul_assoc, vertexElem_mul_self]
      have hδ_tgt : δ * vertexElem K Q (Q.tgt α) = δ := by
        dsimp [δ]; rw [mul_assoc, arrow_mul_vertexElem_tgt]
      have hδ_R2 : δ ∈ arrowIdealPow K Q 2 := by
        have hm := walkElem_mul_eq (K := K) wc (QWalk.arrow α) hα_src.symm
        rw [walkElem_arrow] at hm
        change walkElem K Q wc * arrowElem K Q α ∈ arrowIdealPow K Q 2
        rw [hm]
        exact walkElem_mem_arrowIdealPow 2 _ (by simp [wc, QWalk.arrow])
      let Φ := mkShiftEndo α δ hδ_src hδ_tgt
      have hΦ : IsStdQuiverEndo K Q Φ := isStdQuiverEndo_mkShiftEndo α δ hδ_src hδ_tgt hδ_R2
      have hΦc : Φ (walkElem K Q wc) = walkElem K Q wc + walkElem K Q wc * walkElem K Q wc := by
        have hwc_eq : walkElem K Q wc = arrowElem K Q α * walkElem K Q wrest := by
          have hm := walkElem_mul_eq (K := K) (QWalk.arrow α) wrest rfl
          rw [walkElem_arrow] at hm
          have : (QWalk.arrow α).comp wrest rfl = wc := QWalk.ext hα_src rfl rfl
          rw [← this, ← hm]
        rw [hwc_eq, map_mul, mkShiftEndo_fixes_walk hδ_src hδ_tgt hα_not_rest]
        dsimp [Φ, mkShiftEndo]; rw [mkQuiverEndo_arrow, if_pos rfl, add_mul]
        congr 1; dsimp [δ]; rw [mul_assoc, ← hwc_eq]
      let p₁ : QWalk Q := ⟨u, v, w₁, hw₁.1.2.1⟩
      let p₂ : QWalk Q := ⟨u, v, w₂, hw₂.1.2.1⟩
      let w_1c : QWalk Q := p₁.comp wc rfl
      let w_1cc : QWalk Q := p₁.comp (wc.comp wc rfl) rfl
      let w_2c : QWalk Q := p₂.comp wc rfl
      let g : PathAlgebra K Q := walkElem K Q w_1c - walkElem K Q p₂
      have hg_R2 : g ∈ arrowIdealPow K Q 2 :=
        TwoSidedIdeal.sub_mem _
          (walkElem_mem_arrowIdealPow 2 w_1c (by simp [w_1c, p₁]; omega))
          (walkElem_mem_arrowIdealPow 2 p₂ hlen2)
      let m : ℕ := max (w₁.length + 2 * (α :: rest).length) (w₂.length + (α :: rest).length) + 1
      have hm2 : 2 ≤ m := by omega
      let I : Adm K Q := mkPrincipalAdm hg_R2 hm2
      let F : PathAlgebra K Q →ₗ[K] K := coeffLM K Q w_1cc + coeffLM K Q w_2c
      refine not_inj_of_witness hinj I hm2 le_sup_right hΦ
        ((le_sup_left : _ ≤ I.1) (TwoSidedIdeal.subset_span rfl)) ?_
      apply not_mem_span_singleton_sup_pow F
      · intro p q
        have hsub : walkElem K Q p * g * walkElem K Q q =
            walkElem K Q p * walkElem K Q w_1c * walkElem K Q q -
            walkElem K Q p * walkElem K Q p₂ * walkElem K Q q := by
          dsimp [g]; rw [mul_sub, sub_mul]
        rw [hsub, map_sub]
        simp only [F, LinearMap.add_apply, coeffLM_apply, coeff_mul_walkElem_mul_apply]
        have h1 : (p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ w_1c.w ++ q.w = w_1cc.w) ↔
            (p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w = [] ∧ q.w = α :: rest) := by
          constructor
          · rintro ⟨hpv, hqu, hpu, hqv, heq⟩
            let cq : QWalk Q := wc.comp q hqu
            have hcq_eq : p.w ++ w₁ ++ cq.w = w₁ ++ repeatList 2 (α :: rest) := by
              simpa [cq, w_1c, w_1cc, wc, p₁, QWalk.comp, repeatList, List.append_assoc] using heq
            obtain ⟨hl, _, hr⟩ := hmatch_v 2 w₁ w₁ p cq hw₁.1 hw₁.1 rfl hcq_eq
            simp only [cq, QWalk.comp, wc, repeatList, List.append_nil] at hr
            exact ⟨hpv, hqu, hpu, hqv, hl, List.append_cancel_left hr⟩
          · rintro ⟨hpv, hqu, hpu, hqv, hp, hq⟩
            exact ⟨hpv, hqu, hpu, hqv, by simp [w_1c, w_1cc, wc, p₁, QWalk.comp, hp, hq]⟩
        have h2 : ¬ (p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ w_1c.w ++ q.w = w_2c.w) := by
          rintro ⟨_, hqu, _, _, heq⟩
          let cq : QWalk Q := wc.comp q hqu
          have hcq_eq : p.w ++ w₁ ++ cq.w = w₂ ++ repeatList 1 (α :: rest) := by
            simpa [cq, w_1c, w_2c, wc, p₁, p₂, QWalk.comp, repeatList, List.append_assoc] using heq
          obtain ⟨_, hw12, _⟩ := hmatch_v 1 w₁ w₂ p cq hw₁.1 hw₂.1 rfl hcq_eq
          exact hne hw12
        have h3 : ¬ (p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ p₂.w ++ q.w = w_1cc.w) := by
          rintro ⟨_, hqu, _, _, heq⟩
          have hq_eq : p.w ++ w₂ ++ q.w = w₁ ++ repeatList 2 (α :: rest) := by
            simpa [w_1cc, wc, p₁, p₂, QWalk.comp, repeatList, List.append_assoc] using heq
          obtain ⟨_, hw21, _⟩ := hmatch_v 2 w₂ w₁ p q hw₂.1 hw₁.1 hqu.symm hq_eq
          exact hne hw21.symm
        have h4 : (p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ p₂.w ++ q.w = w_2c.w) ↔
            (p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w = [] ∧ q.w = α :: rest) := by
          constructor
          · rintro ⟨hpv, hqu, hpu, hqv, heq⟩
            have hq_eq : p.w ++ w₂ ++ q.w = w₂ ++ repeatList 1 (α :: rest) := by
              simpa [w_2c, wc, p₂, QWalk.comp, repeatList, List.append_assoc] using heq
            obtain ⟨hl, _, hr⟩ := hmatch_v 1 w₂ w₂ p q hw₂.1 hw₂.1 hqu.symm hq_eq
            simp only [repeatList, List.append_nil] at hr
            exact ⟨hpv, hqu, hpu, hqv, hl, hr⟩
          · rintro ⟨hpv, hqu, hpu, hqv, hp, hq⟩
            exact ⟨hpv, hqu, hpu, hqv, by simp [w_2c, wc, p₂, QWalk.comp, hp, hq]⟩
        change ((if p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ w_1c.w ++ q.w = w_1cc.w
            then (1 : K) else 0) +
          (if p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ w_1c.w ++ q.w = w_2c.w
            then 1 else 0)) -
          ((if p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ p₂.w ++ q.w = w_1cc.w
            then 1 else 0) +
          (if p.v = u ∧ v = q.u ∧ p.u = u ∧ q.v = v ∧ p.w ++ p₂.w ++ q.w = w_2c.w
            then 1 else 0)) = 0
        simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, zero_add, sub_self]
      · intro p hp
        simp only [F, LinearMap.add_apply, coeffLM_apply, coeff_walkElem]
        rw [if_neg, if_neg]
        · simp
        · intro h; have := congr_arg (fun q => q.w.length) h
          simp only [w_2c, wc, p₂, QWalk.comp, List.length_append] at this; omega
        · intro h; have := congr_arg (fun q => q.w.length) h
          simp only [w_1cc, wc, p₁, QWalk.comp, List.length_append] at this; omega
      · have hw1c_eq : walkElem K Q w_1c = walkElem K Q p₁ * walkElem K Q wc :=
          (walkElem_mul_eq (K := K) p₁ wc rfl).symm
        have hw1cc_eq : walkElem K Q w_1cc =
            walkElem K Q p₁ * (walkElem K Q wc * walkElem K Q wc) := by
          rw [walkElem_mul_eq (K := K) wc wc rfl, walkElem_mul_eq (K := K) p₁ (wc.comp wc rfl) rfl]
        have hΦg : Φ g = walkElem K Q w_1c + walkElem K Q w_1cc - walkElem K Q p₂ := by
          dsimp [g]
          rw [map_sub, hw1c_eq, map_mul, hΦc, mkShiftEndo_fixes_walk hδ_src hδ_tgt hα_not_w1,
            mkShiftEndo_fixes_walk hδ_src hδ_tgt hα_not_w2, mul_add, ← hw1c_eq, ← hw1cc_eq]
        rw [hΦg, map_sub, map_add]
        simp only [F, LinearMap.add_apply, coeffLM_apply, coeff_walkElem]
        have hne1 : w_1c ≠ w_1cc := fun h => by
          have := congr_arg (fun q => q.w.length) h
          simp only [w_1c, w_1cc, wc, p₁, QWalk.comp, List.length_append,
            List.length_cons] at this
          omega
        have hne2 : w_1c ≠ w_2c := fun h => by
          have := congr_arg QWalk.w h
          simp only [w_1c, w_2c, wc, p₁, p₂, QWalk.comp] at this
          exact hne (List.append_cancel_right this)
        have hne3 : w_1cc ≠ w_2c := fun h => by
          have hw := congr_arg QWalk.w h
          simp only [w_1cc, w_2c, wc, p₁, p₂, QWalk.comp, ← List.append_assoc] at hw
          have hw' := List.append_cancel_right hw
          exact hα_not_w2 (hw' ▸ List.mem_append_right _ (List.mem_cons_self ..))
        have hne4 : p₂ ≠ w_1cc := fun h => by
          have hw : w₂ = w₁ ++ ((α :: rest) ++ (α :: rest)) := by
            simpa [p₂, w_1cc, wc, p₁, QWalk.comp] using congr_arg QWalk.w h
          exact hα_not_w2 (hw ▸ List.mem_append_right _
            (List.mem_append_left _ (List.mem_cons_self ..)))
        have hne5 : p₂ ≠ w_2c := fun h => by
          have := congr_arg (fun q => q.w.length) h
          simp only [w_2c, wc, p₂, QWalk.comp, List.length_append, List.length_cons] at this
          omega
        simp [hne1, hne2, hne3, hne4, hne5]

/-- Question 2 Necessity: injectivity of `Adm K Q → Iso K Q` implies `IsRigidQuiver K Q`. -/
lemma part2_nec {K : Type} [Field K] {Q : FinQuiver}
    (hinj : ∀ I J : Adm K Q, AdmIso K Q I J → I = J) : IsRigidQuiver K Q := by
  have hC1 : Q.CondC1 := nec_C1 hinj
  have hC2 : Q.CondC2 := nec_C2 hinj
  have hC3 : Q.CondC3 := nec_C3 hinj
  have hC4 : Q.CondC4 := nec_C4 hinj hC2
  exact ⟨hC1, hC2, hC3, hC4, fun hK => nec_C5 hinj hC1 hK, fun _ => nec_C5F2 hinj hC1 hC2⟩

end OMA.S_mo_159055.Proof
/-! ## Section 6: Cardinal Comparisons, `twoCycleQuiver` Nuance, and Final Theorem -/

namespace OMA.S_mo_159055.Proof

open OMA.S_mo_159055

/-- Question 2 equivalence: `Adm → Iso` is injective iff `IsRigidQuiver K Q`. -/
lemma part2 (K : Type) [Field K] (Q : FinQuiver) :
    (∀ I J : Adm K Q, AdmIso K Q I J → I = J) ↔ IsRigidQuiver K Q :=
  ⟨part2_nec, part2_suff⟩

/-- Part 3: Cardinal comparisons between `Iso K Q` and `Adm K Q`. -/
lemma part3 (K : Type) [Field K] (Q : FinQuiver) :
    (Finite (Adm K Q) →
      (Cardinal.mk (Iso K Q) < Cardinal.mk (Adm K Q) ↔ ¬ IsRigidQuiver K Q) ∧
      (Cardinal.mk (Iso K Q) = Cardinal.mk (Adm K Q) ↔ IsRigidQuiver K Q)) ∧
    (IsRigidQuiver K Q → Cardinal.mk (Iso K Q) = Cardinal.mk (Adm K Q)) := by
  let q : Adm K Q → Iso K Q := Quotient.mk (admIsoSetoid K Q)
  have hq_surj : Function.Surjective q := Quotient.mk_surjective
  have hq_inj_iff : Function.Injective q ↔ IsRigidQuiver K Q := by
    rw [← part2 K Q]
    constructor
    · intro hinj I J hiso
      exact hinj (Quotient.sound hiso)
    · intro h I J hq
      exact h I J (Quotient.exact hq)
  have hrigid_eq : IsRigidQuiver K Q → Cardinal.mk (Iso K Q) = Cardinal.mk (Adm K Q) := by
    intro hR
    have hbij : Function.Bijective q := ⟨hq_inj_iff.mpr hR, hq_surj⟩
    exact Cardinal.mk_congr (Equiv.ofBijective q hbij).symm
  refine ⟨fun hfin => ?_, hrigid_eq⟩
  have : Finite (Adm K Q) := hfin
  have : Fintype (Adm K Q) := Fintype.ofFinite (Adm K Q)
  have : Finite (Iso K Q) := Finite.of_surjective q hq_surj
  have : Fintype (Iso K Q) := Fintype.ofFinite (Iso K Q)
  have hle : Cardinal.mk (Iso K Q) ≤ Cardinal.mk (Adm K Q) :=
    Cardinal.mk_le_of_surjective hq_surj
  have heq_iff : Cardinal.mk (Iso K Q) = Cardinal.mk (Adm K Q) ↔ IsRigidQuiver K Q := by
    constructor
    · intro hmk
      rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_inj] at hmk
      have hbij : Function.Bijective q :=
        (Fintype.bijective_iff_surjective_and_card q).mpr ⟨hq_surj, hmk.symm⟩
      exact hq_inj_iff.mp hbij.1
    · exact hrigid_eq
  refine ⟨?_, heq_iff⟩
  rw [lt_iff_le_and_ne]
  exact ⟨fun h => fun hR => h.2 (heq_iff.mpr hR),
    fun hnR => ⟨hle, fun h => hnR (heq_iff.mp h)⟩⟩

/-- Every walk of length `r` starting at vertex `u` in `twoCycleQuiver` is uniquely determined,
and decomposes as `repeatList k [u, u + 1] ++ p` with `p = []` (if `v = u`) or `p = [u]`
(if `v = u + 1`). -/
lemma twoCycleQuiver_walk_decomp {u v : Fin 2} {w : List (Fin 2)}
    (hw : twoCycleQuiver.IsWalk u v w) :
    ∃ k : ℕ, w = repeatList k [u, u + 1] ++ (if u = v then [] else [u]) := by
  have haux : ∀ (n : ℕ) (u v : Fin 2) (w : List (Fin 2)), w.length ≤ n →
      twoCycleQuiver.IsWalk u v w →
      ∃ k : ℕ, w = repeatList k [u, u + 1] ++ (if u = v then [] else [u]) := by
    intro n
    induction n with
    | zero =>
      intro u v w hlen hw
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [FinQuiver.IsWalk] at hw
      exact ⟨0, by simp [repeatList, hw]⟩
    | succ n ih =>
      intro u v w hlen hw
      cases w with
      | nil =>
        simp only [FinQuiver.IsWalk] at hw
        exact ⟨0, by simp [repeatList, hw]⟩
      | cons a as =>
        have ha : a = u := hw.1
        subst ha
        have htu : twoCycleQuiver.tgt a = a + 1 := rfl
        cases as with
        | nil =>
          have hv : a + 1 = v := hw.2
          subst hv
          have hne : a ≠ a + 1 := by fin_cases a <;> decide
          exact ⟨0, by simp [repeatList, hne]⟩
        | cons b bs =>
          have hb : b = a + 1 := hw.2.1
          subst hb
          have htb : twoCycleQuiver.tgt (a + 1) = a := by
            show (a + 1 : Fin 2) + 1 = a; fin_cases a <;> decide
          have hbs : twoCycleQuiver.IsWalk a v bs := htb ▸ hw.2.2
          have hlen' : bs.length ≤ n := by simp at hlen; omega
          obtain ⟨k, hk⟩ := ih a v bs hlen' hbs
          exact ⟨k + 1, by rw [repeatList_succ, List.append_assoc, ← hk]; rfl⟩
  exact haux w.length u v w le_rfl hw

/-- `twoCycleQuiver` admits a directed walk of every natural-number length. -/
lemma twoCycleQuiver_exists_walk_of_length (r : ℕ) :
    ∃ (v : Fin 2) (w : List (Fin 2)), twoCycleQuiver.IsWalk (0 : Fin 2) v w ∧ w.length = r := by
  induction r with
  | zero => exact ⟨(0 : Fin 2), [], rfl, rfl⟩
  | succ r ih =>
    obtain ⟨v, w, hw, hlen⟩ := ih
    refine ⟨v + 1, w ++ [v], isWalk_append hw ⟨rfl, rfl⟩, ?_⟩
    simp [hlen]

/-- Part 4: `twoCycleQuiver` is NOT rigid, yet
`#(Iso K twoCycleQuiver) = #(Adm K twoCycleQuiver)`. -/
lemma part4 (K : Type) [Field K] :
    ¬ IsRigidQuiver K twoCycleQuiver ∧
    Cardinal.mk (Iso K twoCycleQuiver) = Cardinal.mk (Adm K twoCycleQuiver) := by
  classical
  constructor
  · -- `¬ CondC1` via swapping vertices `0 ↔ 1` and arrows `0 ↔ 1`.
    intro hR
    let τ : FinQuiver.QuiverAut twoCycleQuiver :=
      { vEquiv := Equiv.swap (0 : Fin 2) (1 : Fin 2)
        aEquiv := Equiv.swap (0 : Fin 2) (1 : Fin 2)
        map_src := fun a => by fin_cases a <;> rfl
        map_tgt := fun a => by fin_cases a <;> decide }
    have hact : twoCycleQuiver.IsActiveArrow (0 : Fin 2) :=
      ⟨(0 : Fin 2), (0 : Fin 2), [(0 : Fin 2), (1 : Fin 2)], le_rfl,
        ⟨rfl, rfl, (rfl : (1 : Fin 2) + 1 = 0)⟩, List.mem_cons_self ..⟩
    have hfix := hR.1 τ (0 : Fin 2) hact
    have h1 : τ.aEquiv (0 : Fin 2) = (1 : Fin 2) := Equiv.swap_apply_left (0 : Fin 2) (1 : Fin 2)
    rw [h1] at hfix
    exact (by decide : (1 : Fin 2) ≠ (0 : Fin 2)) hfix
  · -- Prove `#(Iso) = #(Adm)` via `#(Adm) ≤ ℵ₀ ≤ #(Iso) ≤ #(Adm)`.
    have hle_top : Cardinal.mk (Iso K twoCycleQuiver) ≤ Cardinal.mk (Adm K twoCycleQuiver) :=
      Cardinal.mk_le_of_surjective Quotient.mk_surjective
    -- Lower bound: `n ↦ ⟦R_Q^{n+2}⟧` injects `ℕ ↪ Iso K twoCycleQuiver`.
    have hle_bot : Cardinal.aleph0 ≤ Cardinal.mk (Iso K twoCycleQuiver) := by
      let f : ℕ → Iso K twoCycleQuiver := fun n =>
        Quotient.mk (admIsoSetoid K twoCycleQuiver)
          ⟨arrowIdealPow K twoCycleQuiver (n + 2),
            ⟨arrowIdealPow_antitone K twoCycleQuiver (by omega), n + 2, by omega, le_rfl⟩⟩
      have hf_inj : Function.Injective f := by
        intro n k hnk
        have hiso : AdmIso K twoCycleQuiver
            ⟨arrowIdealPow K twoCycleQuiver (n + 2),
              ⟨arrowIdealPow_antitone K twoCycleQuiver (by omega), n + 2, by omega, le_rfl⟩⟩
            ⟨arrowIdealPow K twoCycleQuiver (k + 2),
              ⟨arrowIdealPow_antitone K twoCycleQuiver (by omega), k + 2, by omega, le_rfl⟩⟩ :=
          Quotient.exact hnk
        have hle1 : arrowIdealPow K twoCycleQuiver (n + 2) ≤
            arrowIdealPow K twoCycleQuiver (k + 2) :=
          (((part1 K twoCycleQuiver _ _).2 (n + 2) (by omega) le_rfl).mp hiso).1
        have hle2 : arrowIdealPow K twoCycleQuiver (k + 2) ≤
            arrowIdealPow K twoCycleQuiver (n + 2) :=
          (((part1 K twoCycleQuiver _ _).2 (k + 2) (by omega) le_rfl).mp
            ⟨(Classical.choice hiso).symm⟩).1
        have hpow_le : ∀ a b : ℕ,
            arrowIdealPow K twoCycleQuiver a ≤ arrowIdealPow K twoCycleQuiver b → b ≤ a := by
          intro a b hab
          by_contra hlt
          have hlt' : a < b := Nat.lt_of_not_ge hlt
          obtain ⟨v, w, hw, hlen⟩ := twoCycleQuiver_exists_walk_of_length a
          let pw : QWalk twoCycleQuiver := ⟨(0 : Fin 2), v, w, hw⟩
          have hpw_len : pw.w.length = a := hlen
          have hmem : walkElem K twoCycleQuiver pw ∈ arrowIdealPow K twoCycleQuiver b :=
            hab (walkElem_mem_arrowIdealPow a pw (le_of_eq hpw_len.symm))
          have h0 := mem_arrowIdealPow_iff.mp hmem pw (hpw_len ▸ hlt')
          rw [coeff_walkElem, if_pos rfl] at h0
          exact one_ne_zero h0
        have h1 := hpow_le (n + 2) (k + 2) hle1
        have h2 := hpow_le (k + 2) (n + 2) hle2
        omega
      rw [← Cardinal.mk_nat]
      exact Cardinal.mk_le_of_injective hf_inj
    -- Upper bound: every `I : Adm K twoCycleQuiver` is uniquely determined by the minimal cycle
    -- power in each of the 4 corners `Fin 2 × Fin 2 → ℕ`.
    have hle_adm : Cardinal.mk (Adm K twoCycleQuiver) ≤ Cardinal.aleph0 := by
      have hc_walk : ∀ u : Fin 2, twoCycleQuiver.IsWalk u u [u, u + 1] := fun u =>
        ⟨rfl, rfl, by show (u + 1 : Fin 2) + 1 = u; fin_cases u <;> decide⟩
      have hp_walk : ∀ u v : Fin 2,
          twoCycleQuiver.IsWalk u v (if u = v then [] else [u]) := fun u v => by
        by_cases h : u = v
        · rw [if_pos h]; exact h
        · rw [if_neg h]
          refine ⟨rfl, ?_⟩
          show u + 1 = v
          fin_cases u <;> fin_cases v <;> simp_all
      let C : Fin 2 → PathAlgebra K twoCycleQuiver := fun u =>
        walkElem K twoCycleQuiver ⟨u, u, [u, u + 1], hc_walk u⟩
      let P : Fin 2 → Fin 2 → PathAlgebra K twoCycleQuiver := fun u v =>
        walkElem K twoCycleQuiver ⟨u, v, if u = v then [] else [u], hp_walk u v⟩
      let wk : Fin 2 → Fin 2 → ℕ → QWalk twoCycleQuiver := fun u v k =>
        ⟨u, v, repeatList k [u, u + 1] ++ (if u = v then [] else [u]),
          isWalk_append (isWalk_repeatList (hc_walk u) k) (hp_walk u v)⟩
      let tailLen : Fin 2 → Fin 2 → ℕ := fun u v => if u = v then 0 else 1
      have hwk_len : ∀ (u v : Fin 2) (k : ℕ),
          (wk u v k).w.length = k * 2 + tailLen u v := by
        intro u v k
        change (repeatList k [u, u + 1] ++ (if u = v then [] else [u])).length = _
        rw [List.length_append, repeatList_length]
        by_cases h : u = v <;> simp [tailLen, h]
      have hwk_eq : ∀ (u v : Fin 2) (k : ℕ),
          walkElem K twoCycleQuiver (wk u v k) =
            vertexElem K twoCycleQuiver u * C u ^ k * P u v := by
        intro u v k
        have hm := walkElem_mul_walkElem K twoCycleQuiver
          ⟨u, u, repeatList k [u, u + 1], isWalk_repeatList (hc_walk u) k⟩
          ⟨u, v, if u = v then [] else [u], hp_walk u v⟩
        rw [dif_pos rfl] at hm
        have heq : (⟨u, u, repeatList k [u, u + 1], isWalk_repeatList (hc_walk u) k⟩ :
            QWalk twoCycleQuiver).comp ⟨u, v, if u = v then [] else [u], hp_walk u v⟩ rfl =
            wk u v k := QWalk.ext rfl rfl rfl
        rw [← heq, ← hm, walkElem_repeatList (hc_walk u) k]
      have hCR : ∀ u : Fin 2, C u ∈ arrowIdeal K twoCycleQuiver := fun u => by
        rw [← arrowIdealPow_one]
        exact walkElem_mem_arrowIdealPow 1
          (⟨u, u, [u, u + 1], hc_walk u⟩ : QWalk twoCycleQuiver) (Nat.le_succ 1)
      have hCe_l : ∀ u : Fin 2, vertexElem K twoCycleQuiver u * C u = C u := fun u => by
        dsimp [C, walkElem]
        rw [← mul_assoc]
        exact congrArg (· * _) (vertexElem_mul_self K twoCycleQuiver u)
      have hCe_r : ∀ u : Fin 2, C u * vertexElem K twoCycleQuiver u = C u := fun u =>
        walkElem_mul_tgt K twoCycleQuiver _
      have hexists : ∀ (I : Adm K twoCycleQuiver) (u v : Fin 2),
          ∃ k : ℕ, vertexElem K twoCycleQuiver u * C u ^ k * P u v ∈ I.1 := by
        intro I u v
        obtain ⟨_, m, _, hmI⟩ := I.2
        refine ⟨m, hmI ?_⟩
        rw [← hwk_eq u v m]
        exact walkElem_mem_arrowIdealPow m (wk u v m) (by rw [hwk_len u v m]; omega)
      let minPow : Adm K twoCycleQuiver → (Fin 2 × Fin 2 → ℕ) :=
        fun I uv => Nat.find (hexists I uv.1 uv.2)
      have hminPow_inj : Function.Injective minPow := by
        have hle_of_eq : ∀ I J : Adm K twoCycleQuiver, minPow I = minPow J → I.1 ≤ J.1 := by
          intro I J heq x hxI
          obtain ⟨_, m, _, hmI⟩ := I.2
          rw [← corner_sum x]
          refine twoSidedIdeal_sum_mem _ _ _ fun u _ =>
            twoSidedIdeal_sum_mem _ _ _ fun v _ => ?_
          let y : PathAlgebra K twoCycleQuiver :=
            vertexElem K twoCycleQuiver u * x * vertexElem K twoCycleQuiver v
          change y ∈ J.1
          have hyI : y ∈ I.1 :=
            TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hxI)
          by_cases hy0 : y = 0
          · rw [hy0]; exact TwoSidedIdeal.zero_mem _
          have hsupp_ne : ((pathAlgEquiv K twoCycleQuiver y).support).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            apply hy0; apply eq_iff_coeff_eq.mpr; intro p; rw [coeff_zero]
            exact Finsupp.notMem_support_iff.mp (hemp ▸ Finset.notMem_empty p)
          have hsupp_wk : ∀ p ∈ (pathAlgEquiv K twoCycleQuiver y).support,
              ∃ k : ℕ, p = wk u v k := by
            intro p hp
            have hne : coeff K twoCycleQuiver p y ≠ 0 := Finsupp.mem_support_iff.mp hp
            have huv : p.u = u ∧ p.v = v := by
              by_contra h
              exact hne (by dsimp [y]; rw [coeff_vertex_mul_mul_vertex, if_neg h])
            have hpw : twoCycleQuiver.IsWalk u v p.w := by have h := p.hw; rwa [huv.1, huv.2] at h
            obtain ⟨k, hk⟩ := twoCycleQuiver_walk_decomp hpw
            exact ⟨k, QWalk.ext huv.1 huv.2 hk⟩
          let ks : Finset ℕ := ((pathAlgEquiv K twoCycleQuiver y).support).image
            (fun p => (p.w.length - tailLen u v) / 2)
          have hwk_inj : Function.Injective (wk u v) := by
            intro j k hjk
            have := congr_arg (fun q => q.w.length) hjk
            rw [hwk_len u v j, hwk_len u v k] at this
            omega
          have hy_sum : y = ∑ k ∈ ks, coeff K twoCycleQuiver (wk u v k) y •
              (vertexElem K twoCycleQuiver u * C u ^ k * P u v) := by
            conv_lhs => rw [eq_sum_coeff_walkElem y]
            symm
            refine Finset.sum_bij (fun k _ => wk u v k) ?_ ?_ ?_ ?_
            · intro k hk
              rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
              obtain ⟨j, hpeq⟩ := hsupp_wk p hp
              have hdiv : (p.w.length - tailLen u v) / 2 = j := by
                rw [hpeq, hwk_len u v j]; omega
              rw [hdiv, ← hpeq]; exact hp
            · intro j _ k _ h; exact hwk_inj h
            · intro p hp
              obtain ⟨k, hpeq⟩ := hsupp_wk p hp
              refine ⟨k, Finset.mem_image.mpr ⟨p, hp, ?_⟩, hpeq.symm⟩
              rw [hpeq, hwk_len u v k]; omega
            · intro k _; rw [hwk_eq u v k]
          have hks_ne : ks.Nonempty := Finset.Nonempty.image hsupp_ne _
          let k₀ : ℕ := ks.min' hks_ne
          have hk₀_mem : k₀ ∈ ks := Finset.min'_mem ks hks_ne
          have hk₀_min : ∀ k ∈ ks, k₀ ≤ k := fun k hk => Finset.min'_le ks k hk
          have hα₀ : coeff K twoCycleQuiver (wk u v k₀) y ≠ 0 := by
            rcases Finset.mem_image.mp hk₀_mem with ⟨p, hp, hdiv⟩
            obtain ⟨j, hpeq⟩ := hsupp_wk p hp
            have hj : (p.w.length - tailLen u v) / 2 = j := by
              rw [hpeq, hwk_len u v j]; omega
            have : k₀ = j := hdiv.symm.trans hj
            rw [this, ← hpeq]; exact Finsupp.mem_support_iff.mp hp
          have hW_memI : vertexElem K twoCycleQuiver u * C u ^ k₀ * P u v ∈ I.1 :=
            cycle_left_monomial_mem hmI (hCR u) (hCe_l u) (hCe_r u) ks
              (fun k => coeff K twoCycleQuiver (wk u v k) y) k₀ hk₀_mem hk₀_min hα₀
              (hy_sum ▸ hyI)
          have hle_min : minPow J (u, v) ≤ k₀ := by
            rw [← congr_fun heq (u, v)]
            exact Nat.find_min' (hexists I u v) hW_memI
          have hJ_min : vertexElem K twoCycleQuiver u * C u ^ (minPow J (u, v)) * P u v ∈ J.1 :=
            Nat.find_spec (hexists J u v)
          rw [hy_sum]
          refine twoSidedIdeal_sum_mem _ _ _ fun k hk => ?_
          have hle_k : minPow J (u, v) ≤ k := le_trans hle_min (hk₀_min k hk)
          rw [Algebra.smul_def]
          refine TwoSidedIdeal.mul_mem_left _ _ _ ?_
          by_cases hkk : k = minPow J (u, v)
          · rw [hkk]; exact hJ_min
          · have hpos : 1 ≤ k - minPow J (u, v) := by omega
            have hCe_pow_l : ∀ j : ℕ, 1 ≤ j →
                vertexElem K twoCycleQuiver u * C u ^ j = C u ^ j := by
              intro j hj; obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
              rw [pow_succ', ← mul_assoc, hCe_l u]
            have hCe_pow_r : ∀ j : ℕ, 1 ≤ j →
                C u ^ j * vertexElem K twoCycleQuiver u = C u ^ j := by
              intro j hj; obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
              rw [pow_succ, mul_assoc, hCe_r u]
            have hsplit : vertexElem K twoCycleQuiver u * C u ^ k * P u v =
                C u ^ (k - minPow J (u, v)) *
                  (vertexElem K twoCycleQuiver u * C u ^ (minPow J (u, v)) * P u v) := by
              rw [← mul_assoc (C u ^ _), ← mul_assoc (C u ^ _),
                hCe_pow_r _ hpos, ← pow_add, Nat.sub_add_cancel hle_k,
                hCe_pow_l k (by omega)]
            rw [hsplit]
            exact TwoSidedIdeal.mul_mem_left _ _ _ hJ_min
        intro I J h
        exact Subtype.ext (le_antisymm (hle_of_eq I J h) (hle_of_eq J I h.symm))
      exact le_trans (Cardinal.mk_le_of_injective hminPow_inj) Cardinal.mk_le_aleph0
    exact le_antisymm hle_top (le_trans hle_adm hle_bot)

end OMA.S_mo_159055.Proof

theorem OMA.solution : type_of% @OMA.S_mo_159055.main :=
  ⟨fun K _ Q I J => OMA.S_mo_159055.Proof.part1 K Q I J,
   fun K _ Q => OMA.S_mo_159055.Proof.part2 K Q,
   fun K _ Q => OMA.S_mo_159055.Proof.part3 K Q,
   fun K _ => OMA.S_mo_159055.Proof.part4 K⟩
