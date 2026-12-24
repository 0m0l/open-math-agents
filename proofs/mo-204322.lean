import OMAStatements.S_mo_204322

open OMA.S_mo_204322

noncomputable section
namespace OMA.Aux

/-! ### The operations on cohomology

Existence, uniqueness and computation rules for `cupH` and `pullH`, which the statement file defines
by their values on classes of cocycles. -/

section Cohomology
variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem comp_vmap {l m n : ℕ} (σ : C(Simplex n, X))
    (f : Fin (m + 1) → Fin (n + 1)) (g : Fin (l + 1) → Fin (m + 1)) :
    (σ.comp (vmap f)).comp (vmap g) = σ.comp (vmap (f ∘ g)) := by
  ext p
  exact congrArg σ (stdSimplex.map_comp_apply g f p)

theorem comp_vmap_id {n : ℕ} (σ : C(Simplex n, X)) : σ.comp (vmap id) = σ := by
  ext p
  exact congrArg σ (stdSimplex.map_id_apply p)

/-- The Leibniz rule `δ(f ∪ g) = δf ∪ g + (-1)^p f ∪ δg`, evaluated on a simplex. -/
theorem leibniz {p q : ℕ} (f : Cochain R X p) (g : Cochain R X q)
    (σ : C(Simplex (p + q + 1), X)) :
    d (p + q) (cup f g) σ =
      d p f (σ.comp (vmap (Fin.castLE (by omega)))) *
          g (σ.comp (vmap fun i : Fin (q + 1) => ⟨p + 1 + i, by omega⟩)) +
        (-1) ^ p * (f (σ.comp (vmap (Fin.castLE (by omega)))) *
          d q g (σ.comp (vmap fun i : Fin (q + 2) => ⟨p + i, by omega⟩))) := by
  have h : p + 1 + (q + 1) = p + q + 2 := by omega
  have e1 : d (p + q) (cup f g) σ = ∑ i : Fin (p + 1 + (q + 1)),
      (-1 : R) ^ (i : ℕ) * cup f g (σ.comp (vmap (i.cast h).succAbove)) :=
    (Fin.sum_congr' (fun i : Fin (p + q + 2) =>
      (-1 : R) ^ (i : ℕ) * cup f g (σ.comp (vmap i.succAbove))) h).symm
  have e2 : d p f (σ.comp (vmap (Fin.castLE (by omega)))) = ∑ i : Fin (p + 2),
    (-1 : R) ^ (i : ℕ) * f ((σ.comp (vmap (Fin.castLE (by omega)))).comp (vmap i.succAbove)) := rfl
  have e3 : d q g (σ.comp (vmap fun i : Fin (q + 2) => ⟨p + i, by omega⟩)) = ∑ i : Fin (q + 2),
    (-1 : R) ^ (i : ℕ) * g ((σ.comp (vmap fun i : Fin (q + 2) => ⟨p + i, by omega⟩)).comp
      (vmap i.succAbove)) := rfl
  rw [e1, e2, e3, Fin.sum_univ_add, Fin.sum_univ_castSucc (n := p + 1),
    Fin.sum_univ_succ (n := q + 1), add_mul, mul_add, mul_add, Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum]
  simp only [cup, comp_vmap]
  have a1 : ∀ i : Fin (p + 1),
      (((Fin.castAdd (q + 1) i).cast h).succAbove ∘ Fin.castLE (by omega) :
        Fin (p + 1) → Fin (p + q + 1 + 1)) = Fin.castLE (by omega) ∘ i.castSucc.succAbove := by
    intro i; funext j; ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp_all
    exact (not_lt.2 ‹i ≤ j› ‹j < i›).elim
  have a2 : ∀ i : Fin (p + 1),
      (((Fin.castAdd (q + 1) i).cast h).succAbove ∘ Fin.natAdd p :
        Fin (q + 1) → Fin (p + q + 1 + 1)) = fun j => ⟨p + 1 + j, by omega⟩ := by
    intro i; funext j; ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp_all <;> omega
  have a3 : ∀ i : Fin (q + 1),
      (((Fin.natAdd (p + 1) i).cast h).succAbove ∘ Fin.castLE (by omega) :
        Fin (p + 1) → Fin (p + q + 1 + 1)) = Fin.castLE (by omega) := by
    intro i; funext j; ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp_all
    omega
  have a4 : ∀ i : Fin (q + 1),
      (((Fin.natAdd (p + 1) i).cast h).succAbove ∘ Fin.natAdd p :
        Fin (q + 1) → Fin (p + q + 1 + 1)) =
        (fun j : Fin (q + 2) => ⟨p + j, by omega⟩) ∘ i.succ.succAbove := by
    intro i; funext j; ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp_all <;> omega
  have a5 : (Fin.castLE (by omega) ∘ (Fin.last (p + 1)).succAbove :
      Fin (p + 1) → Fin (p + q + 1 + 1)) = Fin.castLE (by omega) := by
    funext j; ext; simp
  have a6 : ((fun j : Fin (q + 2) => ⟨p + j, by omega⟩) ∘ (0 : Fin (q + 2)).succAbove :
      Fin (q + 1) → Fin (p + q + 1 + 1)) = fun j => ⟨p + 1 + j, by omega⟩ := by
    funext j; ext; simp
    omega
  simp only [a1, a2, a3, a4, a5, a6]
  have b1 : ∀ x : R, (-1 : R) ^ ((Fin.last (p + 1) : Fin (p + 2)) : ℕ) * x = -((-1) ^ p * x) := by
    intro x; simp [pow_succ]
  simp only [b1, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ,
    Fin.val_zero, pow_zero, one_mul, pow_add, pow_one]
  rw [neg_mul, ← add_assoc, mul_assoc ((-1) ^ p), neg_add_cancel_right]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

theorem cup_mem_cocycles {p q : ℕ} {f : Cochain R X p} {g : Cochain R X q}
    (hf : f ∈ cocycles R X p) (hg : g ∈ cocycles R X q) : cup f g ∈ cocycles R X (p + q) := by
  have hf' : d p f = 0 := hf
  have hg' : d q g = 0 := hg
  show d (p + q) (cup f g) = 0
  funext σ
  rw [leibniz, hf', hg']
  simp

theorem mem_cobounds_of {n m : ℕ} (h : n = m + 1) (g : Cochain R X n) (w : Cochain R X m)
    (hw : ∀ σ : C(Simplex n, X), g σ = d m w (σ.comp (vmap (Fin.cast (by omega))))) :
    g ∈ cobounds R X n := by
  subst h
  refine ⟨w, funext fun σ => ?_⟩
  rw [hw]
  exact congrArg _ (comp_vmap_id σ).symm

theorem cup_mem_cobounds_left {p q : ℕ} {f : Cochain R X p} {g : Cochain R X q}
    (hf : f ∈ cobounds R X p) (hg : g ∈ cocycles R X q) : cup f g ∈ cobounds R X (p + q) := by
  have hg' : d q g = 0 := hg
  cases p with
  | zero =>
    have h0 : f = 0 := (Submodule.mem_bot R).1 hf
    have : cup f g = 0 := by funext σ; simp [cup, h0]
    rw [this]; exact zero_mem _
  | succ p =>
    obtain ⟨u, rfl⟩ := hf
    refine mem_cobounds_of (by omega : p + 1 + q = p + q + 1) _ (cup u g) fun σ => ?_
    rw [leibniz, hg']
    simp only [Pi.zero_apply, mul_zero, add_zero, cup, comp_vmap]
    rfl

theorem cup_mem_cobounds_right {p q : ℕ} {f : Cochain R X p} {g : Cochain R X q}
    (hf : f ∈ cocycles R X p) (hg : g ∈ cobounds R X q) : cup f g ∈ cobounds R X (p + q) := by
  have hf' : d p f = 0 := hf
  cases q with
  | zero =>
    have h0 : g = 0 := (Submodule.mem_bot R).1 hg
    have : cup f g = 0 := by funext σ; simp [cup, h0]
    rw [this]; exact zero_mem _
  | succ q =>
    obtain ⟨u, rfl⟩ := hg
    refine ⟨(-1 : R) ^ p • cup f u, funext fun σ => ?_⟩
    show d (p + q) ((-1 : R) ^ p • cup f u) σ = _
    rw [map_smul, Pi.smul_apply, leibniz, hf', Pi.zero_apply, zero_mul, zero_add, smul_eq_mul,
      ← mul_assoc, ← mul_pow]
    simp only [neg_mul_neg, mul_one, one_pow, one_mul]
    rfl

variable (R X) in
/-- The cup product on cohomology, constructed on the quotients. -/
def cupL (p q : ℕ) : H R X p →ₗ[R] H R X q →ₗ[R] H R X (p + q) :=
  LinearMap.liftQ₂ _ _
    (LinearMap.mk₂ R (fun (f : cocycles R X p) (g : cocycles R X q) =>
        cls (cup f.1 g.1) (cup_mem_cocycles f.2 g.2))
      (fun f f' g => congrArg Submodule.Quotient.mk
        (Subtype.ext (funext fun _ => add_mul (f.1 _) (f'.1 _) (g.1 _))))
      (fun r f g => congrArg Submodule.Quotient.mk
        (Subtype.ext (funext fun _ => mul_assoc r (f.1 _) (g.1 _))))
      (fun f g g' => congrArg Submodule.Quotient.mk
        (Subtype.ext (funext fun _ => mul_add (f.1 _) (g.1 _) (g'.1 _))))
      (fun r f g => congrArg Submodule.Quotient.mk
        (Subtype.ext (funext fun _ => mul_left_comm (f.1 _) r (g.1 _)))))
    (fun _ hf => LinearMap.ext fun g =>
      (Submodule.Quotient.mk_eq_zero _).2 (cup_mem_cobounds_left hf g.2))
    (fun _ hg => LinearMap.ext fun f =>
      (Submodule.Quotient.mk_eq_zero _).2 (cup_mem_cobounds_right f.2 hg))

/-- Existence of the cup product. -/
theorem cupH_exists (p q : ℕ) : ∃ μ : H R X p →ₗ[R] H R X q →ₗ[R] H R X (p + q),
    ∀ (f : Cochain R X p) (hf : f ∈ cocycles R X p) (g : Cochain R X q) (hg : g ∈ cocycles R X q),
      ∃ h : cup f g ∈ cocycles R X (p + q), μ (cls f hf) (cls g hg) = cls (cup f g) h :=
  ⟨cupL R X p q, fun _ hf _ hg => ⟨cup_mem_cocycles hf hg, rfl⟩⟩

/-- `cupH` satisfies its specification. -/
theorem cupH_spec {p q : ℕ} (f : Cochain R X p) (hf : f ∈ cocycles R X p) (g : Cochain R X q)
    (hg : g ∈ cocycles R X q) :
    ∃ h : cup f g ∈ cocycles R X (p + q), cupH R X p q (cls f hf) (cls g hg) = cls (cup f g) h :=
  Classical.epsilon_spec (cupH_exists (R := R) (X := X) p q) f hf g hg

/-- Computation rule for the cup product. -/
theorem cupH_cls {p q : ℕ} {f : Cochain R X p} (hf : f ∈ cocycles R X p) {g : Cochain R X q}
    (hg : g ∈ cocycles R X q) :
    cupH R X p q (cls f hf) (cls g hg) = cls (cup f g) (cup_mem_cocycles hf hg) :=
  (cupH_spec f hf g hg).2

/-- Uniqueness of the cup product. -/
theorem cupH_unique {p q : ℕ} (μ : H R X p →ₗ[R] H R X q →ₗ[R] H R X (p + q))
    (hμ : ∀ (f : Cochain R X p) (hf : f ∈ cocycles R X p) (g : Cochain R X q)
      (hg : g ∈ cocycles R X q),
      ∃ h : cup f g ∈ cocycles R X (p + q), μ (cls f hf) (cls g hg) = cls (cup f g) h) :
    μ = cupH R X p q := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact (hμ f hf g hg).2.trans (cupH_cls hf hg).symm

theorem d_pull (f : C(X, Y)) {n : ℕ} (c : Cochain R Y n) : d n (pull f c) = pull f (d n c) := rfl

theorem pull_mem_cocycles (f : C(X, Y)) {n : ℕ} {c : Cochain R Y n} (hc : c ∈ cocycles R Y n) :
    pull f c ∈ cocycles R X n := by
  have hc' : d n c = 0 := hc
  show d n (pull f c) = 0
  rw [d_pull, hc']; rfl

theorem pull_mem_cobounds (f : C(X, Y)) {n : ℕ} {c : Cochain R Y n} (hc : c ∈ cobounds R Y n) :
    pull f c ∈ cobounds R X n := by
  cases n with
  | zero =>
    have h0 : c = 0 := (Submodule.mem_bot R).1 hc
    subst h0; exact zero_mem _
  | succ n =>
    obtain ⟨u, rfl⟩ := hc
    exact ⟨pull f u, d_pull f u⟩

variable (R) in
/-- The induced map on cohomology, constructed on the quotients. -/
def pullL (f : C(X, Y)) (n : ℕ) : H R Y n →ₗ[R] H R X n :=
  Submodule.mapQ _ _
    { toFun := fun c => (⟨pull f c.1, pull_mem_cocycles f c.2⟩ : cocycles R X n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun _ hc => pull_mem_cobounds f hc)

/-- Existence of the induced map. -/
theorem pullH_exists (f : C(X, Y)) (n : ℕ) : ∃ φ : H R Y n →ₗ[R] H R X n,
    ∀ (c : Cochain R Y n) (hc : c ∈ cocycles R Y n),
      ∃ h : pull f c ∈ cocycles R X n, φ (cls c hc) = cls (pull f c) h :=
  ⟨pullL R f n, fun _ hc => ⟨pull_mem_cocycles f hc, rfl⟩⟩

/-- `pullH` satisfies its specification. -/
theorem pullH_spec (f : C(X, Y)) {n : ℕ} (c : Cochain R Y n) (hc : c ∈ cocycles R Y n) :
    ∃ h : pull f c ∈ cocycles R X n, pullH R f n (cls c hc) = cls (pull f c) h :=
  Classical.epsilon_spec (pullH_exists (R := R) f n) c hc

/-- Computation rule for the induced map. -/
theorem pullH_cls (f : C(X, Y)) {n : ℕ} {c : Cochain R Y n} (hc : c ∈ cocycles R Y n) :
    pullH R f n (cls c hc) = cls (pull f c) (pull_mem_cocycles f hc) :=
  (pullH_spec f c hc).2

/-- Uniqueness of the induced map. -/
theorem pullH_unique (f : C(X, Y)) {n : ℕ} (φ : H R Y n →ₗ[R] H R X n)
    (hφ : ∀ (c : Cochain R Y n) (hc : c ∈ cocycles R Y n),
      ∃ h : pull f c ∈ cocycles R X n, φ (cls c hc) = cls (pull f c) h) :
    φ = pullH R f n := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (hφ c hc).2.trans (pullH_cls f hc).symm

theorem cupH_eq (p q : ℕ) : cupH R X p q = cupL R X p q :=
  (cupH_unique _ fun _ hf _ hg => ⟨cup_mem_cocycles hf hg, rfl⟩).symm

theorem pullH_eq (f : C(X, Y)) (n : ℕ) : pullH R f n = pullL R f n :=
  (pullH_unique f _ fun _ hc => ⟨pull_mem_cocycles f hc, rfl⟩).symm

theorem cup_assoc {m n : ℕ} (x : Cochain R X m) (y : Cochain R X n) (e : Cochain R X 2) :
    cup (p := m + n) (q := 2) (cup x y) e = cup (p := m) (q := n + 2) x (cup y e) := by
  have h1 : ((Fin.castLE (by omega) : Fin (m + n + 1) → Fin (m + n + 2 + 1)) ∘
      (Fin.castLE (by omega) : Fin (m + 1) → Fin (m + n + 1))) =
      Fin.castLE (by omega) := by
    funext i; ext; simp
  have h2 : ((Fin.castLE (by omega) : Fin (m + n + 1) → Fin (m + n + 2 + 1)) ∘
      (Fin.natAdd m : Fin (n + 1) → Fin (m + n + 1))) =
      (Fin.natAdd m : Fin (n + 2 + 1) → Fin (m + (n + 2) + 1)) ∘ Fin.castLE (by omega) := by
    funext i; ext; simp
  have h3 : (Fin.natAdd (m + n) : Fin (2 + 1) → Fin (m + n + 2 + 1)) =
      (Fin.natAdd m : Fin (n + 2 + 1) → Fin (m + (n + 2) + 1)) ∘ Fin.natAdd n := by
    funext i; ext; simp [add_assoc]
  funext σ
  simp only [cup, comp_vmap]
  rw [h1, h2, h3, mul_assoc]

/-- Associativity of the cup product (the case that is needed). -/
theorem cupH_assoc (m n : ℕ) (x : H R X m) (y : H R X n) (e : H R X 2) :
    cupH R X (m + n) 2 (cupH R X m n x y) e = cupH R X m (n + 2) x (cupH R X n 2 y e) := by
  simp only [cupH_eq]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  exact congrArg Submodule.Quotient.mk (Subtype.ext (cup_assoc x.1 y.1 e.1))

/-- `ker e` is an ideal, hence a module over `H^*(X; R)`. -/
theorem cup_mem_eulerKer {e : H R X 2} {m n : ℕ} (β : H R X m) {x : H R X n}
    (hx : x ∈ eulerKer e n) : cupH R X m n β x ∈ eulerKer e (m + n) := by
  have hx' : cupH R X n 2 x e = 0 := hx
  show cupH R X (m + n) 2 (cupH R X m n β x) e = 0
  rw [cupH_assoc, hx', map_zero]

/-- `IsLinear` is linearity on the summands with the action of `β` on `ker e` given by
`cup_mem_eulerKer`: the membership asserted in `succ_succ` is no extra condition. -/
theorem isLinear_iff {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {e : H R B 2}
    (Φ : GradedIso E e) (π : C(E, B)) : Φ.IsLinear π ↔
    (∀ (β y : H R B 0), Φ.zero (Submodule.Quotient.mk (cupH R B 0 0 β y)) =
      cupH R E 0 0 (pullH R π 0 β) (Φ.zero (Submodule.Quotient.mk y))) ∧
    (∀ (m : ℕ) (β : H R B (m + 1)) (y : H R B 0),
      Φ.succ m (Submodule.Quotient.mk (cupH R B (m + 1) 0 β y), 0) =
        cupH R E (m + 1) 0 (pullH R π (m + 1) β) (Φ.zero (Submodule.Quotient.mk y))) ∧
    (∀ (m n : ℕ) (β : H R B m) (y : H R B (n + 1)) (x : eulerKer e n),
      Φ.succ (m + n) (Submodule.Quotient.mk (cupH R B m (n + 1) β y),
          ⟨cupH R B m n β x.1, cup_mem_eulerKer β x.2⟩) =
        cupH R E m (n + 1) (pullH R π m β) (Φ.succ n (Submodule.Quotient.mk y, x))) :=
  ⟨fun h => ⟨h.zero_zero, h.succ_zero, fun m n β y x => (h.succ_succ m n β y x).2⟩,
    fun h => ⟨h.1, h.2.1, fun m n β y x => ⟨cup_mem_eulerKer β x.2, h.2.2 m n β y x⟩⟩⟩

end Cohomology

abbrev 𝕋 : Type := UnitAddCircle

instance (n : ℕ) : ContractibleSpace (Simplex n) :=
  (convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace
    ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (n+1))).2⟩
instance (n : ℕ) : LocallyPathConnectedSpace (Simplex n) :=
  (convex_stdSimplex ℝ (Fin (n+1))).locallyPathConnectedSpace

def vx (n : ℕ) (i : Fin (n+1)) : Simplex n := stdSimplex.vertex i

lemma vmap_vx {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (i : Fin (m+1)) :
    vmap f (vx m i) = vx n (f i) := stdSimplex.map_vertex f i

lemma liftAC {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : C(A, 𝕋)) : ∃ F : C(A, ℝ), ∀ x, ((F x : ℝ) : 𝕋) = f x := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (f a₀)
  obtain ⟨F, hF, -⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts f a₀ e he
  exact ⟨F, fun x => congrFun hF.2 x⟩

lemma int_diff {r s : ℝ} (h : (r : 𝕋) = (s : 𝕋)) : ∃ n : ℤ, r = s + n := by
  have h0 : ((r - s : ℝ) : 𝕋) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).1 h0
  refine ⟨n, ?_⟩
  simp at hn
  linarith

lemma coe_add_int (r : ℝ) (n : ℤ) : ((r + n : ℝ) : 𝕋) = r := by
  have : ((n : ℝ) : 𝕋) = 0 := (AddCircle.coe_eq_zero_iff (1:ℝ)).2 ⟨n, by simp⟩
  rw [AddCircle.coe_add, this, add_zero]

lemma lift_uniq {A : Type} [TopologicalSpace A] [PreconnectedSpace A] [Nonempty A] (F G : C(A, ℝ))
    (h : ∀ x, ((F x : ℝ) : 𝕋) = (G x : 𝕋)) : ∃ n : ℤ, ∀ x, F x = G x + n := by
  choose n hn using fun x => int_diff (h x)
  have hc : Continuous n := by
    have h1 : Continuous fun x => ((n x : ℤ) : ℝ) := by
      have : (fun x => ((n x : ℤ) : ℝ)) = fun x => F x - G x := by
        funext x; rw [hn x]; ring
      rw [this]; fun_prop
    exact (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff).2 h1
  obtain ⟨a⟩ : Nonempty A := inferInstance
  exact ⟨n a, fun x => by rw [hn x, PreconnectedSpace.constant inferInstance hc (x := x) (y := a)]⟩

/-! ### Integral winding cochains

All cochains below are integer valued, so that they can be used with every coefficient ring. The
integer attached to a path is the deck transformation relating its two ends, read off in a
fundamental domain `[0,1)^n`. -/

/-- integral winding number of a path in the circle -/
def WI (σ : C(Simplex 1, 𝕋)) : ℤ :=
  ⌊(liftAC σ).choose (vx 1 1)⌋ - ⌊(liftAC σ).choose (vx 1 0)⌋

lemma WI_eq (σ : C(Simplex 1, 𝕋)) (F : C(Simplex 1, ℝ)) (h : ∀ x, ((F x : ℝ) : 𝕋) = σ x) :
    WI σ = ⌊F (vx 1 1)⌋ - ⌊F (vx 1 0)⌋ := by
  obtain ⟨n, hn⟩ := lift_uniq (liftAC σ).choose F
    (fun x => ((liftAC σ).choose_spec x).trans (h x).symm)
  rw [WI, hn, hn, Int.floor_add_intCast, Int.floor_add_intCast]; ring

lemma WI_face {n : ℕ} (σ : C(Simplex n, 𝕋)) (F : C(Simplex n, ℝ))
    (h : ∀ x, ((F x : ℝ) : 𝕋) = σ x) (f : Fin 2 → Fin (n+1)) :
    WI (σ.comp (vmap f)) = ⌊F (vx n (f 1))⌋ - ⌊F (vx n (f 0))⌋ := by
  rw [WI_eq _ (F.comp (vmap f)) (fun x => h _)]
  simp only [ContinuousMap.comp_apply]
  rw [vmap_vx, vmap_vx]

/-- third integral coordinate of a point of `ℝ^3` with respect to the Heisenberg group -/
def kk (r Y Z : ℝ) : ℤ := ⌊Z - ⌊r⌋ * Int.fract Y⌋

lemma kk_shift (r Y Z : ℝ) (n m k : ℤ) :
    kk (r + n) (Y + m) (Z + n * Y + k) = kk r Y Z + k + n * ⌊Y⌋ := by
  have h : Z + n * Y + k - ((⌊r⌋ + n : ℤ) : ℝ) * Int.fract Y =
      Z - ⌊r⌋ * Int.fract Y + ((k + n * ⌊Y⌋ : ℤ) : ℝ) := by
    have := Int.self_sub_floor Y
    push_cast
    rw [← this]; ring
  rw [kk, kk, Int.floor_add_intCast, Int.fract_add_intCast, h, Int.floor_add_intCast]
  ring

/-- `n (n - 1) / 2` -/
def tri (n : ℤ) : ℤ := n * (n - 1) / 2

lemma two_tri (n : ℤ) : 2 * tri n = n * (n - 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd

lemma tri_add (a b : ℤ) : tri (a + b) = tri a + tri b + a * b := by
  have h1 := two_tri a
  have h2 := two_tri b
  have h3 := two_tri (a + b)
  have : 2 * tri (a + b) = 2 * (tri a + tri b + a * b) := by
    linear_combination h3 - h1 - h2
  omega

/-- representative in `[a, a+1)` -/
def lif (a : ℝ) (c : 𝕋) : ℝ := (AddCircle.equivIco 1 a c : ℝ)

lemma coe_lif (a : ℝ) (c : 𝕋) : ((lif a c : ℝ) : 𝕋) = c :=
  AddCircle.coe_equivIco (p := (1:ℝ)) (a := a)

lemma lif_coe {a r : ℝ} (h : r ∈ Set.Ico a (a+1)) : lif a (r : 𝕋) = r :=
  AddCircle.equivIco_coe_of_mem (p := (1:ℝ)) (a := a) h

def act (r s : ℝ) (y : 𝕋) : 𝕋 := round (r - s) • y

lemma act_int (s : ℝ) (n : ℤ) (y : 𝕋) : act (s + n) s y = n • y := by
  simp [act]

lemma act_self (s : ℝ) (y : 𝕋) : act s s y = 0 := by simp [act]

lemma act_add {r s t : ℝ} (h1 : (r : 𝕋) = s) (h2 : (s : 𝕋) = t) (y : 𝕋) :
    act s t y + act r s y = act r t y := by
  obtain ⟨n, rfl⟩ := int_diff h1
  obtain ⟨m, rfl⟩ := int_diff h2
  have : t + (m:ℝ) + (n:ℝ) = t + ((m + n : ℤ) : ℝ) := by push_cast; ring
  rw [act_int, act_int, this, act_int, add_smul]

lemma continuousAt_lif {a : ℝ} {c : 𝕋} (h : c ≠ a) : ContinuousAt (lif a) c :=
  continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 a h)

lemma half_ne (r : ℝ) : (r : 𝕋) ≠ ((r - 1/2 : ℝ) : 𝕋) := by
  intro h
  obtain ⟨n, hn⟩ := int_diff h
  have h2 : (2 * n : ℝ) = 1 := by linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

section core
variable {X : Type} [TopologicalSpace X] (x y : C(X, 𝕋))

def core : FiberBundleCore ℝ X 𝕋 where
  baseSet a := {b | x b ≠ (a : 𝕋)}
  isOpen_baseSet a := isOpen_ne.preimage x.continuous
  indexAt b := lif 0 (x b) - 1/2
  mem_baseSet_at b := by
    have := half_ne (lif 0 (x b))
    rwa [coe_lif] at this
  coordChange a a' b z := z + act (lif a' (x b)) (lif a (x b)) (y b)
  coordChange_self a b _ z := by simp [act_self]
  continuousOn_coordChange a a' := by
    rintro ⟨b, z⟩ ⟨⟨h1, h2⟩, -⟩
    apply ContinuousAt.continuousWithinAt
    have c1 : ContinuousAt (fun p : X × 𝕋 => lif a (x p.1)) (b, z) :=
      ContinuousAt.comp (f := fun p : X × 𝕋 => x p.1) (continuousAt_lif h1) (by fun_prop)
    have c2 : ContinuousAt (fun p : X × 𝕋 => lif a' (x p.1)) (b, z) :=
      ContinuousAt.comp (f := fun p : X × 𝕋 => x p.1) (continuousAt_lif h2) (by fun_prop)
    have hev : ∀ᶠ p : X × 𝕋 in nhds (b, z),
        round (lif a' (x p.1) - lif a (x p.1)) = round (lif a' (x b) - lif a (x b)) := by
      have := (c2.sub c1).eventually (Metric.ball_mem_nhds _ (zero_lt_one' ℝ))
      filter_upwards [this] with p hp
      obtain ⟨n, hn⟩ := int_diff ((coe_lif a' (x p.1)).trans (coe_lif a (x p.1)).symm)
      obtain ⟨m, hm⟩ := int_diff ((coe_lif a' (x b)).trans (coe_lif a (x b)).symm)
      rw [Real.dist_eq] at hp
      simp only [Pi.sub_apply] at hp
      rw [hn, hm] at hp ⊢
      simp only [add_sub_cancel_left, round_intCast] at hp ⊢
      have : |((n - m : ℤ) : ℝ)| < 1 := by push_cast; exact hp
      have h3 : |n - m| < 1 := by exact_mod_cast this
      have := Int.abs_lt_one_iff.1 h3
      omega
    have : ContinuousAt (fun p : X × 𝕋 =>
        p.2 + round (lif a' (x b) - lif a (x b)) • (y p.1)) (b, z) := by fun_prop
    refine this.congr ?_
    filter_upwards [hev] with p hp
    simp only [act, hp]
  coordChange_comp a a' a'' b _ z := by
    rw [add_assoc, act_add]
    · rw [coe_lif, coe_lif]
    · rw [coe_lif, coe_lif]

abbrev Tot : Type := (core x y).TotalSpace

def prj : C(Tot x y, X) := ⟨(core x y).proj, (core x y).continuous_proj⟩

/-- canonical real representative at a base point -/
def cr (b : X) : ℝ := lif ((core x y).indexAt b) (x b)

lemma coe_cr (b : X) : ((cr x y b : ℝ) : 𝕋) = x b := coe_lif _ _

/-- fibre coordinate relative to a real lift `r` -/
def zt (u : Tot x y) (r : ℝ) : 𝕋 := (show 𝕋 from u.2) + act r (cr x y u.1) (y u.1)

lemma zt_add (u : Tot x y) (r : ℝ) (hr : (r : 𝕋) = x u.1) (n : ℤ) :
    zt x y u (r + n) = zt x y u r + n • y u.1 := by
  rw [zt, zt, ← act_add (coe_add_int r n) (hr.trans (coe_cr x y u.1).symm), act_int, add_assoc]

lemma near {T : Type} [TopologicalSpace T] (r : C(T, ℝ)) (t0 : T) :
    ∀ᶠ t in nhds t0, r t ∈ Set.Ico (r t0 - 1/2) (r t0 - 1/2 + 1) := by
  have : Set.Ioo (r t0 - 1/2) (r t0 - 1/2 + 1) ∈ nhds (r t0) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [r.continuous.continuousAt this] with t ht using ⟨ht.1.le, ht.2⟩

lemma cont_zt {T : Type} [TopologicalSpace T] (σ : C(T, Tot x y)) (r : C(T, ℝ))
    (h : ∀ t, ((r t : ℝ) : 𝕋) = x (σ t).1) : Continuous fun t => zt x y (σ t) (r t) := by
  rw [continuous_iff_continuousAt]
  intro t0
  have hs : σ t0 ∈ ((core x y).localTriv (r t0 - 1/2)).source := by
    rw [FiberBundleCore.mem_localTriv_source]
    show x (σ t0).1 ≠ _
    rw [← h]; exact half_ne _
  have hc := (((core x y).localTriv (r t0 - 1/2)).continuousAt hs).comp σ.continuous.continuousAt
  have hc2 := continuousAt_snd.comp hc
  refine hc2.congr ?_
  filter_upwards [near r t0] with t ht
  show (show 𝕋 from (σ t).2) + act (lif _ (x (σ t).1)) (cr x y (σ t).1) (y (σ t).1) = _
  rw [zt, ← h, lif_coe ht]

lemma cont_mk {T : Type} [TopologicalSpace T] (b : C(T, X)) (r : C(T, ℝ))
    (h : ∀ t, ((r t : ℝ) : 𝕋) = x (b t)) (z : C(T, 𝕋)) :
    Continuous fun t => (⟨b t, z t + act (cr x y (b t)) (r t) (y (b t))⟩ : Tot x y) := by
  rw [continuous_iff_continuousAt]
  intro t0
  have hs : (b t0, z t0) ∈ ((core x y).localTriv (r t0 - 1/2)).target := by
    rw [Bundle.Trivialization.mem_target]
    show x (b t0) ≠ _
    rw [← h]; exact half_ne _
  have hc := ContinuousAt.comp (f := fun t => (b t, z t))
    (((core x y).localTriv (r t0 - 1/2)).continuousAt_symm hs) (by fun_prop)
  refine hc.congr ?_
  filter_upwards [near r t0] with t ht
  show (⟨b t, z t + act (cr x y (b t)) (lif _ (x (b t))) (y (b t))⟩ : Tot x y) = _
  rw [← h, lif_coe ht]

def mkT {T : Type} [TopologicalSpace T] (b : C(T, X)) (r : C(T, ℝ))
    (h : ∀ t, ((r t : ℝ) : 𝕋) = x (b t)) (z : C(T, 𝕋)) : C(T, Tot x y) := ⟨_, cont_mk x y b r h z⟩

lemma zt_mkT {T : Type} [TopologicalSpace T] (b : C(T, X)) (r : C(T, ℝ))
    (h : ∀ t, ((r t : ℝ) : 𝕋) = x (b t)) (z : C(T, 𝕋)) (t : T) :
    zt x y (mkT x y b r h z t) (r t) = z t := by
  show z t + act (cr x y (b t)) (r t) (y (b t)) + act (r t) (cr x y (b t)) (y (b t)) = z t
  rw [add_assoc, act_add, act_self, add_zero]
  · rw [h, coe_cr]
  · rw [h, coe_cr]

def IsL {T : Type} [TopologicalSpace T] (σ : C(T, Tot x y)) (r Y Z : C(T, ℝ)) : Prop :=
  ∀ t, ((r t : ℝ) : 𝕋) = x (σ t).1 ∧ ((Y t : ℝ) : 𝕋) = y (σ t).1 ∧
    ((Z t : ℝ) : 𝕋) = zt x y (σ t) (r t)

lemma exL {T : Type} [TopologicalSpace T] [SimplyConnectedSpace T] [LocallyPathConnectedSpace T]
    (σ : C(T, Tot x y)) : ∃ q : C(T, ℝ) × C(T, ℝ) × C(T, ℝ), IsL x y σ q.1 q.2.1 q.2.2 := by
  obtain ⟨r, hr⟩ := liftAC (x.comp ((prj x y).comp σ))
  obtain ⟨Y, hY⟩ := liftAC (y.comp ((prj x y).comp σ))
  obtain ⟨Z, hZ⟩ := liftAC ⟨fun t => zt x y (σ t) (r t), cont_zt x y σ r hr⟩
  exact ⟨(r, Y, Z), fun t => ⟨hr t, hY t, hZ t⟩⟩


/-- the integral angular cochain -/
def ZI (σ : C(Simplex 1, Tot x y)) : ℤ :=
  let q := (exL x y σ).choose
  kk (q.1 (vx 1 1)) (q.2.1 (vx 1 1)) (q.2.2 (vx 1 1))
    - kk (q.1 (vx 1 0)) (q.2.1 (vx 1 0)) (q.2.2 (vx 1 0))
    - ⌊q.1 (vx 1 0)⌋ * (⌊q.2.1 (vx 1 1)⌋ - ⌊q.2.1 (vx 1 0)⌋)

lemma ZI_eq (σ : C(Simplex 1, Tot x y)) (r Y Z : C(Simplex 1, ℝ)) (h : IsL x y σ r Y Z) :
    ZI x y σ = kk (r (vx 1 1)) (Y (vx 1 1)) (Z (vx 1 1)) - kk (r (vx 1 0)) (Y (vx 1 0)) (Z (vx 1 0))
      - ⌊r (vx 1 0)⌋ * (⌊Y (vx 1 1)⌋ - ⌊Y (vx 1 0)⌋) := by
  have h' := (exL x y σ).choose_spec
  rw [ZI]
  generalize (exL x y σ).choose = q at h'
  obtain ⟨r', Y', Z'⟩ := q
  obtain ⟨n, hn⟩ := lift_uniq r' r (fun t => (h' t).1.trans (h t).1.symm)
  obtain ⟨m, hm⟩ := lift_uniq Y' Y (fun t => (h' t).2.1.trans (h t).2.1.symm)
  obtain ⟨k, hk⟩ := lift_uniq Z' (Z + (n : ℝ) • Y) (fun t => by
    have h1 := (h' t).2.2
    dsimp only at h1 hn
    rw [h1, hn t, zt_add _ _ _ _ (h t).1, ← (h t).2.2, ← (h t).2.1]
    show _ = ((Z t + (n : ℝ) * Y t : ℝ) : 𝕋)
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul])
  have hk' : ∀ t, Z' t = Z t + n * Y t + k := hk
  dsimp only at hn hm ⊢
  rw [hk', hk', hm, hm, hn, hn, kk_shift, kk_shift, Int.floor_add_intCast, Int.floor_add_intCast,
    Int.floor_add_intCast]
  ring

lemma ZI_face {n : ℕ} (σ : C(Simplex n, Tot x y)) (r Y Z : C(Simplex n, ℝ)) (h : IsL x y σ r Y Z)
    (f : Fin 2 → Fin (n+1)) :
    ZI x y (σ.comp (vmap f)) =
      kk (r (vx n (f 1))) (Y (vx n (f 1))) (Z (vx n (f 1)))
      - kk (r (vx n (f 0))) (Y (vx n (f 0))) (Z (vx n (f 0)))
      - ⌊r (vx n (f 0))⌋ * (⌊Y (vx n (f 1))⌋ - ⌊Y (vx n (f 0))⌋) := by
  rw [ZI_eq _ _ _ (r.comp (vmap f)) (Y.comp (vmap f)) (Z.comp (vmap f)) (fun t => h _)]
  simp only [ContinuousMap.comp_apply]
  rw [vmap_vx, vmap_vx]

end core

section formulas
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

lemma c1 {α : Type} {m : ℕ} (g : Fin (m+1) → α) (i : Fin (m+1)) : g ∘ ![i] = ![g i] := by
  funext a; fin_cases a; rfl
lemma c2 {α : Type} {m : ℕ} (g : Fin (m+1) → α) (i j : Fin (m+1)) : g ∘ ![i,j] = ![g i, g j] := by
  funext a; fin_cases a <;> rfl
lemma c3 {α : Type} {m : ℕ} (g : Fin (m+1) → α) (i j k : Fin (m+1)) :
    g ∘ ![i,j,k] = ![g i, g j, g k] := by
  funext a; fin_cases a <;> rfl

lemma d0_apply (c : Cochain R X 0) (σ : C(Simplex 1, X)) :
    d 0 c σ = c (σ.comp (vmap ![1])) - c (σ.comp (vmap ![0])) := by
  show ∑ i : Fin 2, (-1 : R) ^ (i : ℕ) * c (σ.comp (vmap i.succAbove)) = _
  rw [Fin.sum_univ_two]
  rw [show (Fin.succAbove 0 : Fin 1 → Fin 2) = ![1] by decide,
    show (Fin.succAbove 1 : Fin 1 → Fin 2) = ![0] by decide]
  simp; ring

lemma d1_apply (c : Cochain R X 1) (σ : C(Simplex 2, X)) :
    d 1 c σ = c (σ.comp (vmap ![1,2])) - c (σ.comp (vmap ![0,2])) + c (σ.comp (vmap ![0,1])) := by
  show ∑ i : Fin 3, (-1 : R) ^ (i : ℕ) * c (σ.comp (vmap i.succAbove)) = _
  rw [Fin.sum_univ_three]
  rw [show (Fin.succAbove 0 : Fin 2 → Fin 3) = ![1,2] by decide,
    show (Fin.succAbove 1 : Fin 2 → Fin 3) = ![0,2] by decide,
    show (Fin.succAbove 2 : Fin 2 → Fin 3) = ![0,1] by decide]
  simp; ring

lemma d2_apply (c : Cochain R X 2) (σ : C(Simplex 3, X)) :
    d 2 c σ = c (σ.comp (vmap ![1,2,3])) - c (σ.comp (vmap ![0,2,3]))
      + c (σ.comp (vmap ![0,1,3])) - c (σ.comp (vmap ![0,1,2])) := by
  show ∑ i : Fin 4, (-1 : R) ^ (i : ℕ) * c (σ.comp (vmap i.succAbove)) = _
  rw [Fin.sum_univ_four]
  rw [show (Fin.succAbove 0 : Fin 3 → Fin 4) = ![1,2,3] by decide,
    show (Fin.succAbove 1 : Fin 3 → Fin 4) = ![0,2,3] by decide,
    show (Fin.succAbove 2 : Fin 3 → Fin 4) = ![0,1,3] by decide,
    show (Fin.succAbove 3 : Fin 3 → Fin 4) = ![0,1,2] by decide]
  simp [pow_succ]; ring

lemma d3_apply (c : Cochain R X 3) (σ : C(Simplex 4, X)) :
    d 3 c σ = c (σ.comp (vmap ![1,2,3,4])) - c (σ.comp (vmap ![0,2,3,4]))
      + c (σ.comp (vmap ![0,1,3,4])) - c (σ.comp (vmap ![0,1,2,4]))
      + c (σ.comp (vmap ![0,1,2,3])) := by
  show ∑ i : Fin 5, (-1 : R) ^ (i : ℕ) * c (σ.comp (vmap i.succAbove)) = _
  rw [Fin.sum_univ_five]
  rw [show (Fin.succAbove 0 : Fin 4 → Fin 5) = ![1,2,3,4] by decide,
    show (Fin.succAbove 1 : Fin 4 → Fin 5) = ![0,2,3,4] by decide,
    show (Fin.succAbove 2 : Fin 4 → Fin 5) = ![0,1,3,4] by decide,
    show (Fin.succAbove 3 : Fin 4 → Fin 5) = ![0,1,2,4] by decide,
    show (Fin.succAbove 4 : Fin 4 → Fin 5) = ![0,1,2,3] by decide]
  simp [pow_succ]; ring

lemma cup11 (f : Cochain R X 1) (g : Cochain R X 1) (σ : C(Simplex 2, X)) :
    cup (p := 1) (q := 1) f g σ = f (σ.comp (vmap ![0,1])) * g (σ.comp (vmap ![1,2])) := by
  rw [cup]
  congr 3 <;> (congr 1; funext i; fin_cases i <;> rfl)

lemma cup12 (f : Cochain R X 1) (g : Cochain R X 2) (σ : C(Simplex 3, X)) :
    cup (p := 1) (q := 2) f g σ = f (σ.comp (vmap ![0,1])) * g (σ.comp (vmap ![1,2,3])) := by
  rw [cup]
  congr 3 <;> (congr 1; funext i; fin_cases i <;> rfl)

lemma cup10 (f : Cochain R X 1) (g : Cochain R X 0) (σ : C(Simplex 1, X)) :
    cup (p := 1) (q := 0) f g σ = f (σ.comp (vmap ![0,1])) * g (σ.comp (vmap ![1])) := by
  rw [cup]
  congr 3 <;> (congr 1; funext i; fin_cases i <;> rfl)

end formulas

lemma cf1 {X : Type} [TopologicalSpace X] {m n : ℕ} (σ : C(Simplex n, X))
    (f : Fin (m+1) → Fin (n+1)) (i : Fin (m+1)) :
    (σ.comp (vmap f)).comp (vmap (m := 0) ![i]) = σ.comp (vmap (m := 0) ![f i]) := by
  rw [comp_vmap, c1]

lemma cf2 {X : Type} [TopologicalSpace X] {m n : ℕ} (σ : C(Simplex n, X))
    (f : Fin (m+1) → Fin (n+1)) (i j : Fin (m+1)) :
    (σ.comp (vmap f)).comp (vmap (m := 1) ![i, j]) = σ.comp (vmap (m := 1) ![f i, f j]) := by
  rw [comp_vmap, c2]

lemma cf3 {X : Type} [TopologicalSpace X] {m n : ℕ} (σ : C(Simplex n, X))
    (f : Fin (m+1) → Fin (n+1)) (i j k : Fin (m+1)) :
    (σ.comp (vmap f)).comp (vmap (m := 2) ![i, j, k]) =
      σ.comp (vmap (m := 2) ![f i, f j, f k]) := by
  rw [comp_vmap, c3]

def fstT : C(𝕋 × 𝕋, 𝕋) := ⟨Prod.fst, continuous_fst⟩
def sndT : C(𝕋 × 𝕋, 𝕋) := ⟨Prod.snd, continuous_snd⟩
/-- the Heisenberg nilmanifold -/
abbrev P : Type := Tot fstT sndT
/-- the base -/
abbrev BB : Type := P × 𝕋
def toP : C(BB, P) := ⟨Prod.fst, continuous_fst⟩
def xB : C(BB, 𝕋) := fstT.comp ((prj fstT sndT).comp toP)
def yB : C(BB, 𝕋) := sndT.comp ((prj fstT sndT).comp toP)
def tB : C(BB, 𝕋) := ⟨Prod.snd, continuous_snd⟩
/-- the total space -/
abbrev EE : Type := Tot xB tB
def piE : C(EE, BB) := prj xB tB

lemma bundleE : IsCircleBundle piE := fun b =>
  ⟨(core xB tB).localTrivAt b, (core xB tB).mem_baseSet_at b⟩

/-! ### The cochains on the base and on the total space -/

def iA (σ : C(Simplex 1, BB)) : ℤ := WI (xB.comp σ)
def iY (σ : C(Simplex 1, BB)) : ℤ := WI (yB.comp σ)
def iT (σ : C(Simplex 1, BB)) : ℤ := WI (tB.comp σ)
def iZ (σ : C(Simplex 1, BB)) : ℤ := ZI fstT sndT (toP.comp σ)

lemma exLB {n : ℕ} (σ : C(Simplex n, BB)) : ∃ r Y Z t : Fin (n+1) → ℤ, ∀ f : Fin 2 → Fin (n+1),
    iA (σ.comp (vmap f)) = r (f 1) - r (f 0) ∧ iY (σ.comp (vmap f)) = Y (f 1) - Y (f 0) ∧
    iT (σ.comp (vmap f)) = t (f 1) - t (f 0) ∧
    iZ (σ.comp (vmap f)) = Z (f 1) - Z (f 0) - r (f 0) * (Y (f 1) - Y (f 0)) := by
  obtain ⟨⟨r, Y, Z⟩, h⟩ := exL fstT sndT (toP.comp σ)
  obtain ⟨t, ht⟩ := liftAC (tB.comp σ)
  refine ⟨fun i => ⌊r (vx n i)⌋, fun i => ⌊Y (vx n i)⌋,
    fun i => kk (r (vx n i)) (Y (vx n i)) (Z (vx n i)), fun i => ⌊t (vx n i)⌋,
    fun f => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact WI_face (xB.comp σ) r (fun p => (h p).1) f
  · exact WI_face (yB.comp σ) Y (fun p => (h p).2.1) f
  · exact WI_face (tB.comp σ) t ht f
  · exact ZI_face fstT sndT (toP.comp σ) r Y Z h f

section coefficients
variable (R : Type) [CommRing R]

/-- the class `x` -/
def cA : Cochain R BB 1 := fun σ => (iA σ : R)
/-- the class `y` -/
def cY : Cochain R BB 1 := fun σ => (iY σ : R)
/-- the class `t` -/
def cT : Cochain R BB 1 := fun σ => (iT σ : R)
def hh : Cochain R BB 1 := fun σ => -(tri (iA σ) : R)
/-- the Euler cocycle `-x ∪ t` -/
def eps : Cochain R BB 2 := -(cup (p := 1) (q := 1) (cA R) (cT R))
/-- the angular cochain on the total space, a representative of `α` on each fibre -/
def aa : Cochain R EE 1 := fun σ => (ZI xB tB σ : R)
/-- the primitive of `y ∪ x` -/
def gg : Cochain R BB 1 := fun σ => (iZ σ : R) - cA R σ * cY R σ
/-- the primitive of `x ∪ eps` -/
def kap : Cochain R BB 2 := -(cup (p := 1) (q := 1) (hh R) (cT R))

lemma dA : d 1 (cA R) = 0 := by
  funext σ
  obtain ⟨r, Y, Z, t, h⟩ := exLB σ
  rw [d1_apply]
  simp only [cA, (h _).1]
  simp

lemma dY : d 1 (cY R) = 0 := by
  funext σ
  obtain ⟨r, Y, Z, t, h⟩ := exLB σ
  rw [d1_apply]
  simp only [cY, (h _).2.1]
  simp

lemma dT : d 1 (cT R) = 0 := by
  funext σ
  obtain ⟨r, Y, Z, t, h⟩ := exLB σ
  rw [d1_apply]
  simp only [cT, (h _).2.2.1]
  simp

lemma deps : d 2 (eps R) = 0 := by
  have h : eps R ∈ cocycles R BB 2 :=
    neg_mem (cup_mem_cocycles (p := 1) (q := 1) (dA R) (dT R))
  exact h

lemma dkap : d 2 (kap R) = cup (p := 1) (q := 2) (cA R) (eps R) := by
  funext σ
  obtain ⟨r, Y, Z, t, h⟩ := exLB σ
  have ht := congrArg (Int.cast : ℤ → R) (tri_add (r 1 - r 0) (r 2 - r 1))
  rw [show r 1 - r 0 + (r 2 - r 1) = r 2 - r 0 by ring] at ht
  rw [d2_apply, cup12]
  simp only [eps, kap, hh, cA, cT, Pi.neg_apply, cup11, comp_vmap, (h _).1, (h _).2.2.1]
  simp
  push_cast at ht
  linear_combination (-(t 3 : R) + t 2) * ht

lemma dgg : d 1 (gg R) = cup (p := 1) (q := 1) (cY R) (cA R) := by
  funext σ
  obtain ⟨r, Y, Z, t, h⟩ := exLB σ
  rw [d1_apply, cup11]
  simp only [gg, cA, cY, (h _).1, (h _).2.1, (h _).2.2.2]
  simp
  ring

/-- `δ a = π^* eps`: the Euler class of the bundle is `-x ∪ t`. -/
lemma daa : d 1 (aa R) = pull piE (eps R) := by
  funext σ
  obtain ⟨⟨r, Y, Z⟩, h⟩ := exL xB tB σ
  have h1 : ∀ f : Fin 2 → Fin 3, iA ((piE.comp σ).comp (vmap f)) =
      ⌊r (vx 2 (f 1))⌋ - ⌊r (vx 2 (f 0))⌋ :=
    fun f => WI_face (xB.comp (piE.comp σ)) r (fun p => (h p).1) f
  have h2 : ∀ f : Fin 2 → Fin 3, iT ((piE.comp σ).comp (vmap f)) =
      ⌊Y (vx 2 (f 1))⌋ - ⌊Y (vx 2 (f 0))⌋ :=
    fun f => WI_face (tB.comp (piE.comp σ)) Y (fun p => (h p).2.1) f
  rw [d1_apply, pull, eps, Pi.neg_apply, cup11]
  simp only [cA, cT, h1, h2, aa, ZI_face xB tB σ r Y Z h]
  simp
  ring

lemma WI_const (σ : C(Simplex 1, 𝕋)) (c : 𝕋) (h : ∀ p, σ p = c) : WI σ = 0 := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective c
  rw [WI_eq σ (ContinuousMap.const _ r) (fun p => by rw [h]; exact hr)]
  simp

lemma fib_simplex (b : BB) (τ : C(Simplex 1, EE)) (hτ : ∀ p, τ p = (⟨b, loop p⟩ : EE)) :
    ZI xB tB τ = 1 := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (tB b)
  have hL : IsL xB tB τ (ContinuousMap.const _ (cr xB tB b)) (ContinuousMap.const _ t)
      ⟨fun p => p.1 1, (continuous_apply 1).comp continuous_subtype_val⟩ := by
    intro p
    rw [hτ p]
    refine ⟨coe_cr xB tB b, ht, ?_⟩
    have : zt xB tB (⟨b, loop p⟩ : EE) (cr xB tB b) = loop p := by
      rw [zt, act_self, add_zero]
    exact this.symm
  have h := ZI_eq xB tB τ _ _ _ hL
  have hk := kk_shift (cr xB tB b) t 0 0 0 1
  simp only [Int.cast_zero, add_zero, zero_mul, zero_add, Int.cast_one] at hk
  rw [h]
  simp [vx, hk]

lemma fibgen (b : BB) : ∃ h : UnitAddCircle ≃ₜ (piE ⁻¹' {b}),
    pull (fibreIncl piE b) (aa R) ((h : C(UnitAddCircle, piE ⁻¹' {b})).comp loop) = 1 := by
  let e := ((core xB tB).localTrivAt b).preimageSingletonHomeomorph
    ((core xB tB).mem_baseSet_at b)
  have key : ∀ z : 𝕋, ((e.symm z : piE ⁻¹' {b}) : EE) = ⟨b, z⟩ := by
    intro z
    have h2 : e ⟨(⟨b, z⟩ : EE), rfl⟩ = z :=
      congrArg Prod.snd ((core xB tB).localTrivAt_apply_mk b z)
    have h3 := e.symm_apply_apply ⟨(⟨b, z⟩ : EE), rfl⟩
    rw [h2] at h3
    exact congrArg Subtype.val h3
  exact ⟨e.symm, (congrArg (Int.cast : ℤ → R)
    (fib_simplex b _ (fun p => key (loop p)))).trans Int.cast_one⟩

/-- the Euler class of `E → B`, equal to `-x ∪ t` -/
def eH : H R BB 2 := cls (eps R) (deps R)

lemma eulerE : IsEulerClass piE (eH R) := by
  refine ⟨aa R, eps R, deps R, rfl, daa R, fun b => ⟨?_, fibgen R b⟩⟩
  show d 1 _ = 0
  funext τ
  have h1 : d 1 (pull (fibreIncl piE b) (aa R)) τ = d 1 (aa R) ((fibreIncl piE b).comp τ) := rfl
  rw [h1, daa, pull, eps, Pi.neg_apply, cup11]
  have : iA ((piE.comp ((fibreIncl piE b).comp τ)).comp (vmap ![0,1])) = 0 :=
    WI_const _ (xB b) (fun p => congrArg xB (τ (vmap ![0,1] p)).2)
  rw [cA, this]; simp

end coefficients

abbrev V : Type := Fin 5 → ℝ

def aff {n : ℕ} (v : Fin (n+1) → V) : C(Simplex n, V) :=
  ⟨fun p => ∑ i, p.1 i • v i, by
    refine continuous_finsetSum _ fun i _ => ?_
    have h : Continuous fun p : Simplex n => p.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    exact h.smul continuous_const⟩

lemma aff_apply {n : ℕ} (v : Fin (n+1) → V) (p : Simplex n) (j : Fin 5) :
    aff v p j = ∑ i, p.1 i * v i j := by
  show (∑ i, p.1 i • v i) j = _
  simp [Finset.sum_apply]

lemma aff_vx {n : ℕ} (v : Fin (n+1) → V) (i : Fin (n+1)) : aff v (vx n i) = v i := by
  show ∑ k, (Pi.single i (1:ℝ) : Fin (n+1) → ℝ) k • v k = v i
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

lemma aff_vmap {m n : ℕ} (v : Fin (n+1) → V) (f : Fin (m+1) → Fin (n+1)) :
    (aff v).comp (vmap f) = aff (v ∘ f) := by
  ext p j
  rw [ContinuousMap.comp_apply, aff_apply, aff_apply]
  have : ∀ i, (vmap f p).1 i = ∑ k with f k = i, p.1 k := by
    intro i
    show (stdSimplex.map f p : Fin (n+1) → ℝ) i = _
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    rfl
  simp only [this, Finset.sum_mul]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_filter] at hk
  rw [Function.comp_apply, hk.2]

def co (i : Fin 5) : C(V, ℝ) := ⟨fun v => v i, continuous_apply i⟩
def cc (i : Fin 5) : C(V, 𝕋) :=
  ⟨fun v => ((v i : ℝ) : 𝕋), (AddCircle.continuous_mk' 1).comp (continuous_apply i)⟩

def pV : C(V, P) :=
  mkT fstT sndT ⟨fun v => (cc 0 v, cc 1 v), by fun_prop⟩ (co 0) (fun _ => rfl) (cc 2)
def bV : C(V, BB) := ⟨fun v => (pV v, cc 3 v), by fun_prop⟩
def qV : C(V, EE) := mkT xB tB bV (co 0) (fun _ => rfl) (cc 4)

def pt {X : Type} [TopologicalSpace X] (x y : C(X, 𝕋)) (b : X) (r : ℝ) (z : 𝕋) : Tot x y :=
  ⟨b, z + act (cr x y b) r (y b)⟩

lemma pt_shift {X : Type} [TopologicalSpace X] (x y : C(X, 𝕋)) (b : X) (r : ℝ) (z : 𝕋)
    (hr : (r : 𝕋) = x b) (l : ℤ) : pt x y b (r + l) (z + l • y b) = pt x y b r z := by
  have := act_add (r := cr x y b) (s := r + l) (t := r)
    (by rw [coe_cr, coe_add_int, hr]) (coe_add_int r l) (y b)
  rw [act_int] at this
  rw [pt, pt, add_assoc, this]

lemma pV_eq {v v' : V} (l : ℤ) (h0 : v' 0 = v 0 + l) (h1 : ((v' 1 : ℝ) : 𝕋) = (v 1 : ℝ))
    (h2 : ((v' 2 : ℝ) : 𝕋) = (v 2 : ℝ) + l • ((v 1 : ℝ) : 𝕋)) : pV v' = pV v := by
  have hb : (((v' 0 : ℝ) : 𝕋), ((v' 1 : ℝ) : 𝕋)) = (((v 0 : ℝ) : 𝕋), ((v 1 : ℝ) : 𝕋)) := by
    rw [h0, h1, coe_add_int]
  show pt fstT sndT (((v' 0 : ℝ) : 𝕋), ((v' 1 : ℝ) : 𝕋)) (v' 0) (v' 2 : ℝ)
    = pt fstT sndT (((v 0 : ℝ) : 𝕋), ((v 1 : ℝ) : 𝕋)) (v 0) (v 2 : ℝ)
  rw [hb, h0, h2]
  exact pt_shift fstT sndT (((v 0 : ℝ) : 𝕋), ((v 1 : ℝ) : 𝕋)) (v 0) (v 2 : ℝ) rfl l

lemma bV_eq {v v' : V} (l : ℤ) (h0 : v' 0 = v 0 + l) (h1 : ((v' 1 : ℝ) : 𝕋) = (v 1 : ℝ))
    (h2 : ((v' 2 : ℝ) : 𝕋) = (v 2 : ℝ) + l • ((v 1 : ℝ) : 𝕋))
    (h3 : ((v' 3 : ℝ) : 𝕋) = (v 3 : ℝ)) : bV v' = bV v :=
  Prod.ext (pV_eq l h0 h1 h2) h3

lemma qV_eq {v v' : V} (l : ℤ) (h0 : v' 0 = v 0 + l) (h1 : ((v' 1 : ℝ) : 𝕋) = (v 1 : ℝ))
    (h2 : ((v' 2 : ℝ) : 𝕋) = (v 2 : ℝ) + l • ((v 1 : ℝ) : 𝕋))
    (h3 : ((v' 3 : ℝ) : 𝕋) = (v 3 : ℝ))
    (h4 : ((v' 4 : ℝ) : 𝕋) = (v 4 : ℝ) + l • ((v 3 : ℝ) : 𝕋)) : qV v' = qV v := by
  have hb := bV_eq l h0 h1 h2 h3
  show pt xB tB (bV v') (v' 0) (v' 4 : ℝ) = pt xB tB (bV v) (v 0) (v 4 : ℝ)
  rw [hb, h0, h4]
  exact pt_shift xB tB (bV v) (v 0) (v 4 : ℝ) rfl l

/-- deck transformations -/
def Gb (l m n o : ℤ) (a a' : V) : Prop :=
  a' 0 = a 0 + l ∧ a' 1 = a 1 + m ∧ a' 2 = a 2 + n + l * a 1 ∧ a' 3 = a 3 + o
def Ge (l m n o u : ℤ) (a a' : V) : Prop := Gb l m n o a a' ∧ a' 4 = a 4 + u + l * a 3

lemma affsum {n : ℕ} (p : Simplex n) (c : ℝ) : ∑ i, p.1 i * c = c := by
  rw [← Finset.sum_mul, p.2.2, one_mul]

lemma aff_G {n : ℕ} {l m k o : ℤ} {v v' : Fin (n+1) → V} (h : ∀ i, Gb l m k o (v i) (v' i))
    (p : Simplex n) : Gb l m k o (aff v p) (aff v' p) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [aff_apply]
  · simp only [(h _).1, mul_add, Finset.sum_add_distrib, affsum]
  · simp only [(h _).2.1, mul_add, Finset.sum_add_distrib, affsum]
  · simp only [(h _).2.2.1, mul_add, Finset.sum_add_distrib, affsum, Finset.mul_sum, mul_left_comm]
  · simp only [(h _).2.2.2, mul_add, Finset.sum_add_distrib, affsum]

lemma coe_lin (a b : ℝ) (n l : ℤ) : ((a + n + l * b : ℝ) : 𝕋) = (a : 𝕋) + l • (b : 𝕋) := by
  rw [AddCircle.coe_add, coe_add_int, ← zsmul_eq_mul, AddCircle.coe_zsmul]

lemma bV_inv {n : ℕ} {l m k o : ℤ} {v v' : Fin (n+1) → V} (h : ∀ i, Gb l m k o (v i) (v' i)) :
    bV.comp (aff v') = bV.comp (aff v) := by
  ext1 p
  obtain ⟨h0, h1, h2, h3⟩ := aff_G h p
  exact bV_eq l h0 (by rw [h1, coe_add_int]) (by rw [h2, coe_lin]) (by rw [h3, coe_add_int])

lemma qV_inv {n : ℕ} {l m k o u : ℤ} {v v' : Fin (n+1) → V}
    (h : ∀ i, Ge l m k o u (v i) (v' i)) : qV.comp (aff v') = qV.comp (aff v) := by
  ext1 p
  obtain ⟨h0, h1, h2, h3⟩ := aff_G (fun i => (h i).1) p
  have h4 : aff v' p 4 = aff v p 4 + u + l * aff v p 3 := by
    simp only [aff_apply]
    simp only [(h _).2, mul_add, Finset.sum_add_distrib, affsum, Finset.mul_sum, mul_left_comm]
  exact qV_eq l h0 (by rw [h1, coe_add_int]) (by rw [h2, coe_lin]) (by rw [h3, coe_add_int])
    (by rw [h4, coe_lin])

/-! ### Evaluation on affine simplices with integral vertices -/

abbrev VZ : Type := Fin 5 → ℤ
def ι (a : VZ) : V := fun i => (a i : ℝ)

def GeZ (l m k o u : ℤ) (a a' : VZ) : Prop :=
  a' 0 = a 0 + l ∧ a' 1 = a 1 + m ∧ a' 2 = a 2 + k + l * a 1 ∧ a' 3 = a 3 + o ∧
    a' 4 = a 4 + u + l * a 3

lemma GeZ.toGe {l m k o u : ℤ} {a a' : VZ} (h : GeZ l m k o u a a') : Ge l m k o u (ι a) (ι a') := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [ι]
  · rw [h0]; push_cast; ring
  · rw [h1]; push_cast; ring
  · rw [h2]; push_cast; ring
  · rw [h3]; push_cast; ring
  · rw [h4]; push_cast; ring

lemma kk_int (a b c : ℤ) : kk a b c = c := by simp [kk]

section coefficients
variable (R : Type) [CommRing R]

lemma cA_aff (a b : VZ) : cA R (bV.comp (aff ![ι a, ι b])) = (b 0 : R) - a 0 := by
  have := WI_eq (xB.comp (bV.comp (aff ![ι a, ι b]))) ((co 0).comp (aff ![ι a, ι b]))
    (fun _ => rfl)
  rw [cA, iA, this]
  simp only [ContinuousMap.comp_apply, aff_vx]
  show ((⌊((b 0 : ℤ) : ℝ)⌋ - ⌊((a 0 : ℤ) : ℝ)⌋ : ℤ) : R) = _
  simp

lemma cY_aff (a b : VZ) : cY R (bV.comp (aff ![ι a, ι b])) = (b 1 : R) - a 1 := by
  have := WI_eq (yB.comp (bV.comp (aff ![ι a, ι b]))) ((co 1).comp (aff ![ι a, ι b]))
    (fun _ => rfl)
  rw [cY, iY, this]
  simp only [ContinuousMap.comp_apply, aff_vx]
  show ((⌊((b 1 : ℤ) : ℝ)⌋ - ⌊((a 1 : ℤ) : ℝ)⌋ : ℤ) : R) = _
  simp

lemma aa_aff (a b : VZ) :
    aa R (qV.comp (aff ![ι a, ι b])) = (b 4 : R) - a 4 - a 0 * (b 3 - a 3) := by
  have := ZI_eq xB tB (qV.comp (aff ![ι a, ι b])) ((co 0).comp (aff ![ι a, ι b]))
    ((co 3).comp (aff ![ι a, ι b])) ((co 4).comp (aff ![ι a, ι b]))
    (fun t => ⟨rfl, rfl, (zt_mkT xB tB bV (co 0) (fun _ => rfl) (cc 4) (aff _ t)).symm⟩)
  rw [aa, this]
  simp only [ContinuousMap.comp_apply, aff_vx]
  show ((kk ((b 0 : ℤ) : ℝ) ((b 3 : ℤ) : ℝ) ((b 4 : ℤ) : ℝ)
    - kk ((a 0 : ℤ) : ℝ) ((a 3 : ℤ) : ℝ) ((a 4 : ℤ) : ℝ)
    - ⌊((a 0 : ℤ) : ℝ)⌋ * (⌊((b 3 : ℤ) : ℝ)⌋ - ⌊((a 3 : ℤ) : ℝ)⌋) : ℤ) : R) = _
  rw [kk_int, kk_int]
  simp

variable {R}

/-- values of a cochain on affine simplices -/
def ev (w : Cochain R EE 2) (a b c : VZ) : R := w (qV.comp (aff ![ι a, ι b, ι c]))

omit [CommRing R] in
lemma ev_inv (w : Cochain R EE 2) (l m k o u : ℤ) {a b c a' b' c' : VZ} (h1 : GeZ l m k o u a a')
    (h2 : GeZ l m k o u b b') (h3 : GeZ l m k o u c c') : ev w a' b' c' = ev w a b c := by
  unfold ev
  rw [qV_inv (l := l) (m := m) (k := k) (o := o) (u := u) (v := ![ι a, ι b, ι c])
    (v' := ![ι a', ι b', ι c'])
    (by intro i; fin_cases i <;> first | exact h1.toGe | exact h2.toGe | exact h3.toGe)]

lemma ev_d (w om : Cochain R EE 2) (hw : cup (p := 1) (q := 2) (pull piE (cY R)) om = d 2 w)
    (a b c e : VZ) :
    ((b 1 : R) - a 1) * ev om b c e = ev w b c e - ev w a c e + ev w a b e - ev w a b c := by
  have h := congrFun hw (qV.comp (aff ![ι a, ι b, ι c, ι e]))
  rw [d2_apply, cup12] at h
  simp only [ContinuousMap.comp_assoc, aff_vmap] at h
  have h1 : pull piE (cY R) (qV.comp (aff ![ι a, ι b])) = (b 1 : R) - a 1 := cY_aff R a b
  have f1 : ![ι a, ι b, ι c, ι e] ∘ ![0, 1] = ![ι a, ι b] := by
    funext i; fin_cases i <;> rfl
  have f2 : ![ι a, ι b, ι c, ι e] ∘ ![1, 2, 3] = ![ι b, ι c, ι e] := by
    funext i; fin_cases i <;> rfl
  have f3 : ![ι a, ι b, ι c, ι e] ∘ ![0, 2, 3] = ![ι a, ι c, ι e] := by
    funext i; fin_cases i <;> rfl
  have f4 : ![ι a, ι b, ι c, ι e] ∘ ![0, 1, 3] = ![ι a, ι b, ι e] := by
    funext i; fin_cases i <;> rfl
  have f5 : ![ι a, ι b, ι c, ι e] ∘ ![0, 1, 2] = ![ι a, ι b, ι c] := by
    funext i; fin_cases i <;> rfl
  rw [f1, f2, f3, f4, f5, h1] at h
  exact h

def B0 : VZ := ![0,0,0,0,0]
def Bp : VZ := ![1,0,0,0,0]
def Br (c : ℤ) : VZ := ![0,0,1,0,c]
def Bpr (c : ℤ) : VZ := ![1,0,1,0,c]
def Bb (c : ℤ) : VZ := ![1,0,2,0,2*c]
def T0 (c : ℤ) : VZ := ![0,1,0,c,0]
def Tp (c : ℤ) : VZ := ![1,1,1,c,c]
def Tr (c : ℤ) : VZ := ![0,1,1,c,c]
def Tpr (c : ℤ) : VZ := ![1,1,2,c,2*c]

lemma GeZ_mk {l m k o u : ℤ} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℤ} (h0 : b0 = a0 + l)
    (h1 : b1 = a1 + m) (h2 : b2 = a2 + k + l * a1) (h3 : b3 = a3 + o)
    (h4 : b4 = a4 + u + l * a3) :
    GeZ l m k o u ![a0,a1,a2,a3,a4] ![b0,b1,b2,b3,b4] := ⟨h0, h1, h2, h3, h4⟩

lemma torus (c : ℤ) (w om : Cochain R EE 2)
    (hw : cup (p := 1) (q := 2) (pull piE (cY R)) om = d 2 w) :
    ev om (T0 c) (Tp c) (Tpr c) = ev om (T0 c) (Tr c) (Tpr c) := by
  have E1 := ev_d w om hw B0 (T0 c) (Tp c) (Tpr c)
  have E2 := ev_d w om hw B0 Bp (Tp c) (Tpr c)
  have E3 := ev_d w om hw B0 Bp (Bpr c) (Tpr c)
  have F1 := ev_d w om hw B0 (T0 c) (Tr c) (Tpr c)
  have F2 := ev_d w om hw B0 (Br c) (Tr c) (Tpr c)
  have F3 := ev_d w om hw B0 (Br c) (Bpr c) (Tpr c)
  have T := ev_d w om hw B0 (Br c) (Bpr c) (Bb c)
  have y1 : ((T0 c 1 : ℤ) : R) - (B0 1 : ℤ) = 1 := by simp [T0, B0]
  have y2 : ((Bp 1 : ℤ) : R) - (B0 1 : ℤ) = 0 := by simp [Bp, B0]
  have y3 : ((Br c 1 : ℤ) : R) - (B0 1 : ℤ) = 0 := by simp [Br, B0]
  rw [y1] at E1 F1
  rw [y2] at E2 E3
  rw [y3] at F2 F3 T
  have p1 : GeZ 1 0 0 0 0 B0 Bp := by apply GeZ_mk <;> ring
  have p2 : GeZ 1 0 0 0 0 (T0 c) (Tp c) := by apply GeZ_mk <;> ring
  have p3 : GeZ 1 0 0 0 0 (Tr c) (Tpr c) := by apply GeZ_mk <;> ring
  have p4 : GeZ 1 0 0 0 0 (Br c) (Bpr c) := by apply GeZ_mk <;> ring
  have r1 : GeZ 0 0 1 0 c B0 (Br c) := by apply GeZ_mk <;> ring
  have r2 : GeZ 0 0 1 0 c Bp (Bpr c) := by apply GeZ_mk <;> ring
  have r3 : GeZ 0 0 1 0 c (T0 c) (Tr c) := by apply GeZ_mk <;> ring
  have r4 : GeZ 0 0 1 0 c (Tp c) (Tpr c) := by apply GeZ_mk <;> ring
  have r5 : GeZ 0 0 1 0 c (Bpr c) (Bb c) := by apply GeZ_mk <;> ring
  have s1 : GeZ 0 1 0 c 0 B0 (T0 c) := by apply GeZ_mk <;> ring
  have s2 : GeZ 0 1 0 c 0 (Bpr c) (Tp c) := by apply GeZ_mk <;> ring
  have s3 : GeZ 0 1 0 c 0 (Br c) (Tr c) := by apply GeZ_mk <;> ring
  have s4 : GeZ 0 1 0 c 0 (Bb c) (Tpr c) := by apply GeZ_mk <;> ring
  have I1 := ev_inv w _ _ _ _ _ p1 p2 p3
  have I2 := ev_inv w _ _ _ _ _ p1 p4 p3
  have I3 := ev_inv w _ _ _ _ _ r1 r3 r4
  have I4 := ev_inv w _ _ _ _ _ r1 r2 r4
  have I5 := ev_inv w _ _ _ _ _ r1 r2 r5
  have I6 := ev_inv w _ _ _ _ _ s1 s2 s4
  have I7 := ev_inv w _ _ _ _ _ s1 s3 s4
  linear_combination E1 - F1 - E2 + F2 + E3 - F3 + T - I1 + I2 + I3 - I4 + I5 + I6 - I7

/-- `y ∪ (x ∪ a + π^* η)` is never a coboundary. -/
lemma no_lift [Nontrivial R] (η : Cochain R BB 2) (w : Cochain R EE 2)
    (hw : cup (p := 1) (q := 2) (pull piE (cY R))
      (cup (p := 1) (q := 1) (pull piE (cA R)) (aa R) + pull piE η) = d 2 w) : False := by
  have h1 := torus 1 w _ hw
  have h0 := torus 0 w _ hw
  have key : ∀ a b c : VZ,
      ev (cup (p := 1) (q := 1) (pull piE (cA R)) (aa R) + pull piE η) a b c =
      ((b 0 : R) - a 0) * ((c 4 : R) - b 4 - b 0 * (c 3 - b 3)) +
        η (bV.comp (aff ![ι a, ι b, ι c])) := by
    intro a b c
    have h2 : ev (cup (p := 1) (q := 1) (pull piE (cA R)) (aa R) + pull piE η) a b c =
      cup (p := 1) (q := 1) (pull piE (cA R)) (aa R) (qV.comp (aff ![ι a, ι b, ι c])) +
        η (bV.comp (aff ![ι a, ι b, ι c])) := rfl
    have f1 : ![ι a, ι b, ι c] ∘ ![0, 1] = ![ι a, ι b] := by
      funext i; fin_cases i <;> rfl
    have f2 : ![ι a, ι b, ι c] ∘ ![1, 2] = ![ι b, ι c] := by
      funext i; fin_cases i <;> rfl
    have h3 : pull piE (cA R) (qV.comp (aff ![ι a, ι b])) = (b 0 : R) - a 0 := cA_aff R a b
    rw [h2, cup11]
    simp only [ContinuousMap.comp_assoc, aff_vmap]
    rw [f1, f2, h3, aa_aff]
  rw [key, key] at h1 h0
  have e1 : bV.comp (aff ![ι (T0 1), ι (Tp 1), ι (Tpr 1)]) =
      bV.comp (aff ![ι (T0 0), ι (Tp 0), ι (Tpr 0)]) :=
    bV_inv (l := 0) (m := 0) (k := 0) (o := 1) (by
      have g : ∀ a : ℤ → VZ, GeZ 0 0 0 1 (a 1 4 - a 0 4) (a 0) (a 1) →
        Gb 0 0 0 1 (ι (a 0)) (ι (a 1)) := fun a h => h.toGe.1
      intro i; fin_cases i
      · exact g T0 (by apply GeZ_mk <;> simp [T0])
      · exact g Tp (by apply GeZ_mk <;> simp [Tp])
      · exact g Tpr (by apply GeZ_mk <;> simp [Tpr]))
  have e2 : bV.comp (aff ![ι (T0 1), ι (Tr 1), ι (Tpr 1)]) =
      bV.comp (aff ![ι (T0 0), ι (Tr 0), ι (Tpr 0)]) :=
    bV_inv (l := 0) (m := 0) (k := 0) (o := 1) (by
      have g : ∀ a : ℤ → VZ, GeZ 0 0 0 1 (a 1 4 - a 0 4) (a 0) (a 1) →
        Gb 0 0 0 1 (ι (a 0)) (ι (a 1)) := fun a h => h.toGe.1
      intro i; fin_cases i
      · exact g T0 (by apply GeZ_mk <;> simp [T0])
      · exact g Tr (by apply GeZ_mk <;> simp [Tr])
      · exact g Tpr (by apply GeZ_mk <;> simp [Tpr]))
  rw [e1, e2] at h1
  have v1 : ∀ c : ℤ, T0 c 0 = 0 := fun _ => rfl
  have v2 : ∀ c : ℤ, Tp c 0 = 1 := fun _ => rfl
  have v3 : ∀ c : ℤ, Tp c 3 = c := fun _ => rfl
  have v4 : ∀ c : ℤ, Tp c 4 = c := fun _ => rfl
  have v5 : ∀ c : ℤ, Tr c 0 = 0 := fun _ => rfl
  have v6 : ∀ c : ℤ, Tr c 3 = c := fun _ => rfl
  have v7 : ∀ c : ℤ, Tr c 4 = c := fun _ => rfl
  have v8 : ∀ c : ℤ, Tpr c 3 = c := fun _ => rfl
  have v9 : ∀ c : ℤ, Tpr c 4 = 2 * c := fun _ => rfl
  simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9] at h1 h0
  push_cast at h1 h0
  have h10 : (1 : R) = 0 := by linear_combination h1 - h0
  exact one_ne_zero h10

end coefficients

lemma qV_surj (e : EE) : ∃ v, qV v = e := by
  obtain ⟨⟨⟨⟨x, y⟩, z⟩, t⟩, s⟩ := e
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hz : ∃ z' : ℝ, pt fstT sndT ((x : 𝕋), (y : 𝕋)) x (z' : 𝕋) = ⟨((x : 𝕋), (y : 𝕋)), z⟩ := by
    obtain ⟨z', hz'⟩ := QuotientAddGroup.mk_surjective
      ((show 𝕋 from z) - act (cr fstT sndT ((x : 𝕋), (y : 𝕋))) x (y : 𝕋))
    refine ⟨z', ?_⟩
    have : (z' : 𝕋) + act (cr fstT sndT ((x : 𝕋), (y : 𝕋))) x (y : 𝕋) = z := by
      rw [show (z' : 𝕋) = _ from hz']; exact sub_add_cancel _ _
    exact congrArg (fun q : 𝕋 => (⟨((x : 𝕋), (y : 𝕋)), q⟩ : Tot fstT sndT)) this
  obtain ⟨z', hz'⟩ := hz
  have hb : bV ![x, y, z', t, 0] = (⟨((x : 𝕋), (y : 𝕋)), z⟩, (t : 𝕋)) := Prod.ext hz' rfl
  obtain ⟨s', hs'⟩ := QuotientAddGroup.mk_surjective
    ((show 𝕋 from s) - act (cr xB tB (bV ![x, y, z', t, 0])) x (t : 𝕋))
  refine ⟨![x, y, z', t, s'], ?_⟩
  have hb2 : bV ![x, y, z', t, s'] = bV ![x, y, z', t, 0] := rfl
  have : (s' : 𝕋) + act (cr xB tB (bV ![x, y, z', t, 0])) x (t : 𝕋) = s := by
    rw [show (s' : 𝕋) = _ from hs']; exact sub_add_cancel _ _
  have h2 : qV ![x, y, z', t, s'] = (⟨bV ![x, y, z', t, 0], s⟩ : Tot xB tB) :=
    congrArg (fun q : 𝕋 => (⟨bV ![x, y, z', t, 0], q⟩ : Tot xB tB)) this
  rw [h2]
  exact congrArg (fun q : BB => (⟨q, s⟩ : Tot xB tB)) hb

/-- winding number of a path -/
def W (σ : C(Simplex 1, 𝕋)) : ℝ := (liftAC σ).choose (vx 1 1) - (liftAC σ).choose (vx 1 0)

lemma W_eq (σ : C(Simplex 1, 𝕋)) (F : C(Simplex 1, ℝ)) (h : ∀ x, ((F x : ℝ) : 𝕋) = σ x) :
    W σ = F (vx 1 1) - F (vx 1 0) := by
  obtain ⟨n, hn⟩ := lift_uniq (liftAC σ).choose F
    (fun x => ((liftAC σ).choose_spec x).trans (h x).symm)
  rw [W, hn, hn]; ring

lemma W_face {n : ℕ} (σ : C(Simplex n, 𝕋)) (F : C(Simplex n, ℝ)) (h : ∀ x, ((F x : ℝ) : 𝕋) = σ x)
    (f : Fin 2 → Fin (n+1)) :
    W (σ.comp (vmap f)) = F (vx n (f 1)) - F (vx n (f 0)) := by
  rw [W_eq _ (F.comp (vmap f)) (fun x => h _)]
  simp only [ContinuousMap.comp_apply]
  rw [vmap_vx, vmap_vx]

/-! ### Every principal circle bundle has an Euler class

This part is independent of the counterexample. It shows that the hypothesis `IsEulerClass` of the
statement is satisfied for some class, for every principal circle bundle over every space and for
every coefficient ring. -/

/-- A principal circle bundle: a continuous action of the circle on `E`, and local trivializations
which are equivariant. This is the usual form of an oriented circle bundle. -/
structure IsPrincipal {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [AddAction 𝕋 E]
    (π : C(E, B)) : Prop where
  cont : Continuous fun p : 𝕋 × E => p.1 +ᵥ p.2
  triv : ∀ b, ∃ t : Bundle.Trivialization 𝕋 π, b ∈ t.baseSet ∧
    ∀ (z : 𝕋) (u : E), π u ∈ t.baseSet → π (z +ᵥ u) = π u ∧ (t (z +ᵥ u)).2 = z + (t u).2

section principal
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [AddAction 𝕋 E] {π : C(E, B)}

lemma IsPrincipal.isCircleBundle (hπ : IsPrincipal π) : IsCircleBundle π := fun b =>
  let ⟨t, ht, _⟩ := hπ.triv b
  ⟨t, ht⟩

lemma IsPrincipal.proj (hπ : IsPrincipal π) (z : 𝕋) (u : E) : π (z +ᵥ u) = π u := by
  obtain ⟨t, hb, ht⟩ := hπ.triv (π u)
  exact (ht z u hb).1

lemma triv_ext (t : Bundle.Trivialization 𝕋 π) {u v : E} (hu : π u ∈ t.baseSet) (h : π v = π u)
    (h2 : (t v).2 = (t u).2) : v = u := by
  refine t.injOn (t.mem_source.2 (h ▸ hu)) (t.mem_source.2 hu) (Prod.ext ?_ h2)
  show (t v).1 = (t u).1
  rw [t.coe_fst' hu, t.coe_fst' (h ▸ hu), h]

/-- the difference of two points in the same fibre -/
def dl (u v : E) : 𝕋 := Classical.epsilon fun z : 𝕋 => v = z +ᵥ u

lemma IsPrincipal.dl_spec (hπ : IsPrincipal π) {u v : E} (h : π v = π u) : v = dl u v +ᵥ u := by
  refine Classical.epsilon_spec (p := fun z : 𝕋 => v = z +ᵥ u) ?_
  obtain ⟨t, hb, ht⟩ := hπ.triv (π u)
  refine ⟨(t v).2 - (t u).2, ?_⟩
  have h1 := ht ((t v).2 - (t u).2) u hb
  refine triv_ext t (h1.1.symm ▸ hb) (h.trans h1.1.symm) ?_
  rw [h1.2, sub_add_cancel]

lemma IsPrincipal.dl_vadd (hπ : IsPrincipal π) (z : 𝕋) (u : E) : dl u (z +ᵥ u) = z := by
  obtain ⟨t, hb, ht⟩ := hπ.triv (π u)
  have h := hπ.dl_spec (hπ.proj z u)
  have h2 := congrArg (fun w => (t w).2) h
  simp only [(ht _ u hb).2] at h2
  exact (add_right_cancel h2).symm

lemma IsPrincipal.dl_triv (hπ : IsPrincipal π) {u v : E} (h : π v = π u)
    (t : Bundle.Trivialization 𝕋 π) (hb : π u ∈ t.baseSet)
    (ht : ∀ (z : 𝕋) (u : E), π u ∈ t.baseSet → π (z +ᵥ u) = π u ∧ (t (z +ᵥ u)).2 = z + (t u).2) :
    dl u v = (t v).2 - (t u).2 := by
  have h2 := congrArg (fun w => (t w).2) (hπ.dl_spec h)
  simp only [(ht _ u hb).2] at h2
  exact eq_sub_of_add_eq h2.symm

lemma IsPrincipal.dl_cont (hπ : IsPrincipal π) {T : Type} [TopologicalSpace T] (s s' : C(T, E))
    (h : ∀ x, π (s' x) = π (s x)) : Continuous fun x => dl (s x) (s' x) := by
  rw [continuous_iff_continuousAt]
  intro x0
  obtain ⟨t, hb, ht⟩ := hπ.triv (π (s x0))
  have c1 : ContinuousAt (fun x => (t (s x)).2) x0 :=
    continuousAt_snd.comp ((t.continuousAt (t.mem_source.2 hb)).comp s.continuous.continuousAt)
  have c2 : ContinuousAt (fun x => (t (s' x)).2) x0 :=
    continuousAt_snd.comp ((t.continuousAt (t.mem_source.2 ((h x0).symm ▸ hb))).comp
      s'.continuous.continuousAt)
  refine (c2.sub c1).congr ?_
  have hn : ∀ᶠ x in nhds x0, π (s x) ∈ t.baseSet :=
    (t.open_baseSet.preimage (π.continuous.comp s.continuous)).mem_nhds hb
  filter_upwards [hn] with x hx
  exact (hπ.dl_triv (h x) t hx ht).symm

/-! #### Sections over simplices -/

/-- there is a section over `C ⊆ ℝ^m` of the pullback along `f` -/
def PP {m : ℕ} (π : C(E, B)) (f : (Fin m → ℝ) → B) (C : Set (Fin m → ℝ)) : Prop :=
  ∃ s : (Fin m → ℝ) → E, ContinuousOn s C ∧ ∀ p ∈ C, π (s p) = f p

omit [AddAction 𝕋 E] in
lemma PP.mono {m : ℕ} {f : (Fin m → ℝ) → B} {C C' : Set (Fin m → ℝ)} (h : PP π f C')
    (hC : C ⊆ C') : PP π f C :=
  let ⟨s, h1, h2⟩ := h
  ⟨s, h1.mono hC, fun p hp => h2 p (hC hp)⟩

lemma PP.glue (hπ : IsPrincipal π) {m : ℕ} {f : (Fin m → ℝ) → B} {C₁ C₂ : Set (Fin m → ℝ)}
    (h₁ : IsClosed C₁) (h₂ : IsClosed C₂) (hc : Convex ℝ (C₁ ∩ C₂)) (p₁ : PP π f C₁)
    (p₂ : PP π f C₂) : PP π f (C₁ ∪ C₂) := by
  classical
  obtain ⟨s₁, c₁, e₁⟩ := p₁
  obtain ⟨s₂, c₂, e₂⟩ := p₂
  obtain ⟨G, hG⟩ : ∃ G : C(Fin m → ℝ, ℝ), ∀ p ∈ C₁ ∩ C₂, s₁ p = ((G p : ℝ) : 𝕋) +ᵥ s₂ p := by
    rcases (C₁ ∩ C₂).eq_empty_or_nonempty with he | hne
    · exact ⟨0, fun p hp => by rw [he] at hp; exact hp.elim⟩
    · have : ContractibleSpace ↥(C₁ ∩ C₂) := hc.contractibleSpace hne
      have : LocallyPathConnectedSpace ↥(C₁ ∩ C₂) := hc.locallyPathConnectedSpace
      let t₁ : C(↥(C₁ ∩ C₂), E) := ⟨_, (c₁.mono Set.inter_subset_left).domRestrict⟩
      let t₂ : C(↥(C₁ ∩ C₂), E) := ⟨_, (c₂.mono Set.inter_subset_right).domRestrict⟩
      have ht : ∀ x, π (t₁ x) = π (t₂ x) := fun x =>
        (e₁ x.1 x.2.1).trans (e₂ x.1 x.2.2).symm
      obtain ⟨F, hF⟩ := liftAC ⟨_, hπ.dl_cont t₂ t₁ ht⟩
      obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (h₁.inter h₂) F
      refine ⟨G, fun p hp => ?_⟩
      have h3 : G p = F ⟨p, hp⟩ := congrArg (fun g : C(↥(C₁ ∩ C₂), ℝ) => g ⟨p, hp⟩) hG
      rw [h3, hF]
      exact hπ.dl_spec (ht ⟨p, hp⟩)
  have c₂' : ContinuousOn (fun p => ((G p : ℝ) : 𝕋) +ᵥ s₂ p) C₂ :=
    hπ.cont.comp_continuousOn (ContinuousOn.prodMk
      ((AddCircle.continuous_mk' 1).comp G.continuous).continuousOn c₂)
  refine ⟨fun p => if p ∈ C₁ then s₁ p else ((G p : ℝ) : 𝕋) +ᵥ s₂ p, ?_, ?_⟩
  · refine ContinuousOn.union_of_isClosed (c₁.congr fun p hp => if_pos hp)
      (c₂'.congr fun p hp => ?_) h₁ h₂
    by_cases h : p ∈ C₁
    · simp only [if_pos h]; exact hG p ⟨h, hp⟩
    · simp only [if_neg h]
  · intro p hp
    by_cases h : p ∈ C₁
    · simp only [if_pos h]; exact e₁ p h
    · simp only [if_neg h]
      rw [hπ.proj]
      exact e₂ p (hp.resolve_left h)

lemma cl_le {m : ℕ} (j : Fin m) (a : ℝ) :
    IsClosed {p : Fin m → ℝ | p j ≤ a} ∧ Convex ℝ {p : Fin m → ℝ | p j ≤ a} :=
  ⟨isClosed_le (continuous_apply j) continuous_const,
    (convex_Iic a).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j)⟩

lemma cl_ge {m : ℕ} (j : Fin m) (a : ℝ) :
    IsClosed {p : Fin m → ℝ | a ≤ p j} ∧ Convex ℝ {p : Fin m → ℝ | a ≤ p j} :=
  ⟨isClosed_le continuous_const (continuous_apply j),
    (convex_Ici a).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j)⟩

lemma PP.slab (hπ : IsPrincipal π) {m : ℕ} {f : (Fin m → ℝ) → B} {C : Set (Fin m → ℝ)}
    (h₁ : IsClosed C) (hc : Convex ℝ C) (j : Fin m) (hj : ∀ p ∈ C, 0 ≤ p j ∧ p j ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) (H : ∀ r, PP π f (C ∩ ({p | r ≤ p j} ∩ {p | p j ≤ r + δ}))) : PP π f C := by
  have claim : ∀ k : ℕ, PP π f (C ∩ {p | p j ≤ k * δ}) := by
    intro k
    induction k with
    | zero =>
      refine (H (-δ)).mono fun p hp => ⟨hp.1, ?_, ?_⟩
      · have := (hj p hp.1).1
        show -δ ≤ p j
        linarith
      · have h2 : p j ≤ ((0 : ℕ) : ℝ) * δ := hp.2
        show p j ≤ -δ + δ
        simpa using h2
    | succ k ih =>
      refine (PP.glue hπ (h₁.inter (cl_le j _).1)
        (h₁.inter ((cl_ge j _).1.inter (cl_le j _).1)) ?_ ih (H (k * δ))).mono ?_
      · exact (hc.inter (cl_le j _).2).inter (hc.inter ((cl_ge j _).2.inter (cl_le j _).2))
      · intro p hp
        have h2 : p j ≤ ((k + 1 : ℕ) : ℝ) * δ := hp.2
        by_cases h : p j ≤ k * δ
        · exact Or.inl ⟨hp.1, h⟩
        · refine Or.inr ⟨hp.1, (not_le.1 h).le, ?_⟩
          show p j ≤ k * δ + δ
          push_cast at h2
          linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / δ)
  refine (claim k).mono fun p hp => ⟨hp, ?_⟩
  have h3 : 1 ≤ k * δ := (div_le_iff₀ hδ).1 hk
  exact (hj p hp).2.trans h3

lemma PP.all (hπ : IsPrincipal π) {m : ℕ} {f : (Fin m → ℝ) → B} {D : Set (Fin m → ℝ)}
    (hD : ∀ p ∈ D, ∀ j, 0 ≤ p j ∧ p j ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (small : ∀ C ⊆ D, (∀ i, ∀ p ∈ C, ∀ q ∈ C, |p i - q i| ≤ δ) → PP π f C) (S : Finset (Fin m)) :
    ∀ C ⊆ D, IsClosed C → Convex ℝ C → (∀ i ∉ S, ∀ p ∈ C, ∀ q ∈ C, |p i - q i| ≤ δ) →
      PP π f C := by
  induction S using Finset.induction_on with
  | empty => exact fun C hC _ _ h => small C hC fun i => h i (Finset.notMem_empty i)
  | insert j S _ ih =>
    intro C hC h₁ hc h
    refine PP.slab hπ h₁ hc j (fun p hp => hD p (hC hp) j) hδ fun r => ?_
    refine ih _ (Set.inter_subset_left.trans hC) (h₁.inter ((cl_ge j _).1.inter (cl_le j _).1))
      (hc.inter ((cl_ge j _).2.inter (cl_le j _).2)) fun i hi p hp q hq => ?_
    by_cases hij : i = j
    · subst hij
      have a1 : r ≤ p i := hp.2.1
      have a2 : p i ≤ r + δ := hp.2.2
      have a3 : r ≤ q i := hq.2.1
      have a4 : q i ≤ r + δ := hq.2.2
      rw [abs_le]; constructor <;> linarith
    · exact h i (by simp [hij, hi]) p hp.1 q hq.1

/-- singular simplices of the base lift to the total space -/
lemma IsPrincipal.section (hπ : IsPrincipal π) {n : ℕ} (σ : C(Simplex n, B)) :
    ∃ s : C(Simplex n, E), ∀ p, π (s p) = σ p := by
  classical
  let D : Set (Fin (n+1) → ℝ) := stdSimplex ℝ (Fin (n+1))
  let b0 : B := σ (vx n 0)
  let f : (Fin (n+1) → ℝ) → B := fun p => if h : p ∈ D then σ ⟨p, h⟩ else b0
  have hf : ∀ p (h : p ∈ D), f p = σ ⟨p, h⟩ := fun p h => dif_pos h
  choose t ht1 _ using hπ.triv
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set (Simplex n)))
    (c := fun b : B => σ ⁻¹' (t b).baseSet) isCompact_univ
    (fun b => (t b).open_baseSet.preimage σ.continuous)
    (fun p _ => Set.mem_iUnion.2 ⟨σ p, ht1 (σ p)⟩)
  have hD : ∀ p ∈ D, ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun p hp j =>
    ⟨hp.1 j, hp.2 ▸ Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ j)⟩
  have small : ∀ C ⊆ D, (∀ i, ∀ p ∈ C, ∀ q ∈ C, |p i - q i| ≤ δ/2) → PP π f C := by
    intro C hC h
    rcases C.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
    · obtain ⟨e0, _⟩ : ∃ e0 : E, True :=
        ⟨(t b0).toOpenPartialHomeomorph.symm (b0, 0), trivial⟩
      exact ⟨fun _ => e0, continuousOn_empty _, fun p hp => hp.elim⟩
    · obtain ⟨b, hb⟩ := hL ⟨p0, hC hp0⟩ (Set.mem_univ _)
      have hb2 : ∀ p (hp : p ∈ C), f p ∈ (t b).baseSet := by
        intro p hp
        rw [hf p (hC hp)]
        refine hb (?_ : dist _ _ < δ)
        refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun i => ?_) (half_lt_self hδ)
        exact h i p hp p0 hp0
      refine ⟨fun p => (t b).toOpenPartialHomeomorph.symm (f p, 0), ?_, fun p hp =>
        (t b).proj_symm_apply' (hb2 p hp)⟩
      refine (t b).toOpenPartialHomeomorph.continuousOn_symm.comp ?_ fun p hp =>
        (t b).mem_target.2 (hb2 p hp)
      refine ContinuousOn.prodMk ?_ continuousOn_const
      have hfD : ContinuousOn f D := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : D.domRestrict f = σ := by funext p; exact hf p.1 p.2
        rw [this]; exact σ.continuous
      exact hfD.mono hC
  obtain ⟨s, hs1, hs2⟩ := PP.all hπ hD (half_pos hδ) small Finset.univ D subset_rfl
    (isClosed_stdSimplex ℝ (Fin (n+1))) (convex_stdSimplex ℝ _)
    (fun i hi => (hi (Finset.mem_univ i)).elim)
  exact ⟨⟨_, hs1.domRestrict⟩, fun p => (hs2 p.1 p.2).trans (hf p.1 p.2)⟩

/-- lifts of simplices; constant simplices have constant lifts -/
lemma IsPrincipal.lift (hπ : IsPrincipal π) {n : ℕ} (σ : C(Simplex n, B)) :
    ∃ s : C(Simplex n, E), (∀ p, π (s p) = σ p) ∧
      ((∀ p q, σ p = σ q) → ∀ p q, s p = s q) := by
  obtain ⟨s, hs⟩ := hπ.section σ
  by_cases h : ∀ p q, σ p = σ q
  · exact ⟨ContinuousMap.const _ (s (vx n 0)), fun p => (hs _).trans (h _ _), fun _ _ _ => rfl⟩
  · exact ⟨s, hs, fun h' => (h h').elim⟩

/-! #### The integral angular cochain -/

/-- chosen lifts of paths -/
def Lf (hπ : IsPrincipal π) (σ : C(Simplex 1, B)) : C(Simplex 1, E) := (hπ.lift σ).choose

lemma Lf_proj (hπ : IsPrincipal π) (σ : C(Simplex 1, B)) (p) : π (Lf hπ σ p) = σ p :=
  (hπ.lift σ).choose_spec.1 p

lemma Lf_const (hπ : IsPrincipal π) (σ : C(Simplex 1, B)) (h : ∀ p q, σ p = σ q) (p q) :
    Lf hπ σ p = Lf hπ σ q := (hπ.lift σ).choose_spec.2 h p q

/-- a chosen point in every fibre that is not empty -/
def pt0 (π : C(E, B)) (u : E) : E := (⟨u, rfl⟩ : ∃ v, π v = π u).choose

omit [AddAction 𝕋 E] in
lemma pt0_proj (u : E) : π (pt0 π u) = π u := (⟨u, rfl⟩ : ∃ v, π v = π u).choose_spec

omit [AddAction 𝕋 E] in
lemma pt0_eq {u v : E} (h : π u = π v) : pt0 π u = pt0 π v := by
  unfold pt0
  congr 1
  funext w
  rw [h]

/-- real angle of a point with respect to the chosen point of the fibre -/
def rho (π : C(E, B)) (u : E) : ℝ := lif 0 (dl (pt0 π u) u)

/-- the angle of `τ` against the chosen lift of its projection -/
def angle (hπ : IsPrincipal π) (τ : C(Simplex 1, E)) : C(Simplex 1, 𝕋) :=
  ⟨_, hπ.dl_cont (Lf hπ (π.comp τ)) τ (fun p => (Lf_proj hπ (π.comp τ) p).symm)⟩

lemma angle_spec (hπ : IsPrincipal π) (τ : C(Simplex 1, E)) (p) :
    τ p = angle hπ τ p +ᵥ Lf hπ (π.comp τ) p :=
  hπ.dl_spec (Lf_proj hπ (π.comp τ) p).symm

lemma rho_spec (hπ : IsPrincipal π) (u : E) : u = ((rho π u : ℝ) : 𝕋) +ᵥ pt0 π u := by
  rw [rho, coe_lif]
  exact hπ.dl_spec (pt0_proj u).symm

lemma rho_diff (hπ : IsPrincipal π) {u v : E} {z : 𝕋} (h : v = z +ᵥ u) :
    ((rho π v : ℝ) : 𝕋) = z + (rho π u : ℝ) := by
  have hp : π v = π u := by rw [h, hπ.proj]
  have h1 := rho_spec hπ v
  have h2 : v = (z + ((rho π u : ℝ) : 𝕋)) +ᵥ pt0 π u := by
    rw [add_vadd, ← rho_spec hπ u]; exact h
  rw [pt0_eq hp] at h1
  have h3 := hπ.dl_vadd ((rho π v : ℝ) : 𝕋) (pt0 π u)
  have h4 := hπ.dl_vadd (z + ((rho π u : ℝ) : 𝕋)) (pt0 π u)
  rw [← h1] at h3
  rw [← h2] at h4
  exact h3.symm.trans h4

/-- real valued version of the angular cochain -/
def ar (hπ : IsPrincipal π) (τ : C(Simplex 1, E)) : ℝ :=
  W (angle hπ τ) - (rho π (τ (vx 1 1)) - rho π (τ (vx 1 0)))
    + (rho π (Lf hπ (π.comp τ) (vx 1 1)) - rho π (Lf hπ (π.comp τ) (vx 1 0)))

lemma ar_int (hπ : IsPrincipal π) (τ : C(Simplex 1, E)) : ∃ n : ℤ, ar hπ τ = n := by
  obtain ⟨F, hF⟩ := liftAC (angle hπ τ)
  have h := fun p => rho_diff hπ (angle_spec hπ τ p)
  have key : ∀ p, ∃ n : ℤ, F p + rho π (Lf hπ (π.comp τ) p) = rho π (τ p) + n := fun p =>
    int_diff (by rw [AddCircle.coe_add, hF, h p])
  obtain ⟨n1, h1⟩ := key (vx 1 1)
  obtain ⟨n0, h0⟩ := key (vx 1 0)
  refine ⟨n1 - n0, ?_⟩
  rw [ar, W_eq _ F hF]
  push_cast
  linarith

/-- the integral angular cochain -/
def ai (hπ : IsPrincipal π) (τ : C(Simplex 1, E)) : ℤ := (ar_int hπ τ).choose

lemma ai_spec (hπ : IsPrincipal π) (τ : C(Simplex 1, E)) : (ai hπ τ : ℝ) = ar hπ τ :=
  (ar_int hπ τ).choose_spec.symm

/-- Two simplices with the same projection: the angular cochains differ by a coboundary. -/
lemma ai_compare (hπ : IsPrincipal π) {n : ℕ} (τ τ' : C(Simplex n, E))
    (h : ∀ p, π (τ p) = π (τ' p)) : ∃ g : Fin (n+1) → ℤ, ∀ f : Fin 2 → Fin (n+1),
      ai hπ (τ.comp (vmap f)) = ai hπ (τ'.comp (vmap f)) + (g (f 1) - g (f 0)) := by
  obtain ⟨T, hT⟩ := liftAC ⟨_, hπ.dl_cont τ' τ h⟩
  have key : ∀ f : Fin 2 → Fin (n+1), ar hπ (τ.comp (vmap f)) = ar hπ (τ'.comp (vmap f)) +
      ((T (vx n (f 1)) - rho π (τ (vx n (f 1))) + rho π (τ' (vx n (f 1)))) -
        (T (vx n (f 0)) - rho π (τ (vx n (f 0))) + rho π (τ' (vx n (f 0))))) := by
    intro f
    obtain ⟨F, hF⟩ := liftAC (angle hπ (τ'.comp (vmap f)))
    have e : π.comp (τ.comp (vmap f)) = π.comp (τ'.comp (vmap f)) := by
      ext1 p; exact h _
    have hF2 : ∀ p, (((F + T.comp (vmap f)) p : ℝ) : 𝕋) = angle hπ (τ.comp (vmap f)) p := by
      intro p
      have h1 := angle_spec hπ (τ'.comp (vmap f)) p
      have h2 : τ (vmap f p) = dl (τ' (vmap f p)) (τ (vmap f p)) +ᵥ τ' (vmap f p) :=
        hπ.dl_spec (h _)
      have h3 : τ (vmap f p) = (((F + T.comp (vmap f)) p : ℝ) : 𝕋) +ᵥ
          Lf hπ (π.comp (τ.comp (vmap f))) p := by
        have h4 : ((T (vmap f p) : ℝ) : 𝕋) = dl (τ' (vmap f p)) (τ (vmap f p)) := hT _
        have h5 : ((F p : ℝ) : 𝕋) = angle hπ (τ'.comp (vmap f)) p := hF p
        have h6 : (((F + T.comp (vmap f)) p : ℝ) : 𝕋) =
            ((T (vmap f p) : ℝ) : 𝕋) + ((F p : ℝ) : 𝕋) := by
          show ((F p + T (vmap f p) : ℝ) : 𝕋) = _
          rw [AddCircle.coe_add, add_comm]
        rw [h6, add_vadd, h4, h5, e, ← h1]
        exact h2
      have h7 := hπ.dl_vadd (((F + T.comp (vmap f)) p : ℝ) : 𝕋)
        (Lf hπ (π.comp (τ.comp (vmap f))) p)
      rw [← h3] at h7
      exact h7.symm
    rw [ar, ar, W_eq _ F hF, W_eq _ _ hF2, e]
    simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, vmap_vx]
    ring
  refine ⟨fun i => ai hπ (τ.comp (vmap ![0, i])) - ai hπ (τ'.comp (vmap ![0, i])), fun f => ?_⟩
  have h1 := key f
  have h2 := key ![0, f 1]
  have h3 := key ![0, f 0]
  simp only [← ai_spec] at h1 h2 h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2 h3
  have : (ai hπ (τ.comp (vmap f)) : ℝ) = ai hπ (τ'.comp (vmap f)) +
      ((ai hπ (τ.comp (vmap ![0, f 1])) - ai hπ (τ'.comp (vmap ![0, f 1]))) -
       (ai hπ (τ.comp (vmap ![0, f 0])) - ai hπ (τ'.comp (vmap ![0, f 0])))) := by
    linarith
  exact_mod_cast this

lemma ai_const (hπ : IsPrincipal π) (u : E) (τ : C(Simplex 1, E)) (h : ∀ p, τ p = u) :
    ai hπ τ = 0 := by
  have hL : ∀ p q, Lf hπ (π.comp τ) p = Lf hπ (π.comp τ) q :=
    Lf_const hπ _ (fun p q => by show π (τ p) = π (τ q); rw [h, h])
  have ha : ∀ p, angle hπ τ p = dl (Lf hπ (π.comp τ) (vx 1 0)) u := by
    intro p
    show dl _ (τ p) = _
    rw [h, hL p (vx 1 0)]
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (dl (Lf hπ (π.comp τ) (vx 1 0)) u)
  have h1 := ai_spec hπ τ
  rw [ar, W_eq _ (ContinuousMap.const _ r) (fun p => by rw [ha]; exact hr), h, h,
    hL (vx 1 1) (vx 1 0)] at h1
  simpa using h1

/-- on a fibre the angular cochain has value `1` on the fundamental loop -/
lemma ai_loop (hπ : IsPrincipal π) (u : E) (τ : C(Simplex 1, E)) (h : ∀ p, τ p = loop p +ᵥ u) :
    ai hπ τ = 1 := by
  have hL : ∀ p q, Lf hπ (π.comp τ) p = Lf hπ (π.comp τ) q :=
    Lf_const hπ _ (fun p q => by show π (τ p) = π (τ q); rw [h, h, hπ.proj, hπ.proj])
  have hpu : π u = π (Lf hπ (π.comp τ) (vx 1 0)) := by
    rw [Lf_proj]; show _ = π (τ _); rw [h, hπ.proj]
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (dl (Lf hπ (π.comp τ) (vx 1 0)) u)
  have ha : ∀ p, (((p.1 1 + r : ℝ)) : 𝕋) = angle hπ τ p := by
    intro p
    have h2 := hπ.dl_vadd (loop p + (r : 𝕋)) (Lf hπ (π.comp τ) (vx 1 0))
    have h3 : (r : 𝕋) +ᵥ Lf hπ (π.comp τ) (vx 1 0) = u := by
      rw [show (r : 𝕋) = _ from hr]; exact (hπ.dl_spec hpu).symm
    rw [add_vadd, h3, ← h, ← hL p] at h2
    exact h2.symm
  have e1 : τ (vx 1 1) = u := by
    rw [h]
    have : loop (vx 1 1) = 0 := by
      show (((vx 1 1).1 1 : ℝ) : 𝕋) = 0
      have : (vx 1 1).1 1 = (1 : ℝ) := by simp [vx]
      rw [this]; exact AddCircle.coe_period 1
    rw [this, zero_vadd]
  have e0 : τ (vx 1 0) = u := by
    rw [h]
    have : loop (vx 1 0) = 0 := by
      show (((vx 1 0).1 1 : ℝ) : 𝕋) = 0
      have : (vx 1 0).1 1 = (0 : ℝ) := by simp [vx]
      rw [this]; rfl
    rw [this, zero_vadd]
  have h1 := ai_spec hπ τ
  rw [ar, W_eq _ ⟨fun p => p.1 1 + r, ((continuous_apply 1).comp continuous_subtype_val).add
    continuous_const⟩ ha, e1, e0, hL (vx 1 1) (vx 1 0)] at h1
  have h5 : (ai hπ τ : ℝ) = 1 := by
    rw [h1]; simp [vx]
  exact_mod_cast h5

/-- **Existence of the Euler class.** Every principal circle bundle, over any base, has an Euler
class in `H^2(B; R)` for every commutative ring `R`. So the hypotheses of `main` are not vacuous. -/
theorem exists_eulerClass (hπ : IsPrincipal π) (R : Type) [CommRing R] :
    ∃ e : H R B 2, IsEulerClass π e := by
  let a : Cochain R E 1 := fun τ => (ai hπ τ : R)
  have cmp : ∀ τ τ' : C(Simplex 2, E), (∀ p, π (τ p) = π (τ' p)) → d 1 a τ = d 1 a τ' := by
    intro τ τ' h
    obtain ⟨g, hg⟩ := ai_compare hπ τ τ' h
    rw [d1_apply, d1_apply]
    simp only [a, hg]
    simp
    ring
  let ε : Cochain R B 2 := fun σ => d 1 a (hπ.section σ).choose
  have hda : d 1 a = pull π ε := by
    funext τ
    exact cmp _ _ fun p => ((hπ.section (π.comp τ)).choose_spec p).symm
  have hε : d 2 ε = 0 := by
    funext σ
    obtain ⟨s, hs⟩ := hπ.section σ
    have h1 : σ = π.comp s := by ext1 p; exact (hs p).symm
    have h2 : d 2 ε σ = d 2 (pull π ε) s := by rw [h1]; rfl
    rw [h2, ← hda, d2_apply]
    simp only [d1_apply, cf2]
    simp
    try ring
  refine ⟨cls ε hε, a, ε, hε, rfl, hda, fun b => ⟨?_, ?_⟩⟩
  · show d 1 _ = 0
    funext τ
    have hb : ∀ p, π (τ p) = b := fun p => (τ p).2
    have h1 : d 1 (pull (fibreIncl π b) a) τ = d 1 a ((fibreIncl π b).comp τ) := rfl
    rw [h1, cmp _ (ContinuousMap.const _ (τ (vx 2 0)).1) (fun p => (hb p).trans (hb _).symm),
      d1_apply]
    simp only [a]
    rw [ai_const hπ (τ (vx 2 0)).1 _ (fun _ => rfl), ai_const hπ (τ (vx 2 0)).1 _ (fun _ => rfl),
      ai_const hπ (τ (vx 2 0)).1 _ (fun _ => rfl)]
    simp
  · obtain ⟨t, hb, ht⟩ := hπ.triv b
    let u : E := t.toOpenPartialHomeomorph.symm (b, 0)
    have hu : π u = b := t.proj_symm_apply' hb
    let e : 𝕋 ≃ₜ (π ⁻¹' {b}) :=
      { toFun := fun z => ⟨z +ᵥ u, (hπ.proj z u).trans hu⟩
        invFun := fun v => dl u v.1
        left_inv := fun z => hπ.dl_vadd z u
        right_inv := fun v => Subtype.ext (hπ.dl_spec ((show π v.1 = b from v.2).trans hu.symm)).symm
        continuous_toFun := (hπ.cont.comp (Continuous.prodMk continuous_id continuous_const)).subtype_mk _
        continuous_invFun := hπ.dl_cont (ContinuousMap.const _ u) (fibreIncl π b)
          (fun v => (show π v.1 = b from v.2).trans hu.symm) }
    refine ⟨e, ?_⟩
    exact (congrArg (Int.cast : ℤ → R) (ai_loop hπ u _ (fun p => rfl))).trans Int.cast_one

end principal

section coefficients
variable {R : Type} [CommRing R]

lemma bV_surj (b : BB) : ∃ v, bV v = b := by
  obtain ⟨v, hv⟩ := qV_surj (⟨b, (0 : 𝕋)⟩ : EE)
  exact ⟨v, congrArg piE hv⟩

lemma h0_const {X : Type} [TopologicalSpace X] (q : C(V, X)) (hq : ∀ b, ∃ v, q v = b)
    (u : Cochain R X 0) (hu : d 0 u = 0) : ∃ c : R, ∀ σ, u σ = c := by
  refine ⟨u (q.comp (aff ![0])), fun σ => ?_⟩
  obtain ⟨v, hv⟩ := hq (σ (vx 0 0))
  have h1 : σ = q.comp (aff ![v]) := by
    ext1 p
    have : p = vx 0 0 := Subsingleton.elim _ _
    rw [this, ← hv, ContinuousMap.comp_apply, aff_vx]
    rfl
  have h := congrFun hu (q.comp (aff ![0, v]))
  rw [d0_apply] at h
  simp only [ContinuousMap.comp_assoc, aff_vmap] at h
  have f1 : ![(0 : V), v] ∘ ![1] = ![v] := by funext i; fin_cases i; rfl
  have f0 : ![(0 : V), v] ∘ ![0] = ![0] := by funext i; fin_cases i; rfl
  rw [f1, f0] at h
  rw [h1]
  exact sub_eq_zero.1 h

lemma cls_congr {X : Type} [TopologicalSpace X] {n : ℕ} {f g : Cochain R X n} (h : f = g)
    (hf : f ∈ cocycles R X n) (hg : g ∈ cocycles R X n) : cls f hf = cls g hg := by
  subst h; rfl

lemma cls_zero {X : Type} [TopologicalSpace X] {n : ℕ} (g : Cochain R X (n+1))
    (hg : g ∈ cocycles R X (n+1)) : cls g hg = 0 ↔ ∃ w, d n w = g :=
  Submodule.Quotient.mk_eq_zero _

lemma cls_zero0 {X : Type} [TopologicalSpace X] (g : Cochain R X 0)
    (hg : g ∈ cocycles R X 0) : cls g hg = 0 ↔ g = 0 :=
  (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_bot R)

/-- the canonical lift of `x ⊗ α` is a cocycle -/
lemma lift_cocycle :
    d 2 (cup (p := 1) (q := 1) (pull piE (cA R)) (aa R) + pull piE (kap R)) = 0 := by
  funext σ
  have h1 := congrFun (dA R) ((piE.comp σ).comp (vmap ![0,1,2]))
  have h2 := congrFun (daa R) (σ.comp (vmap ![1,2,3]))
  have h3 := congrFun (dkap R) (piE.comp σ)
  have hk : d 2 (pull piE (kap R)) σ = d 2 (kap R) (piE.comp σ) := rfl
  have hp : ∀ f : Fin 2 → Fin 4, piE.comp (σ.comp (vmap f)) = (piE.comp σ).comp (vmap f) :=
    fun _ => rfl
  have hp3 : ∀ f : Fin 3 → Fin 4, piE.comp (σ.comp (vmap f)) = (piE.comp σ).comp (vmap f) :=
    fun _ => rfl
  rw [map_add, Pi.add_apply, hk, h3, d2_apply, cup12]
  rw [d1_apply] at h1 h2
  simp only [cup11, cf2, pull, hp, hp3, Pi.zero_apply] at h1 h2 ⊢
  simp at h1 h2 ⊢
  linear_combination (aa R (σ.comp (vmap ![2,3]))) * h1
    - cA R (piE.comp (σ.comp (vmap ![0,1]))) * h2

/-- `y` times the lift is a pullback up to a coboundary -/
lemma y_lift (η : Cochain R BB 2) :
    cup (p := 1) (q := 2) (pull piE (cY R))
        (cup (p := 1) (q := 1) (pull piE (cA R)) (aa R) + pull piE η) =
      pull piE (cup (p := 1) (q := 2) (gg R) (eps R) + cup (p := 1) (q := 2) (cY R) η) +
        d 2 (cup (p := 1) (q := 1) (pull piE (gg R)) (aa R)) := by
  funext σ
  have h1 := congrFun (dgg R) ((piE.comp σ).comp (vmap ![0,1,2]))
  have h2 := congrFun (daa R) (σ.comp (vmap ![1,2,3]))
  have hp : ∀ f : Fin 2 → Fin 4, piE.comp (σ.comp (vmap f)) = (piE.comp σ).comp (vmap f) :=
    fun _ => rfl
  have hp3 : ∀ f : Fin 3 → Fin 4, piE.comp (σ.comp (vmap f)) = (piE.comp σ).comp (vmap f) :=
    fun _ => rfl
  rw [Pi.add_apply, d2_apply, cup12]
  rw [d1_apply] at h1 h2
  simp only [pull, Pi.add_apply, cup11, cup12, cf2, hp, hp3] at h1 h2 ⊢
  simp at h1 h2 ⊢
  linear_combination -(aa R (σ.comp (vmap ![2,3]))) * h1
    + gg R (piE.comp (σ.comp (vmap ![0,1]))) * h2

lemma nu_cocycle :
    d 3 (cup (p := 1) (q := 2) (gg R) (eps R) + cup (p := 1) (q := 2) (cY R) (kap R)) = 0 := by
  funext σ
  have h1 := congrFun (dgg R) (σ.comp (vmap ![0,1,2]))
  have h2 := congrFun (deps R) (σ.comp (vmap ![1,2,3,4]))
  have h3 := congrFun (dY R) (σ.comp (vmap ![0,1,2]))
  have h4 := congrFun (dkap R) (σ.comp (vmap ![1,2,3,4]))
  rw [d1_apply] at h1 h3
  rw [d2_apply] at h2 h4
  rw [d3_apply]
  simp only [Pi.add_apply, cup11, cup12, cf2, cf3, Pi.zero_apply] at h1 h2 h3 h4 ⊢
  simp at h1 h2 h3 h4 ⊢
  linear_combination (eps R (σ.comp (vmap ![2,3,4]))) * h1 - gg R (σ.comp (vmap ![0,1])) * h2
    + (kap R (σ.comp (vmap ![2,3,4]))) * h3 - cY R (σ.comp (vmap ![0,1])) * h4

/-! ### Classes -/

variable (R)

/-- the class `y ∈ H^1(B)` -/
def yH : H R BB 1 := cls (cY R) (dY R)
/-- the lift of `x ⊗ α` to `H^2(E)` -/
def XH : H R EE 2 := cls _ (lift_cocycle (R := R))
/-- the class on the base with `y ∪ XH = π^* NH` -/
def NH : H R BB 3 := cls _ (nu_cocycle (R := R))

/-- the unit class -/
def oneH (X : Type) [TopologicalSpace X] : H R X 0 :=
  cls (fun _ => 1) (by
    show d 0 _ = 0
    funext σ
    rw [d0_apply]
    simp)

variable {R}

lemma cupH_one {X : Type} [TopologicalSpace X] (n : ℕ) (z : H R X n) :
    cupH R X n 0 z (oneH R X) = z := by
  rw [cupH_eq]
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  show z.1 (σ.comp (vmap id)) * 1 = z.1 σ
  rw [mul_one, comp_vmap_id]

lemma pullH_cup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (p q : ℕ)
    (a : H R Y p) (b : H R Y q) :
    pullH R f (p + q) (cupH R Y p q a b) = cupH R X p q (pullH R f p a) (pullH R f q b) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  simp only [cupH_eq, pullH_eq]
  rfl

lemma y_XH : cupH R EE 1 2 (pullH R piE 1 (yH R)) (XH R) = pullH R piE 3 (NH R) := by
  rw [cupH_eq, pullH_eq, pullH_eq]
  exact (Submodule.Quotient.eq _).2 ⟨cup (p := 1) (q := 1) (pull piE (gg R)) (aa R),
    (sub_eq_iff_eq_add'.2 (y_lift (kap R))).symm⟩

/-- `H^0` of `B` and of `E` consists of the multiples of the unit class. -/
lemma h0_smul {X : Type} [TopologicalSpace X] (q : C(V, X)) (hq : ∀ b, ∃ v, q v = b)
    (z : H R X 0) : ∃ c : R, z = c • oneH R X := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨c, hc⟩ := h0_const q hq u hu
  refine ⟨c, congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))⟩
  show u σ = c * 1
  rw [hc, mul_one]

lemma oneH_smul_inj {X : Type} [TopologicalSpace X] (q : C(V, X)) {c c' : R}
    (h : c • oneH R X = c' • oneH R X) : c = c' := by
  have h1 : (c - c') • oneH R X = 0 := by rw [sub_smul, h, sub_self]
  have h2 := (cls_zero0 (R := R) (X := X) (fun _ => (c - c') * 1) (by
    show d 0 _ = 0
    funext σ
    rw [d0_apply]
    simp)).1 h1
  have h3 := congrFun h2 (q.comp (aff ![0]))
  simpa [sub_eq_zero] using h3

lemma cupH_smul_one {X : Type} [TopologicalSpace X] (n : ℕ) (z : H R X n) (c : R) :
    cupH R X n 0 z (c • oneH R X) = c • z := by
  rw [cupH_eq]
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  show z.1 (σ.comp (vmap id)) * (c * 1) = c * z.1 σ
  rw [mul_one, comp_vmap_id, mul_comm]

/-- On `coker e` a graded linear isomorphism is `π^*` times a unit of `R`. -/
lemma base_part (Φ : GradedIso EE (eH R)) (hΦ : Φ.IsLinear piE) : ∃ c c' : R, c' * c = 1 ∧
    ∀ (m : ℕ) (y : H R BB (m+1)),
      Φ.succ m (Submodule.Quotient.mk y, 0) = c • pullH R piE (m+1) y := by
  obtain ⟨c, hc⟩ := h0_smul qV qV_surj (Φ.zero (Submodule.Quotient.mk (oneH R BB)))
  obtain ⟨z, hz⟩ := Φ.zero.surjective (oneH R EE)
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨c', rfl⟩ := h0_smul bV bV_surj z
  refine ⟨c, c', ?_, ?_⟩
  · have h1 : Φ.zero (Submodule.Quotient.mk (c' • oneH R BB)) = (c' * c) • oneH R EE := by
      rw [Submodule.Quotient.mk_smul, map_smul, hc, smul_smul]
    rw [h1] at hz
    exact oneH_smul_inj qV (hz.trans (one_smul R _).symm)
  · intro m y
    have h := hΦ.succ_zero m y (oneH R BB)
    have h2 := cupH_smul_one (R := R) (X := EE) (m+1) (pullH R piE (m+1) y) c
    have h3 := cupH_one (R := R) (X := BB) (m+1) y
    rw [hc, h3] at h
    exact h.trans h2

/-- The linear algebra behind the counterexample. `Φ₁`, `Φ₂` are the isomorphisms in two degrees,
`p` is pullback, `q` the projection to the cokernel, `mB`, `mE`, `mK` multiplication by `y`. If the
product `mE X` is a pullback, then `X` can be corrected by a pullback so that the product vanishes. -/
lemma correction {B₂ B₃ E₂ E₃ C₂ C₃ K₁ K₂ : Type} [AddCommGroup B₂] [AddCommGroup B₃]
    [AddCommGroup E₂] [AddCommGroup E₃] [AddCommGroup C₂] [AddCommGroup C₃] [AddCommGroup K₁]
    [AddCommGroup K₂] [Module R B₂] [Module R B₃] [Module R E₂] [Module R E₃] [Module R C₂]
    [Module R C₃] [Module R K₁] [Module R K₂]
    (Φ₁ : (C₂ × K₁) ≃ₗ[R] E₂) (Φ₂ : (C₃ × K₂) ≃ₗ[R] E₃) (q₂ : B₂ → C₂) (q₃ : B₃ → C₃)
    (hq : Function.Surjective q₂) (p₂ : B₂ →ₗ[R] E₂) (p₃ : B₃ →ₗ[R] E₃) (mB : B₂ →ₗ[R] B₃)
    (mE : E₂ →ₗ[R] E₃) (mK : K₁ → K₂) (c c' : R) (hcc : c' * c = 1)
    (h₁ : ∀ y, Φ₁ (q₂ y, 0) = c • p₂ y) (h₂ : ∀ y, Φ₂ (q₃ y, 0) = c • p₃ y)
    (hp : ∀ y, p₃ (mB y) = mE (p₂ y)) (hlin : ∀ x, Φ₂ (0, mK x) = mE (Φ₁ (0, x)))
    (X : E₂) (N : B₃) (hX : mE X = p₃ N) : ∃ y : B₂, mE (X - c • p₂ y) = 0 := by
  obtain ⟨⟨y, x'⟩, hyx⟩ := Φ₁.surjective X
  obtain ⟨y0, rfl⟩ := hq y
  have hs : Φ₁ (0, x') = X - c • p₂ y0 := by
    rw [← hyx, ← h₁ y0, ← map_sub]
    congr 1
    ext1 <;> simp
  have h3 : mE (X - c • p₂ y0) = p₃ (N - c • mB y0) := by
    rw [map_sub, hX, map_smul, map_sub, map_smul, hp]
  have h4 : Φ₂ (q₃ (c' • (N - c • mB y0)), 0) = p₃ (N - c • mB y0) := by
    rw [h₂, map_smul, smul_smul, mul_comm, hcc, one_smul]
  have h5 := hlin x'
  rw [hs] at h5
  have h6 : mK x' = 0 := congrArg Prod.snd (Φ₂.injective (h5.trans (h3.trans h4.symm)))
  refine ⟨y0, ?_⟩
  rw [← h5, h6]
  exact map_zero Φ₂

lemma mk_cup_zero : (Submodule.Quotient.mk (cupH R BB 1 2 (yH R) 0) : Coker (eH R) 3) = 0 :=
  (congrArg Submodule.Quotient.mk (map_zero (cupH R BB 1 2 (yH R)))).trans
    (Submodule.Quotient.mk_zero _)

end coefficients

/-! ### The twisted cone of a circle bundle

For a bundle `π : E → B` with angular cochain `a`, `δ a = π^* ε`, the pairs `(y, x)` of cochains on
`B` with the differential `(δ y ± x ∪ ε, δ x)` map to the cochains of `E` by
`(y, x) ↦ π^* y + π^* x ∪ a`. The Gysin sequence says that the cone of this map is acyclic. -/

section cone
variable {R : Type} [CommRing R]

lemma dd {X : Type} [TopologicalSpace X] {n : ℕ} (c : Cochain R X n) : d (n+1) (d n c) = 0 := by
  funext σ
  have h1 : d (n+1) (d n c) σ = ∑ ij : Fin (n + 3) × Fin (n + 2),
      (-1 : R) ^ ((ij.1 : ℕ) + ij.2) *
        c (σ.comp (vmap (ij.1.succAbove ∘ ij.2.succAbove))) := by
    rw [Fintype.sum_prod_type]
    show ∑ i : Fin (n + 3), (-1 : R) ^ (i : ℕ) * (∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) *
      c ((σ.comp (vmap i.succAbove)).comp (vmap j.succAbove))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [comp_vmap, pow_add, mul_assoc]
  rw [h1]
  refine Finset.sum_involution (fun ij _ => (ij.1.succAbove ij.2, ij.2.predAbove ij.1))
    ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩ -
    have e : (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove =
        i.succAbove ∘ j.succAbove :=
      funext fun k => Fin.succAbove_succAbove_succAbove_predAbove i j k
    dsimp only
    rw [e, Fin.neg_one_pow_succAbove_add_predAbove]
    ring
  · rintro ⟨i, j⟩ - - h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · rintro ⟨i, j⟩ -
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)

lemma d_cup1 {X : Type} [TopologicalSpace X] {n : ℕ} (f : Cochain R X n) (g : Cochain R X 1) :
    d (n+1) (cup (p := n) (q := 1) f g) = cup (p := n+1) (q := 1) (d n f) g +
      (-1 : R) ^ n • cup (p := n) (q := 2) f (d 1 g) :=
  funext fun σ => leibniz (p := n) (q := 1) f g σ

lemma d_cup2 {X : Type} [TopologicalSpace X] {n : ℕ} (f : Cochain R X n) (g : Cochain R X 2) :
    d (n+2) (cup (p := n) (q := 2) f g) = cup (p := n+1) (q := 2) (d n f) g +
      (-1 : R) ^ n • cup (p := n) (q := 3) f (d 2 g) :=
  funext fun σ => leibniz (p := n) (q := 2) f g σ

lemma cup_add' {X : Type} [TopologicalSpace X] {p q : ℕ} (f f' : Cochain R X p)
    (g : Cochain R X q) : cup (f + f') g = cup f g + cup f' g :=
  funext fun _ => add_mul _ _ _
lemma cup_sub' {X : Type} [TopologicalSpace X] {p q : ℕ} (f f' : Cochain R X p)
    (g : Cochain R X q) : cup (f - f') g = cup f g - cup f' g :=
  funext fun _ => sub_mul _ _ _
lemma cup_smul' {X : Type} [TopologicalSpace X] {p q : ℕ} (r : R) (f : Cochain R X p)
    (g : Cochain R X q) : cup (r • f) g = r • cup f g :=
  funext fun _ => mul_assoc _ _ _
lemma cup_zero' {X : Type} [TopologicalSpace X] {p q : ℕ} (f : Cochain R X p) :
    cup f (0 : Cochain R X q) = 0 :=
  funext fun _ => mul_zero _
lemma zero_cup' {X : Type} [TopologicalSpace X] {p q : ℕ} (g : Cochain R X q) :
    cup (0 : Cochain R X p) g = 0 :=
  funext fun _ => zero_mul _
lemma pull_add' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {n : ℕ}
    (c c' : Cochain R Y n) : pull f (c + c') = pull f c + pull f c' := rfl
lemma pull_sub' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {n : ℕ}
    (c c' : Cochain R Y n) : pull f (c - c') = pull f c - pull f c' := rfl
lemma pull_smul' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {n : ℕ}
    (r : R) (c : Cochain R Y n) : pull f (r • c) = r • pull f c := rfl
lemma pull_cup' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {p q : ℕ}
    (c : Cochain R Y p) (c' : Cochain R Y q) : pull f (cup c c') = cup (pull f c) (pull f c') := rfl

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : C(E, B)) (a : Cochain R E 1)
  (ε : Cochain R B 2)

def Psi {n : ℕ} (y : Cochain R B (n+1)) (x : Cochain R B n) : Cochain R E (n+1) :=
  pull π y + cup (p := n) (q := 1) (pull π x) a

def DT {n : ℕ} (y : Cochain R B (n+1)) (x : Cochain R B n) : Cochain R B (n+2) :=
  d (n+1) y + (-1 : R) ^ n • cup (p := n) (q := 2) x ε

lemma Psi_sub {n : ℕ} (y y' : Cochain R B (n+1)) (x x' : Cochain R B n) :
    Psi π a (y - y') (x - x') = Psi π a y x - Psi π a y' x' := by
  rw [Psi, Psi, Psi, pull_sub', pull_sub', cup_sub']; abel

lemma DT_sub {n : ℕ} (y y' : Cochain R B (n+1)) (x x' : Cochain R B n) :
    DT ε (y - y') (x - x') = DT ε y x - DT ε y' x' := by
  rw [DT, DT, DT, map_sub, cup_sub', smul_sub]; abel

variable {π a ε}

lemma d_Psi (hda : d 1 a = pull π ε) {n : ℕ} (y : Cochain R B (n+1)) (x : Cochain R B n) :
    d (n+1) (Psi π a y x) = Psi π a (DT ε y x) (d n x) := by
  rw [Psi, map_add, d_cup1, hda, d_pull, d_pull, Psi, DT, pull_add', pull_smul', pull_cup']
  abel

lemma DT_DT (hε : d 2 ε = 0) {n : ℕ} (y : Cochain R B (n+1)) (x : Cochain R B n) :
    DT ε (DT ε y x) (d n x) = 0 := by
  rw [DT, DT, map_add, dd, map_smul, d_cup2, hε, cup_zero', smul_zero, add_zero, zero_add, pow_succ]
  module

variable (π a ε)

/-- closed elements of the cone -/
def Closed {n : ℕ} (w : Cochain R E n) (y : Cochain R B (n+1)) (x : Cochain R B n) : Prop :=
  d n x = 0 ∧ DT ε y x = 0 ∧ d n w = Psi π a y x

/-- acyclicity of the subcomplex of the cone given by subspaces `I`, `J` of the cochains -/
def Acyc (I : ∀ n, Submodule R (Cochain R E n)) (J : ∀ n, Submodule R (Cochain R B n)) : Prop :=
  (∀ w ∈ I 0, ∀ y ∈ J 1, ∀ x ∈ J 0, Closed π a ε w y x →
    ∃ y' ∈ J 0, w = pull π y' ∧ y = d 0 y' ∧ x = 0) ∧
  ∀ n, ∀ w ∈ I (n+1), ∀ y ∈ J (n+2), ∀ x ∈ J (n+1), Closed π a ε w y x →
    ∃ w' ∈ I n, ∃ y' ∈ J (n+1), ∃ x' ∈ J n,
      w = Psi π a y' x' - d n w' ∧ y = DT ε y' x' ∧ x = d n x'

/-- compatible homeomorphisms of `E` and `B` (only the maps matter) -/
structure Mv where
  f : C(E, E)
  g : C(B, B)
  comm : π.comp f = g.comp π
  ha : pull f a = a
  hε : pull g ε = ε

variable {π a ε}

/-- cochains invariant under a list of maps -/
def InvE (L : List (Mv π a ε)) (n : ℕ) : Submodule R (Cochain R E n) where
  carrier := {c | ∀ m ∈ L, pull m.f c = c}
  add_mem' h h' m hm := by rw [pull_add', h m hm, h' m hm]
  zero_mem' _ _ := rfl
  smul_mem' r c h m hm := by rw [pull_smul', h m hm]

def InvB (L : List (Mv π a ε)) (n : ℕ) : Submodule R (Cochain R B n) where
  carrier := {c | ∀ m ∈ L, pull m.g c = c}
  add_mem' h h' m hm := by rw [pull_add', h m hm, h' m hm]
  zero_mem' _ _ := rfl
  smul_mem' r c h m hm := by rw [pull_smul', h m hm]

lemma pull_pi (m : Mv π a ε) {n : ℕ} (c : Cochain R B n) :
    pull m.f (pull π c) = pull π (pull m.g c) := by
  funext σ
  show c (π.comp (m.f.comp σ)) = c (m.g.comp (π.comp σ))
  rw [← ContinuousMap.comp_assoc, m.comm, ContinuousMap.comp_assoc]

lemma pull_Psi (m : Mv π a ε) {n : ℕ} (y : Cochain R B (n+1)) (x : Cochain R B n) :
    pull m.f (Psi π a y x) = Psi π a (pull m.g y) (pull m.g x) := by
  rw [Psi, pull_add', pull_cup', pull_pi, pull_pi, m.ha]; rfl

lemma pull_DT (m : Mv π a ε) {n : ℕ} (y : Cochain R B (n+1)) (x : Cochain R B n) :
    pull m.g (DT ε y x) = DT ε (pull m.g y) (pull m.g x) := by
  rw [DT, pull_add', pull_smul', pull_cup', m.hε, ← d_pull]; rfl

lemma d_InvE {L : List (Mv π a ε)} {n : ℕ} {c : Cochain R E n} (h : c ∈ InvE L n) :
    d n c ∈ InvE L (n+1) := fun m hm => by rw [← d_pull, h m hm]
lemma d_InvB {L : List (Mv π a ε)} {n : ℕ} {c : Cochain R B n} (h : c ∈ InvB L n) :
    d n c ∈ InvB L (n+1) := fun m hm => by rw [← d_pull, h m hm]
lemma pi_Inv {L : List (Mv π a ε)} {n : ℕ} {c : Cochain R B n} (h : c ∈ InvB L n) :
    pull π c ∈ InvE L n := fun m hm => by rw [pull_pi, h m hm]
lemma Psi_Inv {L : List (Mv π a ε)} {n : ℕ} {y : Cochain R B (n+1)} {x : Cochain R B n}
    (hy : y ∈ InvB L (n+1)) (hx : x ∈ InvB L n) : Psi π a y x ∈ InvE L (n+1) :=
  fun m hm => by rw [pull_Psi, hy m hm, hx m hm]
lemma DT_Inv {L : List (Mv π a ε)} {n : ℕ} {y : Cochain R B (n+1)} {x : Cochain R B n}
    (hy : y ∈ InvB L (n+1)) (hx : x ∈ InvB L n) : DT ε y x ∈ InvB L (n+2) :=
  fun m hm => by rw [pull_DT, hy m hm, hx m hm]

/-- `t - 1` acts surjectively on the invariants of `L`, and `t` preserves these invariants. -/
structure Step (t : Mv π a ε) (L : List (Mv π a ε)) : Prop where
  presE : ∀ n, ∀ c ∈ InvE L n, pull t.f c ∈ InvE L n
  presB : ∀ n, ∀ c ∈ InvB L n, pull t.g c ∈ InvB L n
  surjE : ∀ n, ∀ c ∈ InvE L n, ∃ c' ∈ InvE L n, pull t.f c' - c' = c
  surjB : ∀ n, ∀ c ∈ InvB L n, ∃ c' ∈ InvB L n, pull t.g c' - c' = c

lemma mem_consE {t : Mv π a ε} {L : List (Mv π a ε)} {n : ℕ} {c : Cochain R E n} :
    c ∈ InvE (t :: L) n ↔ pull t.f c = c ∧ c ∈ InvE L n := List.forall_mem_cons
lemma mem_consB {t : Mv π a ε} {L : List (Mv π a ε)} {n : ℕ} {c : Cochain R B n} :
    c ∈ InvB (t :: L) n ↔ pull t.g c = c ∧ c ∈ InvB L n := List.forall_mem_cons

/-- passage to the invariants of one more generator -/
lemma Acyc.step (hda : d 1 a = pull π ε) (hε : d 2 ε = 0)
    (hinj : ∀ n (c : Cochain R B n), pull π c = 0 → c = 0) {t : Mv π a ε} {L : List (Mv π a ε)}
    (hs : Step t L) (h : Acyc π a ε (InvE L) (InvB L)) :
    Acyc π a ε (InvE (t :: L)) (InvB (t :: L)) := by
  constructor
  · intro w hw y hy x hx hc
    obtain ⟨hw1, hw2⟩ := mem_consE.1 hw
    obtain ⟨y', hy', e1, e2, e3⟩ := h.1 w hw2 y (mem_consB.1 hy).2 x (mem_consB.1 hx).2 hc
    refine ⟨y', mem_consB.2 ⟨?_, hy'⟩, e1, e2, e3⟩
    refine sub_eq_zero.1 (hinj 0 _ ?_)
    rw [pull_sub', ← pull_pi, ← e1, hw1, sub_self]
  · intro n w hw y hy x hx hc
    obtain ⟨hw1, hw2⟩ := mem_consE.1 hw
    obtain ⟨hy1, hy2⟩ := mem_consB.1 hy
    obtain ⟨hx1, hx2⟩ := mem_consB.1 hx
    obtain ⟨w', hw', y', hy', x', hx', e1, e2, e3⟩ := h.2 n w hw2 y hy2 x hx2 hc
    -- the difference `(t - 1)(w', y', x')` is closed
    have hcl : Closed π a ε (pull t.f w' - w') (pull t.g y' - y') (pull t.g x' - x') := by
      refine ⟨?_, ?_, ?_⟩
      · rw [map_sub, d_pull, ← e3, hx1, sub_self]
      · rw [DT_sub, ← pull_DT, ← e2, hy1, sub_self]
      · rw [Psi_sub, ← pull_Psi, map_sub, d_pull]
        have e4 : d n w' = Psi π a y' x' - w := by rw [e1]; abel
        rw [e4, pull_sub', hw1]; abel
    have mw := sub_mem (hs.presE _ _ hw') hw'
    have my := sub_mem (hs.presB _ _ hy') hy'
    have mx := sub_mem (hs.presB _ _ hx') hx'
    cases n with
    | zero =>
      obtain ⟨z, hz, f1, f2, f3⟩ := h.1 _ mw _ my _ mx hcl
      obtain ⟨z', hz', g⟩ := hs.surjB 0 z hz
      refine ⟨w' - pull π z', mem_consE.2 ⟨?_, sub_mem hw' (pi_Inv hz')⟩,
        y' - d 0 z', mem_consB.2 ⟨?_, sub_mem hy' (d_InvB hz')⟩,
        x', mem_consB.2 ⟨sub_eq_zero.1 f3, hx'⟩, ?_, ?_, e3⟩
      · rw [pull_sub', pull_pi, sub_eq_sub_iff_sub_eq_sub, f1, ← g, pull_sub']
      · rw [pull_sub', ← d_pull, sub_eq_sub_iff_sub_eq_sub, f2, ← g, map_sub]
      · have p1 := Psi_sub π a y' (d 0 z') x' 0
        rw [sub_zero] at p1
        have p2 : Psi π a (d 0 z') 0 = d 0 (pull π z') := by
          rw [Psi, d_pull]
          have : pull π (0 : Cochain R B 0) = 0 := rfl
          rw [this, zero_cup', add_zero]
        rw [p1, p2, map_sub, e1]; abel
      · have p1 := DT_sub ε y' (d 0 z') x' 0
        rw [sub_zero] at p1
        have p2 : DT ε (d 0 z') 0 = 0 := by rw [DT, dd, zero_cup', smul_zero, add_zero]
        rw [p1, p2, sub_zero, e2]
    | succ m =>
      obtain ⟨w1, hw1', y1, hy1', x1, hx1', f1, f2, f3⟩ := h.2 m _ mw _ my _ mx hcl
      obtain ⟨w2, hw2', gw⟩ := hs.surjE _ _ hw1'
      obtain ⟨y2, hy2', gy⟩ := hs.surjB _ _ hy1'
      obtain ⟨x2, hx2', gx⟩ := hs.surjB _ _ hx1'
      refine ⟨w' - (Psi π a y2 x2 - d m w2), mem_consE.2 ⟨?_, sub_mem hw' (sub_mem
          (Psi_Inv hy2' hx2') (d_InvE hw2'))⟩,
        y' - DT ε y2 x2, mem_consB.2 ⟨?_, sub_mem hy' (DT_Inv hy2' hx2')⟩,
        x' - d m x2, mem_consB.2 ⟨?_, sub_mem hx' (d_InvB hx2')⟩, ?_, ?_, ?_⟩
      · rw [pull_sub', sub_eq_sub_iff_sub_eq_sub, f1, pull_sub', pull_Psi, ← d_pull, ← gw, ← gy,
          ← gx, Psi_sub, map_sub]
        abel
      · rw [pull_sub', sub_eq_sub_iff_sub_eq_sub, f2, pull_DT, ← gy, ← gx, DT_sub]
      · rw [pull_sub', sub_eq_sub_iff_sub_eq_sub, f3, ← d_pull, ← gx, map_sub]
      · rw [Psi_sub, map_sub, map_sub, dd, sub_zero, d_Psi hda, e1]; abel
      · rw [DT_sub, DT_DT hε, sub_zero, e2]
      · rw [map_sub, dd, sub_zero, e3]

/-! #### Solving `g (t s) - g s = f s` for a free action of `ℤ` -/

lemma int_sum (h : ℤ → R) : ∃ G : ℤ → R, G 0 = 0 ∧ ∀ k, G (k+1) - G k = h k := by
  refine ⟨fun k => match k with
    | Int.ofNat n => ∑ i ∈ Finset.range n, h i
    | Int.negSucc n => -∑ i ∈ Finset.range (n+1), h (-(i:ℤ)-1), by simp, ?_⟩
  intro k
  match k with
  | Int.ofNat n =>
    show ∑ i ∈ Finset.range (n+1), h i - ∑ i ∈ Finset.range n, h i = h n
    rw [Finset.sum_range_succ]; ring
  | Int.negSucc 0 =>
    show (∑ i ∈ Finset.range 0, h i) - -∑ i ∈ Finset.range (0+1), h (-(i:ℤ)-1) = h (Int.negSucc 0)
    simp
  | Int.negSucc (n+1) =>
    show -(∑ i ∈ Finset.range (n+1), h (-(i:ℤ)-1)) - -∑ i ∈ Finset.range (n+1+1), h (-(i:ℤ)-1)
      = h (Int.negSucc (n+1))
    rw [Finset.sum_range_succ _ (n+1)]
    have : (-((n+1 : ℕ):ℤ)-1) = Int.negSucc (n+1) := by rw [Int.negSucc_eq]; push_cast; ring
    rw [this]; ring

/-- Solutions exist, and those normalized to vanish on the slice `ν = 0` have all symmetries of
the data. -/
lemma solve {S : Type} (t : S ≃ S) (ν : S → ℤ) (hν : ∀ s, ν (t s) = ν s + 1) (f : S → R) :
    ∃ g : S → R, (∀ s, g (t s) - g s = f s) ∧
      ∀ h : S → S, (∀ s, ν (h s) = ν s) → (∀ s, f (h s) = f s) →
        (∀ s, g (h (t s)) = g (t (h s))) → ∀ s, g (h s) = g s := by
  choose G hG0 hG using fun s : S => int_sum (fun k => f ((t ^ k) s))
  have hν' : ∀ (k : ℤ) s, ν ((t ^ k) s) = ν s + k := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ i ih => intro s; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hν]; ring
    | pred i ih =>
      intro s
      have h1 := hν ((t ^ (-(i:ℤ) - 1)) s)
      have h2 : t ((t ^ (-(i:ℤ) - 1)) s) = (t ^ (-(i:ℤ))) s := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; ring
      rw [h2, ih] at h1
      linarith
  let g : S → R := fun s => G ((t ^ (-ν s)) s) (ν s)
  have hg : ∀ s, g (t s) - g s = f s := by
    intro s
    have h1 : (t ^ (-ν (t s))) (t s) = (t ^ (-ν s)) s := by
      rw [hν, ← Equiv.Perm.mul_apply, ← zpow_add_one]; congr 2; ring
    show G ((t ^ (-ν (t s))) (t s)) (ν (t s)) - G ((t ^ (-ν s)) s) (ν s) = f s
    rw [h1, hν, hG]
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
  have hg0 : ∀ s, ν s = 0 → g s = 0 := by
    intro s hs
    show G ((t ^ (-ν s)) s) (ν s) = 0
    rw [hs, hG0]
  refine ⟨g, hg, fun h h1 h2 h3 => ?_⟩
  -- the difference is `t`-invariant and vanishes on the slice
  have hi : ∀ s, g (h (t s)) - g (t s) = g (h s) - g s := by
    intro s
    have e1 := hg (h s)
    have e2 := hg s
    rw [h2] at e1
    rw [h3]
    linear_combination e1 - e2
  have hi' : ∀ (k : ℤ) s, g (h ((t ^ k) s)) - g ((t ^ k) s) = g (h s) - g s := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ i ih => intro s; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hi]
    | pred i ih =>
      intro s
      have h4 := hi ((t ^ (-(i:ℤ) - 1)) s)
      have h5 : t ((t ^ (-(i:ℤ) - 1)) s) = (t ^ (-(i:ℤ))) s := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; ring
      rw [h5, ih] at h4
      exact h4.symm
  intro s
  have h6 := hi' (-ν s) s
  have h7 : ν ((t ^ (-ν s)) s) = 0 := by rw [hν']; ring
  rw [hg0 _ h7, hg0 _ ((h1 _).trans h7), sub_zero] at h6
  exact sub_eq_zero.1 h6.symm

end cone

/-! ### From the acyclic cone to the additive splitting

If the cone is acyclic, there is an exact sequence `0 → coker e → H^*(E) → ker e ⊗ α → 0`, and
it splits as soon as `ker e` is projective in each degree. -/

section splitting
variable {R : Type} [CommRing R] {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
  {π : C(E, B)} {a : Cochain R E 1} {ε : Cochain R B 2}

lemma mem_ker_iff (hε : ε ∈ cocycles R B 2) {n : ℕ} (x : Cochain R B n)
    (hx : x ∈ cocycles R B n) :
    cls x hx ∈ eulerKer (cls ε hε) n ↔ ∃ v, d (n+1) v = cup (p := n) (q := 2) x ε := by
  show cupH R B n 2 (cls x hx) (cls ε hε) = 0 ↔ _
  rw [cupH_eq]
  exact Submodule.Quotient.mk_eq_zero _

/-- pairs `(y, x)` with `δ x = 0`, `δ y ± x ∪ ε = 0` -/
def Pairs (ε : Cochain R B 2) (n : ℕ) : Submodule R (Cochain R B (n+1) × Cochain R B n) where
  carrier := {p | d n p.2 = 0 ∧ DT ε p.1 p.2 = 0}
  add_mem' := by
    rintro ⟨y, x⟩ ⟨y', x'⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨?_, ?_⟩
    · show d n (x + x') = 0
      dsimp only at h1 h1'
      rw [map_add, h1, h1', add_zero]
    · show DT ε (y + y') (x + x') = 0
      dsimp only [DT] at h2 h2' ⊢
      rw [map_add, cup_add', smul_add, add_add_add_comm, h2, h2', add_zero]
  zero_mem' := by
    refine ⟨map_zero _, ?_⟩
    show DT ε 0 0 = 0
    rw [DT, map_zero, zero_cup', smul_zero, add_zero]
  smul_mem' := by
    rintro r ⟨y, x⟩ ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · show d n (r • x) = 0
      dsimp only at h1
      rw [map_smul, h1, smul_zero]
    · show DT ε (r • y) (r • x) = 0
      dsimp only [DT] at h2 ⊢
      rw [map_smul, cup_smul', smul_comm, ← smul_add, h2, smul_zero]

lemma pair_ker (hε : ε ∈ cocycles R B 2) {n : ℕ} (p : Pairs ε n) :
    cls p.1.2 p.2.1 ∈ eulerKer (cls ε hε) n := by
  refine (mem_ker_iff hε _ _).2 ⟨-((-1 : R) ^ n • p.1.1), ?_⟩
  have h := p.2.2
  have h1 : d (n+1) p.1.1 = -((-1 : R) ^ n • cup (p := n) (q := 2) p.1.2 ε) :=
    eq_neg_of_add_eq_zero_left h
  rw [map_neg, map_smul, h1, smul_neg, neg_neg, smul_smul, ← mul_pow]
  simp

/-- the projection `(y, x) ↦ [x]` onto `ker e` -/
def toKer (hε : ε ∈ cocycles R B 2) (n : ℕ) : Pairs ε n →ₗ[R] eulerKer (cls ε hε) n where
  toFun p := ⟨cls p.1.2 p.2.1, pair_ker hε p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toKer_surj (hε : ε ∈ cocycles R B 2) (n : ℕ) : Function.Surjective (toKer hε n) := by
  rintro ⟨x, hx⟩
  obtain ⟨⟨x, hx0⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, hv⟩ := (mem_ker_iff hε x hx0).1 hx
  refine ⟨⟨(-((-1 : R) ^ n • v), x), hx0, ?_⟩, rfl⟩
  show DT ε (-((-1 : R) ^ n • v)) x = 0
  rw [DT, map_neg, map_smul, hv, neg_add_cancel]

lemma toH_mem (hda : d 1 a = pull π ε) {n : ℕ} (p : Pairs ε n) :
    Psi π a p.1.1 p.1.2 ∈ cocycles R E (n+1) := by
  show d (n+1) _ = 0
  have h1 : d n p.1.2 = 0 := p.2.1
  have h2 : DT ε p.1.1 p.1.2 = 0 := p.2.2
  rw [d_Psi hda, h1, h2, Psi]
  have h3 : pull π (0 : Cochain R B (n+1)) = 0 := rfl
  rw [h3, zero_cup', add_zero]; rfl

/-- the class `[π^* y + π^* x ∪ a]` -/
def toH (hda : d 1 a = pull π ε) (n : ℕ) : Pairs ε n →ₗ[R] H R E (n+1) where
  toFun p := cls (Psi π a p.1.1 p.1.2) (toH_mem hda p)
  map_add' p p' := congrArg Submodule.Quotient.mk (Subtype.ext (by
    show Psi π a (p.1.1 + p'.1.1) (p.1.2 + p'.1.2) = Psi π a p.1.1 p.1.2 + Psi π a p'.1.1 p'.1.2
    rw [Psi, Psi, Psi, pull_add', pull_add', cup_add']; abel))
  map_smul' r p := congrArg Submodule.Quotient.mk (Subtype.ext (by
    show Psi π a (r • p.1.1) (r • p.1.2) = r • Psi π a p.1.1 p.1.2
    rw [Psi, Psi, pull_smul', pull_smul', cup_smul', smul_add]))

lemma Psi_zero {n : ℕ} (y : Cochain R B (n+1)) : Psi π a y 0 = pull π y := by
  have h3 : pull π (0 : Cochain R B n) = 0 := rfl
  rw [Psi, h3, zero_cup', add_zero]

lemma DT_zero {n : ℕ} (y : Cochain R B (n+1)) : DT ε y 0 = d (n+1) y := by
  rw [DT, zero_cup', smul_zero, add_zero]

/-- `π^*` kills the ideal `(e)`. -/
lemma pull_image (hda : d 1 a = pull π ε) (hε : ε ∈ cocycles R B 2) (n : ℕ) :
    eulerImage (cls ε hε) (n+1) ≤ LinearMap.ker (pullH R π (n+1)) := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨x, rfl⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hx' : d n x = 0 := hx
    show pullH R π (n+2) (cupH R B n 2 (cls x hx) (cls ε hε)) = 0
    rw [cupH_eq, pullH_eq]
    refine (Submodule.Quotient.mk_eq_zero _).2
      ⟨(-1 : R) ^ n • cup (p := n) (q := 1) (pull π x) a, ?_⟩
    show d (n+1) _ = pull π (cup (p := n) (q := 2) x ε)
    have h0 : d n (pull π x) = 0 := by rw [d_pull, hx']; rfl
    rw [map_smul, d_cup1, h0, zero_cup', zero_add, smul_smul, ← mul_pow, hda, pull_cup']
    simp

/-- the map `coker e → H^*(E)` -/
def fromCoker (hda : d 1 a = pull π ε) (hε : ε ∈ cocycles R B 2) (n : ℕ) :
    Coker (cls ε hε) (n+1) →ₗ[R] H R E (n+1) :=
  Submodule.liftQ _ (pullH R π (n+1)) (pull_image hda hε n)

variable (π a ε) in
/-- acyclicity of the full cone -/
def FullAcyc : Prop := Acyc π a ε (fun _ => ⊤) (fun _ => ⊤)

/-- a cocycle on the base whose pullback is a coboundary represents an element of `(e)` -/
lemma image_of_pull (h : FullAcyc π a ε) (hε : ε ∈ cocycles R B 2) (n : ℕ)
    (y : Cochain R B (n+1)) (hy : y ∈ cocycles R B (n+1)) (w : Cochain R E n)
    (hw : d n w = pull π y) : cls y hy ∈ eulerImage (cls ε hε) (n+1) := by
  have hy' : d (n+1) y = 0 := hy
  have hc : Closed π a ε w y 0 := ⟨map_zero _, by rw [DT_zero, hy'], by rw [Psi_zero, hw]⟩
  cases n with
  | zero =>
    obtain ⟨y', -, -, e, -⟩ := h.1 w trivial y trivial 0 trivial hc
    have : cls y hy = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨y', e.symm⟩
    rw [this]; exact zero_mem _
  | succ n =>
    obtain ⟨w', -, y', -, x', -, -, e2, e3⟩ := h.2 n w trivial y trivial 0 trivial hc
    refine ⟨(-1 : R) ^ n • cls x' e3.symm, ?_⟩
    show cupH R B n 2 ((-1 : R) ^ n • cls x' e3.symm) (cls ε hε) = cls y hy
    rw [cupH_eq]
    refine (Submodule.Quotient.eq _).2 ⟨-y', ?_⟩
    show d (n+1) (-y') = cup (p := n) (q := 2) ((-1 : R) ^ n • x') ε - y
    rw [e2, DT, map_neg, cup_smul']; abel

/-- the map `coker e ⊕ ker e → H^*(E)` obtained from a section `s` -/
def glue (hda : d 1 a = pull π ε) (hε : ε ∈ cocycles R B 2) (n : ℕ)
    (s : eulerKer (cls ε hε) n →ₗ[R] Pairs ε n) :
    (Coker (cls ε hε) (n + 1) × eulerKer (cls ε hε) n) →ₗ[R] H R E (n + 1) :=
  LinearMap.coprod (fromCoker hda hε n) ((toH hda n).comp s)

lemma glue_apply (hda : d 1 a = pull π ε) (hε : ε ∈ cocycles R B 2) (n : ℕ)
    (s : eulerKer (cls ε hε) n →ₗ[R] Pairs ε n) (y : Cochain R B (n+1))
    (hy : y ∈ cocycles R B (n+1)) (x : eulerKer (cls ε hε) n) :
    glue hda hε n s (Submodule.Quotient.mk (cls y hy), x) =
      cls (pull π y) (pull_mem_cocycles π hy) + toH hda n (s x) :=
  (LinearMap.coprod_apply _ _ _).trans (congrArg (· + toH hda n (s x)) (pullH_cls π hy))

lemma glue_inj (hda : d 1 a = pull π ε) (hε : ε ∈ cocycles R B 2) (h : FullAcyc π a ε) (n : ℕ)
    (s : eulerKer (cls ε hε) n →ₗ[R] Pairs ε n) (hs' : ∀ x, toKer hε n (s x) = x) :
    Function.Injective (glue hda hε n s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨y, x⟩ hyx
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hy' : d (n+1) y = 0 := hy
  -- a primitive of the image
  have h1 : cls (pull π y + Psi π a (s x).1.1 (s x).1.2) (add_mem (pull_mem_cocycles π hy)
      (toH_mem hda (s x))) = 0 := (glue_apply hda hε n s y hy x).symm.trans hyx
  obtain ⟨w, hw⟩ := (cls_zero _ _).1 h1
  have hw' : d n w = Psi π a (y + (s x).1.1) (s x).1.2 :=
    hw.trans (funext fun σ => (add_assoc (_ : R) _ _).symm)
  have hc : Closed π a ε w (y + (s x).1.1) (s x).1.2 := by
    refine ⟨(s x).2.1, ?_, hw'⟩
    have h2 : DT ε (s x).1.1 (s x).1.2 = 0 := (s x).2.2
    rw [DT, map_add, hy', zero_add]; exact h2
  -- so the `ker e` component vanishes
  have hx0 : toKer hε n (s x) = 0 := by
    refine Subtype.ext ?_
    show cls (s x).1.2 (s x).2.1 = 0
    cases n with
    | zero =>
      obtain ⟨_, -, -, -, e⟩ := h.1 _ trivial _ trivial _ trivial hc
      exact (cls_zero0 _ _).2 e
    | succ m =>
      obtain ⟨_, -, _, -, x', -, -, -, e⟩ := h.2 m _ trivial _ trivial _ trivial hc
      exact (cls_zero _ _).2 ⟨x', e.symm⟩
  rw [hs'] at hx0
  subst hx0
  have h5 : d n w = pull π y := by
    rw [hw', map_zero]
    show Psi π a (y + 0) 0 = _
    rw [add_zero, Psi_zero]
  exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 (image_of_pull h hε n y hy w h5)) rfl

lemma exact_pair (hda : d 1 a = pull π ε) (hε : ε ∈ cocycles R B 2) (n : ℕ) (q : Pairs ε n)
    (h2 : toKer hε n q = 0) : ∃ y2, ∃ hy2 : y2 ∈ cocycles R B (n+1),
      toH hda n q = cls (pull π y2) (pull_mem_cocycles π hy2) := by
  obtain ⟨⟨y3, x3⟩, h31, h32⟩ := q
  have h4 : cls x3 h31 = 0 := congrArg Subtype.val h2
  have h32' : DT ε y3 x3 = 0 := h32
  cases n with
  | zero =>
    have h5 : x3 = 0 := (cls_zero0 _ _).1 h4
    subst h5
    exact ⟨y3, (DT_zero y3).symm.trans h32', cls_congr (Psi_zero y3) _ _⟩
  | succ m =>
    obtain ⟨ξ, hξ⟩ := (cls_zero _ _).1 h4
    subst hξ
    have hcy : d (m+2) (y3 - DT ε 0 ξ) = 0 := by
      have h6 := DT_DT (show d 2 ε = 0 from hε) 0 ξ
      have h7 := DT_sub ε y3 (DT ε 0 ξ) (d m ξ) (d m ξ)
      rw [h32', h6, sub_self, sub_zero, DT_zero] at h7
      exact h7
    refine ⟨y3 - DT ε 0 ξ, hcy, (Submodule.Quotient.eq _).2 ⟨Psi π a 0 ξ, ?_⟩⟩
    show d (m+1) (Psi π a 0 ξ) = Psi π a y3 (d m ξ) - pull π (y3 - DT ε 0 ξ)
    rw [d_Psi hda, Psi, Psi, pull_sub']; abel

lemma toH_onto (hda : d 1 a = pull π ε) (h : FullAcyc π a ε) (n : ℕ) :
    Function.Surjective (toH hda n) := by
  intro c
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hc' : d (n+1) c = 0 := hc
  obtain ⟨w', -, y', -, x', -, e1, e2, e3⟩ := h.2 n c trivial 0 trivial 0 trivial
    ⟨map_zero _, by rw [DT_zero, map_zero], by rw [Psi_zero, hc']; rfl⟩
  refine ⟨⟨(y', x'), e3.symm, e2.symm⟩, (Submodule.Quotient.eq _).2 ⟨w', ?_⟩⟩
  show d n w' = Psi π a y' x' - c
  rw [e1]; abel

lemma glue_surj (hda : d 1 a = pull π ε) (hε : ε ∈ cocycles R B 2) (h : FullAcyc π a ε) (n : ℕ)
    (s : eulerKer (cls ε hε) n →ₗ[R] Pairs ε n) (hs' : ∀ x, toKer hε n (s x) = x) :
    Function.Surjective (glue hda hε n s) := by
  intro c
  obtain ⟨p, rfl⟩ := toH_onto hda h n c
  have h2 : toKer hε n (p - s (toKer hε n p)) = 0 := by rw [map_sub, hs', sub_self]
  obtain ⟨y2, hy2, h3⟩ := exact_pair hda hε n _ h2
  refine ⟨(Submodule.Quotient.mk (cls y2 hy2), toKer hε n p), ?_⟩
  refine (glue_apply hda hε n s y2 hy2 _).trans ?_
  rw [← h3, ← map_add, sub_add_cancel]

/-- **Additive splitting**: if the cone is acyclic and `ker e` is projective in each degree, there is
an additive graded isomorphism `coker e ⊕ (ker e ⊗ α) ≅ H^*(E)`. -/
theorem splitting (hda : d 1 a = pull π ε) (hε : ε ∈ cocycles R B 2)
    (hinj : ∀ n (c : Cochain R B n), pull π c = 0 → c = 0) (h : FullAcyc π a ε)
    (hproj : ∀ n, Module.Projective R (eulerKer (cls ε hε) n)) :
    Nonempty (GradedIso E (cls ε hε)) := by
  have hz : Function.Bijective (pullH R π 0 : H R B 0 →ₗ[R] H R E 0) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      obtain ⟨⟨y, hy0⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have h1 : pull π y = 0 := (cls_zero0 (pull π y) (pull_mem_cocycles π hy0)).1
        ((pullH_cls π hy0).symm.trans hy)
      exact (cls_zero0 y hy0).2 (hinj 0 y h1)
    · intro w
      obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      have hw' : d 0 w = 0 := hw
      obtain ⟨y', -, e1, e2, -⟩ := h.1 w trivial 0 trivial 0 trivial
        ⟨map_zero _, by rw [DT_zero, map_zero], by rw [Psi_zero, hw']; rfl⟩
      subst e1
      exact ⟨cls y' e2.symm, pullH_cls (c := y') π e2.symm⟩
  have hs : ∀ n : ℕ, Nonempty ((Coker (cls ε hε) (n + 1) × eulerKer (cls ε hε) n) ≃ₗ[R]
      H R E (n + 1)) := by
    intro n
    have := hproj n
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (toKer hε n) LinearMap.id (toKer_surj hε n)
    have hs' : ∀ x, toKer hε n (s x) = x := fun x => LinearMap.congr_fun hs x
    exact ⟨LinearEquiv.ofBijective (glue hda hε n s)
      ⟨glue_inj hda hε h n s hs', glue_surj hda hε h n s hs'⟩⟩
  exact ⟨⟨(Submodule.quotEquivOfEqBot _ rfl).trans (LinearEquiv.ofBijective _ hz),
    fun n => (hs n).some⟩⟩

end splitting

/-! ### Cochains on `ℝ^m` are exact in positive degrees -/

section contractible

lemma vmap_sum {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (p : Simplex m) (i : Fin (n+1)) :
    (vmap f p).1 i = ∑ k with f k = i, p.1 k := by
  show (stdSimplex.map f p : Fin (n+1) → ℝ) i = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rfl

lemma vmap_inj {m n : ℕ} {f : Fin (m+1) → Fin (n+1)} (hf : Function.Injective f) (p : Simplex m)
    (k : Fin (m+1)) : (vmap f p).1 (f k) = p.1 k := by
  rw [vmap_sum]
  have : (Finset.univ.filter fun j => f j = f k) = {k} := by
    ext j; simp [hf.eq_iff]
  rw [this, Finset.sum_singleton]

lemma vmap_nr {m n : ℕ} {f : Fin (m+1) → Fin (n+1)} (p : Simplex m)
    (i : Fin (n+1)) (h : ∀ k, f k ≠ i) : (vmap f p).1 i = 0 := by
  rw [vmap_sum]
  have : (Finset.univ.filter fun j => f j = i) = ∅ := by
    ext j; simp [h j]
  rw [this, Finset.sum_empty]

lemma le_one' {n : ℕ} (p : Simplex n) (i : Fin (n+1)) : p.1 i ≤ 1 :=
  p.2.2 ▸ Finset.single_le_sum (fun j _ => p.2.1 j) (Finset.mem_univ i)

/-- projection from the first vertex -/
def cproj {n : ℕ} (p : Simplex (n+1)) : Simplex n :=
  if h : p.1 0 < 1 then
    ⟨fun i => p.1 i.succ / (1 - p.1 0), fun i => div_nonneg (p.2.1 _) (by linarith), by
      have h1 := p.2.2
      rw [Fin.sum_univ_succ] at h1
      rw [← Finset.sum_div, div_eq_one_iff_eq (by linarith)]
      linarith⟩
  else vx n 0

lemma cproj_apply {n : ℕ} (p : Simplex (n+1)) (h : p.1 0 < 1) (i : Fin (n+1)) :
    (cproj p).1 i = p.1 i.succ / (1 - p.1 0) := by
  rw [cproj, dif_pos h]

variable {m : ℕ}

/-- the cone with vertex `0` -/
def coneS {n : ℕ} (s : C(Simplex n, Fin m → ℝ)) : C(Simplex (n+1), Fin m → ℝ) :=
  ⟨fun p => (1 - p.1 0) • s (cproj p), by
    have c0 : ∀ i, Continuous fun p : Simplex (n+1) => p.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    rw [continuous_iff_continuousAt]
    intro p
    rcases lt_or_eq_of_le (le_one' p 0) with h | h
    · refine ((continuous_const.sub (c0 0)).continuousAt).smul
        (s.continuous.continuousAt.comp ?_)
      rw [Topology.IsInducing.subtypeVal.continuousAt_iff, continuousAt_pi]
      intro i
      have h1 : ContinuousAt (fun q : Simplex (n+1) => q.1 i.succ / (1 - q.1 0)) p :=
        ((c0 _).continuousAt).div ((continuous_const.sub (c0 0)).continuousAt) (by linarith)
      refine h1.congr ?_
      filter_upwards [(c0 0).continuousAt.eventually (gt_mem_nhds h)] with q hq
      exact (cproj_apply q hq i).symm
    · obtain ⟨M, hM⟩ := (isCompact_range s.continuous).isBounded.exists_norm_le
      have h0 : (1 - p.1 0) • s (cproj p) = 0 := by rw [h, sub_self, zero_smul]
      show Filter.Tendsto _ _ (nhds ((1 - p.1 0) • s (cproj p)))
      rw [h0]
      refine squeeze_zero_norm (a := fun q : Simplex (n+1) => (1 - q.1 0) * M) (fun q => ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg (by linarith [le_one' q 0])]
        exact mul_le_mul_of_nonneg_left (hM _ ⟨_, rfl⟩) (by linarith [le_one' q 0])
      · have h2 : Continuous fun q : Simplex (n+1) => (1 - q.1 0) * M :=
          (continuous_const.sub (c0 0)).mul continuous_const
        have h3 := h2.tendsto p
        rwa [h, sub_self, zero_mul] at h3⟩

lemma coneS_face0 {n : ℕ} (s : C(Simplex n, Fin m → ℝ)) :
    (coneS s).comp (vmap (Fin.succAbove 0)) = s := by
  ext1 p
  have h0 : (vmap (Fin.succAbove 0) p).1 0 = 0 := vmap_nr p 0 fun k => Fin.succAbove_ne 0 k
  have h1 : cproj (vmap (Fin.succAbove 0) p) = p := by
    refine Subtype.ext (funext fun i => ?_)
    rw [cproj_apply _ (by rw [h0]; exact zero_lt_one), h0, sub_zero, div_one]
    exact vmap_inj Fin.succAbove_right_injective p i
  show (1 - (vmap (Fin.succAbove 0) p).1 0) • s (cproj (vmap (Fin.succAbove 0) p)) = s p
  rw [h1, h0, sub_zero, one_smul]

lemma coneS_face_succ {n : ℕ} (s : C(Simplex (n+1), Fin m → ℝ)) (i : Fin (n+2)) :
    (coneS s).comp (vmap i.succ.succAbove) = coneS (s.comp (vmap i.succAbove)) := by
  ext1 p
  have hi : Function.Injective i.succ.succAbove := Fin.succAbove_right_injective
  have h0 : (vmap i.succ.succAbove p).1 0 = p.1 0 := by
    have := vmap_inj hi p 0
    rwa [Fin.succ_succAbove_zero] at this
  show (1 - (vmap i.succ.succAbove p).1 0) • s (cproj (vmap i.succ.succAbove p)) =
    (1 - p.1 0) • s (vmap i.succAbove (cproj p))
  rcases lt_or_eq_of_le (le_one' p 0) with h | h
  · have h1 : cproj (vmap i.succ.succAbove p) = vmap i.succAbove (cproj p) := by
      refine Subtype.ext (funext fun j => ?_)
      rw [cproj_apply _ (by rw [h0]; exact h), h0]
      by_cases hj : ∃ k, i.succAbove k = j
      · obtain ⟨k, rfl⟩ := hj
        rw [vmap_inj Fin.succAbove_right_injective, cproj_apply _ h, ← Fin.succ_succAbove_succ,
          vmap_inj hi]
      · have hj' : ∀ k, i.succAbove k ≠ j := fun k hk => hj ⟨k, hk⟩
        rw [vmap_nr _ _ hj', vmap_nr, zero_div]
        intro k hk
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
        · rw [Fin.succ_succAbove_zero] at hk
          exact (Fin.succ_ne_zero j) hk.symm
        · rw [Fin.succ_succAbove_succ] at hk
          exact hj' k (Fin.succ_injective _ hk)
    rw [h1, h0]
  · rw [h0, h, sub_self, zero_smul, zero_smul]

lemma contr {R : Type} [CommRing R] {n : ℕ} (c : Cochain R (Fin m → ℝ) (n+1))
    (h : d (n+1) c = 0) : ∃ w, d n w = c := by
  refine ⟨fun s => c (coneS s), funext fun s => ?_⟩
  have h1 : ∑ i : Fin (n+3), (-1 : R) ^ (i : ℕ) * c ((coneS s).comp (vmap i.succAbove)) = 0 :=
    congrFun h (coneS s)
  rw [Fin.sum_univ_succ, coneS_face0] at h1
  simp only [coneS_face_succ] at h1
  show ∑ i : Fin (n+2), (-1 : R) ^ (i : ℕ) * c (coneS (s.comp (vmap i.succAbove))) = c s
  have h2 : ∑ i : Fin (n+2), (-1 : R) ^ ((i.succ : Fin (n+3)) : ℕ) *
      c (coneS (s.comp (vmap i.succAbove))) =
      -∑ i : Fin (n+2), (-1 : R) ^ (i : ℕ) * c (coneS (s.comp (vmap i.succAbove))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ]; ring
  rw [h2] at h1
  simp only [Fin.val_zero, pow_zero, one_mul] at h1
  linear_combination -h1

end contractible

/-! ### Lifting simplices of the example to `ℝ^5` and `ℝ^4` -/

section lifting

abbrev V4 : Type := Fin 4 → ℝ
def pr : C(V, V4) := ⟨fun v i => v i.castSucc, by fun_prop⟩
def jj : C(V4, V) := ⟨fun w => ![w 0, w 1, w 2, w 3, 0], by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact continuous_apply 3
  · exact continuous_const⟩
def bV4 : C(V4, BB) := bV.comp jj

lemma bV4_pr : bV4.comp pr = bV := by ext1 v; rfl
lemma piE_qV : piE.comp qV = bV := by ext1 v; rfl
lemma pr_jj : pr.comp jj = ContinuousMap.id _ := by
  ext v i; fin_cases i <;> rfl

lemma pt_congr {X : Type} [TopologicalSpace X] (x y : C(X, 𝕋)) {b b' : X} {r r' : ℝ} {z z' : 𝕋}
    (h1 : b = b') (h2 : r = r') (h3 : z = z') : pt x y b r z = pt x y b' r' z' := by
  subst h1 h2 h3; rfl

lemma pt_eta {X : Type} [TopologicalSpace X] (x y : C(X, 𝕋)) (u : Tot x y) (r : ℝ)
    (hr : (r : 𝕋) = x u.1) : pt x y u.1 r (zt x y u r) = u := by
  have h : zt x y u r + act (cr x y u.1) r (y u.1) = u.2 := by
    rw [zt, add_assoc, act_add (coe_cr x y u.1 |>.trans hr.symm) (hr.trans (coe_cr x y u.1).symm),
      act_self, add_zero]
  exact congrArg (fun q : 𝕋 => (⟨u.1, q⟩ : Tot x y)) h

lemma liftE {n : ℕ} (τ : C(Simplex n, EE)) : ∃ s : C(Simplex n, V), qV.comp s = τ := by
  obtain ⟨⟨r, t, z⟩, h⟩ := exL xB tB τ
  obtain ⟨⟨r', Y, Z⟩, h'⟩ := exL fstT sndT (toP.comp (piE.comp τ))
  dsimp only at h h'
  obtain ⟨N, hN⟩ := lift_uniq r r' (fun p => (h p).1.trans (h' p).1.symm)
  let s : C(Simplex n, V) := ⟨fun p => ![r p, Y p, Z p + N * Y p, t p, z p], by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact r.continuous
    · exact Y.continuous
    · exact Z.continuous.add (continuous_const.mul Y.continuous)
    · exact t.continuous
    · exact z.continuous⟩
  refine ⟨s, ?_⟩
  ext1 p
  have hP : pV (s p) = (toP.comp (piE.comp τ)) p := by
    rw [← pt_eta fstT sndT ((toP.comp (piE.comp τ)) p) (r p) (h p).1]
    refine pt_congr fstT sndT (Prod.ext (h p).1 (h' p).2.1) rfl ?_
    rw [hN p, zt_add _ _ _ _ (h' p).1, ← (h' p).2.2, ← (h' p).2.1]
    show ((Z p + N * Y p : ℝ) : 𝕋) = _
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  have hB : bV (s p) = piE (τ p) := Prod.ext hP (h p).2.1
  rw [← pt_eta xB tB (τ p) (r p) (h p).1]
  exact pt_congr xB tB hB rfl (h p).2.2

lemma liftB {n : ℕ} (σ : C(Simplex n, BB)) : ∃ s : C(Simplex n, V4), bV4.comp s = σ := by
  obtain ⟨r, hr⟩ := liftAC (xB.comp σ)
  obtain ⟨s, hs⟩ := liftE (mkT xB tB σ r hr 0)
  refine ⟨pr.comp s, ?_⟩
  rw [← ContinuousMap.comp_assoc, bV4_pr, ← piE_qV, ContinuousMap.comp_assoc, hs]
  ext1 p; rfl

lemma coe_mul_int (a : ℝ) (l : ℤ) : ((l * a : ℝ) : 𝕋) = l • (a : 𝕋) := by
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

/-- two lifts of a simplex of the base differ by a deck transformation -/
lemma uniqB {n : ℕ} (s s' : C(Simplex n, V)) (h : bV.comp s = bV.comp s') :
    ∃ l m k o : ℤ, ∀ p, Gb l m k o (s p) (s' p) := by
  have h' : ∀ p, bV (s p) = bV (s' p) := fun p => congrArg (fun g : C(Simplex n, BB) => g p) h
  obtain ⟨l, hl⟩ := lift_uniq ((co 0).comp s') ((co 0).comp s)
    (fun p => (congrArg xB (h' p)).symm)
  obtain ⟨m, hm⟩ := lift_uniq ((co 1).comp s') ((co 1).comp s)
    (fun p => (congrArg yB (h' p)).symm)
  obtain ⟨o, ho⟩ := lift_uniq ((co 3).comp s') ((co 3).comp s)
    (fun p => (congrArg tB (h' p)).symm)
  have hl' : ∀ p, s' p 0 = s p 0 + l := hl
  have key : ∀ v : V, zt fstT sndT (pV v) (v 0) = ((v 2 : ℝ) : 𝕋) := fun v =>
    zt_mkT fstT sndT _ (co 0) (fun _ => rfl) (cc 2) v
  obtain ⟨k, hk⟩ := lift_uniq ((co 2).comp s') ((co 2).comp s + (l : ℝ) • (co 1).comp s) (fun p => by
    have h1 : pV (s p) = pV (s' p) := congrArg toP (h' p)
    have h2 := key (s' p)
    rw [hl' p, ← h1, zt_add _ _ _ _ rfl, key] at h2
    show ((s' p 2 : ℝ) : 𝕋) = ((s p 2 + l * s p 1 : ℝ) : 𝕋)
    rw [← h2, AddCircle.coe_add, coe_mul_int]
    rfl)
  refine ⟨l, m, k, o, fun p => ⟨hl p, hm p, ?_, ho p⟩⟩
  have h3 : s' p 2 = s p 2 + l * s p 1 + k := hk p
  rw [h3]; ring

lemma uniqE {n : ℕ} (s s' : C(Simplex n, V)) (h : qV.comp s = qV.comp s') :
    ∃ l m k o u : ℤ, ∀ p, Ge l m k o u (s p) (s' p) := by
  have h' : ∀ p, qV (s p) = qV (s' p) := fun p => congrArg (fun g : C(Simplex n, EE) => g p) h
  obtain ⟨l, m, k, o, hb⟩ := uniqB s s' (by
    rw [← piE_qV, ContinuousMap.comp_assoc, h, ContinuousMap.comp_assoc])
  have key : ∀ v : V, zt xB tB (qV v) (v 0) = ((v 4 : ℝ) : 𝕋) := fun v =>
    zt_mkT xB tB _ (co 0) (fun _ => rfl) (cc 4) v
  obtain ⟨u, hu⟩ := lift_uniq ((co 4).comp s') ((co 4).comp s + (l : ℝ) • (co 3).comp s) (fun p => by
    have h2 := key (s' p)
    rw [(hb p).1, ← h' p, zt_add _ _ _ _ rfl, key] at h2
    show ((s' p 4 : ℝ) : 𝕋) = ((s p 4 + l * s p 3 : ℝ) : 𝕋)
    rw [← h2, AddCircle.coe_add, coe_mul_int]
    rfl)
  refine ⟨l, m, k, o, u, fun p => ⟨hb p, ?_⟩⟩
  have h3 : s' p 4 = s p 4 + l * s p 3 + u := hu p
  rw [h3]; ring

end lifting

/-! ### Acyclicity of the cone for the example -/

section gysin

/-! #### One generator -/

section one
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

/-- Relation between a new generator `t` and an old one `h`: they commute, possibly up to an old
generator `z` that commutes with `t`. -/
def Rel (P : C(X, X) → Prop) (t h : C(X, X)) : Prop :=
  t.comp h = h.comp t ∨ ∃ z, P z ∧ t.comp z = z.comp t ∧ t.comp h = z.comp (h.comp t)

lemma pres_one (P : C(X, X) → Prop) (t : C(X, X)) (hP : ∀ h, P h → Rel P t h) {n : ℕ}
    (c : Cochain R X n) (hc : ∀ h, P h → pull h c = c) (h : C(X, X)) (hh : P h) :
    pull h (pull t c) = pull t c := by
  funext σ
  have e : ∀ h, P h → ∀ σ, c (h.comp σ) = c σ := fun h hh σ => congrFun (hc h hh) σ
  show c (t.comp (h.comp σ)) = c (t.comp σ)
  rw [← ContinuousMap.comp_assoc]
  rcases hP h hh with h1 | ⟨z, hz, -, h1⟩
  · rw [h1, ContinuousMap.comp_assoc, e h hh]
  · rw [h1, ContinuousMap.comp_assoc, e z hz, ContinuousMap.comp_assoc, e h hh]

lemma surj_one (P : C(X, X) → Prop) (t t' : C(X, X)) (h1 : t.comp t' = ContinuousMap.id X)
    (h2 : t'.comp t = ContinuousMap.id X) (hP : ∀ h, P h → Rel P t h) (ν : X → ℤ)
    (hν : ∀ x, ν (t x) = ν x + 1) (hνP : ∀ h, P h → ∀ x, ν (h x) = ν x) {n : ℕ}
    (c : Cochain R X n) (hc : ∀ h, P h → pull h c = c) :
    ∃ c' : Cochain R X n, (∀ h, P h → pull h c' = c') ∧ pull t c' - c' = c := by
  let T : C(Simplex n, X) ≃ C(Simplex n, X) :=
    { toFun := fun s => t.comp s
      invFun := fun s => t'.comp s
      left_inv := fun s => by
        show t'.comp (t.comp s) = s
        rw [← ContinuousMap.comp_assoc, h2, ContinuousMap.id_comp]
      right_inv := fun s => by
        show t.comp (t'.comp s) = s
        rw [← ContinuousMap.comp_assoc, h1, ContinuousMap.id_comp] }
  obtain ⟨g, hg, hsym⟩ := solve T (fun s => ν (s (vx n 0))) (fun s => hν _) c
  have hcomm : ∀ h, P h → t.comp h = h.comp t → ∀ s, g (h.comp s) = g s := fun h hh e =>
    hsym (fun s => h.comp s) (fun s => hνP h hh _) (fun s => congrFun (hc h hh) s) (fun s => by
      show g (h.comp (t.comp s)) = g (t.comp (h.comp s))
      rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, e])
  refine ⟨g, fun h hh => funext fun s => ?_, funext hg⟩
  rcases hP h hh with e | ⟨z, hz, ez, e⟩
  · exact hcomm h hh e s
  · refine hsym (fun s => h.comp s) (fun s => hνP h hh _) (fun s => congrFun (hc h hh) s)
      (fun s => ?_) s
    show g (h.comp (t.comp s)) = g (t.comp (h.comp s))
    have e2 : t.comp (h.comp s) = z.comp (h.comp (t.comp s)) := by
      rw [← ContinuousMap.comp_assoc, e]; rfl
    rw [e2, hcomm z hz ez]

lemma pull_zpow (φ : ℤ → C(X, X)) (h0 : φ 0 = ContinuousMap.id X)
    (h1 : ∀ i j, φ (i + j) = (φ i).comp (φ j)) {n : ℕ} (c : Cochain R X n)
    (hc : pull (φ 1) c = c) (i : ℤ) : pull (φ i) c = c := by
  have comp : ∀ i j, pull (φ i) c = c → pull (φ j) c = c → pull (φ (i + j)) c = c := by
    intro i j hi hj
    have : pull (φ (i + j)) c = pull (φ j) (pull (φ i) c) := by rw [h1]; rfl
    rw [this, hi, hj]
  have hid : pull (φ 0) c = c := by rw [h0]; rfl
  have hm : pull (φ (-1)) c = c := by
    have : pull (φ (1 + -1)) c = pull (φ (-1)) (pull (φ 1) c) := by rw [h1]; rfl
    rw [hc] at this
    rw [← this]; exact hid
  induction i using Int.induction_on with
  | zero => exact hid
  | succ i ih => exact comp _ _ ih hc
  | pred i ih => exact comp _ _ ih hm

end one

/-! #### The discrete group acting on `ℝ^5` and `ℝ^4` -/

def gE (l m k o u : ℤ) : C(V, V) :=
  ⟨fun v => ![v 0 + l, v 1 + m, v 2 + k + l * v 1, v 3 + o, v 4 + u + l * v 3], by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).add continuous_const
    · exact (continuous_apply 1).add continuous_const
    · exact ((continuous_apply 2).add continuous_const).add
        (continuous_const.mul (continuous_apply 1))
    · exact (continuous_apply 3).add continuous_const
    · exact ((continuous_apply 4).add continuous_const).add
        (continuous_const.mul (continuous_apply 3))⟩

def gB (l m k o : ℤ) : C(V4, V4) :=
  ⟨fun v => ![v 0 + l, v 1 + m, v 2 + k + l * v 1, v 3 + o], by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).add continuous_const
    · exact (continuous_apply 1).add continuous_const
    · exact ((continuous_apply 2).add continuous_const).add
        (continuous_const.mul (continuous_apply 1))
    · exact (continuous_apply 3).add continuous_const⟩

lemma gE_comp (l m k o u l' m' k' o' u' : ℤ) : (gE l m k o u).comp (gE l' m' k' o' u') =
    gE (l + l') (m + m') (k + k' + l * m') (o + o') (u + u' + l * o') := by
  ext v i
  fin_cases i
  · show v 0 + l' + l = v 0 + ((l + l' : ℤ) : ℝ)
    push_cast; ring
  · show v 1 + m' + m = v 1 + ((m + m' : ℤ) : ℝ)
    push_cast; ring
  · show v 2 + k' + l' * v 1 + k + l * (v 1 + m') =
      v 2 + ((k + k' + l * m' : ℤ) : ℝ) + ((l + l' : ℤ) : ℝ) * v 1
    push_cast; ring
  · show v 3 + o' + o = v 3 + ((o + o' : ℤ) : ℝ)
    push_cast; ring
  · show v 4 + u' + l' * v 3 + u + l * (v 3 + o') =
      v 4 + ((u + u' + l * o' : ℤ) : ℝ) + ((l + l' : ℤ) : ℝ) * v 3
    push_cast; ring

lemma gB_comp (l m k o l' m' k' o' : ℤ) : (gB l m k o).comp (gB l' m' k' o') =
    gB (l + l') (m + m') (k + k' + l * m') (o + o') := by
  ext v i
  fin_cases i
  · show v 0 + l' + l = v 0 + ((l + l' : ℤ) : ℝ)
    push_cast; ring
  · show v 1 + m' + m = v 1 + ((m + m' : ℤ) : ℝ)
    push_cast; ring
  · show v 2 + k' + l' * v 1 + k + l * (v 1 + m') =
      v 2 + ((k + k' + l * m' : ℤ) : ℝ) + ((l + l' : ℤ) : ℝ) * v 1
    push_cast; ring
  · show v 3 + o' + o = v 3 + ((o + o' : ℤ) : ℝ)
    push_cast; ring

lemma gE_zero : gE 0 0 0 0 0 = ContinuousMap.id V := by
  ext v i
  fin_cases i
  · show v 0 + ((0 : ℤ) : ℝ) = v 0
    simp
  · show v 1 + ((0 : ℤ) : ℝ) = v 1
    simp
  · show v 2 + ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * v 1 = v 2
    simp
  · show v 3 + ((0 : ℤ) : ℝ) = v 3
    simp
  · show v 4 + ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * v 3 = v 4
    simp

lemma gB_zero : gB 0 0 0 0 = ContinuousMap.id V4 := by
  ext v i
  fin_cases i
  · show v 0 + ((0 : ℤ) : ℝ) = v 0
    simp
  · show v 1 + ((0 : ℤ) : ℝ) = v 1
    simp
  · show v 2 + ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * v 1 = v 2
    simp
  · show v 3 + ((0 : ℤ) : ℝ) = v 3
    simp

lemma pr_gE (l m k o u : ℤ) : pr.comp (gE l m k o u) = (gB l m k o).comp pr := by
  ext v i; fin_cases i <;> rfl

lemma bV_gE (l m k o u : ℤ) : bV.comp (gE l m k o u) = bV := by
  ext1 v
  refine bV_eq l rfl ?_ ?_ ?_
  · exact coe_add_int _ _
  · exact coe_lin _ _ _ _
  · exact coe_add_int _ _

lemma qV_gE (l m k o u : ℤ) : qV.comp (gE l m k o u) = qV := by
  ext1 v
  refine qV_eq l rfl ?_ ?_ ?_ ?_
  · exact coe_add_int _ _
  · exact coe_lin _ _ _ _
  · exact coe_add_int _ _
  · exact coe_lin _ _ _ _

lemma bV4_gB (l m k o : ℤ) : bV4.comp (gB l m k o) = bV4 := by
  have h : (bV4.comp (gB l m k o)).comp pr = bV4.comp pr := by
    rw [ContinuousMap.comp_assoc, ← pr_gE l m k o 0, ← ContinuousMap.comp_assoc, bV4_pr, bV_gE]
  have h2 := congrArg (fun g : C(V, BB) => g.comp jj) h
  simp only [ContinuousMap.comp_assoc, pr_jj, ContinuousMap.comp_id] at h2
  exact h2

section coefficients
variable (R : Type) [CommRing R]

def aV : Cochain R V 1 := pull qV (aa R)
def eV : Cochain R V4 2 := pull bV4 (eps R)

lemma daV : d 1 (aV R) = pull pr (eV R) := by
  rw [aV, d_pull, daa]; rfl

lemma deV : d 2 (eV R) = 0 := by
  rw [eV, d_pull, deps]; rfl

variable {R} in
lemma pr_inj {n : ℕ} (c : Cochain R V4 n) (h : pull pr c = 0) : c = 0 := by
  funext σ
  have h1 := congrFun h (jj.comp σ)
  have h2 : pr.comp (jj.comp σ) = σ := by
    rw [← ContinuousMap.comp_assoc, pr_jj, ContinuousMap.id_comp]
  rw [← h2]; exact h1

/-- the generators, acting on `ℝ^5 → ℝ^4` -/
def mv (l m k o u : ℤ) : Mv pr (aV R) (eV R) where
  f := gE l m k o u
  g := gB l m k o
  comm := pr_gE l m k o u
  ha := by
    show pull (qV.comp (gE l m k o u)) (aa R) = _
    rw [qV_gE]; rfl
  hε := by
    show pull (bV4.comp (gB l m k o)) (eps R) = _
    rw [bV4_gB]; rfl

/-! #### The base case: the trivial bundle over `ℝ^4` -/

/-- the fibre coordinate, `(u - 1) zV = 1` -/
def zV : Cochain R V 0 := fun s => (kk (s (vx 0 0) 0) (s (vx 0 0) 3) (s (vx 0 0) 4) : R)
/-- a primitive of the Euler cocycle on `ℝ^4` -/
def nV : Cochain R V4 1 := fun s =>
  ((-(⌊s (vx 1 0) 0⌋ * (⌊s (vx 1 1) 3⌋ - ⌊s (vx 1 0) 3⌋)) : ℤ) : R)

lemma aV_eq : aV R = d 0 (zV R) + pull pr (nV R) := by
  funext s
  have h := ZI_eq xB tB (qV.comp s) ((co 0).comp s) ((co 3).comp s) ((co 4).comp s)
    (fun t => ⟨rfl, rfl, (zt_mkT xB tB bV (co 0) (fun _ => rfl) (cc 4) (s t)).symm⟩)
  have h1 : aV R s = ((ZI xB tB (qV.comp s) : ℤ) : R) := rfl
  rw [h1, h, Pi.add_apply, d0_apply]
  simp only [zV, ContinuousMap.comp_apply, vmap_vx]
  show ((kk (s (vx 1 1) 0) (s (vx 1 1) 3) (s (vx 1 1) 4)
    - kk (s (vx 1 0) 0) (s (vx 1 0) 3) (s (vx 1 0) 4)
    - ⌊s (vx 1 0) 0⌋ * (⌊s (vx 1 1) 3⌋ - ⌊s (vx 1 0) 3⌋) : ℤ) : R) =
    ((kk (s (vx 1 1) 0) (s (vx 1 1) 3) (s (vx 1 1) 4) : ℤ) : R)
    - ((kk (s (vx 1 0) 0) (s (vx 1 0) 3) (s (vx 1 0) 4) : ℤ) : R) +
    ((-(⌊s (vx 1 0) 0⌋ * (⌊s (vx 1 1) 3⌋ - ⌊s (vx 1 0) 3⌋)) : ℤ) : R)
  push_cast; ring

lemma dnV : d 1 (nV R) = eV R := by
  refine sub_eq_zero.1 (pr_inj _ ?_)
  have h := daV R
  rw [aV_eq, map_add, dd, zero_add, d_pull] at h
  rw [pull_sub', h, sub_self]

lemma zV_u : pull (gE 0 0 0 0 1) (zV R) - zV R = fun _ => 1 := by
  funext s
  have h := kk_shift (s (vx 0 0) 0) (s (vx 0 0) 3) (s (vx 0 0) 4) 0 0 1
  have h2 : pull (gE 0 0 0 0 1) (zV R) s = ((kk (s (vx 0 0) 0 + ((0:ℤ):ℝ))
    (s (vx 0 0) 3 + ((0:ℤ):ℝ)) (s (vx 0 0) 4 + ((1:ℤ):ℝ) + ((0:ℤ):ℝ) * s (vx 0 0) 3) : ℤ) : R) := rfl
  have h3 : s (vx 0 0) 4 + ((1:ℤ):ℝ) + ((0:ℤ):ℝ) * s (vx 0 0) 3 =
    s (vx 0 0) 4 + ((0:ℤ):ℝ) * s (vx 0 0) 3 + ((1:ℤ):ℝ) := by ring
  rw [Pi.sub_apply, h2, h3, h]
  simp [zV]

variable {R}

lemma const0 {X : Type} [TopologicalSpace X] (q : C(V, X)) (hq : ∀ b, ∃ v, q v = b)
    (c : Cochain R X 0) (hc : d 0 c = 0) : ∃ r : R, c = fun _ => r := by
  obtain ⟨r, hr⟩ := h0_const q hq c hc
  exact ⟨r, funext hr⟩

lemma pr_surj (w : V4) : ∃ v, pr v = w := ⟨jj w, congrArg (fun g : C(V4, V4) => g w) pr_jj⟩

lemma d_const {X : Type} [TopologicalSpace X] (r : R) : d 0 (fun _ => r : Cochain R X 0) = 0 := by
  funext σ
  rw [d0_apply]; exact sub_self r

lemma cup_const {X : Type} [TopologicalSpace X] {q : ℕ} (r : R) (g : Cochain R X q) :
    (cup (p := 0) (q := q) (fun _ => r) g : Cochain R X (0 + q)) =
      fun σ => r * g (σ.comp (vmap (Fin.natAdd 0))) := rfl

lemma cup_const1 {X : Type} [TopologicalSpace X] (r : R) (g : Cochain R X 1) :
    cup (p := 0) (q := 1) (fun _ => r) g = r • g := by
  funext σ
  show r * g (σ.comp (vmap (Fin.natAdd 0))) = r * g σ
  have h : (Fin.natAdd 0 : Fin 2 → Fin (0 + 2)) = id := by funext i; ext; simp
  have h2 : σ.comp (vmap (Fin.natAdd 0)) = σ := (congrArg (fun f => σ.comp (vmap f)) h).trans
    (comp_vmap_id σ)
  rw [h2]

lemma cup_const2 {X : Type} [TopologicalSpace X] (r : R) (g : Cochain R X 2) :
    cup (p := 0) (q := 2) (fun _ => r) g = r • g := by
  funext σ
  show r * g (σ.comp (vmap (Fin.natAdd 0))) = r * g σ
  have h : (Fin.natAdd 0 : Fin 3 → Fin (0 + 3)) = id := by funext i; ext; simp
  have h2 : σ.comp (vmap (Fin.natAdd 0)) = σ := (congrArg (fun f => σ.comp (vmap f)) h).trans
    (comp_vmap_id σ)
  rw [h2]

lemma memE_u {n : ℕ} (c : Cochain R V n) :
    c ∈ InvE [mv R 0 0 0 0 1] n ↔ pull (gE 0 0 0 0 1) c = c :=
  mem_consE.trans ⟨fun h => h.1, fun h => ⟨h, fun _ hm => by simp at hm⟩⟩

lemma memB_u {n : ℕ} (c : Cochain R V4 n) : c ∈ InvB [mv R 0 0 0 0 1] n := by
  refine mem_consB.2 ⟨?_, fun _ hm => by simp at hm⟩
  show pull (gB 0 0 0 0) c = c
  rw [gB_zero]; rfl

lemma rel_of_comm {X : Type} [TopologicalSpace X] {P : C(X, X) → Prop} {t h : C(X, X)}
    (e : t.comp h = h.comp t) : Rel P t h := Or.inl e

/-- solving `(u - 1) c' = c` -/
lemma surj_u {n : ℕ} (c : Cochain R V n) : ∃ c' : Cochain R V n, pull (gE 0 0 0 0 1) c' - c' = c := by
  obtain ⟨c', -, h⟩ := surj_one (R := R) (fun _ => False) (gE 0 0 0 0 1) (gE 0 0 0 0 (-1))
    (by rw [gE_comp]; exact gE_zero) (by rw [gE_comp]; exact gE_zero) (fun _ h => h.elim)
    (fun v => ⌊v 4⌋) (fun v => by
      show ⌊v 4 + ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * v 3⌋ = _
      rw [Int.cast_zero, zero_mul, add_zero, Int.floor_add_intCast]) (fun _ h => h.elim) c
    (fun _ h => h.elim)
  exact ⟨c', h⟩

lemma base_acyc : Acyc pr (aV R) (eV R) (InvE [mv R 0 0 0 0 1]) (InvB [mv R 0 0 0 0 1]) := by
  constructor
  · rintro w hw y - x - ⟨h1, h2, h3⟩
    rw [memE_u] at hw
    obtain ⟨r, rfl⟩ := const0 pr pr_surj x h1
    -- `y + r nV` is closed, hence exact
    have h4 : d 1 (y + r • nV R) = 0 := by
      rw [DT, cup_const2, pow_zero, one_smul] at h2
      rw [map_add, map_smul, dnV]; exact h2
    obtain ⟨y1, hy1⟩ := contr _ h4
    have h5 : d 0 (w - pull pr y1 - r • zV R) = 0 := by
      have e1 : pull pr (fun _ => r : Cochain R V4 0) = fun _ => r := rfl
      rw [map_sub, map_sub, h3, Psi, e1, cup_const1, aV_eq, d_pull, hy1, map_smul, pull_add',
        pull_smul', smul_add]
      abel
    obtain ⟨s, hs⟩ := const0 (ContinuousMap.id V) (fun b => ⟨b, rfl⟩) _ h5
    have h6 : pull (gE 0 0 0 0 1) (w - pull pr y1 - r • zV R) = w - pull pr y1 - r • zV R := by
      rw [hs]; rfl
    have e2 : pull (gE 0 0 0 0 1) (pull pr y1) = pull pr y1 :=
      (pull_pi (mv R 0 0 0 0 1) y1).trans (congrArg (pull pr) ((mem_consB.1 (memB_u y1)).1))
    have h7 : r • (pull (gE 0 0 0 0 1) (zV R) - zV R) = 0 := by
      rw [pull_sub', pull_sub', pull_smul', hw, e2] at h6
      rw [smul_sub]
      have := sub_eq_zero.2 h6
      rw [← neg_eq_zero, ← this]; abel
    have hr : r = 0 := by
      rw [zV_u] at h7
      have := congrFun h7 (ContinuousMap.const _ 0)
      have h8 : r * 1 = 0 := this
      rwa [mul_one] at h8
    subst hr
    refine ⟨y1 + fun _ => s, memB_u _, ?_, ?_, rfl⟩
    · rw [zero_smul, sub_zero, sub_eq_iff_eq_add] at hs
      rw [hs, pull_add', add_comm]; rfl
    · rw [map_add, d_const, add_zero, hy1, zero_smul, add_zero]
  · rintro n w hw y - x - ⟨h1, h2, h3⟩
    rw [memE_u] at hw
    obtain ⟨x', hx'⟩ := contr x h1
    have h4 : d (n+2) (y - (-1 : R) ^ n • cup (p := n) (q := 2) x' (eV R)) = 0 := by
      rw [DT, pow_succ] at h2
      rw [map_sub, map_smul, d_cup2, deV, cup_zero', smul_zero, add_zero, hx', ← h2]
      module
    obtain ⟨y', hy'⟩ := contr _ h4
    have hy2 : y = DT (eV R) y' x' := by rw [DT, hy']; abel
    -- the remaining closed cochain on `ℝ^5`
    have h5 : d (n+1) (Psi pr (aV R) y' x' - w) = 0 := by
      rw [map_sub, d_Psi (daV R), ← hy2, hx', h3, sub_self]
    obtain ⟨w1, hw1⟩ := contr _ h5
    have hPsi : ∀ (y : Cochain R V4 (n+1)) (x : Cochain R V4 n),
        pull (gE 0 0 0 0 1) (Psi pr (aV R) y x) = Psi pr (aV R) y x := fun y x =>
      (pull_Psi (mv R 0 0 0 0 1) y x).trans (by
        rw [(mem_consB.1 (memB_u y)).1, (mem_consB.1 (memB_u x)).1])
    have h6 : d n (pull (gE 0 0 0 0 1) w1 - w1) = 0 := by
      rw [map_sub, d_pull, hw1, pull_sub', hPsi, hw, sub_self]
    have hw3 : w = Psi pr (aV R) y' x' - d n w1 := by rw [hw1]; abel
    cases n with
    | zero =>
      obtain ⟨r, hr⟩ := const0 (ContinuousMap.id V) (fun b => ⟨b, rfl⟩) _ h6
      refine ⟨w1 - r • zV R, (memE_u _).2 ?_, y' + r • nV R, memB_u _, x' - fun _ => r, memB_u _,
        ?_, ?_, ?_⟩
      · have h7 : r • (pull (gE 0 0 0 0 1) (zV R) - zV R) = fun _ => r := by
          rw [zV_u]; funext _; exact mul_one r
        rw [pull_sub', pull_smul', sub_eq_sub_iff_sub_eq_sub, hr, ← smul_sub, h7]
      · have e1 : Psi pr (aV R) (y' + r • nV R) (x' - fun _ => r) =
            Psi pr (aV R) y' x' - r • d 0 (zV R) := by
          have e2 := Psi_sub pr (aV R) y' (-(r • nV R)) x' (fun _ => r)
          rw [sub_neg_eq_add] at e2
          have e3 : pull pr (fun _ => r : Cochain R V4 0) = fun _ => r := rfl
          have e4 : pull pr (-(r • nV R)) = -(r • pull pr (nV R)) := rfl
          rw [e2, Psi, Psi, e3, cup_const1, e4]
          nth_rewrite 2 [aV_eq]
          rw [smul_add]; abel
        rw [e1, map_sub, map_smul, hw3]; abel
      · have e2 := DT_sub (eV R) y' (-(r • nV R)) x' (fun _ => r)
        rw [sub_neg_eq_add] at e2
        rw [e2, hy2, DT, DT, cup_const2, map_neg, map_smul, dnV, pow_zero, one_smul]
        simp
      · rw [map_sub, d_const, sub_zero, hx']
    | succ m =>
      obtain ⟨v, hv⟩ := contr _ h6
      obtain ⟨v', hv'⟩ := surj_u v
      refine ⟨w1 - d m v', (memE_u _).2 ?_, y', memB_u _, x', memB_u _, ?_, hy2, hx'.symm⟩
      · rw [pull_sub', ← d_pull, sub_eq_sub_iff_sub_eq_sub, ← hv, ← hv', map_sub]
      · rw [map_sub, dd, sub_zero]; exact hw3

/-! #### The four remaining generators -/

/-- criterion for `Step` -/
lemma mkStep (t t' : Mv pr (aV R) (eV R)) (L : List (Mv pr (aV R) (eV R)))
    (h1 : t.f.comp t'.f = ContinuousMap.id V) (h2 : t'.f.comp t.f = ContinuousMap.id V)
    (h3 : t.g.comp t'.g = ContinuousMap.id V4) (h4 : t'.g.comp t.g = ContinuousMap.id V4)
    (i : Fin 4) (hi : ∀ v, ⌊t.g v i⌋ = ⌊v i⌋ + 1) (hL : ∀ h ∈ L, ∀ v, ⌊h.g v i⌋ = ⌊v i⌋)
    (hc : ∀ h ∈ L, (t.f.comp h.f = h.f.comp t.f ∧ t.g.comp h.g = h.g.comp t.g) ∨
      ∃ z ∈ L, (t.f.comp z.f = z.f.comp t.f ∧ t.g.comp z.g = z.g.comp t.g) ∧
        (t.f.comp h.f = z.f.comp (h.f.comp t.f) ∧ t.g.comp h.g = z.g.comp (h.g.comp t.g))) :
    Step t L := by
  have rE : ∀ f, (∃ h ∈ L, h.f = f) → Rel (fun f => ∃ h ∈ L, h.f = f) t.f f := by
    rintro _ ⟨h, hh, rfl⟩
    rcases hc h hh with h5 | ⟨z, hz, h5, h6⟩
    · exact Or.inl h5.1
    · exact Or.inr ⟨z.f, ⟨z, hz, rfl⟩, h5.1, h6.1⟩
  have rB : ∀ f, (∃ h ∈ L, h.g = f) → Rel (fun f => ∃ h ∈ L, h.g = f) t.g f := by
    rintro _ ⟨h, hh, rfl⟩
    rcases hc h hh with h5 | ⟨z, hz, h5, h6⟩
    · exact Or.inl h5.2
    · exact Or.inr ⟨z.g, ⟨z, hz, rfl⟩, h5.2, h6.2⟩
  have cm : ∀ (h : Mv pr (aV R) (eV R)) v, pr (h.f v) = h.g (pr v) := fun h v =>
    congrArg (fun f : C(V, V4) => f v) h.comm
  constructor
  · intro n c hcL m hm
    exact pres_one _ t.f rE c (fun f ⟨h, hh, e⟩ => e ▸ hcL h hh) m.f ⟨m, hm, rfl⟩
  · intro n c hcL m hm
    exact pres_one _ t.g rB c (fun f ⟨h, hh, e⟩ => e ▸ hcL h hh) m.g ⟨m, hm, rfl⟩
  · intro n c hcL
    obtain ⟨c', e1, e2⟩ := surj_one _ t.f t'.f h1 h2 rE (fun v => ⌊pr v i⌋)
      (fun v => by rw [cm]; exact hi _)
      (by rintro _ ⟨h, hh, rfl⟩ v; rw [cm]; exact hL h hh _) c (fun f ⟨h, hh, e⟩ => e ▸ hcL h hh)
    exact ⟨c', fun m hm => e1 m.f ⟨m, hm, rfl⟩, e2⟩
  · intro n c hcL
    obtain ⟨c', e1, e2⟩ := surj_one _ t.g t'.g h3 h4 rB (fun v => ⌊v i⌋) hi
      (by rintro _ ⟨h, hh, rfl⟩ v; exact hL h hh _) c (fun f ⟨h, hh, e⟩ => e ▸ hcL h hh)
    exact ⟨c', fun m hm => e1 m.g ⟨m, hm, rfl⟩, e2⟩

variable (R) in
/-- all five generators -/
def gens : List (Mv pr (aV R) (eV R)) :=
  [mv R 1 0 0 0 0, mv R 0 1 0 0 0, mv R 0 0 0 1 0, mv R 0 0 1 0 0, mv R 0 0 0 0 1]

lemma fl_zero (v : V4) (l m k o : ℤ) (i : Fin 4) (h : gB l m k o v i = v i) :
    ⌊gB l m k o v i⌋ = ⌊v i⌋ := by rw [h]

lemma all_acyc : Acyc pr (aV R) (eV R) (InvE (gens R)) (InvB (gens R)) := by
  have go := @Acyc.step R _ V V4 _ _ pr (aV R) (eV R) (daV R) (deV R) (fun n c => pr_inj c)
  have f0 : ∀ v : V4, ∀ l m k o, gB l m k o v 0 = v 0 + l := fun _ _ _ _ _ => rfl
  have f1 : ∀ v : V4, ∀ l m k o, gB l m k o v 1 = v 1 + m := fun _ _ _ _ _ => rfl
  have f2 : ∀ v : V4, ∀ l m k o, gB l m k o v 2 = v 2 + k + l * v 1 := fun _ _ _ _ _ => rfl
  have f3 : ∀ v : V4, ∀ l m k o, gB l m k o v 3 = v 3 + o := fun _ _ _ _ _ => rfl
  have invE : ∀ l m k o u l' m' k' o' u', l + l' = 0 → m + m' = 0 → k + k' + l * m' = 0 →
      o + o' = 0 → u + u' + l * o' = 0 →
      (gE l m k o u).comp (gE l' m' k' o' u') = ContinuousMap.id V := by
    intro l m k o u l' m' k' o' u' h1 h2 h3 h4 h5
    rw [gE_comp, h1, h2, h3, h4, h5, gE_zero]
  have invB : ∀ l m k o l' m' k' o', l + l' = 0 → m + m' = 0 → k + k' + l * m' = 0 →
      o + o' = 0 → (gB l m k o).comp (gB l' m' k' o') = ContinuousMap.id V4 := by
    intro l m k o l' m' k' o' h1 h2 h3 h4
    rw [gB_comp, h1, h2, h3, h4, gB_zero]
  refine go (mkStep _ (mv R (-1) 0 0 0 0) _ (invE _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl)
    (invE _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl) (invB _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
    (invB _ _ _ _ _ _ _ _ rfl rfl rfl rfl) 0 ?_ ?_ ?_) <|
    go (mkStep _ (mv R 0 (-1) 0 0 0) _ (invE _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl)
    (invE _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl) (invB _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
    (invB _ _ _ _ _ _ _ _ rfl rfl rfl rfl) 1 ?_ ?_ ?_) <|
    go (mkStep _ (mv R 0 0 0 (-1) 0) _ (invE _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl)
    (invE _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl) (invB _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
    (invB _ _ _ _ _ _ _ _ rfl rfl rfl rfl) 3 ?_ ?_ ?_) <|
    go (mkStep _ (mv R 0 0 (-1) 0 0) _ (invE _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl)
    (invE _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl) (invB _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
    (invB _ _ _ _ _ _ _ _ rfl rfl rfl rfl) 2 ?_ ?_ ?_) base_acyc
  · intro v; show ⌊gB 1 0 0 0 v 0⌋ = _; rw [f0, Int.floor_add_intCast]
  · intro h hh v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> refine fl_zero v _ _ _ _ 0 ?_ <;> rw [f0] <;> simp
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · refine Or.inr ⟨mv R 0 0 1 0 0, by simp, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
        simp only [mv, gE_comp, gB_comp] <;> rfl
    · refine Or.inr ⟨mv R 0 0 0 0 1, by simp, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
        simp only [mv, gE_comp, gB_comp] <;> rfl
    · refine Or.inl ⟨?_, ?_⟩ <;> simp only [mv, gE_comp, gB_comp] <;> rfl
    · refine Or.inl ⟨?_, ?_⟩ <;> simp only [mv, gE_comp, gB_comp] <;> rfl
  · intro v; show ⌊gB 0 1 0 0 v 1⌋ = _; rw [f1, Int.floor_add_intCast]
  · intro h hh v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> refine fl_zero v _ _ _ _ 1 ?_ <;> rw [f1] <;> simp
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> refine Or.inl ⟨?_, ?_⟩ <;>
      simp only [mv, gE_comp, gB_comp] <;> rfl
  · intro v; show ⌊gB 0 0 0 1 v 3⌋ = _; rw [f3, Int.floor_add_intCast]
  · intro h hh v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> refine fl_zero v _ _ _ _ 3 ?_ <;> rw [f3] <;> simp
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> refine Or.inl ⟨?_, ?_⟩ <;>
      simp only [mv, gE_comp, gB_comp] <;> rfl
  · intro v
    show ⌊gB 0 0 1 0 v 2⌋ = _
    rw [f2, Int.cast_zero, zero_mul, add_zero, Int.floor_add_intCast]
  · intro h hh v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh
    refine fl_zero v _ _ _ _ 2 ?_
    rw [f2]; simp
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh
    refine Or.inl ⟨?_, ?_⟩ <;> simp only [mv, gE_comp, gB_comp] <;> rfl

/-! #### Descent to `E → B` -/

lemma invE_all {n : ℕ} (c : Cochain R V n) (hc : c ∈ InvE (gens R) n) (l m k o u : ℤ) :
    pull (gE l m k o u) c = c := by
  have h1 : pull (gE l 0 0 0 0) c = c :=
    pull_zpow (fun i => gE i 0 0 0 0) gE_zero (fun i j => by rw [gE_comp]; simp) c
      (hc (mv R 1 0 0 0 0) (by simp [gens])) l
  have h2 : pull (gE 0 m 0 0 0) c = c :=
    pull_zpow (fun i => gE 0 i 0 0 0) gE_zero (fun i j => by rw [gE_comp]; simp) c
      (hc (mv R 0 1 0 0 0) (by simp [gens])) m
  have h3 : pull (gE 0 0 0 o 0) c = c :=
    pull_zpow (fun i => gE 0 0 0 i 0) gE_zero (fun i j => by rw [gE_comp]; simp) c
      (hc (mv R 0 0 0 1 0) (by simp [gens])) o
  have h4 : pull (gE 0 0 k 0 0) c = c :=
    pull_zpow (fun i => gE 0 0 i 0 0) gE_zero (fun i j => by rw [gE_comp]; simp) c
      (hc (mv R 0 0 1 0 0) (by simp [gens])) k
  have h5 : pull (gE 0 0 0 0 u) c = c :=
    pull_zpow (fun i => gE 0 0 0 0 i) gE_zero (fun i j => by rw [gE_comp]; simp) c
      (hc (mv R 0 0 0 0 1) (by simp [gens])) u
  have e : gE l m k o u = (gE 0 0 0 0 u).comp ((gE 0 0 k 0 0).comp ((gE 0 0 0 o 0).comp
      ((gE 0 m 0 0 0).comp (gE l 0 0 0 0)))) := by
    simp only [gE_comp]; simp
  rw [e]
  show pull (gE l 0 0 0 0) (pull (gE 0 m 0 0 0) (pull (gE 0 0 0 o 0) (pull (gE 0 0 k 0 0)
    (pull (gE 0 0 0 0 u) c)))) = c
  rw [h5, h4, h3, h2, h1]

lemma invB_all {n : ℕ} (c : Cochain R V4 n) (hc : c ∈ InvB (gens R) n) (l m k o : ℤ) :
    pull (gB l m k o) c = c := by
  have h1 : pull (gB l 0 0 0) c = c :=
    pull_zpow (fun i => gB i 0 0 0) gB_zero (fun i j => by rw [gB_comp]; simp) c
      (hc (mv R 1 0 0 0 0) (by simp [gens])) l
  have h2 : pull (gB 0 m 0 0) c = c :=
    pull_zpow (fun i => gB 0 i 0 0) gB_zero (fun i j => by rw [gB_comp]; simp) c
      (hc (mv R 0 1 0 0 0) (by simp [gens])) m
  have h3 : pull (gB 0 0 0 o) c = c :=
    pull_zpow (fun i => gB 0 0 0 i) gB_zero (fun i j => by rw [gB_comp]; simp) c
      (hc (mv R 0 0 0 1 0) (by simp [gens])) o
  have h4 : pull (gB 0 0 k 0) c = c :=
    pull_zpow (fun i => gB 0 0 i 0) gB_zero (fun i j => by rw [gB_comp]; simp) c
      (hc (mv R 0 0 1 0 0) (by simp [gens])) k
  have e : gB l m k o = (gB 0 0 k 0).comp ((gB 0 0 0 o).comp
      ((gB 0 m 0 0).comp (gB l 0 0 0))) := by
    simp only [gB_comp]; simp
  rw [e]
  show pull (gB l 0 0 0) (pull (gB 0 m 0 0) (pull (gB 0 0 0 o) (pull (gB 0 0 k 0) c))) = c
  rw [h4, h3, h2, h1]

/-- invariant cochains on `ℝ^5` are cochains on `E` -/
lemma descE {n : ℕ} (c : Cochain R V n) (hc : c ∈ InvE (gens R) n) :
    ∃ c' : Cochain R EE n, pull qV c' = c := by
  refine ⟨fun τ => c (liftE τ).choose, funext fun s => ?_⟩
  obtain ⟨l, m, k, o, u, h⟩ := uniqE _ s (liftE (qV.comp s)).choose_spec
  have hs : s = (gE l m k o u).comp (liftE (qV.comp s)).choose := by
    ext p i
    obtain ⟨⟨h0, h1, h2, h3⟩, h4⟩ := h p
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  show c (liftE (qV.comp s)).choose = c s
  conv_rhs => rw [hs]
  exact (congrFun (invE_all c hc l m k o u) _).symm

/-- invariant cochains on `ℝ^4` are cochains on `B` -/
lemma descB {n : ℕ} (c : Cochain R V4 n) (hc : c ∈ InvB (gens R) n) :
    ∃ c' : Cochain R BB n, pull bV4 c' = c := by
  refine ⟨fun τ => c (liftB τ).choose, funext fun s => ?_⟩
  have h0 := (liftB (bV4.comp s)).choose_spec
  obtain ⟨l, m, k, o, h⟩ := uniqB (jj.comp (liftB (bV4.comp s)).choose) (jj.comp s) h0
  have hs : s = (gB l m k o).comp (liftB (bV4.comp s)).choose := by
    ext p i
    obtain ⟨h0, h1, h2, h3⟩ := h p
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  show c (liftB (bV4.comp s)).choose = c s
  conv_rhs => rw [hs]
  exact (congrFun (invB_all c hc l m k o) _).symm

lemma qV_inj {n : ℕ} (c c' : Cochain R EE n) (h : pull qV c = pull qV c') : c = c' := by
  funext τ
  obtain ⟨s, rfl⟩ := liftE τ
  exact congrFun h s

lemma bV4_inj {n : ℕ} (c c' : Cochain R BB n) (h : pull bV4 c = pull bV4 c') : c = c' := by
  funext τ
  obtain ⟨s, rfl⟩ := liftB τ
  exact congrFun h s

lemma qV_mem {n : ℕ} (c : Cochain R EE n) : pull qV c ∈ InvE (gens R) n := by
  have h : ∀ l m k o u, pull (gE l m k o u) (pull qV c) = pull qV c := by
    intro l m k o u
    show pull (qV.comp (gE l m k o u)) c = _
    rw [qV_gE]
  intro t ht
  simp only [gens, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact h _ _ _ _ _

lemma bV4_mem {n : ℕ} (c : Cochain R BB n) : pull bV4 c ∈ InvB (gens R) n := by
  have h : ∀ l m k o, pull (gB l m k o) (pull bV4 c) = pull bV4 c := by
    intro l m k o
    show pull (bV4.comp (gB l m k o)) c = _
    rw [bV4_gB]
  intro t ht
  simp only [gens, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact h _ _ _ _

lemma qV_Psi {n : ℕ} (y : Cochain R BB (n+1)) (x : Cochain R BB n) :
    pull qV (Psi piE (aa R) y x) = Psi pr (aV R) (pull bV4 y) (pull bV4 x) := rfl

lemma bV4_DT {n : ℕ} (y : Cochain R BB (n+1)) (x : Cochain R BB n) :
    pull bV4 (DT (eps R) y x) = DT (eV R) (pull bV4 y) (pull bV4 x) := rfl

lemma piE_inj {n : ℕ} (c : Cochain R BB n) (h : pull piE c = 0) : c = 0 := by
  refine bV4_inj _ _ (pr_inj _ ?_)
  have : pull pr (pull bV4 c) = pull qV (pull piE c) := rfl
  rw [this, h]; rfl

/-- **The cone of `E → B` is acyclic** (this is the Gysin sequence for the example). -/
theorem cone_acyclic : FullAcyc piE (aa R) (eps R) := by
  have H := all_acyc (R := R)
  have hcl : ∀ {n : ℕ} (w : Cochain R EE n) (y : Cochain R BB (n+1)) (x : Cochain R BB n),
      Closed piE (aa R) (eps R) w y x →
      Closed pr (aV R) (eV R) (pull qV w) (pull bV4 y) (pull bV4 x) := by
    rintro n w y x ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [d_pull, h1]; rfl
    · rw [← bV4_DT, h2]; rfl
    · rw [d_pull, h3, qV_Psi]
  constructor
  · rintro w - y - x - hc
    obtain ⟨y', hy', e1, e2, e3⟩ := H.1 _ (qV_mem w) _ (bV4_mem y) _ (bV4_mem x) (hcl _ _ _ hc)
    obtain ⟨y', rfl⟩ := descB y' hy'
    exact ⟨y', trivial, qV_inj _ _ e1, bV4_inj _ _ e2, bV4_inj _ _ e3⟩
  · rintro n w - y - x - hc
    obtain ⟨w', hw', y', hy', x', hx', e1, e2, e3⟩ :=
      H.2 n _ (qV_mem w) _ (bV4_mem y) _ (bV4_mem x) (hcl _ _ _ hc)
    obtain ⟨y', rfl⟩ := descB y' hy'
    obtain ⟨x', rfl⟩ := descB x' hx'
    obtain ⟨w', rfl⟩ := descE w' hw'
    exact ⟨w', trivial, y', trivial, x', trivial, qV_inj _ _ e1, bV4_inj _ _ e2, bV4_inj _ _ e3⟩

end coefficients

end gysin

/-- **The additive isomorphism of the source holds for the example**, whenever `ker e` is
projective over the coefficient ring, in particular over every field. -/
theorem additive_splitting (R : Type) [CommRing R]
    (hproj : ∀ n, Module.Projective R (eulerKer (eH R) n)) : Nonempty (GradedIso EE (eH R)) :=
  splitting (daa R) (deps R) (fun _ => piE_inj) cone_acyclic hproj

/-! ### The same argument for other quotients by discrete subgroups

General forms of the steps above. They are used for the tower `B → P → T² → S¹ → pt`, to show that
the integral cohomology of `B` is free. -/

section tower
variable {R : Type} [CommRing R]

lemma constR {k : ℕ} (c : Cochain R (Fin k → ℝ) 0) (hc : d 0 c = 0) : ∃ r : R, c = fun _ => r := by
  refine ⟨c (ContinuousMap.const _ 0), funext fun s => ?_⟩
  let w := s (vx 0 0)
  let γ : C(Simplex 1, Fin k → ℝ) := ⟨fun p => p.1 1 • w,
    ((continuous_apply 1).comp continuous_subtype_val).smul continuous_const⟩
  have h := congrFun hc γ
  rw [d0_apply] at h
  have h1 : γ.comp (vmap ![1]) = s := by
    ext1 p
    have hp : p = vx 0 0 := Subsingleton.elim _ _
    rw [hp, ContinuousMap.comp_apply, vmap_vx]
    show (vx 1 1).1 1 • w = w
    simp [vx]
  have h0 : γ.comp (vmap ![0]) = ContinuousMap.const _ 0 := by
    ext1 p
    have hp : p = vx 0 0 := Subsingleton.elim _ _
    rw [hp, ContinuousMap.comp_apply, vmap_vx]
    show (vx 1 0).1 1 • w = 0
    simp [vx]
  rw [h1, h0] at h
  exact sub_eq_zero.1 h

section base
variable {m k : ℕ} {p : C(Fin m → ℝ, Fin k → ℝ)} {a : Cochain R (Fin m → ℝ) 1}
  {ε : Cochain R (Fin k → ℝ) 2}

lemma base_gen (hda : d 1 a = pull p ε) (hε : d 2 ε = 0) (z : Cochain R (Fin m → ℝ) 0)
    (nn : Cochain R (Fin k → ℝ) 1) (ha : a = d 0 z + pull p nn) (hn : d 1 nn = ε)
    (u : Mv p a ε) (hu : u.g = ContinuousMap.id _) (hz : pull u.f z - z = fun _ => 1)
    (hs : ∀ n (c : Cochain R (Fin m → ℝ) n), ∃ c' : Cochain R (Fin m → ℝ) n,
      pull u.f c' - c' = c) : Acyc p a ε (InvE [u]) (InvB [u]) := by
  have memE : ∀ {n : ℕ} (c : Cochain R (Fin m → ℝ) n), c ∈ InvE [u] n ↔ pull u.f c = c := fun c =>
    mem_consE.trans ⟨fun h => h.1, fun h => ⟨h, fun _ hm => by simp at hm⟩⟩
  have uB : ∀ {n : ℕ} (c : Cochain R (Fin k → ℝ) n), pull u.g c = c := fun c => by rw [hu]; rfl
  have memB : ∀ {n : ℕ} (c : Cochain R (Fin k → ℝ) n), c ∈ InvB [u] n := fun c =>
    mem_consB.2 ⟨uB c, fun _ hm => by simp at hm⟩
  have hPsi : ∀ {n : ℕ} (y : Cochain R (Fin k → ℝ) (n+1)) (x : Cochain R (Fin k → ℝ) n),
      pull u.f (Psi p a y x) = Psi p a y x := fun y x => by rw [pull_Psi, uB, uB]
  constructor
  · rintro w hw y - x - ⟨h1, h2, h3⟩
    rw [memE] at hw
    obtain ⟨r, rfl⟩ := constR x h1
    have h4 : d 1 (y + r • nn) = 0 := by
      rw [DT, cup_const2, pow_zero, one_smul] at h2
      rw [map_add, map_smul, hn]; exact h2
    obtain ⟨y1, hy1⟩ := contr _ h4
    have h5 : d 0 (w - pull p y1 - r • z) = 0 := by
      have e1 : pull p (fun _ => r : Cochain R (Fin k → ℝ) 0) = fun _ => r := rfl
      rw [map_sub, map_sub, h3, Psi, e1, cup_const1, ha, d_pull, hy1, map_smul, pull_add',
        pull_smul', smul_add]
      abel
    obtain ⟨s, hs'⟩ := constR _ h5
    have h6 : pull u.f (w - pull p y1 - r • z) = w - pull p y1 - r • z := by
      rw [hs']; rfl
    have e2 : pull u.f (pull p y1) = pull p y1 := by rw [pull_pi, uB]
    have h7 : r • (pull u.f z - z) = 0 := by
      rw [pull_sub', pull_sub', pull_smul', hw, e2] at h6
      rw [smul_sub]
      have := sub_eq_zero.2 h6
      rw [← neg_eq_zero, ← this]; abel
    have hr : r = 0 := by
      rw [hz] at h7
      have := congrFun h7 (ContinuousMap.const _ 0)
      have h8 : r * 1 = 0 := this
      rwa [mul_one] at h8
    subst hr
    refine ⟨y1 + fun _ => s, memB _, ?_, ?_, rfl⟩
    · rw [zero_smul, sub_zero, sub_eq_iff_eq_add] at hs'
      rw [hs', pull_add', add_comm]; rfl
    · rw [map_add, d_const, add_zero, hy1, zero_smul, add_zero]
  · rintro n w hw y - x - ⟨h1, h2, h3⟩
    rw [memE] at hw
    obtain ⟨x', hx'⟩ := contr x h1
    have h4 : d (n+2) (y - (-1 : R) ^ n • cup (p := n) (q := 2) x' ε) = 0 := by
      rw [DT, pow_succ] at h2
      rw [map_sub, map_smul, d_cup2, hε, cup_zero', smul_zero, add_zero, hx', ← h2]
      module
    obtain ⟨y', hy'⟩ := contr _ h4
    have hy2 : y = DT ε y' x' := by rw [DT, hy']; abel
    have h5 : d (n+1) (Psi p a y' x' - w) = 0 := by
      rw [map_sub, d_Psi hda, ← hy2, hx', h3, sub_self]
    obtain ⟨w1, hw1⟩ := contr _ h5
    have h6 : d n (pull u.f w1 - w1) = 0 := by
      rw [map_sub, d_pull, hw1, pull_sub', hPsi, hw, sub_self]
    have hw3 : w = Psi p a y' x' - d n w1 := by rw [hw1]; abel
    cases n with
    | zero =>
      obtain ⟨r, hr⟩ := constR _ h6
      refine ⟨w1 - r • z, (memE _).2 ?_, y' + r • nn, memB _, x' - fun _ => r, memB _, ?_, ?_, ?_⟩
      · have h7 : r • (pull u.f z - z) = fun _ => r := by
          rw [hz]; funext _; exact mul_one r
        rw [pull_sub', pull_smul', sub_eq_sub_iff_sub_eq_sub, hr, ← smul_sub, h7]
      · have e1 : Psi p a (y' + r • nn) (x' - fun _ => r) = Psi p a y' x' - r • d 0 z := by
          have e2 := Psi_sub p a y' (-(r • nn)) x' (fun _ => r)
          rw [sub_neg_eq_add] at e2
          have e3 : pull p (fun _ => r : Cochain R (Fin k → ℝ) 0) = fun _ => r := rfl
          have e4 : pull p (-(r • nn)) = -(r • pull p nn) := rfl
          have e5 : Psi p a (-(r • nn)) (fun _ => r) = r • d 0 z := by
            rw [Psi, e3, cup_const1, e4, ha, smul_add]; abel
          rw [e2, e5]
        rw [e1, map_sub, map_smul, hw3]; abel
      · have e2 := DT_sub ε y' (-(r • nn)) x' (fun _ => r)
        rw [sub_neg_eq_add] at e2
        rw [e2, hy2, DT, DT, cup_const2, map_neg, map_smul, hn, pow_zero, one_smul]
        simp
      · rw [map_sub, d_const, sub_zero, hx']
    | succ m =>
      obtain ⟨v, hv⟩ := contr _ h6
      obtain ⟨v', hv'⟩ := hs _ v
      refine ⟨w1 - d m v', (memE _).2 ?_, y', memB _, x', memB _, ?_, hy2, hx'.symm⟩
      · rw [pull_sub', ← d_pull, sub_eq_sub_iff_sub_eq_sub, ← hv, ← hv', map_sub]
      · rw [map_sub, dd, sub_zero]; exact hw3

end base

section general
variable {X Y E B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [TopologicalSpace B] {p : C(X, Y)}

lemma mkStepG {a : Cochain R X 1} {ε : Cochain R Y 2} (t t' : Mv p a ε) (L : List (Mv p a ε))
    (h1 : t.f.comp t'.f = ContinuousMap.id X) (h2 : t'.f.comp t.f = ContinuousMap.id X)
    (h3 : t.g.comp t'.g = ContinuousMap.id Y) (h4 : t'.g.comp t.g = ContinuousMap.id Y)
    (ν : Y → ℤ) (hi : ∀ v, ν (t.g v) = ν v + 1) (hL : ∀ h ∈ L, ∀ v, ν (h.g v) = ν v)
    (hc : ∀ h ∈ L, (t.f.comp h.f = h.f.comp t.f ∧ t.g.comp h.g = h.g.comp t.g) ∨
      ∃ z ∈ L, (t.f.comp z.f = z.f.comp t.f ∧ t.g.comp z.g = z.g.comp t.g) ∧
        (t.f.comp h.f = z.f.comp (h.f.comp t.f) ∧ t.g.comp h.g = z.g.comp (h.g.comp t.g))) :
    Step t L := by
  have rE : ∀ f, (∃ h ∈ L, h.f = f) → Rel (fun f => ∃ h ∈ L, h.f = f) t.f f := by
    rintro _ ⟨h, hh, rfl⟩
    rcases hc h hh with h5 | ⟨z, hz, h5, h6⟩
    · exact Or.inl h5.1
    · exact Or.inr ⟨z.f, ⟨z, hz, rfl⟩, h5.1, h6.1⟩
  have rB : ∀ f, (∃ h ∈ L, h.g = f) → Rel (fun f => ∃ h ∈ L, h.g = f) t.g f := by
    rintro _ ⟨h, hh, rfl⟩
    rcases hc h hh with h5 | ⟨z, hz, h5, h6⟩
    · exact Or.inl h5.2
    · exact Or.inr ⟨z.g, ⟨z, hz, rfl⟩, h5.2, h6.2⟩
  have cm : ∀ (h : Mv p a ε) v, p (h.f v) = h.g (p v) := fun h v =>
    congrArg (fun f : C(X, Y) => f v) h.comm
  constructor
  · intro n c hcL m hm
    exact pres_one _ t.f rE c (fun f ⟨h, hh, e⟩ => e ▸ hcL h hh) m.f ⟨m, hm, rfl⟩
  · intro n c hcL m hm
    exact pres_one _ t.g rB c (fun f ⟨h, hh, e⟩ => e ▸ hcL h hh) m.g ⟨m, hm, rfl⟩
  · intro n c hcL
    obtain ⟨c', e1, e2⟩ := surj_one _ t.f t'.f h1 h2 rE (fun v => ν (p v))
      (fun v => by rw [cm]; exact hi _)
      (by rintro _ ⟨h, hh, rfl⟩ v; rw [cm]; exact hL h hh _) c (fun f ⟨h, hh, e⟩ => e ▸ hcL h hh)
    exact ⟨c', fun m hm => e1 m.f ⟨m, hm, rfl⟩, e2⟩
  · intro n c hcL
    obtain ⟨c', e1, e2⟩ := surj_one _ t.g t'.g h3 h4 rB ν hi
      (by rintro _ ⟨h, hh, rfl⟩ v; exact hL h hh _) c (fun f ⟨h, hh, e⟩ => e ▸ hcL h hh)
    exact ⟨c', fun m hm => e1 m.g ⟨m, hm, rfl⟩, e2⟩

/-- descent of acyclicity to a quotient -/
lemma descendG {π : C(E, B)} {a : Cochain R E 1} {ε : Cochain R B 2} (qE : C(X, E)) (qB : C(Y, B))
    (comm : π.comp qE = qB.comp p) (L : List (Mv p (pull qE a) (pull qB ε)))
    (hqE : ∀ t ∈ L, qE.comp t.f = qE) (hqB : ∀ t ∈ L, qB.comp t.g = qB)
    (lE : ∀ (n : ℕ) (τ : C(Simplex n, E)), ∃ s, qE.comp s = τ)
    (lB : ∀ (n : ℕ) (τ : C(Simplex n, B)), ∃ s, qB.comp s = τ)
    (uE : ∀ (n : ℕ) (c : Cochain R X n), c ∈ InvE L n → ∀ s s', qE.comp s = qE.comp s' → c s = c s')
    (uB : ∀ (n : ℕ) (c : Cochain R Y n), c ∈ InvB L n → ∀ s s', qB.comp s = qB.comp s' → c s = c s')
    (H : Acyc p (pull qE a) (pull qB ε) (InvE L) (InvB L)) : FullAcyc π a ε := by
  have dE : ∀ {n : ℕ} (c : Cochain R X n), c ∈ InvE L n → ∃ c' : Cochain R E n, pull qE c' = c :=
    fun {n} c hc => ⟨fun τ => c (lE n τ).choose, funext fun s =>
      uE n c hc _ _ (lE n (qE.comp s)).choose_spec⟩
  have dB : ∀ {n : ℕ} (c : Cochain R Y n), c ∈ InvB L n → ∃ c' : Cochain R B n, pull qB c' = c :=
    fun {n} c hc => ⟨fun τ => c (lB n τ).choose, funext fun s =>
      uB n c hc _ _ (lB n (qB.comp s)).choose_spec⟩
  have iE : ∀ {n : ℕ} (c c' : Cochain R E n), pull qE c = pull qE c' → c = c' := by
    intro n c c' h; funext τ; obtain ⟨s, rfl⟩ := lE n τ; exact congrFun h s
  have iB : ∀ {n : ℕ} (c c' : Cochain R B n), pull qB c = pull qB c' → c = c' := by
    intro n c c' h; funext τ; obtain ⟨s, rfl⟩ := lB n τ; exact congrFun h s
  have mE : ∀ {n : ℕ} (c : Cochain R E n), pull qE c ∈ InvE L n := fun c t ht => by
    show pull (qE.comp t.f) c = _; rw [hqE t ht]
  have mB : ∀ {n : ℕ} (c : Cochain R B n), pull qB c ∈ InvB L n := fun c t ht => by
    show pull (qB.comp t.g) c = _; rw [hqB t ht]
  have hPsi : ∀ {n : ℕ} (y : Cochain R B (n+1)) (x : Cochain R B n),
      pull qE (Psi π a y x) = Psi p (pull qE a) (pull qB y) (pull qB x) := by
    intro n y x
    have e : ∀ {n : ℕ} (y : Cochain R B n), pull qE (pull π y) = pull p (pull qB y) := by
      intro n y
      show pull (π.comp qE) y = _
      rw [comm]; rfl
    rw [Psi, pull_add', pull_cup', e, e]; rfl
  have hDT : ∀ {n : ℕ} (y : Cochain R B (n+1)) (x : Cochain R B n),
      pull qB (DT ε y x) = DT (pull qB ε) (pull qB y) (pull qB x) := fun y x => rfl
  have hcl : ∀ {n : ℕ} (w : Cochain R E n) (y : Cochain R B (n+1)) (x : Cochain R B n),
      Closed π a ε w y x →
      Closed p (pull qE a) (pull qB ε) (pull qE w) (pull qB y) (pull qB x) := by
    rintro n w y x ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [d_pull, h1]; rfl
    · rw [← hDT, h2]; rfl
    · rw [d_pull, h3, hPsi]
  constructor
  · rintro w - y - x - hc
    obtain ⟨y', hy', e1, e2, e3⟩ := H.1 _ (mE w) _ (mB y) _ (mB x) (hcl _ _ _ hc)
    obtain ⟨y', rfl⟩ := dB y' hy'
    refine ⟨y', trivial, iE _ _ (e1.trans ?_), iB _ _ e2, iB _ _ e3⟩
    show pull (qB.comp p) y' = _
    rw [← comm]; rfl
  · rintro n w - y - x - hc
    obtain ⟨w', hw', y', hy', x', hx', e1, e2, e3⟩ :=
      H.2 n _ (mE w) _ (mB y) _ (mB x) (hcl _ _ _ hc)
    obtain ⟨y', rfl⟩ := dB y' hy'
    obtain ⟨x', rfl⟩ := dB x' hx'
    obtain ⟨w', rfl⟩ := dE w' hw'
    refine ⟨w', trivial, y', trivial, x', trivial, iE _ _ (e1.trans ?_), iB _ _ e2, iB _ _ e3⟩
    rw [pull_sub', hPsi, d_pull]

/-- a retract of a bundle with acyclic cone has an acyclic cone -/
lemma FullAcyc.retract {E' B' : Type} [TopologicalSpace E'] [TopologicalSpace B'] {π : C(E, B)}
    {a : Cochain R E 1} {ε : Cochain R B 2} {π' : C(E', B')} {a' : Cochain R E' 1}
    {ε' : Cochain R B' 2} (h : FullAcyc π a ε) (iE : C(E', E)) (iB : C(B', B)) (rE : C(E, E'))
    (rB : C(B, B')) (hi : π.comp iE = iB.comp π') (hr : π'.comp rE = rB.comp π)
    (hE : rE.comp iE = ContinuousMap.id _) (hB : rB.comp iB = ContinuousMap.id _)
    (ha : pull rE a' = a) (hε : pull rB ε' = ε) : FullAcyc π' a' ε' := by
  have ha' : pull iE a = a' := by
    rw [← ha]; show pull (rE.comp iE) a' = a'; rw [hE]; rfl
  have hε' : pull iB ε = ε' := by
    rw [← hε]; show pull (rB.comp iB) ε' = ε'; rw [hB]; rfl
  have irE : ∀ {n : ℕ} (c : Cochain R E' n), pull iE (pull rE c) = c := fun c => by
    show pull (rE.comp iE) c = c; rw [hE]; rfl
  have irB : ∀ {n : ℕ} (c : Cochain R B' n), pull iB (pull rB c) = c := fun c => by
    show pull (rB.comp iB) c = c; rw [hB]; rfl
  have er : ∀ {n : ℕ} (y : Cochain R B' n), pull rE (pull π' y) = pull π (pull rB y) := by
    intro n y; show pull (π'.comp rE) y = _; rw [hr]; rfl
  have ei : ∀ {n : ℕ} (y : Cochain R B n), pull iE (pull π y) = pull π' (pull iB y) := by
    intro n y; show pull (π.comp iE) y = _; rw [hi]; rfl
  have hPsi : ∀ {n : ℕ} (y : Cochain R B' (n+1)) (x : Cochain R B' n),
      pull rE (Psi π' a' y x) = Psi π a (pull rB y) (pull rB x) := by
    intro n y x; rw [Psi, pull_add', pull_cup', er, er, ha]; rfl
  have hDT : ∀ {n : ℕ} (y : Cochain R B' (n+1)) (x : Cochain R B' n),
      pull rB (DT ε' y x) = DT ε (pull rB y) (pull rB x) := by
    intro n y x; rw [DT, pull_add', pull_smul', pull_cup', hε, ← d_pull]; rfl
  have hPsi' : ∀ {n : ℕ} (y : Cochain R B (n+1)) (x : Cochain R B n),
      pull iE (Psi π a y x) = Psi π' a' (pull iB y) (pull iB x) := by
    intro n y x; rw [Psi, pull_add', pull_cup', ei, ei, ha']; rfl
  have hDT' : ∀ {n : ℕ} (y : Cochain R B (n+1)) (x : Cochain R B n),
      pull iB (DT ε y x) = DT ε' (pull iB y) (pull iB x) := by
    intro n y x; rw [DT, pull_add', pull_smul', pull_cup', hε', ← d_pull]; rfl
  have hcl : ∀ {n : ℕ} (w : Cochain R E' n) (y : Cochain R B' (n+1)) (x : Cochain R B' n),
      Closed π' a' ε' w y x → Closed π a ε (pull rE w) (pull rB y) (pull rB x) := by
    rintro n w y x ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [d_pull, h1]; rfl
    · rw [← hDT, h2]; rfl
    · rw [d_pull, h3, hPsi]
  constructor
  · rintro w - y - x - hc
    obtain ⟨y', -, e1, e2, e3⟩ := h.1 _ trivial _ trivial _ trivial (hcl _ _ _ hc)
    refine ⟨pull iB y', trivial, ?_, ?_, ?_⟩
    · rw [← ei, ← e1, irE]
    · rw [d_pull, ← e2, irB]
    · rw [← irB x, e3]; rfl
  · rintro n w - y - x - hc
    obtain ⟨w', -, y', -, x', -, e1, e2, e3⟩ := h.2 n _ trivial _ trivial _ trivial (hcl _ _ _ hc)
    refine ⟨pull iE w', trivial, pull iB y', trivial, pull iB x', trivial, ?_, ?_, ?_⟩
    · rw [← hPsi', d_pull, ← pull_sub', ← e1, irE]
    · rw [← hDT', ← e2, irB]
    · rw [d_pull, ← e3, irB]

end general

end tower

/-! #### The Heisenberg nilmanifold `P` as a quotient of `ℝ^3` -/

section heis

abbrev V3 : Type := Fin 3 → ℝ
def j3 : C(V3, V) := ⟨fun w => ![w 0, w 1, w 2, 0, 0], by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact continuous_const
  · exact continuous_const⟩
def pV3 : C(V3, P) := pV.comp j3

def gP (l m k : ℤ) : C(V3, V3) :=
  ⟨fun v => ![v 0 + l, v 1 + m, v 2 + k + l * v 1], by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).add continuous_const
    · exact (continuous_apply 1).add continuous_const
    · exact ((continuous_apply 2).add continuous_const).add
        (continuous_const.mul (continuous_apply 1))⟩

lemma gP_comp (l m k l' m' k' : ℤ) : (gP l m k).comp (gP l' m' k') =
    gP (l + l') (m + m') (k + k' + l * m') := by
  ext v i
  fin_cases i
  · show v 0 + l' + l = v 0 + ((l + l' : ℤ) : ℝ)
    push_cast; ring
  · show v 1 + m' + m = v 1 + ((m + m' : ℤ) : ℝ)
    push_cast; ring
  · show v 2 + k' + l' * v 1 + k + l * (v 1 + m') =
      v 2 + ((k + k' + l * m' : ℤ) : ℝ) + ((l + l' : ℤ) : ℝ) * v 1
    push_cast; ring

lemma gP_zero : gP 0 0 0 = ContinuousMap.id V3 := by
  ext v i
  fin_cases i
  · show v 0 + ((0 : ℤ) : ℝ) = v 0
    simp
  · show v 1 + ((0 : ℤ) : ℝ) = v 1
    simp
  · show v 2 + ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * v 1 = v 2
    simp

lemma pV3_gP (l m k : ℤ) : pV3.comp (gP l m k) = pV3 := by
  ext1 v
  refine pV_eq l rfl ?_ ?_
  · exact coe_add_int _ _
  · exact coe_lin _ _ _ _

lemma liftP {n : ℕ} (τ : C(Simplex n, P)) : ∃ s : C(Simplex n, V3), pV3.comp s = τ := by
  obtain ⟨⟨r, Y, Z⟩, h⟩ := exL fstT sndT τ
  dsimp only at h
  let s : C(Simplex n, V3) := ⟨fun p => ![r p, Y p, Z p], by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact r.continuous
    · exact Y.continuous
    · exact Z.continuous⟩
  refine ⟨s, ?_⟩
  ext1 p
  rw [← pt_eta fstT sndT (τ p) (r p) (h p).1]
  exact pt_congr fstT sndT (Prod.ext (h p).1 (h p).2.1) rfl (h p).2.2

lemma uniqP {n : ℕ} (s s' : C(Simplex n, V3)) (h : pV3.comp s = pV3.comp s') :
    ∃ l m k : ℤ, s' = (gP l m k).comp s := by
  obtain ⟨l, m, k, o, hb⟩ := uniqB (j3.comp s) (j3.comp s') (by
    ext1 p
    exact Prod.ext (congrArg (fun g : C(Simplex n, P) => g p) h) rfl)
  refine ⟨l, m, k, ?_⟩
  ext p i
  obtain ⟨h0, h1, h2, -⟩ := hb p
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma uniqB4 {n : ℕ} (s s' : C(Simplex n, V4)) (h : bV4.comp s = bV4.comp s') :
    ∃ l m k o : ℤ, s' = (gB l m k o).comp s := by
  obtain ⟨l, m, k, o, hb⟩ := uniqB (jj.comp s) (jj.comp s') h
  refine ⟨l, m, k, o, ?_⟩
  ext p i
  obtain ⟨h0, h1, h2, h3⟩ := hb p
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma invP_all {R : Type} [CommRing R] {n : ℕ} (c : Cochain R V3 n) (h1 : pull (gP 1 0 0) c = c)
    (h2 : pull (gP 0 1 0) c = c) (h3 : pull (gP 0 0 1) c = c) (l m k : ℤ) :
    pull (gP l m k) c = c := by
  have e1 := pull_zpow (fun i => gP i 0 0) gP_zero (fun i j => by rw [gP_comp]; simp) c h1 l
  have e2 := pull_zpow (fun i => gP 0 i 0) gP_zero (fun i j => by rw [gP_comp]; simp) c h2 m
  have e3 := pull_zpow (fun i => gP 0 0 i) gP_zero (fun i j => by rw [gP_comp]; simp) c h3 k
  have e : gP l m k = (gP 0 0 k).comp ((gP 0 m 0).comp (gP l 0 0)) := by
    simp only [gP_comp]; simp
  rw [e]
  show pull (gP l 0 0) (pull (gP 0 m 0) (pull (gP 0 0 k) c)) = c
  rw [e3, e2, e1]

/-- the closed cochain of a map to the circle -/
def wc (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (f : C(X, 𝕋)) : Cochain R X 1 :=
  fun σ => (WI (f.comp σ) : R)

lemma dwc (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (f : C(X, 𝕋)) :
    d 1 (wc R f) = 0 := by
  funext σ
  obtain ⟨F, hF⟩ := liftAC (f.comp σ)
  have h : ∀ g : Fin 2 → Fin 3, WI (f.comp (σ.comp (vmap g))) =
      ⌊F (vx 2 (g 1))⌋ - ⌊F (vx 2 (g 0))⌋ := fun g => WI_face (f.comp σ) F hF g
  rw [d1_apply]
  simp only [wc, h]
  simp

end heis

/-! #### The trivial bundle `B = P × S¹ → P` -/

section product
variable (R : Type) [CommRing R]

def p43 : C(V4, V3) := ⟨fun v i => v i.castSucc, by fun_prop⟩

lemma dcT0 : d 1 (cT R) = pull toP (0 : Cochain R P 2) := dT R

/-- the generators acting on `ℝ^4 → ℝ^3` -/
def mB (l m k o : ℤ) : Mv p43 (pull bV4 (cT R)) (pull pV3 (0 : Cochain R P 2)) where
  f := gB l m k o
  g := gP l m k
  comm := by ext v i; fin_cases i <;> rfl
  ha := by
    show pull (bV4.comp (gB l m k o)) (cT R) = _
    rw [bV4_gB]
  hε := rfl

def zB : Cochain R V4 0 := fun s => (⌊s (vx 0 0) 3⌋ : R)

lemma cT_eq : pull bV4 (cT R) = d 0 (zB R) + pull p43 0 := by
  funext s
  have h := WI_eq (tB.comp (bV4.comp s)) ⟨fun p => s p 3, (continuous_apply 3).comp s.continuous⟩
    (fun _ => rfl)
  have h1 : pull bV4 (cT R) s = ((WI (tB.comp (bV4.comp s)) : ℤ) : R) := rfl
  rw [h1, h, Pi.add_apply, d0_apply]
  simp only [zB, ContinuousMap.comp_apply, vmap_vx]
  show ((⌊s (vx 1 1) 3⌋ - ⌊s (vx 1 0) 3⌋ : ℤ) : R) =
    ((⌊s (vx 1 1) 3⌋ : ℤ) : R) - ((⌊s (vx 1 0) 3⌋ : ℤ) : R) + 0
  push_cast; ring

lemma baseB : Acyc p43 (pull bV4 (cT R)) (pull pV3 (0 : Cochain R P 2))
    (InvE [mB R 0 0 0 1]) (InvB [mB R 0 0 0 1]) := by
  refine base_gen ?_ (map_zero (d 2)) (zB R) 0 (cT_eq R) (map_zero (d 1)) _ gP_zero ?_ ?_
  · rw [d_pull, dcT0]; rfl
  · funext s
    show ((⌊s (vx 0 0) 3 + ((1 : ℤ) : ℝ)⌋ : ℤ) : R) - ((⌊s (vx 0 0) 3⌋ : ℤ) : R) = 1
    rw [Int.floor_add_intCast]; push_cast; ring
  · intro n c
    obtain ⟨c', -, h⟩ := surj_one (R := R) (fun _ => False) (gB 0 0 0 1) (gB 0 0 0 (-1))
      (by rw [gB_comp]; exact gB_zero) (by rw [gB_comp]; exact gB_zero) (fun _ h => h.elim)
      (fun v => ⌊v 3⌋) (fun v => by
        show ⌊v 3 + ((1 : ℤ) : ℝ)⌋ = _
        rw [Int.floor_add_intCast]) (fun _ h => h.elim) c (fun _ h => h.elim)
    exact ⟨c', h⟩

def gensB : List (Mv p43 (pull bV4 (cT R)) (pull pV3 (0 : Cochain R P 2))) :=
  [mB R 1 0 0 0, mB R 0 1 0 0, mB R 0 0 1 0, mB R 0 0 0 1]

lemma acycB : Acyc p43 (pull bV4 (cT R)) (pull pV3 (0 : Cochain R P 2))
    (InvE (gensB R)) (InvB (gensB R)) := by
  have go := @Acyc.step R _ V4 V3 _ _ p43 (pull bV4 (cT R)) (pull pV3 (0 : Cochain R P 2))
    (by rw [d_pull, dcT0]; rfl) (map_zero (d 2)) (fun n c h => by
      funext σ
      let j : C(V3, V4) := ⟨fun w => ![w 0, w 1, w 2, 0], by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_apply 2
        · exact continuous_const⟩
      have h1 := congrFun h (j.comp σ)
      have h2 : p43.comp (j.comp σ) = σ := by ext p i; fin_cases i <;> rfl
      have h3 : c (p43.comp (j.comp σ)) = 0 := h1
      rw [h2] at h3; exact h3)
  have invE : ∀ l m k o l' m' k' o', l + l' = 0 → m + m' = 0 → k + k' + l * m' = 0 →
      o + o' = 0 → (gB l m k o).comp (gB l' m' k' o') = ContinuousMap.id V4 := by
    intro l m k o l' m' k' o' h1 h2 h3 h4
    rw [gB_comp, h1, h2, h3, h4, gB_zero]
  have invB : ∀ l m k l' m' k', l + l' = 0 → m + m' = 0 → k + k' + l * m' = 0 →
      (gP l m k).comp (gP l' m' k') = ContinuousMap.id V3 := by
    intro l m k l' m' k' h1 h2 h3
    rw [gP_comp, h1, h2, h3, gP_zero]
  have f0 : ∀ v : V3, ∀ l m k, gP l m k v 0 = v 0 + l := fun _ _ _ _ => rfl
  have f1 : ∀ v : V3, ∀ l m k, gP l m k v 1 = v 1 + m := fun _ _ _ _ => rfl
  have f2 : ∀ v : V3, ∀ l m k, gP l m k v 2 = v 2 + k + l * v 1 := fun _ _ _ _ => rfl
  have fl : ∀ (v : V3) (l m k : ℤ) (i : Fin 3), gP l m k v i = v i → ⌊gP l m k v i⌋ = ⌊v i⌋ :=
    fun v l m k i h => by rw [h]
  refine go (mkStepG _ (mB R (-1) 0 0 0) _ (invE _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
    (invE _ _ _ _ _ _ _ _ rfl rfl rfl rfl) (invB _ _ _ _ _ _ rfl rfl rfl)
    (invB _ _ _ _ _ _ rfl rfl rfl) (fun v => ⌊v 0⌋) ?_ ?_ ?_) <|
    go (mkStepG _ (mB R 0 (-1) 0 0) _ (invE _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
    (invE _ _ _ _ _ _ _ _ rfl rfl rfl rfl) (invB _ _ _ _ _ _ rfl rfl rfl)
    (invB _ _ _ _ _ _ rfl rfl rfl) (fun v => ⌊v 1⌋) ?_ ?_ ?_) <|
    go (mkStepG _ (mB R 0 0 (-1) 0) _ (invE _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
    (invE _ _ _ _ _ _ _ _ rfl rfl rfl rfl) (invB _ _ _ _ _ _ rfl rfl rfl)
    (invB _ _ _ _ _ _ rfl rfl rfl) (fun v => ⌊v 2⌋) ?_ ?_ ?_) (baseB R)
  · intro v; show ⌊gP 1 0 0 v 0⌋ = _; rw [f0, Int.floor_add_intCast]
  · intro h hh v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> refine fl v _ _ _ 0 ?_ <;> rw [f0] <;> simp
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · refine Or.inr ⟨mB R 0 0 1 0, by simp, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
        simp only [mB, gB_comp, gP_comp] <;> rfl
    · refine Or.inl ⟨?_, ?_⟩ <;> simp only [mB, gB_comp, gP_comp] <;> rfl
    · refine Or.inl ⟨?_, ?_⟩ <;> simp only [mB, gB_comp, gP_comp] <;> rfl
  · intro v; show ⌊gP 0 1 0 v 1⌋ = _; rw [f1, Int.floor_add_intCast]
  · intro h hh v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> refine fl v _ _ _ 1 ?_ <;> rw [f1] <;> simp
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> refine Or.inl ⟨?_, ?_⟩ <;>
      simp only [mB, gB_comp, gP_comp] <;> rfl
  · intro v
    show ⌊gP 0 0 1 v 2⌋ = _
    rw [f2, Int.cast_zero, zero_mul, add_zero, Int.floor_add_intCast]
  · intro h hh v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh
    refine fl v _ _ _ 2 ?_
    rw [f2]; simp
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh
    refine Or.inl ⟨?_, ?_⟩ <;> simp only [mB, gB_comp, gP_comp] <;> rfl

/-- the cone of `B = P × S¹ → P` is acyclic -/
theorem cone_product : FullAcyc toP (cT R) (0 : Cochain R P 2) := by
  refine descendG bV4 pV3 (by ext1 v; rfl) (gensB R) ?_ ?_ (fun n => liftB) (fun n => liftP) ?_ ?_
    (acycB R)
  · intro t ht
    simp only [gensB, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact bV4_gB _ _ _ _
  · intro t ht
    simp only [gensB, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact pV3_gP _ _ _
  · intro n c hc s s' h
    obtain ⟨l, m, k, o, rfl⟩ := uniqB4 s s' h
    have hc' : c ∈ InvB (gens R) n := by
      intro t ht
      simp only [gens, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact hc (mB R 1 0 0 0) (by simp [gensB])
      · exact hc (mB R 0 1 0 0) (by simp [gensB])
      · exact hc (mB R 0 0 0 1) (by simp [gensB])
      · exact hc (mB R 0 0 1 0) (by simp [gensB])
      · show pull (gB 0 0 0 0) c = c
        rw [gB_zero]; rfl
    exact (congrFun (invB_all c hc' l m k o) s).symm
  · intro n c hc s s' h
    obtain ⟨l, m, k, rfl⟩ := uniqP s s' h
    exact (congrFun (invP_all c (hc (mB R 1 0 0 0) (by simp [gensB]))
      (hc (mB R 0 1 0 0) (by simp [gensB])) (hc (mB R 0 0 1 0) (by simp [gensB])) l m k) s).symm

end product

/-! #### The bundle `P → T²` -/

section nil
variable (R : Type) [CommRing R]

abbrev V2 : Type := Fin 2 → ℝ
def p32 : C(V3, V2) := ⟨fun v i => v i.castSucc, by fun_prop⟩
def tV : C(V2, 𝕋 × 𝕋) := ⟨fun v => (((v 0 : ℝ) : 𝕋), ((v 1 : ℝ) : 𝕋)),
  ((AddCircle.continuous_mk' 1).comp (continuous_apply 0)).prodMk
    ((AddCircle.continuous_mk' 1).comp (continuous_apply 1))⟩

/-- the angular cochain of `P → T²` -/
def aP : Cochain R P 1 := fun σ => (ZI fstT sndT σ : R)
/-- its Euler cocycle `-x ∪ y` -/
def eP : Cochain R (𝕋 × 𝕋) 2 := -(cup (p := 1) (q := 1) (wc R fstT) (wc R sndT))

lemma deP : d 2 (eP R) = 0 := by
  have h : eP R ∈ cocycles R (𝕋 × 𝕋) 2 :=
    neg_mem (cup_mem_cocycles (p := 1) (q := 1) (dwc R fstT) (dwc R sndT))
  exact h

lemma daP : d 1 (aP R) = pull (prj fstT sndT) (eP R) := by
  funext σ
  obtain ⟨⟨r, Y, Z⟩, h⟩ := exL fstT sndT σ
  have h1 : ∀ f : Fin 2 → Fin 3, WI (fstT.comp (((prj fstT sndT).comp σ).comp (vmap f))) =
      ⌊r (vx 2 (f 1))⌋ - ⌊r (vx 2 (f 0))⌋ :=
    fun f => WI_face (fstT.comp ((prj fstT sndT).comp σ)) r (fun p => (h p).1) f
  have h2 : ∀ f : Fin 2 → Fin 3, WI (sndT.comp (((prj fstT sndT).comp σ).comp (vmap f))) =
      ⌊Y (vx 2 (f 1))⌋ - ⌊Y (vx 2 (f 0))⌋ :=
    fun f => WI_face (sndT.comp ((prj fstT sndT).comp σ)) Y (fun p => (h p).2.1) f
  rw [d1_apply, pull, eP, Pi.neg_apply, cup11]
  simp only [wc, h1, h2, aP, ZI_face fstT sndT σ r Y Z h]
  simp
  ring

def gT (l m : ℤ) : C(V2, V2) :=
  ⟨fun v => ![v 0 + l, v 1 + m], by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).add continuous_const
    · exact (continuous_apply 1).add continuous_const⟩

lemma gT_comp (l m l' m' : ℤ) : (gT l m).comp (gT l' m') = gT (l + l') (m + m') := by
  ext v i
  fin_cases i
  · show v 0 + l' + l = v 0 + ((l + l' : ℤ) : ℝ)
    push_cast; ring
  · show v 1 + m' + m = v 1 + ((m + m' : ℤ) : ℝ)
    push_cast; ring

lemma gT_zero : gT 0 0 = ContinuousMap.id V2 := by
  ext v i
  fin_cases i
  · show v 0 + ((0 : ℤ) : ℝ) = v 0
    simp
  · show v 1 + ((0 : ℤ) : ℝ) = v 1
    simp

lemma tV_gT (l m : ℤ) : tV.comp (gT l m) = tV := by
  ext1 v
  exact Prod.ext (coe_add_int _ _) (coe_add_int _ _)

lemma liftT {n : ℕ} (τ : C(Simplex n, 𝕋 × 𝕋)) : ∃ s : C(Simplex n, V2), tV.comp s = τ := by
  obtain ⟨r, hr⟩ := liftAC (fstT.comp τ)
  obtain ⟨Y, hY⟩ := liftAC (sndT.comp τ)
  refine ⟨⟨fun p => ![r p, Y p], by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact r.continuous
    · exact Y.continuous⟩, ?_⟩
  ext1 p
  exact Prod.ext (hr p) (hY p)

lemma uniqT {n : ℕ} (s s' : C(Simplex n, V2)) (h : tV.comp s = tV.comp s') :
    ∃ l m : ℤ, s' = (gT l m).comp s := by
  have h' : ∀ p, tV (s p) = tV (s' p) := fun p =>
    congrArg (fun g : C(Simplex n, 𝕋 × 𝕋) => g p) h
  obtain ⟨l, hl⟩ := lift_uniq ⟨fun p => s' p 0, (continuous_apply 0).comp s'.continuous⟩
    ⟨fun p => s p 0, (continuous_apply 0).comp s.continuous⟩
    (fun p => (congrArg Prod.fst (h' p)).symm)
  obtain ⟨m, hm⟩ := lift_uniq ⟨fun p => s' p 1, (continuous_apply 1).comp s'.continuous⟩
    ⟨fun p => s p 1, (continuous_apply 1).comp s.continuous⟩
    (fun p => (congrArg Prod.snd (h' p)).symm)
  refine ⟨l, m, ?_⟩
  ext p i
  fin_cases i
  · exact hl p
  · exact hm p

/-- the generators acting on `ℝ^3 → ℝ^2` -/
def mP (l m k : ℤ) : Mv p32 (pull pV3 (aP R)) (pull tV (eP R)) where
  f := gP l m k
  g := gT l m
  comm := by ext v i; fin_cases i <;> rfl
  ha := by
    show pull (pV3.comp (gP l m k)) (aP R) = _
    rw [pV3_gP]
  hε := by
    show pull (tV.comp (gT l m)) (eP R) = _
    rw [tV_gT]

def zP : Cochain R V3 0 := fun s => (kk (s (vx 0 0) 0) (s (vx 0 0) 1) (s (vx 0 0) 2) : R)
def nP : Cochain R V2 1 := fun s =>
  ((-(⌊s (vx 1 0) 0⌋ * (⌊s (vx 1 1) 1⌋ - ⌊s (vx 1 0) 1⌋)) : ℤ) : R)

lemma aP_eq : pull pV3 (aP R) = d 0 (zP R) + pull p32 (nP R) := by
  funext s
  have h := ZI_eq fstT sndT (pV3.comp s) ⟨fun p => s p 0, (continuous_apply 0).comp s.continuous⟩
    ⟨fun p => s p 1, (continuous_apply 1).comp s.continuous⟩
    ⟨fun p => s p 2, (continuous_apply 2).comp s.continuous⟩
    (fun t => ⟨rfl, rfl, (zt_mkT fstT sndT _ (co 0) (fun _ => rfl) (cc 2) (j3 (s t))).symm⟩)
  have h1 : pull pV3 (aP R) s = ((ZI fstT sndT (pV3.comp s) : ℤ) : R) := rfl
  rw [h1, h, Pi.add_apply, d0_apply]
  simp only [zP, ContinuousMap.comp_apply, vmap_vx]
  show ((kk (s (vx 1 1) 0) (s (vx 1 1) 1) (s (vx 1 1) 2)
    - kk (s (vx 1 0) 0) (s (vx 1 0) 1) (s (vx 1 0) 2)
    - ⌊s (vx 1 0) 0⌋ * (⌊s (vx 1 1) 1⌋ - ⌊s (vx 1 0) 1⌋) : ℤ) : R) =
    ((kk (s (vx 1 1) 0) (s (vx 1 1) 1) (s (vx 1 1) 2) : ℤ) : R)
    - ((kk (s (vx 1 0) 0) (s (vx 1 0) 1) (s (vx 1 0) 2) : ℤ) : R) +
    ((-(⌊s (vx 1 0) 0⌋ * (⌊s (vx 1 1) 1⌋ - ⌊s (vx 1 0) 1⌋)) : ℤ) : R)
  push_cast; ring

variable {R} in
lemma p32_inj {n : ℕ} (c : Cochain R V2 n) (h : pull p32 c = 0) : c = 0 := by
  funext σ
  let j : C(V2, V3) := ⟨fun w => ![w 0, w 1, 0], by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const⟩
  have h1 := congrFun h (j.comp σ)
  have h2 : p32.comp (j.comp σ) = σ := by ext p i; fin_cases i <;> rfl
  have h3 : c (p32.comp (j.comp σ)) = 0 := h1
  rw [h2] at h3; exact h3

lemma daP' : d 1 (pull pV3 (aP R)) = pull p32 (pull tV (eP R)) := by
  rw [d_pull, daP]; rfl

lemma deP' : d 2 (pull tV (eP R)) = 0 := by rw [d_pull, deP]; rfl

lemma dnP : d 1 (nP R) = pull tV (eP R) := by
  refine sub_eq_zero.1 (p32_inj _ ?_)
  have h := daP' R
  rw [aP_eq, map_add, dd, zero_add, d_pull] at h
  rw [pull_sub', h, sub_self]

lemma baseP : Acyc p32 (pull pV3 (aP R)) (pull tV (eP R))
    (InvE [mP R 0 0 1]) (InvB [mP R 0 0 1]) := by
  refine base_gen (daP' R) (deP' R) (zP R) (nP R) (aP_eq R) (dnP R) _ gT_zero ?_ ?_
  · funext s
    have h := kk_shift (s (vx 0 0) 0) (s (vx 0 0) 1) (s (vx 0 0) 2) 0 0 1
    have h2 : pull (gP 0 0 1) (zP R) s = ((kk (s (vx 0 0) 0 + ((0:ℤ):ℝ))
      (s (vx 0 0) 1 + ((0:ℤ):ℝ)) (s (vx 0 0) 2 + ((1:ℤ):ℝ) + ((0:ℤ):ℝ) * s (vx 0 0) 1) : ℤ) : R) :=
      rfl
    have h3 : s (vx 0 0) 2 + ((1:ℤ):ℝ) + ((0:ℤ):ℝ) * s (vx 0 0) 1 =
      s (vx 0 0) 2 + ((0:ℤ):ℝ) * s (vx 0 0) 1 + ((1:ℤ):ℝ) := by ring
    show pull (gP 0 0 1) (zP R) s - zP R s = 1
    rw [h2, h3, h]
    simp [zP]
  · intro n c
    obtain ⟨c', -, h⟩ := surj_one (R := R) (fun _ => False) (gP 0 0 1) (gP 0 0 (-1))
      (by rw [gP_comp]; exact gP_zero) (by rw [gP_comp]; exact gP_zero) (fun _ h => h.elim)
      (fun v => ⌊v 2⌋) (fun v => by
        show ⌊v 2 + ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * v 1⌋ = _
        rw [Int.cast_zero, zero_mul, add_zero, Int.floor_add_intCast]) (fun _ h => h.elim) c
      (fun _ h => h.elim)
    exact ⟨c', h⟩

def gensP : List (Mv p32 (pull pV3 (aP R)) (pull tV (eP R))) :=
  [mP R 1 0 0, mP R 0 1 0, mP R 0 0 1]

lemma acycP : Acyc p32 (pull pV3 (aP R)) (pull tV (eP R)) (InvE (gensP R)) (InvB (gensP R)) := by
  have go := @Acyc.step R _ V3 V2 _ _ p32 (pull pV3 (aP R)) (pull tV (eP R)) (daP' R) (deP' R)
    (fun n c => p32_inj c)
  have invE : ∀ l m k l' m' k', l + l' = 0 → m + m' = 0 → k + k' + l * m' = 0 →
      (gP l m k).comp (gP l' m' k') = ContinuousMap.id V3 := by
    intro l m k l' m' k' h1 h2 h3
    rw [gP_comp, h1, h2, h3, gP_zero]
  have invB : ∀ l m l' m', l + l' = 0 → m + m' = 0 →
      (gT l m).comp (gT l' m') = ContinuousMap.id V2 := by
    intro l m l' m' h1 h2
    rw [gT_comp, h1, h2, gT_zero]
  have f0 : ∀ v : V2, ∀ l m, gT l m v 0 = v 0 + l := fun _ _ _ => rfl
  have f1 : ∀ v : V2, ∀ l m, gT l m v 1 = v 1 + m := fun _ _ _ => rfl
  have fl : ∀ (v : V2) (l m : ℤ) (i : Fin 2), gT l m v i = v i → ⌊gT l m v i⌋ = ⌊v i⌋ :=
    fun v l m i h => by rw [h]
  refine go (mkStepG _ (mP R (-1) 0 0) _ (invE _ _ _ _ _ _ rfl rfl rfl)
    (invE _ _ _ _ _ _ rfl rfl rfl) (invB _ _ _ _ rfl rfl) (invB _ _ _ _ rfl rfl)
    (fun v => ⌊v 0⌋) ?_ ?_ ?_) <|
    go (mkStepG _ (mP R 0 (-1) 0) _ (invE _ _ _ _ _ _ rfl rfl rfl)
    (invE _ _ _ _ _ _ rfl rfl rfl) (invB _ _ _ _ rfl rfl) (invB _ _ _ _ rfl rfl)
    (fun v => ⌊v 1⌋) ?_ ?_ ?_) (baseP R)
  · intro v; show ⌊gT 1 0 v 0⌋ = _; rw [f0, Int.floor_add_intCast]
  · intro h hh v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> refine fl v _ _ 0 ?_ <;> rw [f0] <;> simp
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · refine Or.inr ⟨mP R 0 0 1, by simp, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
        simp only [mP, gT_comp, gP_comp] <;> rfl
    · refine Or.inl ⟨?_, ?_⟩ <;> simp only [mP, gT_comp, gP_comp] <;> rfl
  · intro v; show ⌊gT 0 1 v 1⌋ = _; rw [f1, Int.floor_add_intCast]
  · intro h hh v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh
    refine fl v _ _ 1 ?_
    rw [f1]; simp
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh
    refine Or.inl ⟨?_, ?_⟩ <;> simp only [mP, gT_comp, gP_comp] <;> rfl

/-- the cone of `P → T²` is acyclic -/
theorem cone_nil : FullAcyc (prj fstT sndT) (aP R) (eP R) := by
  refine descendG pV3 tV (by ext1 v; rfl) (gensP R) ?_ ?_ (fun n => liftP) (fun n => liftT) ?_ ?_
    (acycP R)
  · intro t ht
    simp only [gensP, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> exact pV3_gP _ _ _
  · intro t ht
    simp only [gensP, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> exact tV_gT _ _
  · intro n c hc s s' h
    obtain ⟨l, m, k, rfl⟩ := uniqP s s' h
    exact (congrFun (invP_all c (hc (mP R 1 0 0) (by simp [gensP]))
      (hc (mP R 0 1 0) (by simp [gensP])) (hc (mP R 0 0 1) (by simp [gensP])) l m k) s).symm
  · intro n c hc s s' h
    obtain ⟨l, m, rfl⟩ := uniqT s s' h
    have e1 := pull_zpow (fun i => gT i 0) gT_zero (fun i j => by rw [gT_comp]; simp) c
      (hc (mP R 1 0 0) (by simp [gensP])) l
    have e2 := pull_zpow (fun i => gT 0 i) gT_zero (fun i j => by rw [gT_comp]; simp) c
      (hc (mP R 0 1 0) (by simp [gensP])) m
    have e : gT l m = (gT 0 m).comp (gT l 0) := by rw [gT_comp]; simp
    have h2 : pull (gT l m) c = c := by
      rw [e]
      show pull (gT l 0) (pull (gT 0 m) c) = c
      rw [e2, e1]
    exact (congrFun h2 s).symm

end nil

/-! #### Freeness of the cohomology of `B` over a principal ideal domain -/

section free
variable {R : Type} [CommRing R]

abbrev V0 : Type := Fin 0 → ℝ
def toPt {X : Type} [TopologicalSpace X] : C(X, V0) := ContinuousMap.const _ 0

/-- the inclusion of a circle into `P` over `{0} × S¹` -/
def cirP : C(𝕋, P) :=
  mkT fstT sndT ⟨fun t => (0, t), by fun_prop⟩ (ContinuousMap.const _ 0) (fun _ => rfl)
    (ContinuousMap.const _ 0)
def ptP : C(V0, P) := cirP.comp (ContinuousMap.const _ 0)

lemma cone_torus : FullAcyc fstT (wc R sndT) (0 : Cochain R 𝕋 2) := by
  refine (cone_product R).retract
    (iE := ⟨fun p => (cirP p.1, p.2), by fun_prop⟩) (iB := cirP)
    (rE := ⟨fun b => (sndT (prj fstT sndT b.1), b.2), by fun_prop⟩)
    (rB := sndT.comp (prj fstT sndT)) ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · ext1 p; rfl
  · ext1 p; rfl
  · rfl
  · rfl

lemma cone_circle : FullAcyc (toPt : C(𝕋, V0)) (wc R (ContinuousMap.id 𝕋)) (0 : Cochain R V0 2) := by
  refine (cone_product R).retract
    (iE := ⟨fun t => (ptP 0, t), by fun_prop⟩) (iB := ptP)
    (rE := tB) (rB := toPt) ?_ ?_ ?_ ?_ ?_ ?_
  · ext1 t
    show ptP 0 = ptP _
    exact congrArg ptP (Subsingleton.elim _ _)
  · ext1 t; exact Subsingleton.elim _ _
  · ext1 t; rfl
  · ext1 t; exact Subsingleton.elim _ _
  · rfl
  · rfl

section triv
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {π : C(E, B)} {a : Cochain R E 1}

/-- representatives of cocycles for a bundle with `ε = 0` -/
lemma triv_rep (h : FullAcyc π a (0 : Cochain R B 2)) {n : ℕ} (c : Cochain R E (n+1))
    (hc : d (n+1) c = 0) : ∃ (y : Cochain R B (n+1)) (x : Cochain R B n) (w : Cochain R E n),
      d (n+1) y = 0 ∧ d n x = 0 ∧ c = Psi π a y x - d n w := by
  obtain ⟨w', -, y', -, x', -, e1, e2, e3⟩ := h.2 n c trivial 0 trivial 0 trivial
    ⟨map_zero _, by rw [DT_zero, map_zero], by rw [Psi_zero, hc]; rfl⟩
  refine ⟨y', x', w', ?_, e3.symm, e1⟩
  rw [DT, cup_zero', smul_zero, add_zero] at e2
  exact e2.symm

/-- if the base has no cohomology in degrees `n+1`, `n+2`, the total space has none in degree
`n+2` -/
lemma triv_van (ha : d 1 a = 0) (h : FullAcyc π a (0 : Cochain R B 2)) {n : ℕ}
    (h1 : ∀ x : Cochain R B (n+1), d (n+1) x = 0 → ∃ u, d n u = x)
    (h2 : ∀ x : Cochain R B (n+2), d (n+2) x = 0 → ∃ u, d (n+1) u = x)
    (c : Cochain R E (n+2)) (hc : d (n+2) c = 0) : ∃ u, d (n+1) u = c := by
  obtain ⟨y, x, w, hy, hx, rfl⟩ := triv_rep h c hc
  obtain ⟨y', rfl⟩ := h2 y hy
  obtain ⟨x', rfl⟩ := h1 x hx
  refine ⟨Psi π a y' x' - w, ?_⟩
  have h3 := d_Psi (π := π) (a := a) (ε := 0) (by rw [ha]; rfl) y' x'
  rw [map_sub, h3, DT, cup_zero', smul_zero, add_zero]

end triv

lemma circle_one (c : Cochain R 𝕋 1) (hc : d 1 c = 0) :
    ∃ (r : R) (u : Cochain R 𝕋 0), c = r • wc R (ContinuousMap.id 𝕋) + d 0 u := by
  obtain ⟨y, x, w, hy, hx, rfl⟩ := triv_rep (n := 0) cone_circle c hc
  obtain ⟨y', rfl⟩ := contr y hy
  obtain ⟨r, rfl⟩ := constR x hx
  refine ⟨r, pull toPt y' - w, ?_⟩
  have h1 : pull (toPt : C(𝕋, V0)) (fun _ => r : Cochain R V0 0) = fun _ => r := rfl
  rw [Psi, h1, cup_const1, map_sub, d_pull]
  abel

lemma circle_van {n : ℕ} (c : Cochain R 𝕋 (n+2)) (hc : d (n+2) c = 0) : ∃ u, d (n+1) u = c :=
  triv_van (dwc R _) cone_circle contr contr c hc

lemma torus_two (c : Cochain R (𝕋 × 𝕋) 2) (hc : d 2 c = 0) :
    ∃ (r : R) (u : Cochain R (𝕋 × 𝕋) 1),
      c = r • cup (p := 1) (q := 1) (wc R fstT) (wc R sndT) + d 1 u := by
  obtain ⟨y, x, w, hy, hx, rfl⟩ := triv_rep (n := 1) cone_torus c hc
  obtain ⟨y', rfl⟩ := circle_van y hy
  obtain ⟨r, u, rfl⟩ := circle_one x hx
  refine ⟨r, pull fstT y' + cup (p := 0) (q := 1) (pull fstT u) (wc R sndT) - w, ?_⟩
  have h1 : pull fstT (r • wc R (ContinuousMap.id 𝕋) + d 0 u) =
      r • wc R fstT + d 0 (pull fstT u) := rfl
  have h2 := d_cup1 (n := 0) (pull fstT u) (wc R sndT)
  rw [dwc, cup_zero', smul_zero, add_zero] at h2
  rw [Psi, h1, cup_add', cup_smul', map_sub, map_add]
  have h4 : d 1 (pull fstT y') = pull fstT (d (0+1) y') := rfl
  have h3 : d 1 (cup (p := 0) (q := 1) (pull fstT u) (wc R sndT)) =
    cup (p := 1) (q := 1) (d 0 (pull fstT u)) (wc R sndT) := h2
  rw [h3, h4]
  abel

lemma torus_van {n : ℕ} (c : Cochain R (𝕋 × 𝕋) (n+3)) (hc : d (n+3) c = 0) :
    ∃ u, d (n+2) u = c :=
  triv_van (dwc R _) cone_torus circle_van circle_van c hc

variable (R) in
/-- the cohomology is finite free in each degree -/
def Good (X : Type) [TopologicalSpace X] : Prop :=
  ∀ n, Module.Free R (H R X n) ∧ Module.Finite R (H R X n)

lemma good_of_equiv {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (h : Module.Free R M ∧ Module.Finite R M) :
    Module.Free R N ∧ Module.Finite R N := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩

lemma good_sub [IsDomain R] [IsPrincipalIdealRing R] {M : Type} [AddCommGroup M] [Module R M]
    (h : Module.Free R M ∧ Module.Finite R M) (N : Submodule R M) :
    Module.Free R N ∧ Module.Finite R N := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨inferInstance, inferInstance⟩

lemma good_prod {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (h : Module.Free R M ∧ Module.Finite R M) (h' : Module.Free R N ∧ Module.Finite R N) :
    Module.Free R (M × N) ∧ Module.Finite R (M × N) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  exact ⟨inferInstance, inferInstance⟩

lemma good_step [IsDomain R] [IsPrincipalIdealRing R] {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] {π : C(E, B)} {a : Cochain R E 1} {ε : Cochain R B 2}
    (hda : d 1 a = pull π ε) (hε : ε ∈ cocycles R B 2)
    (hinj : ∀ n (c : Cochain R B n), pull π c = 0 → c = 0) (h : FullAcyc π a ε) (hB : Good R B)
    (hC : ∀ n, Module.Free R (Coker (cls ε hε) n) ∧ Module.Finite R (Coker (cls ε hε) n)) :
    Good R E := by
  obtain ⟨Φ⟩ := splitting hda hε hinj h fun n => by
    have := (good_sub (hB n) (eulerKer (cls ε hε) n)).1
    infer_instance
  intro n
  cases n with
  | zero => exact good_of_equiv Φ.zero (hC 0)
  | succ n => exact good_of_equiv (Φ.succ n) (good_prod (hC _) (good_sub (hB n) _))

lemma image_zero {B : Type} [TopologicalSpace B] (h0 : (0 : Cochain R B 2) ∈ cocycles R B 2) :
    ∀ n, eulerImage (cls (0 : Cochain R B 2) h0) n = ⊥
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have h : cls (0 : Cochain R B 2) h0 = 0 := (Submodule.Quotient.mk_eq_zero _).2 (zero_mem _)
    show LinearMap.range ((cupH R B n 2).flip _) = ⊥
    rw [h, map_zero, LinearMap.range_zero]

lemma good_triv [IsDomain R] [IsPrincipalIdealRing R] {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] {π : C(E, B)} {a : Cochain R E 1} (hda : d 1 a = 0)
    (hinj : ∀ n (c : Cochain R B n), pull π c = 0 → c = 0) (h : FullAcyc π a (0 : Cochain R B 2))
    (hB : Good R B) : Good R E :=
  good_step (hε := zero_mem _) (by rw [hda]; rfl) hinj h hB fun n =>
    good_of_equiv (Submodule.quotEquivOfEqBot _ (image_zero _ n)).symm (hB n)

lemma good_zero {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : ∀ c : Cochain R X (n+1), d (n+1) c = 0 → ∃ u, d n u = c) (c : H R X (n+1)) : c = 0 := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact (cls_zero c hc).2 (h c hc)

lemma good_pt : Good R V0 := by
  intro n
  cases n with
  | zero =>
    let f : R →ₗ[R] H R V0 0 :=
      { toFun := fun r => cls (fun _ => r) (d_const r)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine good_of_equiv (LinearEquiv.ofBijective f ⟨?_, ?_⟩) ⟨inferInstance, inferInstance⟩
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro r hr
      exact congrFun ((cls_zero0 _ _).1 hr) (ContinuousMap.const _ 0)
    · intro c
      obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨r, rfl⟩ := constR c hc
      exact ⟨r, rfl⟩
  | succ n =>
    have : Subsingleton (H R V0 (n+1)) := ⟨fun a b => by rw [good_zero contr a, good_zero contr b]⟩
    exact ⟨inferInstance, inferInstance⟩

lemma inj_section {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {π : C(E, B)}
    (hs : ∀ n (τ : C(Simplex n, B)), ∃ s, π.comp s = τ) (n : ℕ) (c : Cochain R B n)
    (h : pull π c = 0) : c = 0 := by
  funext τ
  obtain ⟨s, rfl⟩ := hs n τ
  exact congrFun h s

variable [IsDomain R] [IsPrincipalIdealRing R]

lemma good_circle : Good R 𝕋 :=
  good_triv (dwc R _) (inj_section fun _ _ => ⟨ContinuousMap.const _ 0,
    ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩) cone_circle good_pt

lemma good_torus : Good R (𝕋 × 𝕋) :=
  good_triv (dwc R _) (inj_section fun _ τ => ⟨⟨fun p => (τ p, 0), by fun_prop⟩, rfl⟩)
    cone_torus good_circle

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma image_nil (n : ℕ) : eulerImage (cls (eP R) (deP R)) (n+2) = ⊤ := by
  rw [eq_top_iff]
  rintro c -
  cases n with
  | zero =>
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨r, u, rfl⟩ := torus_two c hc
    refine ⟨cls (fun _ => -r) (d_const _), (cupH_cls (d_const _) (deP R)).trans
      ((Submodule.Quotient.eq _).2 ⟨-u, ?_⟩)⟩
    show d 1 (-u) = cup (p := 0) (q := 2) (fun _ => -r) (eP R) - _
    rw [cup_const2, eP, map_neg, smul_neg, neg_smul, neg_neg]
    exact (sub_add_cancel_left _ _).symm
  | succ n =>
    rw [good_zero torus_van c]
    exact zero_mem _

lemma good_P : Good R P := by
  refine good_step (daP R) (deP R) (inj_section fun _ τ => ?_) (cone_nil R) good_torus ?_
  · obtain ⟨s, rfl⟩ := liftT τ
    refine ⟨pV3.comp ⟨fun p => ![s p 0, s p 1, 0], ?_⟩, rfl⟩
    have h0 : Continuous fun p => s p 0 := (continuous_apply 0).comp s.continuous
    have h1 : Continuous fun p => s p 1 := (continuous_apply 1).comp s.continuous
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact h0
    · exact h1
    · exact continuous_const
  · intro n
    match n with
    | 0 => exact good_of_equiv (Submodule.quotEquivOfEqBot _ rfl).symm (good_torus 0)
    | 1 => exact good_of_equiv (Submodule.quotEquivOfEqBot _ rfl).symm (good_torus 1)
    | n + 2 =>
      have : Subsingleton (Coker (cls (eP R) (deP R)) (n+2)) :=
        Submodule.Quotient.subsingleton_iff.2 (image_nil n)
      exact ⟨inferInstance, inferInstance⟩

/-- the cohomology of `B` is finite free -/
theorem good_B : Good R BB :=
  good_triv (dcT0 R) (inj_section fun _ τ => ⟨⟨fun p => (τ p, 0), by fun_prop⟩, rfl⟩)
    (cone_product R) good_P

end free

/-- **The additive isomorphism of the source holds for the example over every principal ideal
domain**, in particular for integral cohomology. -/
theorem additive_splitting_pid (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    Nonempty (GradedIso EE (eH R)) :=
  additive_splitting R fun n => by
    have := (good_sub (good_B n) (eulerKer (eH R) n)).1
    infer_instance

section coefficients
variable {R : Type} [CommRing R]

lemma mk_pair_zero (x : eulerKer (eH R) 1) :
    ((Submodule.Quotient.mk (cupH R BB 1 (1 + 1) (yH R) 0),
      ⟨cupH R BB 1 1 (yH R) x.1, cup_mem_eulerKer (yH R) x.2⟩) :
        Coker (eH R) (1 + 1 + 1) × eulerKer (eH R) (1 + 1)) =
    (0, ⟨cupH R BB 1 1 (yH R) x.1, cup_mem_eulerKer (yH R) x.2⟩) :=
  Prod.ext mk_cup_zero rfl

lemma lin_ker (Φ : GradedIso EE (eH R)) (hΦ : Φ.IsLinear piE) (x : eulerKer (eH R) 1) :
    Φ.succ (1 + 1) (0, ⟨cupH R BB 1 1 (yH R) x.1, cup_mem_eulerKer (yH R) x.2⟩) =
        cupH R EE 1 (1 + 1) (pullH R piE 1 (yH R)) (Φ.succ 1 (0, x)) :=
  (congrArg (Φ.succ (1 + 1)) (mk_pair_zero x)).symm.trans (hΦ.succ_succ 1 1 (yH R) 0 x).2

/-- A linear isomorphism would provide a lift of `x ⊗ α` that is annihilated by `y`. -/
lemma exists_corrected (Φ : GradedIso EE (eH R)) (hΦ : Φ.IsLinear piE) :
    ∃ (c : R) (y : H R BB (1 + 1)),
      cupH R EE 1 (1 + 1) (pullH R piE 1 (yH R)) (XH R - c • pullH R piE (1 + 1) y) = 0 := by
  obtain ⟨c, c', hcc, base⟩ := base_part Φ hΦ
  exact ⟨c, correction (Φ.succ 1) (Φ.succ (1 + 1))
    (fun y => Submodule.Quotient.mk y) (fun y => Submodule.Quotient.mk y)
    (Submodule.Quotient.mk_surjective _) (pullH R piE (1 + 1)) (pullH R piE (1 + 1 + 1))
    (cupH R BB 1 (1 + 1) (yH R)) (cupH R EE 1 (1 + 1) (pullH R piE 1 (yH R)))
    (fun x => ⟨cupH R BB 1 1 (yH R) x.1, cup_mem_eulerKer (yH R) x.2⟩) c c' hcc
    (base 1) (base (1 + 1)) (pullH_cup piE 1 (1 + 1) (yH R)) (lin_ker Φ hΦ) (XH R) (NH R) y_XH⟩

lemma XH_sub (c : R) (u : Cochain R BB 2) (hu : u ∈ cocycles R BB 2) :
    ∃ hω : cup (p := 1) (q := 1) (pull piE (cA R)) (aa R) + pull piE (kap R - c • u) ∈
      cocycles R EE 2, XH R - c • pullH R piE 2 (cls u hu) = cls _ hω := by
  have e : cup (p := 1) (q := 1) (pull piE (cA R)) (aa R) + pull piE (kap R - c • u) =
      cup (p := 1) (q := 1) (pull piE (cA R)) (aa R) + pull piE (kap R) - c • pull piE u := by
    funext σ
    exact (add_sub_assoc _ _ _).symm
  have h' : cup (p := 1) (q := 1) (pull piE (cA R)) (aa R) + pull piE (kap R) - c • pull piE u ∈
      cocycles R EE 2 :=
    sub_mem lift_cocycle (Submodule.smul_mem _ c (pull_mem_cocycles piE hu))
  exact ⟨e.symm ▸ h', (congrArg (fun z => XH R - c • z) (pullH_cls piE hu)).trans
    (cls_congr e (e.symm ▸ h') h').symm⟩

/-- No lift of `x ⊗ α` is annihilated by `y`. -/
lemma corrected_ne_zero [Nontrivial R] (c : R) (y : H R BB 2) :
    cupH R EE 1 2 (pullH R piE 1 (yH R)) (XH R - c • pullH R piE 2 y) ≠ 0 := by
  intro h
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨hω, e⟩ := XH_sub c u hu
  have h1 : cupH R EE 1 2 (pullH R piE 1 (yH R)) (cls _ hω) = 0 :=
    (congrArg (cupH R EE 1 2 (pullH R piE 1 (yH R))) e).symm.trans h
  have h2 : cls (cup (p := 1) (q := 2) (pull piE (cY R)) _)
      (cup_mem_cocycles (pull_mem_cocycles piE (dY R)) hω) = 0 :=
    ((congrArg (fun z => cupH R EE 1 2 z (cls _ hω)) (pullH_cls piE (dY R))).trans
      (cupH_cls (pull_mem_cocycles piE (dY R)) hω)).symm.trans h1
  obtain ⟨w, hw⟩ := (cls_zero (n := 2) _ _).1 h2
  exact no_lift _ w hw.symm

/-- For every nontrivial coefficient ring, no graded isomorphism is linear over `coker e`. -/
theorem no_iso [Nontrivial R] (Φ : GradedIso EE (eH R)) (hΦ : Φ.IsLinear piE) : False := by
  obtain ⟨c, y, h⟩ := exists_corrected Φ hΦ
  exact corrected_ne_zero c y h

end coefficients

/-- **The same bundle is a counterexample for every nontrivial commutative coefficient ring**, in
particular for `ℤ` and for every field: whatever additive graded isomorphism is chosen, it is not
linear over `coker e`. -/
private theorem fails_for_every_ring (R : Type) [CommRing R] [Nontrivial R] :
    IsCircleBundle piE ∧ IsEulerClass piE (eH R) ∧ ¬ ∃ Φ : GradedIso EE (eH R), Φ.IsLinear piE :=
  ⟨bundleE, eulerE R, fun ⟨Φ, hΦ⟩ => no_iso Φ hΦ⟩

/-- Integral coefficients: the additive isomorphism exists, but none is linear over `coker e`. -/
private theorem fails_int :
    IsCircleBundle piE ∧ IsEulerClass piE (eH ℤ) ∧ Nonempty (GradedIso EE (eH ℤ)) ∧
      ¬ ∃ Φ : GradedIso EE (eH ℤ), Φ.IsLinear piE :=
  ⟨bundleE, eulerE ℤ, additive_splitting_pid ℤ, (fails_for_every_ring ℤ).2.2⟩

/-- Field coefficients: the additive isomorphism exists, but none is linear over `coker e`. -/
private theorem fails_field (k : Type) [Field k] :
    IsCircleBundle piE ∧ IsEulerClass piE (eH k) ∧ Nonempty (GradedIso EE (eH k)) ∧
      ¬ ∃ Φ : GradedIso EE (eH k), Φ.IsLinear piE :=
  ⟨bundleE, eulerE k, additive_splitting k fun _ => inferInstance, (fails_for_every_ring k).2.2⟩

end OMA.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204322.main) := by
  intro hmain
  obtain ⟨h1, h2, h3, h4⟩ := OMA.Aux.fails_int
  exact h4 (hmain ℤ OMA.Aux.EE OMA.Aux.BB OMA.Aux.piE (OMA.Aux.eH ℤ) h1 h2 h3)
