import OMAStatements.S_arxiv_2511_01424

namespace OMA.S_arxiv_2511_01424

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

noncomputable section

variable {d : ℕ}

abbrev Sites (d : ℕ) := Finset (Lattice d)
abbrev Event (d : ℕ) := Set (Configuration d)
abbrev Profile (d : ℕ) := Sites d → ℝ

def shift (v : Lattice d) (A : Sites d) : Sites d :=
  A.image (fun b => v + b)

def mass (p : UnitInterval) (E : Event d) : ℝ :=
  (bondLaw d p E).toReal

def both (r : ℝ) (p : UnitInterval) (A B : Sites d) (w : Lattice d) : ℝ :=
  mass p (hitEvent r w A ∩ hitEvent r w B)

def triple (r : ℝ) (p : UnitInterval) (z w : Lattice d) : ℝ :=
  both r p {z} {0} w

def box (d n : ℕ) : Set (Lattice d) :=
  {x | ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ)}

def inner (v : Lattice d) (n : ℕ) : Set (Bond d) :=
  {e | ∃ x ∈ box d n, ∃ y ∈ box d n, e = s(v + x, v + y)}

def escapesTwice (d : ℕ) : Filter (Lattice d × Lattice d) :=
  (atInfinity d).bind fun z => (atInfinity d).map (Prod.mk z)

structure Probe (d : ℕ) (ι : Type) where
  origin : ι → Lattice d
  target : ι → Lattice d
  remote : ι → Sites d
  denom : ι → ℝ

variable {ι : Type}

def score (r : ℝ) (p : UnitInterval) (q : Probe d ι) (A : Sites d) (i : ι) : ℝ :=
  both r p (shift (q.origin i) A) (q.remote i) (q.target i) / q.denom i

def loss (r : ℝ) (p : UnitInterval) (q : Probe d ι) (n : ℕ) (i : ι) : ℝ :=
  mass p {ω | ω ∈ hitEvent r (q.target i) (q.remote i) ∧
    ω \ inner (q.origin i) n ∉ hitEvent r (q.target i) (q.remote i)} / q.denom i

structure Regular (r : ℝ) (p : UnitInterval) (F : Filter ι) (q : Probe d ι) : Prop where
  far : ∀ n, ∀ᶠ i in F, q.target i - q.origin i ∉ box d n
  pos : ∀ᶠ i in F, 0 < q.denom i
  bound : ∃ M : ℝ, ∀ x, ∀ᶠ i in F, score r p q {x} i ≤ M
  del : ∀ n, Tendsto (loss r p q n) F (𝓝 0)

def simpleProbe (d : ℕ) (r : ℝ) (p : UnitInterval) : Probe d (Lattice d) :=
  ⟨fun _ => 0, id, fun w => {w}, twoPoint r p⟩

def rightProbe (d : ℕ) (r : ℝ) (p : UnitInterval) : Probe d (Lattice d × Lattice d) :=
  ⟨Prod.fst, Prod.snd, fun _ => {0}, fun i => triple r p i.1 i.2⟩

def leftProbe (r : ℝ) (p : UnitInterval) (B : Sites d) : Probe d (Lattice d × Lattice d) :=
  ⟨fun _ => 0, Prod.snd, fun i => shift i.1 B, fun i => triple r p i.1 i.2⟩

def Decay (d : ℕ) (r : ℝ) (p : UnitInterval) : Prop :=
  ∃ a : ℝ, 0 < a ∧
    Tendsto (fun z => twoPoint r p z * euclideanNorm z ^ ((d : ℝ) - 2))
      (atInfinity d) (𝓝 a)

def powerWeight (d : ℕ) (a : ℝ) (x : Lattice d) : ℝ :=
  (1 + euclideanNorm x) ^ (a - (d : ℝ))

def triangleTerm (t : Lattice d → ℝ) (x : Lattice d) (u : Lattice d × Lattice d) : ℝ :=
  t u.1 * t (u.2 - u.1) * t (x - u.2)

structure Diagrams (d : ℕ) (t : Lattice d → ℝ) : Prop where
  even : ∀ x, t (-x) = t x
  size : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ x, c * powerWeight d 2 x ≤ t x ∧ t x ≤ C * powerWeight d 2 x
  bubble : ∃ C : ℝ, ∀ x, Summable (fun y => t y * t (x - y)) ∧
    (∑' y, t y * t (x - y)) ≤ C * powerWeight d 4 x
  triangle : ∃ C : ℝ, ∀ x, Summable (triangleTerm t x) ∧
    (∑' u, triangleTerm t x u) ≤ C * powerWeight d 6 x
  split : ∃ C : ℝ, ∀ x y, t x * t y ≤ C * t (x - y) * (t x + t y)

def witnessed (E : Event d) : Prop :=
  ∀ ω : Configuration d, ω ∈ E ↔ ∃ s : Finset (Bond d), (↑s : Configuration d) ⊆ ω ∧ (↑s : Configuration d) ∈ E

def apartBits (E G : Event d) : Event d :=
  {ω | ∃ s t : Finset (Bond d), (↑s : Configuration d) ⊆ ω ∧ (↑t : Configuration d) ⊆ ω ∧ Disjoint s t ∧
    (↑s : Configuration d) ∈ E ∧ (↑t : Configuration d) ∈ G}

def readsOnly (S : Set (Bond d)) (E : Event d) : Prop :=
  ∀ ω ω' : Configuration d, ω ∩ S = ω' ∩ S → (ω ∈ E ↔ ω' ∈ E)

def moveConfig (v : Lattice d) (ω : Configuration d) : Configuration d :=
  {e | Sym2.map (fun x => v + x) e ∈ ω}

structure Basics (d : ℕ) (r : ℝ) (p : UnitInterval) : Prop where
  nb : (atInfinity d).NeBot
  param : 0 < (p : ℝ) ∧ (p : ℝ) < 1
  tau : ∀ x : Lattice d, 0 < twoPoint r p x
  diag : Diagrams d (twoPoint r p)
  finite : ∀ x : Lattice d, ∀ᵐ ω ∂bondLaw d p, {y | connected r ω x y}.Finite
  move : ∀ (v : Lattice d) (E : Event d), MeasurableSet E →
    mass p (moveConfig v ⁻¹' E) = mass p E
  indep : ∀ (S : Set (Bond d)) (E G : Event d), MeasurableSet E → MeasurableSet G →
    readsOnly S E → readsOnly Sᶜ G → mass p (E ∩ G) = mass p E * mass p G
  bits : ∀ s t : Finset (Bond d), Disjoint s t →
    mass p {ω : Configuration d | (↑s : Configuration d) ⊆ ω ∧ Disjoint (↑t : Configuration d) ω} =
      (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ t.card
  meas : ∀ E : Event d, witnessed E → MeasurableSet E
  fkg : ∀ E G : Event d, witnessed E → witnessed G → mass p E * mass p G ≤ mass p (E ∩ G)
  bk : ∀ E G : Event d, witnessed E → witnessed G →
    mass p (apartBits E G) ≤ mass p E * mass p G
  ordinary : Regular r p (atInfinity d) (simpleProbe d r p)
  single : ∀ x : Lattice d, Tendsto (capacityRatio r p {x}) (atInfinity d) (𝓝 1)
  translate : ∀ (v : Lattice d) (A : Sites d) (a : ℝ),
    Tendsto (capacityRatio r p A) (atInfinity d) (𝓝 a) →
    Tendsto (capacityRatio r p (shift v A)) (atInfinity d) (𝓝 a)

abbrev Mark (d : ℕ) := Set (Lattice d × Lattice d) × Set (Lattice d)

def readCut (r : ℝ) (n : ℕ) (a : Lattice d × Configuration d) : Mark d :=
  let ω := a.2 \ inner 0 n
  ({xy | xy.1 ∈ box d n ∧ xy.2 ∈ box d n ∧ connected r ω xy.1 xy.2},
   {x | x ∈ box d n ∧ connected r ω a.1 x})

def Port (d : ℕ) (r : ℝ) (n : ℕ) :=
  {b : Mark d // ∃ a : Lattice d × Configuration d,
    a.1 ∉ box d n ∧ readCut r n a = b ∧ b.2.Nonempty}

def realize {r : ℝ} {n : ℕ} (b : Port d r n) : Lattice d × Configuration d :=
  Classical.choose b.property

def refill {r : ℝ} {m : ℕ} (b : Port d r m) (ω : Configuration d) : Configuration d :=
  ((realize b).2 \ inner 0 m) ∪ (ω ∩ inner 0 m)

def kernel {r : ℝ} (p : UnitInterval) {n m : ℕ} (b : Port d r m) (c : Port d r n) : ℝ :=
  mass p {ω | readCut r n ((realize b).1, refill b ω) = c.val}

def testHit {r : ℝ} (p : UnitInterval) {n : ℕ} (b : Port d r n) (A : Sites d) : ℝ :=
  mass p {ω | refill b ω ∈ hitEvent r (realize b).1 A}

structure Flow (d : ℕ) (r : ℝ) where
  wt : (n : ℕ) → Port d r n → ℝ
  h : Profile d

variable {r : ℝ} {p : UnitInterval}

def site (u : Flow d r) (x : Lattice d) : ℝ := u.h {x}

structure Valid (p : UnitInterval) (u : Flow d r) : Prop where
  nonneg : ∀ n b, 0 ≤ u.wt n b
  consistent : ∀ n m, n ≤ m → ∀ c, u.wt n c = ∑' b, u.wt m b * kernel p b c
  eval : ∀ n (A : Sites d), (↑A : Set (Lattice d)) ⊆ box d n →
    u.h A = ∑' b, u.wt n b * testHit p b A
  bounded : ∃ M : ℝ, ∀ x, site u x ≤ M

def Base (p : UnitInterval) (k : Flow d r) : Prop :=
  Valid p k ∧ ∀ x, site k x = 1

def Limited (p : UnitInterval) (u : Flow d r) : Prop :=
  Valid p u ∧ ∀ x, 0 ≤ site u x ∧ site u x ≤ 1

def overlap (p : UnitInterval) (u v : Flow d r) (n : ℕ) (x : Lattice d) : ℝ :=
  ∑' b, min (u.wt n b) (v.wt n b) * testHit p b {x}

def Separate (p : UnitInterval) (u v : Flow d r) : Prop :=
  ∀ x, ∀ ε : ℝ, 0 < ε → ∃ n, x ∈ box d n ∧ overlap p u v n x ≤ ε

def common (u v : Flow d r) (x : Lattice d) : ℝ := min (site u x) (site v x)

def Moves (u v : Flow d r) : Prop :=
  ∀ z, ∃ D : ℝ, 0 < D ∧ ∀ y, site u y ≤ site u (y + z) + D * common u v y

def UniqueFlow (d : ℕ) (r : ℝ) (p : UnitInterval) : Prop :=
  ∀ k : Flow d r, Base p k → ∀ u : Flow d r, Valid p u →
    ∀ A, u.h A = k.h A * site u 0

def Extracts (d : ℕ) (r : ℝ) (p : UnitInterval) : Prop :=
  ∀ {ι : Type} (F : Filter ι), F.NeBot → ∀ q : Probe d ι, Regular r p F q →
    ∃ G : Filter ι, G ≤ F ∧ G.NeBot ∧ ∃ u : Flow d r,
      Valid p u ∧ ∀ A, Tendsto (score r p q A) G (𝓝 (u.h A))

structure Exterior (d : ℕ) (r : ℝ) (p : UnitInterval) : Prop where
  finite : ∀ n, Finite (Port d r n)
  compose : ∀ n l m : ℕ, n ≤ l → l ≤ m → ∀ (b : Port d r m) (c : Port d r n),
    kernel p b c = ∑' a : Port d r l, kernel p b a * kernel p a c
  project : ∀ n m : ℕ, n ≤ m → ∀ (b : Port d r m) (A : Sites d),
    (↑A : Set (Lattice d)) ⊆ box d n →
    testHit p b A = ∑' a : Port d r n, kernel p b a * testHit p a A
  extract : Extracts d r p
  alternative : ¬ UniqueFlow d r p → (∃ k : Flow d r, Base p k) →
    ∃ u v : Flow d r, Limited p u ∧ Limited p v ∧ Separate p u v ∧
      0 < site u 0 ∧ 0 < site v 0 ∧ Moves u v

structure Averages (d : ℕ) (r : ℝ) (p : UnitInterval) where
  T : ℕ → (Lattice d → ℝ) → ℝ
  scale : ∀ N (f g : Lattice d → ℝ) (a : ℝ),
    (∀ y, a * f y ≤ g y) → a * T N f ≤ T N g
  add : ∀ N (f g h : Lattice d → ℝ) (a : ℝ),
    (∀ y, f y ≤ g y + a * h y) → T N f ≤ T N g + a * T N h
  lower : ∀ u : Flow d r, Limited p u → ∀ᶠ N in atTop, site u 0 ≤ T N (site u)
  upper : ∀ u : Flow d r, Limited p u → ∀ ε : ℝ, 0 < ε →
    ∃ (s : Lattice d) (C : ℝ), 0 < C ∧ ∀ x, ∀ᶠ N in atTop,
      T N (fun y => site u (y + (x + s))) ≤ C * site u x + ε
  small : ∀ u v : Flow d r, Limited p u → Limited p v → Separate p u v →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, T N (common u v) ≤ ε

structure Remote (d : ℕ) (r : ℝ) (p : UnitInterval) : Prop where
  right : Regular r p (escapesTwice d) (rightProbe d r p)
  left : ∀ B : Sites d, Regular r p (escapesTwice d) (leftProbe r p B)

theorem reverse_distance (x y : Lattice d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, Int.cast_sub]
  ring

theorem back {ω : Configuration d} {x y : Lattice d} (h : connected r ω x y) :
    connected r ω y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
    refine Relation.ReflTransGen.head ?_ ih
    refine ⟨step.1.symm, ?_, ?_⟩
    · rw [reverse_distance]
      exact step.2.1
    · rw [Sym2.eq_swap]
      exact step.2.2

theorem enlarge {ω ω' : Configuration d} (sub : ω ⊆ ω') {x y : Lattice d}
    (h : connected r ω x y) : connected r ω' x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
    exact Relation.ReflTransGen.tail ih ⟨step.1, step.2.1, sub step.2.2⟩

theorem finite_path {ω : Configuration d} {x y : Lattice d} (h : connected r ω x y) :
    ∃ s : Finset (Bond d), (↑s : Configuration d) ⊆ ω ∧ connected r ↑s x y := by
  classical
  induction h with
  | refl => exact ⟨∅, by simp, Relation.ReflTransGen.refl⟩
  | @tail a b _ step ih =>
    obtain ⟨s, hs, path⟩ := ih
    refine ⟨insert s(a, b) s, ?_, ?_⟩
    · intro c hc
      have hmem : c ∈ insert s(a, b) s := hc
      rcases Finset.mem_insert.mp hmem with eq | mem
      · exact eq.symm ▸ step.2.2
      · exact hs mem
    · have sub : (↑s : Configuration d) ⊆ ↑(insert s(a, b) s : Finset (Bond d)) := by
        intro c hc
        exact Finset.mem_insert.mpr (Or.inr (show c ∈ s from hc))
      exact Relation.ReflTransGen.tail (enlarge sub path)
        ⟨step.1, step.2.1, Finset.mem_insert_self _ _⟩

theorem hit_witness (w : Lattice d) (A : Sites d) : witnessed (hitEvent r w A) := by
  intro ω
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨s, hs, t⟩ := finite_path h
    exact ⟨s, hs, a, ha, t⟩
  · rintro ⟨s, hs, a, ha, h⟩
    exact ⟨a, ha, enlarge hs h⟩

theorem singleton_event (x y : Lattice d) :
    hitEvent r x {y} = {ω | connected r ω x y} := by
  ext ω
  simp [hitEvent]

theorem three_event (z w : Lattice d) :
    hitEvent r w {z} ∩ hitEvent r w {0} = hitEvent r 0 {z} ∩ hitEvent r 0 {w} := by
  simp only [singleton_event]
  ext ω
  constructor
  · rintro ⟨wz, wo⟩
    exact ⟨Relation.ReflTransGen.trans (back wo) wz, back wo⟩
  · rintro ⟨oz, ow⟩
    exact ⟨Relation.ReflTransGen.trans (back ow) oz, back ow⟩

theorem Basics.cond (_b : Basics d r p) (z w : Lattice d) :
    triple r p z w / twoPoint r p w = conditionalTwoPoint r p z w := by
  rw [triple, both, three_event, singleton_event, singleton_event]
  rfl

theorem Basics.lower (b : Basics d r p) (z w : Lattice d) :
    twoPoint r p z ≤ conditionalTwoPoint r p z w := by
  rw [← b.cond, le_div_iff₀ (b.tau w), triple, both, three_event]
  have pos := b.fkg _ _ (hit_witness (r := r) 0 {z}) (hit_witness (r := r) 0 {w})
  rw [singleton_event, singleton_event] at pos
  rw [singleton_event, singleton_event]
  exact pos

theorem hit_union (w : Lattice d) (A B : Sites d) :
    hitEvent r w (A ∪ B) = hitEvent r w A ∪ hitEvent r w B := by
  ext ω
  simp only [Set.mem_union, hitEvent, Set.mem_setOf_eq, Finset.mem_union]
  constructor
  · rintro ⟨x, h | h, hx⟩
    · exact Or.inl ⟨x, h, hx⟩
    · exact Or.inr ⟨x, h, hx⟩
  · rintro (⟨x, h, hx⟩ | ⟨x, h, hx⟩)
    · exact ⟨x, Or.inl h, hx⟩
    · exact ⟨x, Or.inr h, hx⟩

theorem Basics.incl (b : Basics d r p) (A B : Sites d) (w : Lattice d) :
    both r p A B w / twoPoint r p w =
    capacityRatio r p A w + capacityRatio r p B w - capacityRatio r p (A ∪ B) w := by
  have prob : IsProbabilityMeasure (bondLaw d p) := by
    unfold bondLaw
    infer_instance
  have he := measure_union_add_inter (μ := bondLaw d p) (hitEvent r w A)
    (b.meas _ (hit_witness (r := r) w B))
  have ht := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at ht
  unfold both mass capacityRatio
  rw [hit_union, ← add_div, ← sub_div]
  exact congrArg (fun a => a / twoPoint r p w) (by linarith only [ht])

section

/- One-bit correlation estimates. Inserting an edge may change either
witness of disjoint occurrence. It cannot be needed by both witnesses.
M is a mass functional on all events, used below with finite support. -/
private def upF (E : Event d) : Prop :=
  ∀ ⦃a b : Configuration d⦄, a ⊆ b → a ∈ E → b ∈ E

private theorem witUp {E : Event d} (h : witnessed E) : upF E := by
  intro a b hab ha
  obtain ⟨s, hs, he⟩ := (h a).mp ha
  exact (h b).mpr ⟨s, hs.trans hab, he⟩

private def plusF (e : Bond d) (E : Event d) : Event d :=
  {w | insert e w ∈ E}

private theorem plusUp (e : Bond d) {E : Event d} (h : upF E) : upF (plusF e E) :=
  fun _ _ sub mem => h (Set.insert_subset_insert sub) mem

private theorem subPlus (e : Bond d) {E : Event d} (h : upF E) : E ⊆ plusF e E :=
  fun _ hw => h (Set.subset_insert _ _) hw

private theorem apartPlus (e : Bond d) {E G : Event d} (h : upF E) (g : upF G) :
    plusF e (apartBits E G) ⊆ apartBits (plusF e E) G ∪ apartBits E (plusF e G) := by
  classical
  have part : ∀ (A : Event d), upF A → ∀ (s : Finset (Bond d)) (w : Configuration d),
      (↑s : Configuration d) ⊆ insert e w → (↑s : Configuration d) ∈ A →
      (↑(s.erase e) : Configuration d) ⊆ w ∧ (↑(s.erase e) : Configuration d) ∈ plusF e A := by
    intro A a s w sub mem
    rw [Finset.coe_erase]
    constructor
    · intro x hx
      exact (Set.mem_insert_iff.mp (sub hx.1)).resolve_left hx.2
    · apply a _ mem
      intro x hx
      by_cases he : x = e
      · exact Set.mem_insert_iff.mpr (Or.inl he)
      · exact Set.mem_insert_iff.mpr (Or.inr ⟨hx, he⟩)
  have leave : ∀ (s : Finset (Bond d)) (w : Configuration d), e ∉ s →
      (↑s : Configuration d) ⊆ insert e w → (↑s : Configuration d) ⊆ w := by
    intro s w he sub x hx
    exact (Set.mem_insert_iff.mp (sub hx)).resolve_left (fun eq => he (eq ▸ hx))
  rintro w ⟨s, t, hs, ht, dis, hE, hG⟩
  by_cases he : e ∈ s
  · obtain ⟨hs', hm⟩ := part _ h _ _ hs hE
    exact Or.inl ⟨s.erase e, t, hs', leave _ _ (Finset.disjoint_left.mp dis he) ht,
      dis.mono_left (Finset.erase_subset _ _), hm, hG⟩
  · obtain ⟨ht', hm⟩ := part _ g _ _ ht hG
    exact Or.inr ⟨s, t.erase e, leave _ _ he hs, ht',
      dis.mono_right (Finset.erase_subset _ _), hE, hm⟩

private structure GoodF (M : Event d → ℝ) : Prop where
  mono : ∀ ⦃E G⦄, E ⊆ G → M E ≤ M G
  add : ∀ E G, M (E ∪ G) + M (E ∩ G) = M E + M G
  pos : ∀ E G, upF E → upF G → M E * M G ≤ M (E ∩ G)
  sep : ∀ E G, upF E → upF G → M (apartBits E G) ≤ M E * M G

private def addF (M : Event d → ℝ) (e : Bond d) (q : ℝ) (E : Event d) : ℝ :=
  (1-q) * M E + q * M (plusF e E)

private theorem goodStep {M : Event d → ℝ} (a : GoodF M) (e : Bond d)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1/2) : GoodF (addF M e q) := by
  have u : 0 ≤ 1-q := by linarith
  have u' : 0 ≤ 1-2*q := by linarith
  constructor
  · intro E G sub
    exact add_le_add (mul_le_mul_of_nonneg_left (a.mono sub) u)
      (mul_le_mul_of_nonneg_left (a.mono (show plusF e E ⊆ plusF e G from
        fun _ hw => sub hw)) hq)
  · intro E G
    change ((1-q)*M (E ∪ G) + q*M (plusF e E ∪ plusF e G)) +
      ((1-q)*M (E ∩ G) + q*M (plusF e E ∩ plusF e G)) = _
    unfold addF
    linarith only [congrArg (fun x : ℝ => (1-q)*x) (a.add E G),
      congrArg (fun x : ℝ => q*x) (a.add (plusF e E) (plusF e G))]
  · intro E G h g
    have diff := mul_nonneg (sub_nonneg.mpr (a.mono (subPlus e h)))
      (sub_nonneg.mpr (a.mono (subPlus e g)))
    change _ ≤ (1-q)*M (E ∩ G) + q*M (plusF e E ∩ plusF e G)
    unfold addF
    linarith only [mul_nonneg (mul_nonneg u hq) diff,
      mul_le_mul_of_nonneg_left (a.pos E G h g) u,
      mul_le_mul_of_nonneg_left (a.pos _ _ (plusUp e h) (plusUp e g)) hq]
  · intro E G h g
    have diff := mul_nonneg (sub_nonneg.mpr (a.mono (subPlus e h)))
      (sub_nonneg.mpr (a.mono (subPlus e g)))
    have sub : apartBits E G ⊆ apartBits (plusF e E) G ∩ apartBits E (plusF e G) := by
      rintro w ⟨s, t, hs, ht, dis, hE, hG⟩
      exact ⟨⟨s, t, hs, ht, dis, subPlus e h hE, hG⟩, ⟨s, t, hs, ht, dis, hE, subPlus e g hG⟩⟩
    have key : M (plusF e (apartBits E G)) + M (apartBits E G) ≤
        M (plusF e E) * M G + M E * M (plusF e G) := by
      refine (add_le_add (a.mono (apartPlus e h g)) (a.mono sub)).trans ?_
      rw [a.add]
      exact add_le_add (a.sep _ _ (plusUp e h) g) (a.sep _ _ h (plusUp e g))
    unfold addF
    linarith only [mul_le_mul_of_nonneg_left key hq, mul_nonneg (sq_nonneg q) diff,
      mul_le_mul_of_nonneg_left (a.sep E G h g) u']

/- For q > 1/2, insert the same edge with probabilities 2q - 1 and 1/2
in succession. The failure probability doubles in the recursive call.
Idempotence of insertion gives the exact combined law. -/
private theorem goodAny {M : Event d → ℝ} (a : GoodF M) (e : Bond d)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) : GoodF (addF M e q) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hq') (show (1 : ℝ)/2 < 1 by norm_num)
  clear hq'
  induction n generalizing q with
  | zero => simp at hn; linarith
  | succ n ih =>
    by_cases half : q ≤ 1/2
    · exact goodStep a e q hq half
    rw [pow_succ] at hn
    have b := ih (2*q-1) (by linarith) (by linarith)
    have eq : addF M e q = addF (addF M e (2*q-1)) e (1/2) := by
      funext E
      have idem : plusF e (plusF e E) = plusF e E := by ext w; simp [plusF]
      unfold addF
      rw [idem]
      ring
    rw [eq]
    exact goodStep b e _ (by norm_num) le_rfl

/- Escape from bounded sets, translation of the filter, and the ratio
limit. Only the given Euclidean asymptotic is used here. -/
private theorem normNNF (x : Lattice d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

private theorem normSqF (x : Lattice d) :
    euclideanNorm x ^ 2 = ∑ i, (x i : ℝ) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem coordF (x : Lattice d) (i : Fin d) : |(x i : ℝ)| ≤ euclideanNorm x := by
  have aux : (x i : ℝ)^2 ≤ euclideanNorm x ^ 2 := by
    rw [normSqF]
    exact Finset.single_le_sum (f := fun j => (x j : ℝ)^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith only [aux, sq_abs (x i : ℝ), normNNF x]

private theorem triF (x y : Lattice d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y := by
  have cs : ∑ i, (x i : ℝ) * (y i : ℝ) ≤ euclideanNorm x * euclideanNorm y :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hs : euclideanNorm (x+y)^2 =
      euclideanNorm x ^ 2 + euclideanNorm y ^ 2 + 2 * ∑ i, (x i : ℝ)*(y i : ℝ) := by
    rw [normSqF, normSqF, normSqF, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Int.cast_add]
    ring
  nlinarith only [cs, hs, normNNF x, normNNF y]

private theorem normNegF (x : Lattice d) : euclideanNorm (-x) = euclideanNorm x := by
  simpa using reverse_distance (0 : Lattice d) x

private theorem normSubF (x y : Lattice d) :
    euclideanNorm (x-y) ≤ euclideanNorm x + euclideanNorm y := by
  simpa [sub_eq_add_neg, normNegF] using triF x (-y)

private theorem finiteBoxF (d n : ℕ) : (box d n).Finite := by
  let S : Fin d → Finset ℤ := fun _ => Finset.Icc (-(n : ℤ)) n
  have h : box d n = (↑(Fintype.piFinset S) : Set (Lattice d)) := by
    ext x
    simp [S, box]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [h]
  exact Finset.finite_toSet _

private theorem finiteBallF (d : ℕ) (R : ℝ) :
    {x : Lattice d | euclideanNorm x ≤ R}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt R
  apply (finiteBoxF d n).subset
  intro x hx i
  have h := abs_le.mp ((coordF x i).trans (le_trans hx hn.le))
  exact_mod_cast h

private theorem normInfF (d : ℕ) :
    Tendsto (@euclideanNorm d) (atInfinity d) atTop := tendsto_comap

private theorem nbF (hd : 6 < d) : (atInfinity d).NeBot := by
  let i : Fin d := ⟨0, by omega⟩
  let f : ℕ → Lattice d := fun n _ => n
  have h : Tendsto f atTop (atInfinity d) := by
    rw [atInfinity, tendsto_comap_iff]
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    have a := coordF (f n) i
    simpa [f] using a
  exact h.neBot

private theorem infFiniteF {S : Set (Lattice d)} (h : S.Finite) :
    ∀ᶠ w in atInfinity d, w ∉ S := by
  obtain ⟨C, hC⟩ := (h.image (@euclideanNorm d)).bddAbove
  filter_upwards [(normInfF d).eventually (eventually_gt_atTop C)] with w hw
  exact fun mem => (not_le.mpr hw) (hC (Set.mem_image_of_mem _ mem))

private theorem subInfF (v : Lattice d) :
    Tendsto (fun w => w-v) (atInfinity d) (atInfinity d) := by
  rw [atInfinity, tendsto_comap_iff]
  apply tendsto_atTop.2
  intro b
  filter_upwards [(normInfF d).eventually (eventually_ge_atTop (b + euclideanNorm v))] with w hw
  have hi := triF (w-v) v
  rw [sub_add_cancel] at hi
  change b ≤ euclideanNorm (w-v)
  linarith

private theorem normRatioF (v : Lattice d) :
    Tendsto (fun w => euclideanNorm w / euclideanNorm (w-v)) (atInfinity d) (𝓝 1) := by
  have h := (normInfF d).comp (subInfF v)
  have small : Tendsto (fun w => euclideanNorm v / euclideanNorm (w-v))
      (atInfinity d) (𝓝 0) := tendsto_const_nhds.div_atTop h
  rw [Metric.tendsto_nhds] at small ⊢
  intro ε he
  filter_upwards [small ε he, h.eventually (eventually_gt_atTop 0)] with w hw hp
  change 0 < euclideanNorm (w-v) at hp
  rw [Real.dist_eq, sub_zero] at hw
  rw [Real.dist_eq, abs_lt]
  have h₁ := triF (w-v) v
  rw [sub_add_cancel] at h₁
  have h₂ := normSubF w v
  have h₃ := (div_lt_iff₀ hp).mp ((le_abs_self _).trans_lt hw)
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]
    linarith

private theorem ratioF (ha : Decay d r p) (v : Lattice d) :
    Tendsto (fun w => twoPoint r p (w-v) / twoPoint r p w) (atInfinity d) (𝓝 1) := by
  obtain ⟨a, pa, lim⟩ := ha
  have ht := ((lim.comp (subInfF v)).div lim pa.ne').mul
    ((normRatioF v).rpow_const (p := (d : ℝ)-2) (Or.inl one_ne_zero))
  rw [div_self pa.ne', Real.one_rpow, mul_one] at ht
  apply ht.congr'
  filter_upwards [(normInfF d).eventually (eventually_gt_atTop 0),
    ((normInfF d).comp (subInfF v)).eventually (eventually_gt_atTop 0)] with w hw hv
  change 0 < euclideanNorm (w-v) at hv
  simp only [Pi.div_apply, Function.comp_apply, Real.div_rpow hw.le hv.le]
  have s := Real.rpow_pos_of_pos hw ((d : ℝ)-2)
  have t := Real.rpow_pos_of_pos hv ((d : ℝ)-2)
  rw [mul_div_mul_comm, mul_assoc, div_mul_div_comm, mul_comm (euclideanNorm (w-v) ^ _),
    div_self (mul_pos s t).ne', mul_one]

private theorem decayZeroF (hd : 6 < d) (ha : Decay d r p) :
    Tendsto (twoPoint r p) (atInfinity d) (𝓝 0) := by
  obtain ⟨a, _, lim⟩ := ha
  have pos : 0 < (d : ℝ)-2 := by
    have : (6 : ℝ) < d := by exact_mod_cast hd
    linarith
  apply (lim.div_atTop ((tendsto_rpow_atTop pos).comp (normInfF d))).congr'
  filter_upwards [(normInfF d).eventually (eventually_gt_atTop 0)] with w hw
  exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hw _).ne'

/- Transport paths by a lattice translation and deduce the statements
about singleton sets and the ordinary probe from stationarity. -/
private theorem walkF (v : Lattice d) (ω : Configuration d) (x y : Lattice d)
    (h : connected r (moveConfig v ω) x y) : connected r ω (v+x) (v+y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
    refine Relation.ReflTransGen.tail ih ⟨fun eq => step.1 (add_left_cancel eq), ?_, ?_⟩
    · rw [add_sub_add_left_eq_sub]
      exact step.2.1
    · exact step.2.2

private theorem pushF (v : Lattice d) (ω : Configuration d) (x y : Lattice d) :
    connected r (moveConfig v ω) x y ↔ connected r ω (v+x) (v+y) := by
  constructor
  · exact walkF _ _ _ _
  · intro h
    have h' : connected r (moveConfig (-v) (moveConfig v ω)) (v+x) (v+y) := by
      have eq : moveConfig (-v) (moveConfig v ω) = ω := by
        ext e
        induction e using Sym2.ind with
        | _ a b => simp [moveConfig]
      rwa [eq]
    simpa using walkF _ _ _ _ h'

private def stationaryF (d : ℕ) (p : UnitInterval) : Prop :=
  ∀ (v : Lattice d) (E : Event d), MeasurableSet E → mass p (moveConfig v ⁻¹' E) = mass p E

private def measurableF (d : ℕ) : Prop :=
  ∀ E : Event d, witnessed E → MeasurableSet E

private theorem hitMoveF (hm : measurableF d) (hs : stationaryF d p)
    (v w : Lattice d) (A : Sites d) :
    mass p (hitEvent r w (shift v A)) = mass p (hitEvent r (w-v) A) := by
  rw [← hs v _ (hm _ (hit_witness (w-v) A))]
  congr 1
  ext ω
  simp only [Set.mem_preimage, hitEvent, Set.mem_ofPred_eq, shift, Finset.mem_image, pushF,
    add_sub_cancel]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hc⟩
    exact ⟨x, hx, by simpa [add_comm v (w-v)] using hc⟩
  · rintro ⟨x, hx, hc⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by simpa [add_comm v (w-v)] using hc⟩

private theorem pairMassF (hm : measurableF d) (hs : stationaryF d p)
    (x y : Lattice d) :
    mass p (hitEvent r y {x}) = twoPoint r p (y-x) := by
  have eq := hitMoveF (r := r) hm hs x y {0}
  rw [show shift x {0} = {x} by simp [shift], singleton_event (y-x) 0] at eq
  rw [eq, show {ω | connected r ω (y-x) 0} = {ω | connected r ω 0 (y-x)} from
    Set.ext fun _ => ⟨back, back⟩]
  rfl

private theorem evenF (hm : measurableF d) (hs : stationaryF d p) (x : Lattice d) :
    twoPoint r p (-x) = twoPoint r p x := by
  have eq := pairMassF (r := r) hm hs x 0
  rw [zero_sub, singleton_event] at eq
  exact eq.symm

private instance probF (d : ℕ) (p : UnitInterval) : IsProbabilityMeasure (bondLaw d p) := by
  unfold bondLaw
  infer_instance


private theorem mMonoF {E G : Event d} (h : E ⊆ G) : mass p E ≤ mass p G :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

private def harrisF (d : ℕ) (p : UnitInterval) : Prop :=
  ∀ E G : Event d, witnessed E → witnessed G → mass p E * mass p G ≤ mass p (E ∩ G)

/- To reach x, use positive correlation of two connections to a common
distant point. Both probabilities are eventually positive by Decay. -/
private theorem tauF (hd : 6 < d) (ha : Decay d r p) (hm : measurableF d)
    (hs : stationaryF d p) (hf : harrisF d p) (x : Lattice d) :
    0 < twoPoint r p x := by
  obtain ⟨a, pa, h⟩ := ha
  have pos : ∀ᶠ w in atInfinity d, 0 < twoPoint r p w := by
    filter_upwards [h.eventually (lt_mem_nhds pa)] with w hw
    exact pos_of_mul_pos_left hw (Real.rpow_nonneg (normNNF w) _)
  have nb := nbF hd
  obtain ⟨w, h₁, h₂⟩ := (pos.and ((subInfF x).eventually pos)).exists
  have b := hf _ _ (hit_witness (r := r) 0 {w}) (hit_witness (r := r) w {x})
  rw [pairMassF hm hs x w, singleton_event] at b
  refine (mul_pos h₁ h₂).trans_le (b.trans (mMonoF ?_))
  rw [singleton_event]
  exact fun _ hw => Relation.ReflTransGen.trans hw.1 hw.2

private theorem singleF (ha : Decay d r p) (hm : measurableF d)
    (hs : stationaryF d p) (x : Lattice d) :
    Tendsto (capacityRatio r p {x}) (atInfinity d) (𝓝 1) := by
  apply (ratioF ha x).congr'
  apply Eventually.of_forall
  intro w
  change twoPoint r p (w-x) / twoPoint r p w = _
  rw [← pairMassF hm hs x w]
  rfl

private theorem translateF (ha : Decay d r p) (hm : measurableF d)
    (hs : stationaryF d p) (ht : ∀ x : Lattice d, 0 < twoPoint r p x)
    (v : Lattice d) (A : Sites d) (a : ℝ)
    (h : Tendsto (capacityRatio r p A) (atInfinity d) (𝓝 a)) :
    Tendsto (capacityRatio r p (shift v A)) (atInfinity d) (𝓝 a) := by
  have lim := (h.comp (subInfF v)).mul (ratioF ha v)
  rw [mul_one] at lim
  apply lim.congr'
  apply Eventually.of_forall
  intro w
  change mass p (hitEvent r (w-v) A) / twoPoint r p (w-v) *
    (twoPoint r p (w-v) / twoPoint r p w) =
    mass p (hitEvent r w (shift v A)) / twoPoint r p w
  rw [hitMoveF hm hs, ← mul_div_assoc, div_mul_cancel₀ _ (ht _).ne']

private theorem ordinaryF (ha : Decay d r p) (hm : measurableF d)
    (hs : stationaryF d p) (ht : ∀ x : Lattice d, 0 < twoPoint r p x) :
    Regular r p (atInfinity d) (simpleProbe d r p) := by
  have always : ∀ (w : Lattice d) (ω : Configuration d), ω ∈ hitEvent r w {w} :=
    fun w _ => ⟨w, Finset.mem_singleton_self _, Relation.ReflTransGen.refl⟩
  refine ⟨?_, Eventually.of_forall ht, ⟨2, ?_⟩, ?_⟩
  · intro n
    simpa [simpleProbe] using infFiniteF (finiteBoxF d n)
  · intro x
    filter_upwards [(singleF ha hm hs x).eventually
      (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with w hw
    change both r p (shift 0 {x}) {w} w / twoPoint r p w ≤ 2
    rw [both, show shift 0 {x} = {x} by simp [shift],
      Set.eq_univ_of_forall (always w), Set.inter_univ]
    exact hw.le
  · intro n
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro w
    change 0 = mass p {ω | ω ∈ hitEvent r w {w} ∧
      ω \ inner 0 n ∉ hitEvent r w {w}} / twoPoint r p w
    simp [always, mass]

private def independentF (d : ℕ) (p : UnitInterval) : Prop :=
  ∀ (S : Set (Bond d)) (E G : Event d), MeasurableSet E → MeasurableSet G →
    readsOnly S E → readsOnly Sᶜ G → mass p (E ∩ G) = mass p E * mass p G

private def bitsF (d : ℕ) (p : UnitInterval) : Prop :=
  ∀ s t : Finset (Bond d), Disjoint s t →
    mass p {ω : Configuration d | (↑s : Configuration d) ⊆ ω ∧ Disjoint (↑t : Configuration d) ω} =
      (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ t.card

/- The positive finite cylinders form a generating pi-system. Their
probabilities follow directly from the product representation of the law. -/
private def allF (s : Finset (Bond d)) : Event d := {w | (↑s : Configuration d) ⊆ w}

private theorem memMeasF (e : Bond d) :
    MeasurableSet {w : Configuration d | e ∈ w} :=
  measurableSet_setOfPred.mpr (measurable_set_mem e)

private theorem allMeasF (s : Finset (Bond d)) : MeasurableSet (allF s) := by
  have eq : allF s = ⋂ e ∈ s, {w : Configuration d | e ∈ w} := by
    ext w
    simp [allF, Set.subset_def]
  rw [eq]
  exact MeasurableSet.biInter s.finite_toSet.countable (fun e _ => memMeasF e)

private theorem measF (d : ℕ) : measurableF d := by
  intro E h
  have eq : E = ⋃ (s : Finset (Bond d)) (_ : (↑s : Configuration d) ∈ E), allF s := by
    ext w
    rw [h w]
    simp only [Set.mem_iUnion, allF, Set.mem_ofPred_eq]
    exact exists_congr fun _ => ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b⟩⟩
  rw [eq]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => allMeasF s

private def lawF (p : UnitInterval) : Measure Prop :=
  unitInterval.toNNReal p • Measure.dirac True +
    unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac False

private instance lawProbF (p : UnitInterval) : IsProbabilityMeasure (lawF p) := by
  constructor
  rw [lawF, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ]
  change (unitInterval.toNNReal p : ENNReal) * 1 +
    (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) * 1 = 1
  rw [mul_one, mul_one, ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj]
  apply NNReal.eq
  change (p : ℝ) + (1 - (p : ℝ)) = 1
  ring


private theorem allMassF (p : UnitInterval) (s : Finset (Bond d)) :
    mass p (allF s) = (p : ℝ)^s.card := by
  let μ := fun _ : Bond d => lawF p
  have atom : lawF p {True} = (unitInterval.toNNReal p : ENNReal) := by
    rw [lawF, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply,
      Measure.dirac_apply]
    simp only [Set.indicator_of_mem (Set.mem_singleton True),
      Set.indicator_of_notMem (show False ∉ ({True} : Set Prop) by simp), Pi.one_apply, smul_zero,
      add_zero]
    exact mul_one _
  unfold mass bondLaw
  rw [setBernoulli_apply']
  have eq : ((fun f : Bond d → Prop => {e | f e}) ⁻¹' allF s) =
      (↑s : Set (Bond d)).pi (fun _ => ({True} : Set Prop)) := by
    ext w
    simp [Set.mem_pi, allF, Set.subset_def]
  rw [eq]
  change ((Measure.infinitePi μ) _).toReal = _
  rw [Measure.infinitePi_pi μ (s := s) (t := fun _ => ({True} : Set Prop))
    (fun _ _ => measurableSet_singleton _)]
  simp [μ, atom]

private theorem massMeasIndF (d : ℕ) {P : Event d → Prop}
    (all : ∀ s, P (allF s))
    (comp : ∀ E, MeasurableSet E → P E → P Eᶜ)
    (union : ∀ f : ℕ → Event d, Pairwise (Function.onFun Disjoint f) →
      (∀ i, MeasurableSet (f i)) → (∀ i, P (f i)) → P (⋃ i, f i))
    (E : Event d) (hE : MeasurableSet E) : P E := by
  let C := Set.range (@allF d)
  have hC : IsPiSystem C := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    exact ⟨s ∪ t, by ext w; simp [allF]⟩
  have gen : (inferInstance : MeasurableSpace (Configuration d)) =
      MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · suffices h : @Measurable (Configuration d) (Configuration d)
          (MeasurableSpace.generateFrom C) inferInstance id from fun _ hE => h hE
      let mGen : MeasurableSpace (Configuration d) := MeasurableSpace.generateFrom C
      apply measurable_set_iff.mpr
      intro e
      rw [← measurableSet_setOfPred]
      exact MeasurableSpace.measurableSet_generateFrom
        (show {w : Configuration d | e ∈ id w} ∈ C from ⟨{e}, by ext; simp [allF]⟩)
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨s, rfl⟩
      exact allMeasF s
  have univ : P Set.univ := by simpa [allF] using all ∅
  refine MeasurableSpace.induction_on_inter (C := fun t _ => P t) gen hC ?_ ?_ ?_ ?_ E hE
  · simpa using comp _ MeasurableSet.univ univ
  · rintro _ ⟨s, rfl⟩
    exact all s
  · exact comp
  · exact union

/- Extend a factorization on cylinders to every measurable event.
Taking A to be the full space also gives a test for equal laws. -/
private theorem remapF (p : UnitInterval) (f g : Configuration d → Configuration d)
    (hf : Measurable f) (hg : Measurable g) (A : Event d) (ha : MeasurableSet A)
    (h : ∀ s, mass p (f ⁻¹' allF s ∩ A) = mass p (g ⁻¹' allF s) * mass p A)
    (E : Event d) (he : MeasurableSet E) :
    mass p (f ⁻¹' E ∩ A) = mass p (g ⁻¹' E) * mass p A := by
  apply massMeasIndF d (P := fun B => mass p (f ⁻¹' B ∩ A) = mass p (g ⁻¹' B) * mass p A)
    h _ _ E he
  · intro B hb ih
    have eq : f ⁻¹' Bᶜ ∩ A = A \ (f ⁻¹' B ∩ A) := by ext; simp; tauto
    rw [eq, Set.preimage_compl]
    change (bondLaw d p).real _ = (bondLaw d p).real _ * _
    rw [measureReal_sdiff (μ := bondLaw d p) Set.inter_subset_right ((hf hb).inter ha),
      measureReal_compl (hg hb), probReal_univ]
    change mass p A - mass p (f ⁻¹' B ∩ A) = (1 - mass p (g ⁻¹' B)) * mass p A
    rw [ih]
    ring
  · intro T dis mt ih
    have df : Pairwise (Function.onFun Disjoint (fun i => f ⁻¹' T i ∩ A)) :=
      fun i j hij => ((dis hij).preimage f).mono Set.inter_subset_left Set.inter_subset_left
    have dg : Pairwise (Function.onFun Disjoint (fun i => g ⁻¹' T i)) :=
      fun i j hij => (dis hij).preimage g
    simp only [Set.preimage_iUnion, Set.iUnion_inter]
    unfold mass
    rw [measure_iUnion df (fun i => (hf (mt i)).inter ha),
      measure_iUnion dg (fun i => hg (mt i)), ← ENNReal.toReal_mul, ← ENNReal.tsum_mul_right]
    apply congrArg ENNReal.toReal
    apply tsum_congr
    intro i
    have e := ih i
    unfold mass at e
    rw [← ENNReal.toReal_mul] at e
    have a := congrArg ENNReal.ofReal e
    rwa [ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at a

private theorem statF (d : ℕ) (p : UnitInterval) : stationaryF d p := by
  intro v E hE
  have hf : Measurable (moveConfig v) := measurable_set_iff.mpr fun _ => measurable_set_mem _
  have step : ∀ s : Finset (Bond d), mass p (moveConfig v ⁻¹' allF s) = mass p (allF s) := by
    intro s
    let f := Sym2.map (fun x : Lattice d => v+x)
    have inj : Function.Injective f := Sym2.map.injective (fun _ _ h => add_left_cancel h)
    have eq : moveConfig v ⁻¹' allF s = allF (s.image f) := by
      ext w
      simp [allF, Set.subset_def, moveConfig, f]
    rw [eq, allMassF, allMassF, Finset.card_image_of_injective _ inj]
  have h := remapF p (moveConfig v) id hf measurable_id Set.univ MeasurableSet.univ
    (fun s => by simp only [Set.inter_univ, Set.preimage_id, step]
                 simp [mass]) E hE
  simpa [mass] using h

private def maskF (S : Configuration d) (w : Configuration d) : Configuration d := w ∩ S

private theorem maskMeasF (S : Configuration d) : Measurable (maskF S) := by
  rw [measurable_set_iff]
  intro b
  by_cases h : b ∈ S
  · simpa [maskF, h] using (measurable_set_mem b)
  · simp [maskF, h, measurable_const]

/- Intersecting the configuration with S preserves any event reading
only S. Preimages of positive cylinders are positive cylinders or empty.
Apply this extension twice to obtain independence on complementary sets. -/
private theorem maskedIndF (S : Configuration d) (A : Event d) (ha : MeasurableSet A)
    (h : ∀ s : Finset (Bond d), (↑s : Configuration d) ⊆ S →
      mass p (allF s ∩ A) = mass p (allF s) * mass p A)
    (E : Event d) (he : MeasurableSet E) (re : readsOnly S E) :
    mass p (E ∩ A) = mass p E * mass p A := by
  have eq : maskF S ⁻¹' E = E :=
    Set.ext fun w => re _ _ (by simp [maskF])
  have aux : ∀ s, mass p (maskF S ⁻¹' allF s ∩ A) = mass p (maskF S ⁻¹' allF s) * mass p A := by
    intro s
    by_cases hs : (↑s : Configuration d) ⊆ S
    · have e : maskF S ⁻¹' allF s = allF s := by ext; simp [maskF, allF, Set.subset_inter_iff, hs]
      rw [e]
      exact h s hs
    · have e : maskF S ⁻¹' allF s = ∅ := by ext; simp [maskF, allF, Set.subset_inter_iff, hs]
      simp [e, mass]
  simpa only [eq] using remapF p _ _ (maskMeasF S) (maskMeasF S) A ha aux E he

private theorem indepF (d : ℕ) (p : UnitInterval) : independentF d p := by
  intro S E G he hg re rg
  refine maskedIndF S G hg ?_ E he re
  intro s hs
  rw [Set.inter_comm, mul_comm]
  refine maskedIndF Sᶜ _ (allMeasF s) ?_ G hg rg
  intro t ht
  have dis : Disjoint t s := Finset.disjoint_left.mpr fun _ a b => ht a (hs b)
  have eq : allF t ∩ allF s = allF (t ∪ s) := by ext; simp [allF]
  rw [eq, allMassF, allMassF, allMassF, Finset.card_union_of_disjoint dis, pow_add]

/- Finite restrictions, followed by exhaustion over the directed set of
finite bond sets. The restriction of an arbitrary event is measurable.
For the limit step it suffices to know that an event has finite witnesses. -/
open scoped Classical

private theorem emptyGoodF (d : ℕ) :
    GoodF (fun E : Event d => if (∅ : Configuration d) ∈ E then 1 else 0) := by
  classical
  constructor
  · intro E G sub
    by_cases h : (∅ : Configuration d) ∈ E
    · simp [h, sub h]
    · simp [h]; split <;> norm_num
  · intro E G
    by_cases h : (∅ : Configuration d) ∈ E <;>
      by_cases g : (∅ : Configuration d) ∈ G <;> simp [h, g]
  · intro E G _ _
    by_cases h : (∅ : Configuration d) ∈ E <;>
      by_cases g : (∅ : Configuration d) ∈ G <;> simp [h, g]
  · intro E G h g
    by_cases b : (∅ : Configuration d) ∈ apartBits E G
    · obtain ⟨s, t, hs, ht, _, he, hg⟩ := b
      have a := h hs he
      have c := g ht hg
      rw [if_pos a, if_pos c]
      split <;> norm_num
    · rw [if_neg b]
      split <;> split <;> norm_num

private def restrictedF (s : Finset (Bond d)) (E : Event d) : Event d :=
  {ω | ω ∩ (↑s : Configuration d) ∈ E}

private theorem readsRestrF {s : Finset (Bond d)} {e : Bond d} (he : e ∉ s) (E : Event d) :
    readsOnly ({e} : Set (Bond d))ᶜ (restrictedF s E) := by
  intro w v eq
  have sub : (↑s : Configuration d) ⊆ ({e} : Configuration d)ᶜ := by
    intro b hb h
    have hbe : b = e := h
    exact he (hbe ▸ hb)
  have h := congrArg (fun S : Configuration d => S ∩ ↑s) eq
  simp only [Set.inter_assoc, Set.inter_eq_self_of_subset_right sub] at h
  change w ∩ ↑s ∈ E ↔ v ∩ ↑s ∈ E
  rw [h]

private theorem oneBitF (p : UnitInterval) (e : Bond d) (A : Event d)
    (ha : MeasurableSet A) (hr : readsOnly ({e} : Configuration d)ᶜ A) :
    mass p ({w | e ∈ w} ∩ A) = (p : ℝ) * mass p A ∧
    mass p ({w | e ∉ w} ∩ A) = (1-(p : ℝ)) * mass p A := by
  have mn := memMeasF e
  have rd : readsOnly {e} {w : Configuration d | e ∈ w} := by
    intro w v h
    simpa using Set.ext_iff.mp h e
  have pm : mass p {w : Configuration d | e ∈ w} = (p : ℝ) := by
    simpa [allF] using allMassF p {e}
  have pc : mass p {w : Configuration d | e ∉ w} = 1-(p : ℝ) := by
    rw [← pm]
    have e := measureReal_compl (μ := bondLaw d p) mn
    rw [probReal_univ] at e
    exact e
  rw [indepF d p _ _ _ mn ha rd hr, pm,
    indepF d p _ {w | e ∉ w} _ mn.compl ha (fun a b h => not_congr (rd a b h)) hr, pc]
  exact ⟨rfl, rfl⟩

private def offF (t : Finset (Bond d)) : Event d :=
  {w | Disjoint (↑t : Configuration d) w}

private theorem offMeasF (t : Finset (Bond d)) : MeasurableSet (offF t) := by
  have eq : offF t = ⋂ e ∈ t, {w : Configuration d | e ∉ w} := by
    ext w
    simp [offF, Set.disjoint_left]
  rw [eq]
  exact MeasurableSet.biInter t.finite_toSet.countable (fun e _ => (memMeasF e).compl)

private theorem bitsMassF (d : ℕ) (p : UnitInterval) : bitsF d p := by
  intro s t h
  change mass p (allF s ∩ offF t) = _
  induction t using Finset.induction_on with
  | empty => simp [offF, allMassF]
  | @insert e t he ih =>
    rw [Finset.disjoint_insert_right] at h
    have eq : allF s ∩ offF (insert e t) =
        {w | e ∉ w} ∩ (allF s ∩ offF t) := by
      ext w
      simp [offF, Set.disjoint_left]
      tauto
    have rd : readsOnly ({e} : Configuration d)ᶜ (allF s ∩ offF t) := by
      intro w v hv
      have em : ∀ b, b ≠ e → (b ∈ w ↔ b ∈ v) := by
        intro b ne
        simpa [ne] using Set.ext_iff.mp hv b
      have sm : ∀ b ∈ s, b ∈ w ↔ b ∈ v :=
        fun b hb => em b (fun a => h.1 (a ▸ hb))
      have tm : ∀ b ∈ t, b ∈ w ↔ b ∈ v :=
        fun b hb => em b (fun a => he (a ▸ hb))
      simp only [Set.mem_inter_iff, allF, offF, Set.mem_ofPred_eq, Set.subset_def,
        Set.disjoint_left, Finset.mem_coe]
      exact and_congr (forall_congr' fun b => forall_congr' (sm b))
        (forall_congr' fun b => forall_congr' fun hb => not_congr (tm b hb))
    rw [eq, (oneBitF p e _ ((allMeasF s).inter (offMeasF t)) rd).2, ih h.2,
      Finset.card_insert_of_notMem he, pow_succ]
    ring

private theorem restrictedMeasF (s : Finset (Bond d)) (E : Event d) :
    MeasurableSet (restrictedF s E) := by
  have eq : restrictedF s E =
      ⋃ (t : Finset (Bond d)) (_ : (↑t : Configuration d) ∈ E),
        maskF (↑s) ⁻¹' {(↑t : Configuration d)} := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, maskF, restrictedF,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      have fin : (w ∩ (↑s : Configuration d)).Finite :=
        s.finite_toSet.subset Set.inter_subset_right
      exact ⟨fin.toFinset, by simpa using h, fin.coe_toFinset.symm⟩
    · rintro ⟨t, h, e⟩
      rwa [e]
  rw [eq]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
    (measurableSet_singleton _).preimage (maskMeasF _)

private theorem finiteGoodF (p : UnitInterval) (hp : (p : ℝ) < 1) (s : Finset (Bond d)) :
    GoodF (fun E => mass p (restrictedF s E)) := by
  induction s using Finset.induction_on with
  | empty =>
    have eq : (fun E : Event d => mass p (restrictedF ∅ E)) =
        (fun E => if (∅ : Configuration d) ∈ E then (1 : ℝ) else 0) := by
      funext E
      by_cases h : (∅ : Configuration d) ∈ E <;> simp [restrictedF, h, mass]
    rw [eq]
    exact emptyGoodF d
  | @insert e s he ih =>
    have eq : (fun E => mass p (restrictedF (insert e s) E)) =
        addF (fun E => mass p (restrictedF s E)) e (p : ℝ) := by
      funext E
      let A := {w | e ∉ w} ∩ restrictedF s E
      let B := {w | e ∈ w} ∩ restrictedF s (plusF e E)
      have split : restrictedF (insert e s) E = A ∪ B := by
        ext w
        by_cases h : e ∈ w
        · have i : w ∩ (↑(insert e s) : Configuration d) = insert e (w ∩ ↑s) := by
            ext b; by_cases hb : b = e <;> simp [hb, h]
          simp [restrictedF, A, B, plusF, h, show w ∩ insert e (↑s : Configuration d) =
            insert e (w ∩ ↑s) by simpa using i]
        · have i : w ∩ insert e (↑s : Configuration d) = w ∩ ↑s := by
            ext b; by_cases hb : b = e <;> simp [hb, h]
          simp [restrictedF, A, B, plusF, h, i]
      have dis : Disjoint A B := Set.disjoint_left.mpr (fun _ a b => a.1 b.1)
      have mb : MeasurableSet B := (memMeasF e).inter (restrictedMeasF _ _)
      have union : mass p (A ∪ B) = mass p A + mass p B := by
        unfold mass
        rw [measure_union dis mb, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rw [split, union]
      exact congrArg₂ (· + ·)
        (oneBitF p e _ (restrictedMeasF s E) (readsRestrF he E)).2
        (oneBitF p e _ (restrictedMeasF s (plusF e E)) (readsRestrF he _)).1
    rw [eq]
    exact goodAny ih e _ p.property.1 hp

private theorem witInterF {E G : Event d} (h : witnessed E) (g : witnessed G) :
    witnessed (E ∩ G) := by
  intro w
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨s, hs, he⟩ := (h w).mp a
    obtain ⟨t, ht, hg⟩ := (g w).mp b
    refine ⟨s ∪ t, ?_, witUp h ?_ he, witUp g ?_ hg⟩
    · simpa using Set.union_subset hs ht
    · simp
    · simp
  · rintro ⟨s, hs, a, b⟩
    exact ⟨witUp h hs a, witUp g hs b⟩

private theorem witApartF (E G : Event d) : witnessed (apartBits E G) := by
  intro w
  constructor
  · rintro ⟨s, t, hs, ht, hd, a, b⟩
    exact ⟨s ∪ t, by simpa using Set.union_subset hs ht, s, t, by simp, by simp, hd, a, b⟩
  · rintro ⟨u, hu, s, t, hs, ht, hd, a, b⟩
    exact ⟨s, t, hs.trans hu, ht.trans hu, hd, a, b⟩

private theorem restrictedLimF (p : UnitInterval) {E : Event d} (h : witnessed E) :
    Tendsto (fun s => mass p (restrictedF s E)) atTop (𝓝 (mass p E)) := by
  have mono : Monotone (fun s => restrictedF s E) := by
    intro s t hst w hw
    exact witUp h (Set.inter_subset_inter (fun _ h => h) (Finset.coe_subset.mpr hst)) hw
  have eq : (⋃ s, restrictedF s E) = E := by
    ext w
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs⟩
      exact witUp h Set.inter_subset_left hs
    · intro hw
      obtain ⟨s, hs, he⟩ := (h w).mp hw
      exact ⟨s, witUp h (Set.subset_inter hs (fun _ h => h)) he⟩
  have lim := tendsto_measure_iUnion_atTop (μ := bondLaw d p) mono
  rw [eq] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

private theorem correlationF (d : ℕ) (p : UnitInterval) (hp : (p : ℝ) < 1) :
    harrisF d p ∧ (∀ E G : Event d, witnessed E → witnessed G →
    mass p (apartBits E G) ≤ mass p E * mass p G) := by
  constructor
  · intro E G h g
    apply le_of_tendsto_of_tendsto ((restrictedLimF p h).mul (restrictedLimF p g))
      (restrictedLimF p (witInterF h g))
    exact Eventually.of_forall fun s => (finiteGoodF p hp s).pos E G (witUp h) (witUp g)
  · intro E G h g
    apply le_of_tendsto_of_tendsto (restrictedLimF p (witApartF E G))
      ((restrictedLimF p h).mul (restrictedLimF p g))
    exact Eventually.of_forall fun s => (finiteGoodF p hp s).sep E G (witUp h) (witUp g)

/- A Dirac law cannot assign a connection a probability strictly
between zero and one. Such a connection exists by the two limits. -/
private theorem interiorF (hd : 6 < d) (ha : Decay d r p) :
    0 < (p : ℝ) ∧ (p : ℝ) < 1 := by
  have nb := nbF hd
  have zero := decayZeroF hd ha
  obtain ⟨a, pa, lim⟩ := ha
  obtain ⟨w, hw, hw'⟩ := ((lim.eventually (lt_mem_nhds pa)).and
    (zero.eventually (gt_mem_nhds zero_lt_one))).exists
  have pos : 0 < twoPoint r p w := pos_of_mul_pos_left hw (Real.rpow_nonneg (normNNF w) _)
  change twoPoint r p w < 1 at hw'
  have m : MeasurableSet {ω | connected r ω (0:Lattice d) w} := by
    rw [← singleton_event]
    exact measF d _ (hit_witness _ _)
  have bad : ∀ u : Configuration d, bondLaw d p ≠ Measure.dirac u := by
    intro u h
    unfold twoPoint at pos hw'
    rw [h, Measure.dirac_apply' _ m] at pos hw'
    by_cases c : connected r u 0 w
    · simp [Set.indicator, c] at hw'
    · simp [Set.indicator, c] at pos
  constructor
  · refine lt_of_le_of_ne p.property.1 ?_
    intro eq
    have h : p = 0 := Subtype.ext eq.symm
    apply bad ∅
    rw [bondLaw, h, setBernoulli_zero]
  · refine lt_of_le_of_ne p.property.2 ?_
    intro eq
    have h : p = 1 := Subtype.ext eq
    apply bad Set.univ
    rw [bondLaw, h, setBernoulli_one]

/- Comparison with the regularized power at every site. Treat the
bounded exceptional region using its finite minimum and maximum. -/
private def radF (x : Lattice d) := 1 + euclideanNorm x

private theorem radPosF (x : Lattice d) : 0 < radF x :=
  add_pos_of_pos_of_nonneg zero_lt_one (normNNF x)

private theorem radLeF (x y : Lattice d) : radF (x-y) ≤ radF x + radF y := by
  unfold radF
  linarith only [normSubF x y]

private theorem radSumF (x y : Lattice d) : radF x ≤ radF y + radF (x-y) := by
  have h := triF y (x-y)
  rw [add_sub_cancel] at h
  unfold radF
  linarith

private theorem weightPosF (a : ℝ) (x : Lattice d) : 0 < powerWeight d a x :=
  Real.rpow_pos_of_pos (radPosF x) _

private theorem compareF (ha : Decay d r p) (ht : ∀ x : Lattice d, 0 < twoPoint r p x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x,
    c * powerWeight d 2 x ≤ twoPoint r p x ∧ twoPoint r p x ≤ C * powerWeight d 2 x := by
  obtain ⟨a, pa, h⟩ := ha
  let f := fun x => twoPoint r p x / powerWeight d 2 x
  have hr : Tendsto (fun x : Lattice d => radF x / euclideanNorm x)
      (atInfinity d) (𝓝 1) := by
    have lim : Tendsto (fun x : Lattice d => 1 / euclideanNorm x) (atInfinity d) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (normInfF d)
    have l := lim.add_const 1
    rw [zero_add] at l
    apply l.congr'
    filter_upwards [(normInfF d).eventually (eventually_gt_atTop 0)] with w hw
    rw [radF, add_div, div_self hw.ne']
  have lim : Tendsto f (atInfinity d) (𝓝 a) := by
    have aux := h.mul (hr.rpow_const (p := (d : ℝ)-2) (Or.inl one_ne_zero))
    rw [Real.one_rpow, mul_one] at aux
    apply aux.congr'
    filter_upwards [(normInfF d).eventually (eventually_gt_atTop 0)] with w hw
    change _ = twoPoint r p w / radF w ^ (2-(d : ℝ))
    rw [Real.div_rpow (radPosF w).le hw.le, mul_assoc, mul_div_cancel₀ _
      (Real.rpow_pos_of_pos hw _).ne', ← neg_sub (d : ℝ) 2, Real.rpow_neg (radPosF w).le,
      div_inv_eq_mul]
  have near : ∀ᶠ x in atInfinity d, a/2 < f x ∧ f x < a+1 :=
    (lim.eventually (lt_mem_nhds (half_lt_self pa))).and
      (lim.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.mp near)
  let S := insert 0 {x : Lattice d | euclideanNorm x ≤ R}
  have fin : S.Finite := (finiteBallF d R).insert _
  have ne : fin.toFinset.Nonempty := ⟨0, fin.mem_toFinset.mpr (Set.mem_insert _ _)⟩
  obtain ⟨u, _, hu⟩ := Finset.exists_min_image fin.toFinset f ne
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image fin.toFinset f ne
  have hp : ∀ x, 0 < f x := fun x => div_pos (ht x) (weightPosF 2 x)
  refine ⟨min (f u) (a/2), max (f v) (a+1), lt_min (hp u) (half_pos pa),
    (hp v).trans_le (le_max_left _ _), fun x => ?_⟩
  rw [← le_div_iff₀ (weightPosF 2 x), ← div_le_iff₀ (weightPosF 2 x)]
  by_cases h : euclideanNorm x ≤ R
  · have mem := fin.mem_toFinset.mpr (show x ∈ S from Or.inr h)
    exact ⟨(min_le_left _ _).trans (hu x mem), (hv x mem).trans (le_max_left _ _)⟩
  · have hx := hR _ (le_of_not_ge h) x rfl
    exact ⟨(min_le_right _ _).trans hx.1.le, hx.2.le.trans (le_max_right _ _)⟩

private theorem splitF (hd : 6 < d) {t : Lattice d → ℝ}
    {c C : ℝ} (pc : 0 < c) (pC : 0 < C)
    (h : ∀ x, c * powerWeight d 2 x ≤ t x ∧ t x ≤ C * powerWeight d 2 x) :
    ∃ K : ℝ, ∀ x y, t x * t y ≤ K * t (x - y) * (t x + t y) := by
  have hn : 2 - (d : ℝ) ≤ 0 := by
    have : (6 : ℝ) < d := by exact_mod_cast hd
    linarith
  let K := C * ((1 : ℝ)/2) ^ (2-(d : ℝ)) / c
  have large : ∀ x z : Lattice d, radF z ≤ 2*radF x → t x ≤ K * t z := by
    intro x z hz
    have hp := radPosF z
    apply (h x).2.trans
    calc
      _ ≤ C * (((1 : ℝ)/2)*radF z) ^ (2-(d : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by change 1/2*radF z ≤ radF x; linarith) hn) pC.le
      _ = K * (c * powerWeight d 2 z) := by
        rw [Real.mul_rpow (by norm_num) hp.le]
        change _ = K * (c * radF z ^ (2-(d : ℝ)))
        dsimp [K]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h z).1 (by dsimp [K]; positivity)
  have ht : ∀ x, 0 ≤ t x := fun x => (mul_pos pc (weightPosF _ _)).le.trans (h x).1
  have pk : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, fun x y => ?_⟩
  have hxy := radLeF x y
  rcases le_total (radF y) (radF x) with hy | hx
  · exact mul_le_mul (large x (x-y) (by linarith)) (le_add_of_nonneg_left (ht x))
      (ht y) (mul_nonneg pk (ht _))
  · rw [mul_comm (t x)]
    exact mul_le_mul (large y (x-y) (by linarith)) (le_add_of_nonneg_right (ht y))
      (ht x) (mul_nonneg pk (ht _))

private theorem boxCardF (d n : ℕ) :
    ((finiteBoxF d n).toFinset).card = (2*n+1)^d := by
  let S : Fin d → Finset ℤ := fun _ => Finset.Icc (-(n : ℤ)) n
  have h : (finiteBoxF d n).toFinset = Fintype.piFinset S := by
    ext x
    simp [S, box]
  rw [h, Fintype.card_piFinset]
  have hs : ∀ i, (S i).card = 2*n+1 := by
    intro i
    dsimp [S]
    rw [Int.card_Icc]
    omega
  simp [hs]

private theorem countF (s : Sites d) (R : ℝ) (hR : 0 < R)
    (hs : ∀ y ∈ s, radF y ≤ R) : (s.card : ℝ) ≤ (3*R)^d := by
  by_cases he : s.Nonempty
  · obtain ⟨x, hx⟩ := he
    have h1 : 1 ≤ R := by have a := hs x hx; unfold radF at a; linarith [normNNF x]
    let n := ⌊R⌋₊
    have hsub : s ⊆ (finiteBoxF d n).toFinset := by
      intro y hy
      apply (finiteBoxF d n).mem_toFinset.mpr
      intro i
      have a := hs y hy
      unfold radF at a
      have b := coordF y i
      have c : R < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have e : -(n : ℝ) ≤ (y i : ℝ) ∧ (y i : ℝ) ≤ n := abs_le.mp (by linarith)
      exact_mod_cast e
    have hn := Finset.card_le_card hsub
    rw [boxCardF] at hn
    have hnn : (n : ℝ) ≤ R := Nat.floor_le hR.le
    calc
      _ ≤ ((2 : ℝ)*n+1)^d := by exact_mod_cast hn
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
  · simp [Finset.not_nonempty_iff_eq_empty.mp he, show 0 ≤ (3*R)^d by positivity]

/- All sums in the dyadic estimates are over arbitrary finite subsets.
On a ball of radius R the inner half incurs a factor (1/2)^a. On the
remaining shell use the volume bound and the weight at R/2. -/
private theorem ballSumF (d : ℕ) (a : ℝ) (pa : 0 < a) (ha : a ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℝ), 0 < R → ∀ s : Sites d, (∀ y ∈ s, radF y ≤ R) →
      ∑ y ∈ s, powerWeight d a y ≤ K * R ^ a := by
  let q := ((1 : ℝ)/2)^a
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) pa
  let C := (3 : ℝ)^d * ((1 : ℝ)/2)^(a-d)
  have pc : 0 < C := by dsimp [C]; positivity
  let K := C/(1-q)
  have pk : 0 < K := div_pos pc (sub_pos.mpr hq)
  have eq : K*q + C = K := by
    have h : K * (1-q) = C := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
    linarith
  refine ⟨K, pk, fun R pR s hs => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (show (1 : ℝ)<2 by norm_num)
  induction n generalizing R s with
  | zero =>
    rw [pow_zero] at hn
    have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => by
      have a := hs y hy
      unfold radF at a
      linarith [normNNF y]
    rw [he, Finset.sum_empty]
    positivity
  | succ n ih =>
    let P := fun y : Lattice d => radF y ≤ 1/2*R
    have hR : 0 < 1/2*R := by positivity
    have low := ih (1/2*R) hR (s.filter P) (fun y hy => (Finset.mem_filter.mp hy).2)
      (by rw [pow_succ] at hn; linarith)
    let t := s.filter (fun x => ¬ P x)
    have high : ∑ y ∈ t, powerWeight d a y ≤ C*R^a := by
      calc
        _ ≤ ∑ _y ∈ t, (1/2*R)^(a-d) := by
          apply Finset.sum_le_sum
          intro y hy
          exact Real.rpow_le_rpow_of_nonpos hR
            (le_of_not_ge (Finset.mem_filter.mp hy).2) (sub_nonpos.mpr ha)
        _ = t.card * (1/2*R)^(a-d) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3*R)^d * (1/2*R)^(a-d) := mul_le_mul_of_nonneg_right
          (countF t R pR fun y hy => hs y (Finset.mem_filter.mp hy).1) (by positivity)
        _ = C*R^a := by
          rw [mul_pow, Real.mul_rpow (by norm_num) pR.le,
            ← Real.rpow_natCast R, Real.rpow_sub pR]
          dsimp [C]
          have h := Real.rpow_pos_of_pos pR (d : ℝ)
          field_simp
    rw [← Finset.sum_filter_add_sum_filter_not s P]
    refine (add_le_add low high).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) pR.le, ← mul_assoc, ← add_mul]
    exact congrArg (fun u => u*R^a) eq

/- For radF x at most 2R, sum over radF (x-y) at least R. On the shell
up to 2R we have radF y at most 4R. Doubling R for the remaining tail
costs the geometric factor 2^(a+b-d). -/
private theorem farSumF (d : ℕ) (a b : ℝ) (pa : 0 < a) (pb : 0 < b)
    (hab : a+b < d) :
    ∃ K : ℝ, ∀ (x : Lattice d) (R : ℝ), 0 < R → radF x ≤ 2*R →
    ∀ s : Sites d, (∀ y ∈ s, R ≤ radF (x-y)) →
      ∑ y ∈ s, powerWeight d a y * powerWeight d b (x-y) ≤ K * R ^ (a+b-d) := by
  obtain ⟨B, pB, bound⟩ := ballSumF d a pa (by linarith)
  let q := (2 : ℝ)^(a+b-d)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C := B * (4 : ℝ)^a
  let K := C / (1-q)
  have pk : 0 < K := div_pos (by dsimp [C]; positivity) (sub_pos.mpr hq)
  have eq : C + K*q = K := by
    have h : K * (1-q) = C := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
    linarith
  refine ⟨K, fun x R pR hx s hs => ?_⟩
  obtain ⟨M, hM⟩ := (s.finite_toSet.image (fun y => radF (x-y))).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M/R) (show (1 : ℝ)<2 by norm_num)
  have cut : ∀ y ∈ s, radF (x-y) < 2^n * R := fun y hy =>
    (hM (Set.mem_image_of_mem _ hy)).trans_lt ((div_lt_iff₀ pR).mp hn)
  clear hn hM
  induction n generalizing R s with
  | zero =>
    have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => by
      have a := cut y hy
      rw [pow_zero, one_mul] at a
      exact not_lt_of_ge (hs y hy) a
    rw [he, Finset.sum_empty]
    positivity
  | succ n ih =>
    let P := fun y : Lattice d => radF (x-y) < 2*R
    let t := s.filter P
    have lo : ∑ y ∈ t, powerWeight d a y * powerWeight d b (x-y) ≤ C*R^(a+b-d) := by
      have near : ∀ y ∈ t, radF y ≤ 4*R := by
        intro y hy
        have m : radF (x-y) < 2*R := (Finset.mem_filter.mp hy).2
        have w := radLeF x (x-y)
        rw [sub_sub_cancel] at w
        linarith
      calc
        _ ≤ ∑ y ∈ t, powerWeight d a y * R^(b-d) := by
          apply Finset.sum_le_sum
          intro y hy
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos pR (hs y (Finset.mem_filter.mp hy).1) (by linarith))
            (weightPosF _ _).le
        _ = (∑ y ∈ t, powerWeight d a y) * R^(b-d) := (Finset.sum_mul ..).symm
        _ ≤ B*(4*R)^a * R^(b-d) :=
          mul_le_mul_of_nonneg_right (bound _ (by positivity) _ near) (by positivity)
        _ = _ := by
          rw [Real.mul_rpow (by norm_num) pR.le, show a+b-d = a+(b-d) by ring, Real.rpow_add pR]
          dsimp [C]
          ring
    have hi := ih (2*R) (by positivity) (by linarith)
      (s.filter (fun y => ¬P y)) (fun y hy => le_of_not_gt (Finset.mem_filter.mp hy).2)
      (fun y hy => by
        have c := cut y (Finset.mem_filter.mp hy).1
        rwa [pow_succ, mul_assoc] at c)
    rw [← Finset.sum_filter_add_sum_filter_not s P]
    refine (add_le_add lo hi).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) pR.le, ← mul_assoc K, ← add_mul]
    exact congrArg (fun u => u*R^(a+b-d)) eq

/- At least one of the two radii is at least half the output radius.
Reflect one of the two pieces to reuse the same tail estimate. -/
private theorem convSumF (d : ℕ) (a b : ℝ) (pa : 0 < a) (pb : 0 < b)
    (hab : a+b < d) :
    ∃ K : ℝ, ∀ (x : Lattice d) (s : Sites d),
      ∑ y ∈ s, powerWeight d a y * powerWeight d b (x-y) ≤ K * powerWeight d (a+b) x := by
  obtain ⟨A, hA⟩ := farSumF d a b pa pb hab
  obtain ⟨B, hB⟩ := farSumF d b a pb pa (by linarith)
  refine ⟨(A+B)*((1 : ℝ)/2)^(a+b-d), fun x s => ?_⟩
  let R := 1/2 * radF x
  have pR : 0 < R := mul_pos (by norm_num) (radPosF x)
  have hx : radF x ≤ 2*R := by dsimp [R]; linarith
  let P := fun y => R ≤ radF (x-y)
  let t := s.filter (fun y => ¬P y)
  have h₁ := hA x R pR hx (s.filter P) fun _ hy => (Finset.mem_filter.mp hy).2
  have h₂ := hB x R pR hx (t.image (fun y => x-y)) (by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [sub_sub_cancel]
    have lt : radF (x-y) < R := lt_of_not_ge (Finset.mem_filter.mp hy).2
    have m := radSumF x y
    dsimp [R] at *
    linarith)
  rw [Finset.sum_image (by intro u _ v _ eq; exact sub_right_inj.mp eq),
    add_comm b a] at h₂
  simp only [sub_sub_cancel, mul_comm (powerWeight d b _)] at h₂
  rw [← Finset.sum_filter_add_sum_filter_not s P]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← add_mul]
  change (A+B) * (1/2 * radF x)^(a+b-d) = _ * radF x^(a+b-d)
  rw [Real.mul_rpow (by norm_num) (radPosF x).le, mul_assoc]

private theorem convF {a b : ℝ} (pa : 0 < a) (pb : 0 < b) (hab : a+b < d)
    {f g : Lattice d → ℝ} {A B : ℝ}
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ A * powerWeight d a y)
    (hg : ∀ y, 0 ≤ g y ∧ g y ≤ B * powerWeight d b y) :
    ∃ K : ℝ, ∀ x, Summable (fun y => f y * g (x-y)) ∧
      (∑' y, f y * g (x-y)) ≤ K * powerWeight d (a+b) x := by
  obtain ⟨C, hC⟩ := convSumF d a b pa pb hab
  have pA := nonneg_of_mul_nonneg_left ((hf 0).1.trans (hf 0).2) (weightPosF a 0)
  have pB := nonneg_of_mul_nonneg_left ((hg 0).1.trans (hg 0).2) (weightPosF b 0)
  refine ⟨A*B*C, fun x => ?_⟩
  have pos : ∀ y, 0 ≤ f y * g (x-y) := fun y => mul_nonneg (hf _).1 (hg _).1
  have bd : ∀ s : Sites d, ∑ y ∈ s, f y * g (x-y) ≤ A*B*C * powerWeight d (a+b) x := by
    intro s
    rw [mul_assoc (A*B)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC x s) (mul_nonneg pA pB))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [mul_mul_mul_comm A B]
    exact mul_le_mul (hf _).2 (hg _).2 (hg _).1 ((hf _).1.trans (hf _).2)
  have sm := summable_of_sum_le pos bd
  exact ⟨sm, sm.tsum_le_of_sum_le bd⟩

/- Apply the convolution estimate twice. Swap the two summation
variables in the triangle so its inner sum is the bubble times the
last factor. Nonnegativity justifies passage to the product sum. -/
set_option maxHeartbeats 800000 in
private theorem powerDiagramsF (hd : 6 < d) (t : Lattice d → ℝ) (ht : ∀ x, 0 < t x)
    (he : ∀ x, t (-x) = t x) {c C : ℝ} (pc : 0 < c) (pC : 0 < C)
    (bounds : ∀ x, c * powerWeight d 2 x ≤ t x ∧ t x ≤ C * powerWeight d 2 x) :
    Diagrams d t := by
  have h₆ : (6 : ℝ) < d := by exact_mod_cast hd
  have h : ∀ y, 0 ≤ t y ∧ t y ≤ C * powerWeight d 2 y := fun y => ⟨(ht y).le, (bounds y).2⟩
  obtain ⟨D, hD⟩ := convF (a := 2) (b := 2) (f := t) (g := t) (by norm_num) (by norm_num) (by linarith) h h
  rw [show (2 : ℝ)+2 = 4 by norm_num] at hD
  refine ⟨he, ⟨c, C, pc, pC, bounds⟩, ⟨D, hD⟩, ?_, splitF hd pc pC bounds⟩
  let f := fun x : Lattice d => ∑' y, t y * t (x-y)
  have hf : ∀ y, 0 ≤ f y ∧ f y ≤ D * powerWeight d 4 y := fun y =>
    ⟨tsum_nonneg fun _ => mul_nonneg (h _).1 (h _).1, (hD y).2⟩
  obtain ⟨E, hE⟩ := convF (a := 4) (b := 2) (f := f) (g := t) (by norm_num) (by norm_num) (by linarith) hf h
  rw [show (4 : ℝ)+2 = 6 by norm_num] at hE
  refine ⟨E, fun x => ?_⟩
  have hs : ∀ z, Summable (fun y => triangleTerm t x (y, z)) :=
    fun z => (hD z).1.mul_right (t (x-z))
  have eq : ∀ z, (∑' y, triangleTerm t x (y, z)) = f z * t (x-z) := by
    intro z
    simp only [triangleTerm, f, tsum_mul_right]
  have nn : ∀ u, 0 ≤ triangleTerm t x u := fun _ =>
    mul_nonneg (mul_nonneg (h _).1 (h _).1) (h _).1
  let e := Equiv.prodComm (Lattice d) (Lattice d)
  have sm : Summable (triangleTerm t x ∘ e) := by
    rw [summable_prod_of_nonneg (f := triangleTerm t x ∘ e) (fun u => nn (e u))]
    refine ⟨hs, ?_⟩
    change Summable (fun z => ∑' y, triangleTerm t x (y, z))
    simp_rw [eq]
    exact (hE x).1
  refine ⟨e.summable_iff.mp sm, ?_⟩
  rw [← e.tsum_eq (triangleTerm t x)]
  refine sm.tsum_prod.trans_le ?_
  change (∑' z, ∑' y, triangleTerm t x (y, z)) ≤ _
  simp_rw [eq]
  exact (hE x).2

private theorem diagramsF (hd : 6 < d) (ha : Decay d r p) (ht : ∀ x : Lattice d, 0 < twoPoint r p x)
    (he : ∀ x : Lattice d, twoPoint r p (-x) = twoPoint r p x) : Diagrams d (twoPoint r p) := by
  obtain ⟨c, C, pc, pC, bounds⟩ := compareF ha ht
  exact powerDiagramsF hd (twoPoint r p) ht he pc pC bounds

/- Counting cuts by terminal pairs. Each index i has a cut P i separating
its own pair. Choose an index of maximal rank k. Outside its exceptional
set B i all other pairs lie on one side or the other. Recurse on both
sides. The subtraction of one in the bound pays for B i at this split. -/
private theorem pairCountF {α : Type} (X Y : α → α) (k : α → ℕ)
    (P : α → α → Prop) (B : α → Finset α) (L : ℕ) (s T : Finset α)
    (mem : ∀ i ∈ s, X i ∈ T ∧ Y i ∈ T)
    (cost : ∀ i ∈ s, i ∈ B i ∧ (B i).card ≤ L)
    (cut : ∀ i ∈ s, P i (X i) ∧ ¬P i (Y i))
    (order : ∀ i ∈ s, ∀ j ∈ s, j ∉ B i → k j ≤ k i → (P i (X j) ↔ P i (Y j))) :
    s.card ≤ L * (T.card - 1) := by
  classical
  induction s using Finset.strongInductionOn generalizing T with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i, hi, max⟩ := Finset.exists_max_image s k ne
      let a := s \ B i
      have sub : a ⊂ s := ⟨Finset.sdiff_subset, fun h =>
        (Finset.mem_sdiff.mp (h hi)).2 (cost i hi).1⟩
      have bound : ∀ Q : α → Prop, (∀ j ∈ a, Q (X j) ↔ Q (Y j)) →
          (a.filter (fun j => Q (X j))).card ≤ L * ((T.filter Q).card - 1) := by
        intro Q h
        let t := a.filter (fun j => Q (X j))
        have le : t ⊆ a := Finset.filter_subset _ _
        have lt : t ⊂ s := ⟨le.trans sub.1, fun g => sub.2 (g.trans le)⟩
        apply ih t lt
        · intro j hj
          have u := (Finset.mem_filter.mp hj).2
          have m := mem j (lt.1 hj)
          exact ⟨Finset.mem_filter.mpr ⟨m.1, u⟩,
            Finset.mem_filter.mpr ⟨m.2, (h j (le hj)).mp u⟩⟩
        · exact fun j hj => cost j (lt.1 hj)
        · exact fun j hj => cut j (lt.1 hj)
        · exact fun j hj l hl => order j (lt.1 hj) l (lt.1 hl)
      have ok : ∀ j ∈ a, P i (X j) ↔ P i (Y j) := fun j hj =>
        order i hi j (sub.1 hj) (Finset.mem_sdiff.mp hj).2 (max j (sub.1 hj))
      have lo := bound (P i) ok
      have up := bound (fun x => ¬P i x) (fun j hj => not_congr (ok j hj))
      have add := add_le_add lo up
      rw [Finset.card_filter_add_card_filter_not, ← Nat.mul_add] at add
      have pos : 0 < (T.filter (P i)).card :=
        Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨(mem i hi).1, (cut i hi).1⟩⟩
      have neg : 0 < (T.filter (fun x => ¬P i x)).card :=
        Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨(mem i hi).2, (cut i hi).2⟩⟩
      have eq : T.card-1 = ((T.filter (P i)).card - 1 +
          ((T.filter (fun x => ¬P i x)).card - 1)) + 1 := by
        have tot := Finset.card_filter_add_card_filter_not (s := T) (P i)
        omega
      rw [eq, Nat.mul_succ]
      have h : s.card ≤ a.card + (B i).card := by
        refine le_trans (Finset.card_le_card (show s ⊆ a ∪ B i from ?_)) (Finset.card_union_le _ _)
        intro j hj
        by_cases b : j ∈ B i
        · exact Finset.mem_union.mpr (Or.inr b)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hj, b⟩))
      refine h.trans (Nat.add_le_add ?_ (cost i hi).2)
      convert add using 1 <;> congr 5
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/- A translate F i can serve as a connector if its ends are linked to i
using only F i. An encounter means that F i is open and three terminals
connected to i become pairwise separated when F i is erased. -/
private def linkedF (r : ℝ) (i : Lattice d) (s : Finset (Bond d)) : Prop :=
  ∀ x y : Lattice d, s(x, y) ∈ s → connected r ↑s i x

private def afterF (r : ℝ) (w : Configuration d) (F : Lattice d → Finset (Bond d))
    (i : Lattice d) := connected r (w \ ↑(F i))

private def meetF (r : ℝ) (w : Configuration d) (T : Sites d)
    (F : Lattice d → Finset (Bond d)) (i : Lattice d) : Prop :=
  (↑(F i) : Configuration d) ⊆ w ∧ ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T,
    connected r w i x ∧ connected r w i y ∧ connected r w i z ∧
    ¬afterF r w F i x y ∧ ¬afterF r w F i x z ∧ ¬afterF r w F i y z

private theorem rootPairF {w : Configuration d} {T : Sites d}
    {F : Lattice d → Finset (Bond d)} {i : Lattice d} (h : meetF r w T F i)
    (u : Lattice d) :
    ∃ x ∈ T, ∃ y ∈ T, connected r w i x ∧ connected r w i y ∧
      ¬afterF r w F i x u ∧ ¬afterF r w F i y u ∧ ¬afterF r w F i x y := by
  obtain ⟨_, x, hx, y, hy, z, hz, cx, cy, cz, xy, xz, yz⟩ := h
  by_cases a : afterF r w F i x u
  · exact ⟨y, hy, z, hz, cy, cz, fun g => xy (a.trans (back g)), fun g => xz (a.trans (back g)), yz⟩
  by_cases b : afterF r w F i y u
  · exact ⟨x, hx, z, hz, cx, cz, a, fun g => yz (b.trans (back g)), xz⟩
  exact ⟨x, hx, y, hy, cx, cy, a, b, xy⟩

/- For disjoint open connectors, follow a path from x. If x cannot
reach either center while avoiding the other connector, the path can
never use a first edge of either connector. -/
private theorem cutPairF {w : Configuration d} {F : Lattice d → Finset (Bond d)}
    {i j : Lattice d} (li : linkedF r i (F i)) (lj : linkedF r j (F j))
    (hi : (↑(F i) : Configuration d) ⊆ w) (hj : (↑(F j) : Configuration d) ⊆ w)
    (dis : Disjoint (F i) (F j)) (x y : Lattice d)
    (a : ¬afterF r w F i x j) (b : ¬afterF r w F j x i) (h : connected r w x y) :
    afterF r w F i x y ∧ afterF r w F j x y := by
  have si : (↑(F i) : Configuration d) ⊆ w \ ↑(F j) :=
    fun _ h => ⟨hi h, Finset.disjoint_left.mp dis h⟩
  have sj : (↑(F j) : Configuration d) ⊆ w \ ↑(F i) :=
    fun _ h => ⟨hj h, Finset.disjoint_left.mp dis.symm h⟩
  induction h with
  | refl => exact ⟨.refl, .refl⟩
  | @tail u v _ step ih =>
    exact ⟨ih.1.tail ⟨step.1, step.2.1, step.2.2, fun e =>
        b (ih.2.trans (back (enlarge si (li u v e))))⟩,
      ih.2.tail ⟨step.1, step.2.1, step.2.2, fun e =>
        a (ih.1.trans (back (enlarge sj (lj u v e))))⟩⟩

/- Choose a common root in each component. D i consists of terminals
in that component cut off from the root by erasing F i. Choose two
separated terminals in D i. If erasing a disjoint connector F i also
separates the pair chosen at j, then D i is a strict subset of D j.
Thus the cardinality of D gives the rank needed by pairCountF. -/
private theorem countMeetF (r : ℝ) (w : Configuration d) (T s : Sites d)
    (F : Lattice d → Finset (Bond d)) (link : ∀ i, linkedF r i (F i))
    (B : Lattice d → Sites d) (L : ℕ) (cost : ∀ i, i ∈ B i ∧ (B i).card ≤ L)
    (free : ∀ i j, j ∉ B i → Disjoint (F i) (F j))
    (active : ∀ i ∈ s, meetF r w T F i) : s.card ≤ L * T.card := by
  classical
  let C := fun i : Lattice d => {x | connected r w i x}
  let root := fun i => Classical.choose (show (C i).Nonempty from ⟨i, .refl⟩)
  have here : ∀ i, connected r w i (root i) := fun i =>
    Classical.choose_spec (show (C i).Nonempty from ⟨i, .refl⟩)
  have same : ∀ i j, connected r w i j → root i = root j := by
    intro i j h
    have eq : C i = C j := Set.ext fun _ => ⟨fun g => (back h).trans g, fun g => h.trans g⟩
    let pick := fun A : Set (Lattice d) => if h : A.Nonempty then Classical.choose h else 0
    have idp : ∀ i, root i = pick (C i) := by
      intro i
      dsimp only [pick]
      rw [dif_pos (show (C i).Nonempty from ⟨i, .refl⟩)]
    rw [idp i, idp j, eq]
  let R := afterF r w F
  let D := fun i => T.filter fun x => connected r w i x ∧ ¬R i x (root i)
  have choosePair : ∀ i, ∃ x y, i ∈ s →
      x ∈ D i ∧ y ∈ D i ∧ ¬R i x y := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨x, hx, y, hy, cx, cy, a, b, h⟩ := rootPairF (active i hi) (root i)
      exact ⟨x, y, fun _ => ⟨Finset.mem_filter.mpr ⟨hx, cx, a⟩, Finset.mem_filter.mpr ⟨hy, cy, b⟩, h⟩⟩
    exact ⟨0, 0, fun h => (hi h).elim⟩
  choose X Y pair using choosePair
  have path : ∀ i x y, R i x y → connected r w x y :=
    fun _ _ _ h => enlarge Set.sdiff_subset h
  have key : ∀ i ∈ s, ∀ j ∈ s, j ∉ B i → ¬R i (X j) (Y j) → (D i).card < (D j).card := by
    intro i hi j hj ne sep
    obtain ⟨xj, yj, sepj⟩ := pair j hj
    have cx := (Finset.mem_filter.mp xj).2
    have cy := (Finset.mem_filter.mp yj).2
    have cp := cutPairF (link i) (link j) (active i hi).1 (active j hj).1 (free i j ne)
    have sides : R j (X j) i ∨ R j (Y j) i := by
      by_contra! bad
      have xx : R i (X j) j := by
        by_contra no
        exact sep (cp _ _ no bad.1 ((back cx.1).trans cy.1)).1
      have yy : R i (Y j) j := by
        by_contra no
        exact sep (back (cp _ _ no bad.2 ((back cy.1).trans cx.1)).1)
      exact sep (xx.trans (back yy))
    have ij : connected r w i j := by
      rcases sides with a | a
      · exact back (cx.1.trans (path _ _ _ a))
      · exact back (cy.1.trans (path _ _ _ a))
    have e := same i j ij
    have outside : ¬R j (root i) i := by
      rw [e]
      intro hr
      rcases sides with a | a
      · exact cx.2 (a.trans (back hr))
      · exact cy.2 (a.trans (back hr))
    have parent : R i (root i) j := by
      by_contra no
      exact outside (cp _ _ no outside (back (here i))).2
    have deep : ∀ x ∈ D i, R j x i := by
      intro x hx
      have c := (Finset.mem_filter.mp hx).2
      by_contra no
      have a : ¬R i x j := fun h => c.2 (h.trans (back parent))
      exact c.2 (cp _ _ a no ((back c.1).trans (here i))).1
    apply Finset.card_lt_card
    constructor
    · intro x hx
      have c := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨c.1, (back ij).trans c.2.1, ?_⟩
      rw [← e]
      exact fun h => outside ((back h).trans (deep x hx))
    · exact fun sub => sepj ((deep _ (sub xj)).trans (back (deep _ (sub yj))))
  apply le_trans _ (Nat.mul_le_mul_left L (Nat.sub_le T.card 1))
  apply pairCountF X Y (fun i => (D i).card) (fun i => R i (X i)) B
  · intro i hi
    exact ⟨(Finset.mem_filter.mp (pair i hi).1).1, (Finset.mem_filter.mp (pair i hi).2.1).1⟩
  · exact fun i _ => cost i
  · exact fun i hi => ⟨.refl, (pair i hi).2.2⟩
  · intro i hi j hj ne le
    have h : R i (X j) (Y j) := by
      by_contra no
      exact not_lt_of_ge le (key i hi j hj ne no)
    exact ⟨fun a => a.trans h, fun a => a.trans (back h)⟩

/- Build a fixed finite connector for three prescribed sites, then
translate it. Each translate intersects only a bounded number of others. -/
private theorem linkPathF {w : Configuration d} {i x : Lattice d}
    (h : connected r w i x) :
    ∃ s : Finset (Bond d), linkedF r i s ∧ connected r ↑s i x := by
  classical
  induction h with
  | refl => exact ⟨∅, by intro x y e; simp at e, .refl⟩
  | @tail a b _ step ih =>
    obtain ⟨s, l, c⟩ := ih
    let t := insert s(a, b) s
    have sub : (↑s : Configuration d) ⊆ ↑t := by simp [t]
    have ca := enlarge sub c
    have cb : connected r ↑t i b := ca.tail ⟨step.1, step.2.1, Finset.mem_insert_self _ _⟩
    refine ⟨t, ?_, cb⟩
    intro x y e
    rcases Finset.mem_insert.mp e with eq | mem
    · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ca
      · exact cb
    · exact enlarge sub (l x y mem)

private def translatedF (s : Finset (Bond d)) (i : Lattice d) : Finset (Bond d) :=
  s.image (Sym2.map (fun x => i+x))

private theorem linkShiftF {s : Finset (Bond d)} (l : linkedF r 0 s)
    (i : Lattice d) : linkedF r i (translatedF s i) := by
  intro x y e
  obtain ⟨z, hz, eq⟩ := Finset.mem_image.mp e
  induction z using Sym2.ind with
  | _ a b =>
    have sub : (↑s : Configuration d) ⊆ moveConfig i ↑(translatedF s i) :=
      fun z h => Finset.mem_image.mpr ⟨z, h, rfl⟩
    change s(i+a, i+b) = s(x, y) at eq
    rcases Sym2.eq_iff.mp eq with ⟨ea, eb⟩ | ⟨ea, eb⟩
    · rw [← ea]
      simpa using walkF i _ _ _ (enlarge sub (l a b hz))
    · rw [← eb]
      rw [Sym2.eq_swap] at hz
      simpa using walkF i _ _ _ (enlarge sub (l b a hz))

private theorem conflictF (s : Finset (Bond d)) :
    ∃ (B : Lattice d → Sites d) (L : ℕ), (∀ i, i ∈ B i ∧ (B i).card ≤ L) ∧
      (∀ i j, j ∉ B i → Disjoint (translatedF s i) (translatedF s j)) := by
  classical
  have reps : ∀ e : Bond d, ∃ a b : Lattice d, e = s(a, b) := by
    intro e
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, b, rfl⟩
  choose a b eq using reps
  let D := s.image a ∪ s.image b
  let B := fun i : Lattice d => insert i ((D ×ˢ D).image (fun u => i+u.1-u.2))
  refine ⟨B, (D ×ˢ D).card+1, fun i => ⟨Finset.mem_insert_self _ _, ?_⟩, ?_⟩
  · exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_image_le _)
  intro i j h
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hf
  rw [eq v, eq u] at heq
  change s(j+a v, j+b v) = s(i+a u, i+b u) at heq
  have ma : ∀ z ∈ s, a z ∈ D := fun z hz => Finset.mem_union.mpr
    (Or.inl (Finset.mem_image_of_mem _ hz))
  have mb : ∀ z ∈ s, b z ∈ D := fun z hz => Finset.mem_union.mpr
    (Or.inr (Finset.mem_image_of_mem _ hz))
  apply h
  apply Finset.mem_insert.mpr
  right
  rcases Sym2.eq_iff.mp heq with ⟨ea, _⟩ | ⟨ea, _⟩
  · exact Finset.mem_image.mpr ⟨(a u, a v), Finset.mem_product.mpr ⟨ma _ hu, ma _ hv⟩,
      by dsimp; rw [← ea, add_sub_cancel_right]⟩
  · exact Finset.mem_image.mpr ⟨(b u, a v), Finset.mem_product.mpr ⟨mb _ hu, ma _ hv⟩,
      by dsimp; rw [← ea, add_sub_cancel_right]⟩

private theorem linkTripleF (a b : Lattice d) (ht : ∀ x : Lattice d, 0 < twoPoint r p x) :
    ∃ s : Finset (Bond d), linkedF r 0 s ∧
      (∀ i : Lattice d, connected r ↑(translatedF s i) i (i+a) ∧
        connected r ↑(translatedF s i) i (i+b)) := by
  have path : ∀ x : Lattice d, connected r Set.univ 0 x := by
    intro x
    by_contra bad
    have empty : {w | connected r w 0 x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w h => bad (enlarge (Set.subset_univ w) h)
    have h := ht x
    simp [twoPoint, empty] at h
  obtain ⟨u, lu, cu⟩ := linkPathF (path a)
  obtain ⟨v, lv, cv⟩ := linkPathF (path b)
  let s := u ∪ v
  have su : (↑u : Configuration d) ⊆ ↑s := by simp [s]
  have sv : (↑v : Configuration d) ⊆ ↑s := by simp [s]
  refine ⟨s, ?_, ?_⟩
  · intro x y e
    rcases Finset.mem_union.mp e with h | h
    · exact enlarge su (lu _ _ h)
    · exact enlarge sv (lv _ _ h)
  intro i
  have sub : (↑s : Configuration d) ⊆ moveConfig i ↑(translatedF s i) :=
    fun z h => Finset.mem_image.mpr ⟨z, h, rfl⟩
  exact ⟨by simpa using walkF i _ _ _ (enlarge (su.trans sub) cu),
    by simpa using walkF i _ _ _ (enlarge (sv.trans sub) cv)⟩

/- An infinite cluster meeting a cube hits the outer shell of thickness
at least the range. The ratio of shell volume to bulk volume tends to zero. -/
private def cubeF (d n : ℕ) := (finiteBoxF d n).toFinset

private theorem cubeMemF (x : Lattice d) (n : ℕ) : x ∈ cubeF d n ↔ x ∈ box d n :=
  (finiteBoxF d n).mem_toFinset

private theorem stepBoxF {n k : ℕ} {x y : Lattice d} (h : x ∈ box d n)
    (a : euclideanNorm (y-x) ≤ k) : y ∈ box d (n+k) := by
  intro i
  have hy := abs_le.mp ((coordF (y-x) i).trans a)
  simp only [Pi.sub_apply, Int.cast_sub] at hy
  have c : -(k : ℤ) ≤ y i - x i ∧ y i - x i ≤ k := by exact_mod_cast hy
  have b := h i
  omega

private def rimF (d n k : ℕ) := cubeF d (n+k) \ cubeF d n

private theorem reachesF {n k : ℕ} (hr : r ≤ k) {w : Configuration d}
    {x y : Lattice d} (h : connected r w x y) (mem : x ∈ box d n) :
    y ∈ box d n ∨ w ∈ hitEvent r x (rimF d n k) := by
  induction h with
  | refl => exact Or.inl mem
  | @tail a b path step ih =>
    rcases ih with ha | yes
    · by_cases hb : b ∈ box d n
      · exact Or.inl hb
      right
      have m := stepBoxF ha (step.2.1.trans hr)
      exact ⟨b, Finset.mem_sdiff.mpr ⟨(cubeMemF _ _).mpr m, mt (cubeMemF _ _).mp hb⟩,
        path.tail step⟩
    · exact Or.inr yes

private def infEventF (r : ℝ) (x : Lattice d) : Event d :=
  {w | ¬ {y | connected r w x y}.Finite}

private theorem rimLowerF {n k : ℕ} (hr : r ≤ k) (x y : Lattice d) (hy : y ∈ box d n) :
    mass p (infEventF r x) ≤ mass p (hitEvent r y (rimF d n k)) := by
  rw [← statF d p (x-y) _ (measF d _ (hit_witness _ _))]
  apply mMonoF
  intro w hw
  have h : Set.Infinite {z | connected r (moveConfig (x-y) w) y z} := by
    intro fin
    apply hw
    have sub : {t | connected r w x t} ⊆
        (fun z => x-y+z) '' {z | connected r (moveConfig (x-y) w) y z} := by
      intro t ht
      refine ⟨t-(x-y), ?_, add_sub_cancel _ _⟩
      change connected r (moveConfig (x-y) w) y (t-(x-y))
      rw [pushF, sub_add_cancel, show x-y+(t-(x-y)) = t by rw [add_sub_cancel]]
      exact ht
    exact (fin.image _).subset sub
  obtain ⟨z, hz, no⟩ := h.exists_notMem_finite (finiteBoxF d n)
  exact (reachesF hr hz hy).resolve_left no

private theorem rimRatioF (d k : ℕ) :
    Tendsto (fun n : ℕ => ((rimF d (n+k) k).card : ℝ) / (cubeF d n).card) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2 : ℝ)*n+1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim : ∀ a : ℕ, Tendsto
      (fun n : ℕ => ((2 : ℝ)*(n+a : ℕ)+1)^d / (2*n+1)^d) atTop (𝓝 1) := by
    intro a
    have m : Tendsto (fun n : ℕ => (2 : ℝ)*a/(2*n+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h
    have u := (m.const_add 1).pow d
    rw [add_zero, one_pow] at u
    apply u.congr'
    apply Eventually.of_forall
    intro n
    simp only [Nat.cast_add, ← div_pow]
    have ne : (2 : ℝ)*n+1 ≠ 0 := by positivity
    congr 1
    field_simp
    ring
  have lim := (hlim (k+k)).sub (hlim k)
  rw [sub_self] at lim
  apply lim.congr'
  apply Eventually.of_forall
  intro n
  have sub : cubeF d (n+k) ⊆ cubeF d (n+k+k) := by
    intro y hy
    apply (cubeMemF _ _).mpr
    intro i
    have a := (cubeMemF _ _).mp hy i
    omega
  dsimp only [rimF]
  rw [Finset.card_sdiff_of_subset sub, Nat.cast_sub (Finset.card_le_card sub)]
  simp only [cubeF, boxCardF, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    sub_div, add_assoc]

private theorem exMeasF {T : Sites d} {H : Lattice d → Configuration d → Prop}
    (h : ∀ x, MeasurableSet {w | H x w}) :
    MeasurableSet {w | ∃ x ∈ T, H x w} := by
  rw [show {w | ∃ x ∈ T, H x w} = ⋃ x ∈ T, {w | H x w} by ext; simp]
  exact MeasurableSet.biUnion T.finite_toSet.countable (fun x _ => h x)

private theorem connMeasF (r : ℝ) (x y : Lattice d) :
    MeasurableSet {w | connected r w x y} := by
  rw [← singleton_event]
  exact measF d _ (hit_witness _ _)

private theorem meetMeasF (r : ℝ) (T : Sites d) (F : Lattice d → Finset (Bond d))
    (i : Lattice d) : MeasurableSet {w | meetF r w T F i} := by
  have del : Measurable (fun w : Configuration d => w \ ↑(F i)) :=
    maskMeasF (↑(F i) : Configuration d)ᶜ
  have m : ∀ x y, MeasurableSet {w | ¬afterF r w F i x y} :=
    fun x y => ((connMeasF r x y).preimage del).compl
  unfold meetF
  rw [Set.ofPred_and]
  apply (allMeasF (F i)).inter
  apply exMeasF
  intro x
  apply exMeasF
  intro y
  apply exMeasF
  intro z
  exact (connMeasF r i x).inter ((connMeasF r i y).inter ((connMeasF r i z).inter
    ((m x y).inter ((m x z).inter (m y z)))))

/- Integrate the deterministic count over configurations. -/
private theorem sumMeetF (p : UnitInterval) (r : ℝ) (T s : Sites d)
    (F : Lattice d → Finset (Bond d)) (link : ∀ i, linkedF r i (F i))
    (B : Lattice d → Sites d) (L : ℕ) (cost : ∀ i, i ∈ B i ∧ (B i).card ≤ L)
    (free : ∀ i j, j ∉ B i → Disjoint (F i) (F j)) :
    ∑ i ∈ s, mass p {w | meetF r w T F i} ≤ (L : ℝ) * T.card := by
  classical
  let μ := bondLaw d p
  let H := fun (i : Lattice d) => {w | meetF r w T F i}
  let f := fun i => (H i).indicator (1 : Configuration d → ℝ)
  have hf : ∀ i ∈ s, Integrable (f i) μ :=
    fun i _ => (integrable_const (1 : ℝ)).indicator (meetMeasF _ _ _ _)
  have bd : (fun w => ∑ i ∈ s, f i w) ≤ (fun _ => (L : ℝ) * T.card) := by
    intro w
    let t := s.filter fun i => meetF r w T F i
    have c := countMeetF r w T t F link B L cost free fun _ hi => (Finset.mem_filter.mp hi).2
    have eq : ∑ i ∈ s, f i w = (t.card : ℝ) := by
      change _ = ((s.filter fun i => meetF r w T F i).card : ℝ)
      simp [f, H, Set.indicator]
    change ∑ i ∈ s, f i w ≤ (L : ℝ) * T.card
    rw [eq]
    exact_mod_cast c
  have e := integral_mono (integrable_finsetSum s hf)
    (integrable_const ((L : ℝ)*T.card)) bd
  rw [integral_finsetSum _ hf, integral_const, probReal_univ, one_smul] at e
  simpa only [f, H, integral_indicator_one (meetMeasF _ _ _ _), 
    μ, Measure.real_def, mass] using e

private theorem setMassAddF (p : UnitInterval) (E G : Event d) (mg : MeasurableSet G) :
    mass p (E ∪ G) ≤ mass p E + mass p G := by
  have h := measureReal_union_add_inter (μ := bondLaw d p) (s := E) mg
  exact (le_add_of_nonneg_right (show 0 ≤ (bondLaw d p).real (E ∩ G) from
    ENNReal.toReal_nonneg)).trans h.le

/- Force all edges of F i open. If the three sites reached the shell in
different clusters, their terminals remain separated after erasure.
The test after forced opening reads only the exterior, so independence
charges exactly the probability of opening this finite connector. -/
private theorem meetLowerF (p : UnitInterval) (hf : harrisF d p)
    (T : Sites d) (F : Lattice d → Finset (Bond d)) (i j k : Lattice d)
    (cij : connected r ↑(F i) i j) (cik : connected r ↑(F i) i k)
    (θ : ℝ) (pt : 0 < θ)
    (hi : θ ≤ mass p (hitEvent r i T)) (hj : θ ≤ mass p (hitEvent r j T))
    (hk : θ ≤ mass p (hitEvent r k T))
    (sij : twoPoint r p (j-i) < θ^3/6) (sik : twoPoint r p (k-i) < θ^3/6)
    (sjk : twoPoint r p (k-j) < θ^3/6) :
    (p : ℝ)^(F i).card * (θ^3/2) ≤ mass p {w | meetF r w T F i} := by
  let H := @hitEvent d r
  let A := (H i T ∩ H j T) ∩ H k T
  let D := H j {i} ∪ H k {i} ∪ H k {j}
  let fill := fun w : Configuration d => w ∪ (↑(F i) : Configuration d)
  let G := fill ⁻¹' {w | meetF r w T F i}
  have ma : θ^3 ≤ mass p A := by
    have a := hit_witness (r := r) i T
    have b := hit_witness (r := r) j T
    have c := hit_witness (r := r) k T
    have lo := (mul_le_mul hi hj pt.le (pt.le.trans hi)).trans (hf _ _ a b)
    rw [pow_succ, sq]
    exact (mul_le_mul lo hk pt.le ((mul_pos pt pt).le.trans lo)).trans
      (hf _ _ (witInterF a b) c)
  have md : mass p D ≤ θ^3/2 := by
    have m : ∀ x y : Lattice d, MeasurableSet (H x {y}) :=
      fun x y => measF d _ (hit_witness x {y})
    apply (setMassAddF p _ _ (m k j)).trans
    apply (add_le_add_left (setMassAddF p _ _ (m k i)) _).trans
    dsimp [H]
    rw [pairMassF (measF d) (statF d p), pairMassF (measF d) (statF d p),
      pairMassF (measF d) (statF d p)]
    linarith
  have sub : A ⊆ D ∪ G := by
    rintro w ⟨⟨⟨x, hx, cx⟩, ⟨y, hy, cy⟩⟩, ⟨z, hz, cz⟩⟩
    by_cases bad : w ∈ D
    · exact Or.inl bad
    right
    have a : w ⊆ fill w := Set.subset_union_left
    have b : (↑(F i) : Configuration d) ⊆ fill w := Set.subset_union_right
    have small : fill w \ (↑(F i) : Configuration d) ⊆ w :=
      fun _ h => h.1.resolve_right h.2
    exact ⟨b, x, hx, y, hy, z, hz, enlarge a cx, (enlarge b cij).trans (enlarge a cy),
      (enlarge b cik).trans (enlarge a cz),
      fun h => bad (Or.inl (Or.inl ⟨i, Finset.mem_singleton_self _,
        back ((cx.trans (enlarge small h)).trans (back cy))⟩)),
      fun h => bad (Or.inl (Or.inr ⟨i, Finset.mem_singleton_self _,
        back ((cx.trans (enlarge small h)).trans (back cz))⟩)),
      fun h => bad (Or.inr ⟨j, Finset.mem_singleton_self _,
        back ((cy.trans (enlarge small h)).trans (back cz))⟩)⟩
  have mf : Measurable fill := measurable_set_iff.mpr fun b =>
    (measurable_set_mem b).or measurable_const
  have mg : MeasurableSet G := (meetMeasF r T F i).preimage mf
  have lower : θ^3/2 ≤ mass p G := by
    have h := ma.trans ((mMonoF sub).trans (setMassAddF p D G mg))
    linarith
  have rg : readsOnly (↑(F i) : Configuration d)ᶜ G := by
    intro w v h
    have eq : fill w = fill v := by
      ext b
      have e := Set.ext_iff.mp h b
      by_cases hb : b ∈ F i <;> simp [fill, hb] at e ⊢
      exact e
    change meetF r (fill w) T F i ↔ meetF r (fill v) T F i
    rw [eq]
  have ra : readsOnly ↑(F i) (allF (F i)) := by
    intro w v h
    change (↑(F i) : Configuration d) ⊆ w ↔ (↑(F i) : Configuration d) ⊆ v
    have a : (↑(F i) : Configuration d) ⊆ w ∩ ↑(F i) ↔ (↑(F i) : Configuration d) ⊆ w := by
      simp [Set.subset_inter_iff]
    rw [← a, h]
    simp [Set.subset_inter_iff]
  have pr := indepF d p _ _ _ (allMeasF (F i)) mg ra rg
  rw [allMassF] at pr
  refine (mul_le_mul_of_nonneg_left lower (pow_nonneg p.property.1 _)).trans
    (pr.symm.le.trans (mMonoF ?_))
  intro w hw
  have eq : fill w = w := Set.union_eq_self_of_subset_right hw.1
  have m : meetF r (fill w) T F i := hw.2
  rwa [eq] at m

/- If the probability of an infinite cluster is positive, choose three
sufficiently separated sites. The lower bound for encounters at every
translate in the bulk contradicts the bound by the shell volume. -/
private theorem finiteF (hd : 6 < d) (ha : Decay d r p) (hp : 0 < (p : ℝ))
    (ht : ∀ x : Lattice d, 0 < twoPoint r p x) (hf : harrisF d p) (x : Lattice d) :
    ∀ᵐ w ∂bondLaw d p, {y | connected r w x y}.Finite := by
  rw [ae_iff]
  by_contra bad
  let θ := mass p (infEventF r x)
  have pt : 0 < θ := ENNReal.toReal_pos bad (measure_ne_top _ _)
  have nb := nbF hd
  have small : ∀ᶠ y in atInfinity d, twoPoint r p y < θ^3 / 6 :=
    (decayZeroF hd ha).eventually (gt_mem_nhds (by positivity))
  obtain ⟨a, sa⟩ := small.exists
  obtain ⟨b, sb, sba⟩ := (small.and ((subInfF a).eventually small)).exists
  obtain ⟨s, ls, link⟩ := linkTripleF a b ht
  obtain ⟨B, L, cost, free⟩ := conflictF s
  let F := translatedF s
  obtain ⟨k, hk⟩ := exists_nat_gt (max r (max (euclideanNorm a) (euclideanNorm b)))
  obtain ⟨hr, hk'⟩ := max_lt_iff.mp hk
  obtain ⟨hka, hkb⟩ := max_lt_iff.mp hk'
  let c := (p : ℝ)^s.card * (θ^3/2)
  have pc : 0 < c := by dsimp [c]; positivity
  have bd : ∀ n : ℕ, c ≤ (L : ℝ) *
      (((rimF d (n+k) k).card : ℝ) / (cubeF d n).card) := by
    intro n
    let T := rimF d (n+k) k
    have lo : ∀ i ∈ cubeF d n, c ≤ mass p {w | meetF r w T F i} := by
      intro i hi
      have m := (cubeMemF i n).mp hi
      have mi : i ∈ box d (n+k) := by
        intro j
        have u := m j
        omega
      have ma : i+a ∈ box d (n+k) := stepBoxF m (by simpa using hka.le)
      have mb : i+b ∈ box d (n+k) := stepBoxF m (by simpa using hkb.le)
      have mT : ∀ y ∈ box d (n+k), θ ≤ mass p (hitEvent r y T) :=
        fun y hy => rimLowerF hr.le x y hy
      have h := meetLowerF p hf T F i (i+a) (i+b) (link i).1 (link i).2 θ pt
        (mT i mi) (mT _ ma) (mT _ mb) (by simpa using sa) (by simpa using sb)
        (by simpa using sba)
      have card : (F i).card = s.card := Finset.card_image_of_injective _
        (Sym2.map.injective (fun _ _ e => add_left_cancel e))
      rw [card] at h
      exact h
    have num := (Finset.sum_le_sum lo).trans
      (sumMeetF p r T (cubeF d n) F (linkShiftF ls) B L cost free)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm _ c] at num
    have pQ : 0 < ((cubeF d n).card : ℝ) := by
      rw [cubeF, boxCardF]
      positivity
    rw [← mul_div_assoc, le_div_iff₀ pQ]
    exact num
  have lim := (rimRatioF d k).const_mul (L : ℝ)
  rw [mul_zero] at lim
  exact (not_le.mpr pc) (ge_of_tendsto lim (Eventually.of_forall bd))

end

theorem foundation (hd : 6 < d) (hr : 1 ≤ r) (ha : Decay d r p) :
    Basics d r p := by
  -- Positivity supplies the finite paths, so the lower bound on r is redundant.
  clear hr
  have m := measF d
  have s := statF d p
  have hp := interiorF hd ha
  obtain ⟨pos, sep⟩ := correlationF d p hp.2
  have tau := tauF hd ha m s pos
  exact ⟨nbF hd, hp, tau, diagramsF hd ha tau (evenF m s), finiteF hd ha hp.1 tau pos,
    s, indepF d p, bitsMassF d p, m, pos, sep, ordinaryF ha m s tau, singleF ha m s,
    translateF ha m s tau⟩

section

-- Only the relation on the box and the marked subset enter the state.
-- In conn_transfer the last stretch of a path uses exterior edges alone.
private theorem box_sub {n m : ℕ} (h : n ≤ m) : box d n ⊆ box d m := by
  intro x hx i
  have hi := hx i
  constructor <;> omega

private theorem inner_sub {n m : ℕ} (h : n ≤ m) :
    inner (0 : Lattice d) n ⊆ inner 0 m := by
  rintro e ⟨x,hx,y,hy,e⟩
  exact ⟨x,box_sub h hx,y,box_sub h hy,e⟩

private theorem in_inner {n : ℕ} {x y : Lattice d} (h : s(x,y) ∈ inner 0 n) :
    x ∈ box d n ∧ y ∈ box d n := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  rw [zero_add, zero_add, Sym2.eq_iff] at e
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨ha,hb⟩
  · exact ⟨hb,ha⟩

private theorem box_finite (d n : ℕ) : (box d n).Finite := by
  let f : ↥(box d n) → Fin d → Fin (2*n+1) := fun x i =>
    ⟨(x.val i + (n : ℤ)).toNat, by have h := x.property i; omega⟩
  suffices Finite ↥(box d n) from Set.finite_coe_iff.mp this
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  funext i
  have hx := x.property i
  have hy := y.property i
  have h := congrArg Fin.val (congrFun he i)
  dsimp [f] at h
  omega

private theorem in_box_eventually (x : Lattice d) :
    ∀ᶠ n : ℕ in atTop, x ∈ box d n := by
  change ∀ᶠ n : ℕ in atTop, ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ)
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_ge_atTop (x i).natAbs] with n hn
  constructor <;> omega

private theorem covers (A : Sites d) : ∃ n, (↑A : Set (Lattice d)) ⊆ box d n := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ A, x ∈ box d n := by
    apply (eventually_all_finset A).mpr
    intro x _
    exact in_box_eventually x
  exact h.exists

private theorem actual {n : ℕ} (c : Port d r n) :
    (realize c).1 ∉ box d n ∧ readCut r n (realize c) = c.val ∧ c.val.2.Nonempty :=
  Classical.choose_spec c.property

private theorem port_finite (d : ℕ) (r : ℝ) (n : ℕ) : Finite (Port d r n) := by
  let Q := box d n
  have hf := box_finite d n
  have h := (hf.prod hf).powerset.prod hf.powerset
  have hs : ∀ c : Port d r n, c.val ∈ (Q ×ˢ Q).powerset ×ˢ Q.powerset := by
    intro c
    rw [← (actual c).2.1]
    exact ⟨fun _ h => ⟨h.1,h.2.1⟩,fun _ h => h.1⟩
  let _ := h.to_subtype
  exact Finite.of_injective (fun c : Port d r n =>
    (⟨c.val,hs c⟩ : ↥((Q ×ˢ Q).powerset ×ˢ Q.powerset)))
    (fun _ _ e => Subtype.ext (Subtype.mk.inj e))

private noncomputable instance port_type (d : ℕ) (r : ℝ) (n : ℕ) :
    Fintype (Port d r n) :=
  @Fintype.ofFinite _ (port_finite d r n)


private theorem conn_transfer {n : ℕ} {s t y : Lattice d} {w v : Configuration d}
    (hinside : w ∩ inner 0 n = v ∩ inner 0 n)
    (hbox : ∀ a ∈ box d n, ∀ x ∈ box d n,
      connected r (w \ inner 0 n) a x → connected r (v \ inner 0 n) a x)
    (hstart : ∀ x ∈ box d n,
      connected r (w \ inner 0 n) s x → connected r (v \ inner 0 n) t x)
    (h : connected r w s y) (hy : y ∈ box d n) : connected r v t y := by
  let R := fun z => connected r (w \ inner 0 n) s z ∨
    ∃ a ∈ box d n, connected r v t a ∧ connected r (w \ inner 0 n) a z
  have finish : ∀ z ∈ box d n, R z → connected r v t z := by
    rintro z hz (hz' | ⟨a,ha,ht,hz'⟩)
    · exact enlarge Set.sdiff_subset (hstart z hz hz')
    · exact Relation.ReflTransGen.trans ht (enlarge Set.sdiff_subset (hbox a ha z hz hz'))
  apply finish y hy
  clear hy
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail a b _ step ih =>
    by_cases hb : s(a,b) ∈ inner 0 n
    · have he : s(a,b) ∈ w ∩ inner 0 n := ⟨step.2.2,hb⟩
      rw [hinside] at he
      have hm := in_inner hb
      exact Or.inr ⟨b,hm.2,Relation.ReflTransGen.tail (finish a hm.1 ih)
        ⟨step.1,step.2.1,he.1⟩,Relation.ReflTransGen.refl⟩
    · rcases ih with ih | ⟨z,hz,ht,ih⟩
      · exact Or.inl (Relation.ReflTransGen.tail ih ⟨step.1,step.2.1,step.2.2,hb⟩)
      · exact Or.inr ⟨z,hz,ht,Relation.ReflTransGen.tail ih
          ⟨step.1,step.2.1,step.2.2,hb⟩⟩

private theorem mark_exists {n : ℕ} {s y : Lattice d} {w : Configuration d}
    (h : connected r w s y) (hy : y ∈ box d n) : (readCut r n (s,w)).2.Nonempty := by
  suffices hh : connected r (w \ inner 0 n) s y ∨ (readCut r n (s,w)).2.Nonempty by
    exact hh.elim (fun a => ⟨y,hy,a⟩) id
  clear hy
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail a b _ step ih =>
    rcases ih with ih | ih
    · by_cases hb : s(a,b) ∈ inner 0 n
      · exact Or.inr ⟨a,(in_inner hb).1,ih⟩
      · exact Or.inl (Relation.ReflTransGen.tail ih ⟨step.1,step.2.1,step.2.2,hb⟩)
    · exact Or.inr ih

private theorem conn_equiv {n : ℕ} {s t : Lattice d} {w v : Configuration d}
    (he : readCut r n (s,w) = readCut r n (t,v))
    (hi : w ∩ inner 0 n = v ∩ inner 0 n) :
    (∀ x ∈ box d n, connected r w s x ↔ connected r v t x) ∧
    (∀ a ∈ box d n, ∀ x ∈ box d n, connected r w a x ↔ connected r v a x) := by
  have hbox : ∀ a ∈ box d n, ∀ x ∈ box d n,
      connected r (w \ inner 0 n) a x ↔ connected r (v \ inner 0 n) a x := by
    intro a ha x hx
    have h : (a,x) ∈ (readCut r n (s,w)).1 ↔ (a,x) ∈ (readCut r n (t,v)).1 := by rw [he]
    exact ⟨fun z => (h.mp ⟨ha,hx,z⟩).2.2,fun z => (h.mpr ⟨ha,hx,z⟩).2.2⟩
  have hstart : ∀ x ∈ box d n,
      connected r (w \ inner 0 n) s x ↔ connected r (v \ inner 0 n) t x := by
    intro x hx
    have h : x ∈ (readCut r n (s,w)).2 ↔ x ∈ (readCut r n (t,v)).2 := by rw [he]
    exact ⟨fun z => (h.mp ⟨hx,z⟩).2,fun z => (h.mpr ⟨hx,z⟩).2⟩
  have fw := fun a ha x hx => (hbox a ha x hx).mp
  have bw := fun a ha x hx => (hbox a ha x hx).mpr
  constructor
  · intro x hx
    exact ⟨fun z => conn_transfer hi fw (fun y hy => (hstart y hy).mp) z hx,
      fun z => conn_transfer hi.symm bw (fun y hy => (hstart y hy).mpr) z hx⟩
  · intro a ha x hx
    exact ⟨fun z => conn_transfer hi fw (fw a ha) z hx,
      fun z => conn_transfer hi.symm bw (bw a ha) z hx⟩


-- The patch combines fixed open bonds with a restriction of the sample.
-- Both box hits and smaller nonblank states are observations at a cut.
private def patch (W S ω : Configuration d) := W ∪ (ω ∩ S)

private theorem patch_diff (W S ω D : Configuration d) :
    patch W S ω \ D = patch (W \ D) (S \ D) ω := by
  ext e
  simp only [patch, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  tauto

private theorem patch_hit (W S : Configuration d) (x : Lattice d) (A : Sites d) :
    witnessed {ω | patch W S ω ∈ hitEvent r x A} := by
  classical
  intro ω
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨s,hs,hc⟩ := finite_path h
    refine ⟨s.filter (· ∈ ω),?_,y,hy,enlarge ?_ hc⟩
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro e he
      rcases hs he with h | ⟨h,k⟩
      · exact Or.inl h
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨he,h⟩,k⟩
  · rintro ⟨s,hs,y,hy,h⟩
    refine ⟨y,hy,enlarge ?_ h⟩
    rintro e (h | ⟨h,k⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hs h,k⟩

private theorem conn_meas (B : Basics d r p) (W S : Configuration d)
    (x y : Lattice d) : MeasurableSet {ω | connected r (patch W S ω) x y} := by
  have h := B.meas _ (patch_hit (r := r) W S x {y})
  rw [singleton_event] at h
  exact h

private theorem meas_fixed {Ω : Type} [MeasurableSpace Ω] {P : Ω → Prop}
    (h : MeasurableSet {ω | P ω}) (q : Prop) :
    MeasurableSet {ω | P ω ↔ q} := by
  exact h.iff (MeasurableSet.const q)

private theorem meas_all {Ω α : Type} [MeasurableSpace Ω] [Countable α]
    {P : Ω → α → Prop} (h : ∀ a, MeasurableSet {ω | P ω a}) :
    MeasurableSet {ω | ∀ a, P ω a} := by
  rw [show {ω | ∀ a, P ω a} = ⋂ a, {ω | P ω a} by ext; simp]
  exact MeasurableSet.iInter h

private theorem meas_and {Ω : Type} [MeasurableSpace Ω] {P : Ω → Prop}
    (q : Prop) (h : MeasurableSet {ω | P ω}) :
    MeasurableSet {ω | q ∧ P ω} := by
  by_cases hq : q
  · simpa only [hq, true_and] using h
  · simp [hq]

private def view (r : ℝ) {m : ℕ} (c : Port d r m) (x : Lattice d) : Event d :=
  {w | readCut r m (x,w) = c.val}

private theorem view_meas (B : Basics d r p) {m : ℕ} (c : Port d r m)
    (x : Lattice d) (W S : Configuration d) :
    MeasurableSet {ω | patch W S ω ∈ view r c x} := by
  change MeasurableSet {ω | readCut r m (x,patch W S ω) = (c.val.1,c.val.2)}
  simp only [readCut, Prod.mk.injEq, Set.ext_iff, patch_diff, Set.mem_ofPred]
  change MeasurableSet ({ω | ∀ a : Lattice d × Lattice d,
      (a.1 ∈ box d m ∧ a.2 ∈ box d m ∧ connected r (patch (W \ inner 0 m)
      (S \ inner 0 m) ω) a.1 a.2) ↔ a ∈ c.val.1} ∩ {ω | ∀ a : Lattice d,
      (a ∈ box d m ∧ connected r (patch (W \ inner 0 m) (S \ inner 0 m) ω) x a) ↔ a ∈ c.val.2})
  apply MeasurableSet.inter
  · apply meas_all
    intro a
    apply meas_fixed
    apply meas_and
    apply meas_and
    exact conn_meas B _ _ _ _
  · apply meas_all
    intro a
    apply meas_fixed
    apply meas_and
    exact conn_meas B _ _ _ _

private def observable (r : ℝ) (n : ℕ) (O : Lattice d → Event d) : Prop :=
  (∀ x w, w ∈ O x → (readCut r n (x,w)).2.Nonempty) ∧
  (∀ x y w v, readCut r n (x,w) = readCut r n (y,v) →
    w ∩ inner 0 n = v ∩ inner 0 n → (w ∈ O x ↔ v ∈ O y)) ∧
  (∀ x W S, MeasurableSet {ω | patch W S ω ∈ O x})

private theorem hit_obs (B : Basics d r p) {n : ℕ} (A : Sites d)
    (hA : (↑A : Set (Lattice d)) ⊆ box d n) :
    observable r n (fun x => hitEvent r x A) := by
  refine ⟨?_,?_,fun x W S => B.meas _ (patch_hit W S x A)⟩
  · rintro x w ⟨a,ha,h⟩
    exact mark_exists h (hA ha)
  · intro x y w v he hi
    have H := (conn_equiv he hi).1
    constructor
    · rintro ⟨a,ha,h⟩
      exact ⟨a,ha,(H a (hA ha)).mp h⟩
    · rintro ⟨a,ha,h⟩
      exact ⟨a,ha,(H a (hA ha)).mpr h⟩

private theorem cut_diff {n m : ℕ} (h : m ≤ n) (x : Lattice d) (w : Configuration d) :
    readCut r n (x,w \ inner 0 m) = readCut r n (x,w) := by
  have e : (w \ inner 0 m) \ inner 0 n = w \ inner 0 n := by
    ext a
    simp only [Set.mem_sdiff]
    have h' : a ∈ inner 0 m → a ∈ inner 0 n := @inner_sub d m n h a
    tauto
  simp only [readCut, e]

private theorem view_obs (B : Basics d r p) {m n : ℕ} (c : Port d r m)
    (h : m ≤ n) : observable r n (view r c) := by
  refine ⟨?_,?_,view_meas B c⟩
  · intro x w hmem
    have hne := (actual c).2.2
    change readCut r m (x,w) = c.val at hmem
    rw [← hmem] at hne
    obtain ⟨y,hy,hc⟩ := hne
    exact mark_exists (enlarge Set.sdiff_subset hc) (box_sub h hy)
  · intro x y w v he hi
    have he' : readCut r n (x,w \ inner 0 m) = readCut r n (y,v \ inner 0 m) := by
      rw [cut_diff h, cut_diff h, he]
    have hi' : (w \ inner 0 m) ∩ inner 0 n = (v \ inner 0 m) ∩ inner 0 n := by
      ext a
      have e := Set.ext_iff.mp hi a
      simp only [Set.mem_sdiff, Set.mem_inter_iff] at *
      tauto
    obtain ⟨hs,hb⟩ := conn_equiv he' hi'
    have e : readCut r m (x,w) = readCut r m (y,v) := by
      apply Prod.ext
      · ext a
        exact and_congr_right fun ha => and_congr_right fun ha' =>
          hb a.1 (box_sub h ha) a.2 (box_sub h ha')
      · ext a
        exact and_congr_right fun ha => hs a (box_sub h ha)
    change readCut r m (x,w) = c.val ↔ readCut r m (y,v) = c.val
    rw [e]


-- Partition by the state before revealing inner bits. The chosen
-- representative can have probability zero.
private theorem refill_inside {n m : ℕ} (h : n ≤ m) (a : Port d r m) (ω : Configuration d) :
    refill a ω ∩ inner 0 n = ω ∩ inner 0 n := by
  ext e
  have he : e ∈ inner 0 n → e ∈ inner 0 m := @inner_sub d n m h e
  simp only [refill, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
  tauto

private theorem refill_cut {n : ℕ} (a : Port d r n) (ω : Configuration d) :
    readCut r n ((realize a).1,refill a ω) = a.val := by
  have h : refill a ω \ inner 0 n = (realize a).2 \ inner 0 n := by
    ext e
    simp only [refill, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [← (actual a).2.1]
  simp only [readCut,h]

private theorem outside_cut {n : ℕ} (x : Lattice d) (W S : Configuration d)
    {ω ω' : Configuration d} (h : ω ∩ (inner 0 n)ᶜ = ω' ∩ (inner 0 n)ᶜ) :
    readCut r n (x,patch W S ω) = readCut r n (x,patch W S ω') := by
  have e : patch W S ω \ inner 0 n = patch W S ω' \ inner 0 n := by
    ext a
    have ha := Set.ext_iff.mp h a
    simp only [patch, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff] at ha ⊢
    tauto
  simp only [readCut,e]

private theorem mass_total {α : Type} [Fintype α] (E : α → Event d)
    (hm : ∀ i, MeasurableSet (E i)) (hd : Pairwise (Function.onFun Disjoint E)) :
    mass p (⋃ i, E i) = ∑' i, mass p (E i) := by
  have : IsProbabilityMeasure (bondLaw d p) := by unfold bondLaw; infer_instance
  unfold mass
  rw [measure_iUnion hd hm, tsum_fintype, tsum_fintype, ENNReal.toReal_sum]
  intro i _
  exact measure_ne_top _ _

private theorem factor (B : Basics d r p) {n : ℕ} {O : Lattice d → Event d}
    (ho : observable r n O) (x : Lattice d) (hx : x ∉ box d n)
    (W S : Configuration d) (hi : ∀ ω, patch W S ω ∩ inner 0 n = ω ∩ inner 0 n)
    (H : Event d) (hm : MeasurableSet H) (hrd : readsOnly (inner 0 n)ᶜ H) :
    mass p ({ω | patch W S ω ∈ O x} ∩ H) =
      ∑' a : Port d r n, mass p ({ω | patch W S ω ∈ view r a x} ∩ H) *
        mass p {ω | refill a ω ∈ O (realize a).1} := by
  let E := fun a : Port d r n => {ω | patch W S ω ∈ view r a x} ∩ H
  let G := fun a : Port d r n => {ω | refill a ω ∈ O (realize a).1}
  have hE : ∀ a, MeasurableSet (E a) :=
    fun a => (view_meas B a x W S).inter hm
  have hG : ∀ a, MeasurableSet (G a) :=
    fun a => ho.2.2 (realize a).1 ((realize a).2 \ inner 0 n) (inner 0 n)
  have hpart : {ω | patch W S ω ∈ O x} ∩ H = ⋃ a, E a ∩ G a := by
    ext ω
    rw [Set.mem_iUnion]
    have hg : ∀ a : Port d r n, ω ∈ E a → (patch W S ω ∈ O x ↔ ω ∈ G a) := by
      intro a ha
      have he : readCut r n (x,patch W S ω) = a.val := ha.1
      exact ho.2.1 _ _ _ _ (he.trans (refill_cut a ω).symm)
        ((hi ω).trans (refill_inside le_rfl a ω).symm)
    constructor
    · rintro ⟨hw,hH⟩
      let a : Port d r n :=
        ⟨readCut r n (x,patch W S ω), (x,patch W S ω), hx, rfl, ho.1 x _ hw⟩
      have he : ω ∈ E a := ⟨rfl,hH⟩
      exact ⟨a,he,(hg a he).mp hw⟩
    · rintro ⟨a,he,hg'⟩
      exact ⟨(hg a he).mpr hg',he.2⟩
  rw [hpart, mass_total (fun a => E a ∩ G a) (fun a => (hE a).inter (hG a))]
  · apply tsum_congr
    intro a
    rw [Set.inter_comm (E a), mul_comm]
    apply B.indep (inner 0 n) _ _ (hG a) (hE a)
    · intro ω ω' he
      change refill a ω ∈ O _ ↔ refill a ω' ∈ O _
      unfold refill
      rw [he]
    · intro ω ω' he
      change (readCut r n (x,patch W S ω) = a.val ∧ ω ∈ H) ↔
        (readCut r n (x,patch W S ω') = a.val ∧ ω' ∈ H)
      rw [outside_cut (r := r) x W S he, hrd ω ω' he]
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro ω ha hb
    have ha' : readCut r n (x,patch W S ω) = a.val := ha.1.1
    have hb' : readCut r n (x,patch W S ω) = b.val := hb.1.1
    exact hab (Subtype.ext (ha'.symm.trans hb'))

private theorem factor_refill (B : Basics d r p) {n m : ℕ} (h : n ≤ m)
    {O : Lattice d → Event d} (ho : observable r n O) (b : Port d r m) :
    mass p {ω | refill b ω ∈ O (realize b).1} =
      ∑' a : Port d r n, kernel p b a * mass p {ω | refill a ω ∈ O (realize a).1} := by
  have ht := factor B ho (realize b).1 (fun hx => (actual b).1 (box_sub h hx))
    ((realize b).2 \ inner 0 m) (inner 0 m) (refill_inside h b)
    Set.univ MeasurableSet.univ (fun _ _ _ => Iff.rfl)
  simp only [Set.inter_univ] at ht
  exact ht

private theorem ext_compose (B : Basics d r p) (n l m : ℕ) (hn : n ≤ l) (hl : l ≤ m)
    (b : Port d r m) (c : Port d r n) :
    kernel p b c = ∑' a : Port d r l, kernel p b a * kernel p a c :=
  factor_refill B hl (view_obs B c hn) b

private theorem ext_project (B : Basics d r p) (n m : ℕ) (h : n ≤ m)
    (b : Port d r m) (A : Sites d) (hA : (↑A : Set (Lattice d)) ⊆ box d n) :
    testHit p b A = ∑' a : Port d r n, kernel p b a * testHit p a A :=
  factor_refill B h (hit_obs B A hA) b


-- Recenter both the full remote hit and the hit after deleting inner bits.
private theorem conn_move {x y v : Lattice d} {ω : Configuration d}
    (h : connected r (moveConfig v ω) x y) : connected r ω (v + x) (v + y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
    apply Relation.ReflTransGen.tail ih
    refine ⟨fun e => step.1 (add_left_cancel e), ?_, ?_⟩
    · rw [add_sub_add_left_eq_sub]
      exact step.2.1
    · simpa only [moveConfig,Set.mem_ofPred,Sym2.map_mk] using step.2.2

private theorem undo_move (v : Lattice d) (ω : Configuration d) :
    moveConfig (-v) (moveConfig v ω) = ω := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => simp [moveConfig,add_neg_cancel_left]

private theorem hit_move (v x : Lattice d) (A : Sites d) (ω : Configuration d) :
    moveConfig v ω ∈ hitEvent r x A ↔ ω ∈ hitEvent r (v+x) (shift v A) := by
  constructor
  · rintro ⟨a,ha,hc⟩
    exact ⟨v+a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,conn_move hc⟩
  · rintro ⟨b,hb,hc⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    rw [← undo_move v ω] at hc
    exact ⟨a,ha,by simpa only [neg_add_cancel_left] using conn_move hc⟩

private theorem move_delete (v : Lattice d) (ω : Configuration d) (n : ℕ) :
    moveConfig v ω \ inner 0 n = moveConfig v (ω \ inner v n) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [moveConfig, Set.mem_ofPred, Set.mem_sdiff, Sym2.map_mk, inner, zero_add,
      Sym2.eq_iff, add_right_inj]

private theorem mass_le {E G : Event d} (h : E ⊆ G) : mass p E ≤ mass p G := by
  have : IsProbabilityMeasure (bondLaw d p) := by unfold bondLaw; infer_instance
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

private theorem mass_sum_le {E G H : Event d} (h : E ⊆ G ∪ H) :
    mass p E ≤ mass p G + mass p H := by
  have : IsProbabilityMeasure (bondLaw d p) := by unfold bondLaw; infer_instance
  unfold mass
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,measure_ne_top _ _⟩) ((measure_mono h).trans (measure_union_le _ _))

private def dest (q : Probe d ι) (i : ι) := q.target i - q.origin i
private def farSet (q : Probe d ι) (i : ι) := shift (-(q.origin i)) (q.remote i)
private def full (r : ℝ) (q : Probe d ι) (i : ι) := hitEvent r (dest q i) (farSet q i)
private def removed (r : ℝ) (q : Probe d ι) (i : ι) (n : ℕ) : Event d :=
  {ω | ω \ inner 0 n ∈ full r q i}

private theorem far_move (q : Probe d ι) (i : ι) (ω : Configuration d) :
    moveConfig (q.origin i) ω ∈ full r q i ↔ ω ∈ hitEvent r (q.target i) (q.remote i) := by
  have he : shift (q.origin i) (farSet q i) = q.remote i := by
    unfold farSet shift
    rw [Finset.image_image]
    ext b
    simp only [Finset.mem_image,Function.comp_apply,add_neg_cancel_left,exists_eq_right]
  unfold full
  rw [hit_move, he, dest, add_comm (q.origin i), sub_add_cancel]

private theorem removed_meas (B : Basics d r p) (q : Probe d ι) (i : ι) (n : ℕ) :
    MeasurableSet (removed r q i n) := by
  have h := B.meas _ (patch_hit (r := r) ∅ (inner (0 : Lattice d) n)ᶜ (dest q i) (farSet q i))
  simpa only [removed,full,patch,Set.empty_union,Set.sdiff_eq] using h

private theorem removed_mono (r : ℝ) (q : Probe d ι) (i : ι) {n m : ℕ} (h : n ≤ m) :
    removed r q i m ⊆ removed r q i n := by
  rintro ω ⟨x,hx,hc⟩
  exact ⟨x,hx,enlarge (Set.sdiff_subset_sdiff_right (inner_sub h)) hc⟩

private theorem removed_full (r : ℝ) (q : Probe d ι) (i : ι) (n : ℕ) :
    removed r q i n ⊆ full r q i := by
  rintro ω ⟨x,hx,hc⟩
  exact ⟨x,hx,enlarge Set.sdiff_subset hc⟩

private theorem score_eq (B : Basics d r p) (q : Probe d ι) (i : ι) (A : Sites d) :
    score r p q A i = mass p (hitEvent r (dest q i) A ∩ full r q i) / q.denom i := by
  rw [← B.move (q.origin i) (hitEvent r (dest q i) A ∩ full r q i)
    ((B.meas _ (hit_witness _ _)).inter (B.meas _ (hit_witness _ _)))]
  unfold score both
  apply congrArg (fun T => mass p T / q.denom i)
  ext ω
  simp only [Set.mem_preimage, Set.mem_inter_iff, far_move, hit_move]
  rw [dest, add_comm (q.origin i), sub_add_cancel]

private theorem loss_eq (B : Basics d r p) (q : Probe d ι) (i : ι) (n : ℕ) :
    loss r p q n i = mass p (full r q i \ removed r q i n) / q.denom i := by
  rw [← B.move (q.origin i) (full r q i \ removed r q i n)
    ((B.meas _ (hit_witness _ _)).diff (removed_meas B q i n))]
  unfold loss
  apply congrArg (fun T => mass p T / q.denom i)
  ext ω
  simp only [Set.mem_preimage, Set.mem_sdiff, removed, Set.mem_ofPred, far_move, move_delete]


-- Use a single finer ultrafilter. The compact bound for a coordinate
-- only needs to hold eventually for that coordinate.
private def digit (r : ℝ) (p : UnitInterval) (q : Probe d ι) (n : ℕ)
    (c : Port d r n) (i : ι) :=
  mass p (view r c (dest q i) ∩ removed r q i n) / q.denom i

private theorem digit_bound (B : Basics d r p) {F : Filter ι} {q : Probe d ι}
    (hq : Regular r p F q) (n : ℕ) (c : Port d r n) :
    ∃ M, ∀ᶠ i in F, digit r p q n c i ∈ Set.Icc (0 : ℝ) M := by
  obtain ⟨M,hM⟩ := hq.bound
  obtain ⟨x,hx⟩ := (actual c).2.2
  refine ⟨M,?_⟩
  filter_upwards [hq.pos,hM x] with i hi h
  refine ⟨div_nonneg ENNReal.toReal_nonneg hi.le,le_trans ?_ h⟩
  rw [score_eq B]
  apply div_le_div_of_nonneg_right _ hi.le
  apply mass_le
  intro ω hω
  have he : readCut r n (dest q i,ω) = c.val := hω.1
  rw [← he] at hx
  exact ⟨⟨x,Finset.mem_singleton_self _,enlarge Set.sdiff_subset hx.2⟩,
    removed_full r q i n hω.2⟩

private theorem digit_test (B : Basics d r p) (q : Probe d ι) {m : ℕ}
    {O : Lattice d → Event d} (ho : observable r m O) {i : ι}
    (hi : dest q i ∉ box d m) :
    mass p (O (dest q i) ∩ removed r q i m) / q.denom i =
      ∑' a : Port d r m, digit r p q m a i * mass p {ω | refill a ω ∈ O (realize a).1} := by
  have hr : readsOnly (inner 0 m)ᶜ (removed r q i m) := by
    intro ω ω' h
    change ω \ inner 0 m ∈ full r q i ↔ ω' \ inner 0 m ∈ full r q i
    rw [Set.sdiff_eq,Set.sdiff_eq,h]
  have he : ∀ ω : Configuration d, patch ∅ Set.univ ω = ω := by
    intro ω
    simp [patch]
  have h := factor B ho (dest q i) hi ∅ Set.univ (by intro ω; rw [he])
    (removed r q i m) (removed_meas B q i m) hr
  simp only [he, Set.ofPred_mem_eq] at h
  rw [h, tsum_fintype, tsum_fintype, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  unfold digit
  ring

private theorem test_limit (B : Basics d r p) {F : Filter ι} {q : Probe d ι}
    (hq : Regular r p F q) {G : Filter ι} (hg : G ≤ F)
    {m : ℕ} {O : Lattice d → Event d} (ho : observable r m O)
    {u : Port d r m → ℝ} (hu : ∀ a, Tendsto (digit r p q m a) G (𝓝 (u a)))
    (H : ι → Event d) (hH : ∀ i, removed r q i m ⊆ H i)
    (hH' : ∀ i, H i ⊆ full r q i) :
    Tendsto (fun i => mass p (O (dest q i) ∩ H i) / q.denom i) G
      (𝓝 (∑' a : Port d r m, u a * mass p {ω | refill a ω ∈ O (realize a).1})) := by
  let f := fun i => mass p (O (dest q i) ∩ removed r q i m) / q.denom i
  have h : Tendsto f G (𝓝 (∑' a : Port d r m, u a *
      mass p {ω | refill a ω ∈ O (realize a).1})) := by
    rw [tsum_fintype]
    apply (tendsto_finsetSum _ fun a _ =>
      (hu a).mul (tendsto_const_nhds (x := mass p {ω | refill a ω ∈ O (realize a).1}))).congr'
    filter_upwards [(hq.far m).filter_mono hg] with i hi
    simpa only [tsum_fintype] using (digit_test B q ho (i := i) hi).symm
  have h' := h.add ((hq.del m).mono_left hg)
  rw [add_zero] at h'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h h'
  · filter_upwards [hq.pos.filter_mono hg] with i hi
    apply div_le_div_of_nonneg_right _ hi.le
    exact mass_le (fun _ hw => ⟨hw.1,hH i hw.2⟩)
  · filter_upwards [hq.pos.filter_mono hg] with i hi
    change _ ≤ f i + loss r p q m i
    unfold f
    rw [loss_eq B, ← add_div]
    apply div_le_div_of_nonneg_right _ hi.le
    apply mass_sum_le
    rintro ω ⟨hw,hω⟩
    by_cases hmem : ω ∈ removed r q i m
    · exact Or.inl ⟨hw,hmem⟩
    · exact Or.inr ⟨hH' i hω,hmem⟩

private theorem ext_extract (B : Basics d r p) : Extracts d r p := by
  intro ι F hF q hq
  let U := Ultrafilter.of F
  let G := (U : Filter ι)
  have hg : G ≤ F := Ultrafilter.of_le F
  have : G.NeBot := inferInstanceAs (U : Filter ι).NeBot
  have coord : ∀ n (c : Port d r n), ∃ x : ℝ, Tendsto (digit r p q n c) G (𝓝 x) := by
    intro n c
    obtain ⟨M,hM⟩ := digit_bound B hq n c
    have hh : Set.Icc (0 : ℝ) M ∈ U.map (digit r p q n c) := hg hM
    obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hh
    exact ⟨x,hx⟩
  choose wt hwt using coord
  have scores : ∀ A : Sites d, ∀ n, (↑A : Set (Lattice d)) ⊆ box d n →
      Tendsto (score r p q A) G (𝓝 (∑' a, wt n a * testHit p a A)) := by
    intro A n hn
    have h := test_limit B hq hg (hit_obs B A hn) (hwt n) (full r q)
      (fun i => removed_full r q i n) (fun _ _ hx => hx)
    exact h.congr' (Eventually.of_forall fun i => (score_eq B q i A).symm)
  have prof : ∀ A : Sites d, ∃ x : ℝ, Tendsto (score r p q A) G (𝓝 x) := by
    intro A
    obtain ⟨n,hn⟩ := covers A
    exact ⟨_,scores A n hn⟩
  choose h hh using prof
  refine ⟨G,hg,inferInstance,⟨wt,h⟩,⟨?_,?_,?_,?_⟩,hh⟩
  · intro n c
    apply ge_of_tendsto (hwt n c)
    filter_upwards [hq.pos.filter_mono hg] with i hi
    exact div_nonneg ENNReal.toReal_nonneg hi.le
  · intro n m hnm c
    exact tendsto_nhds_unique (hwt n c)
      (test_limit B hq hg (view_obs B c hnm) (hwt m) (fun i => removed r q i n)
        (fun i => removed_mono r q i hnm) (fun i => removed_full r q i n))
  · intro n A hn
    exact tendsto_nhds_unique (hh A) (scores A n hn)
  · obtain ⟨M,hM⟩ := hq.bound
    exact ⟨M,fun x => le_of_tendsto (hh {x}) ((hM x).filter_mono hg)⟩


-- Finite weighted sums and projections between levels.
private def mix {α : Type} (w f : α → ℝ) : ℝ := ∑' a, w a * f a

private theorem mix_mono {α : Type} [Fintype α] {u v f : α → ℝ}
    (huv : ∀ a, u a ≤ v a) (hf : ∀ a, 0 ≤ f a) : mix u f ≤ mix v f := by
  simp only [mix,tsum_fintype]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (huv a) (hf a)

private theorem mix_nonneg {α : Type} [Fintype α] {u f : α → ℝ}
    (hu : ∀ a, 0 ≤ u a) (hf : ∀ a, 0 ≤ f a) : 0 ≤ mix u f := by
  rw [mix,tsum_fintype]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hu a) (hf a)

private theorem mix_mul {α : Type} [Fintype α] (u f : α → ℝ) (c : ℝ) :
    mix (fun a => c * u a) f = c * mix u f := by
  simp only [mix,tsum_fintype,Finset.mul_sum,mul_assoc]

private theorem mix_add {α : Type} [Fintype α] (u v f : α → ℝ) :
    mix (fun a => u a + v a) f = mix u f + mix v f := by
  simp only [mix,tsum_fintype,add_mul,Finset.sum_add_distrib]

private theorem mix_sub {α : Type} [Fintype α] (u v f : α → ℝ) :
    mix (fun a => u a - v a) f = mix u f - mix v f := by
  simp only [mix,tsum_fintype,sub_mul,Finset.sum_sub_distrib]

private theorem mix_lim {α : Type} [Fintype α] {w : ℕ → α → ℝ} {u : α → ℝ}
    (h : ∀ a, Tendsto (fun m => w m a) atTop (𝓝 (u a))) (f : α → ℝ) :
    Tendsto (fun m => mix (w m) f) atTop (𝓝 (mix u f)) := by
  simp only [mix,tsum_fintype]
  exact tendsto_finsetSum _ fun a _ => (h a).mul tendsto_const_nhds

private theorem mix_bind {α β : Type} [Fintype α] [Fintype β]
    (u : β → ℝ) (K : β → α → ℝ) (f : α → ℝ) :
    mix u (fun b => mix (K b) f) = mix (fun a => mix u (fun b => K b a)) f := by
  simp only [mix,tsum_fintype,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

private abbrev Weights (d : ℕ) (r : ℝ) := (n : ℕ) → Port d r n → ℝ

private def pushWt (p : UnitInterval) (w : Weights d r) (n m : ℕ) (a : Port d r n) :=
  mix (w m) (fun b => kernel p b a)

private def valueAt (p : UnitInterval) (w : Weights d r) (A : Sites d) (m : ℕ) :=
  mix (w m) (fun b => testHit p b A)

private theorem push_push (B : Basics d r p) (w : Weights d r)
    {n l m : ℕ} (h : n ≤ l) (h' : l ≤ m) (a : Port d r n) :
    pushWt p w n m a = mix (pushWt p w l m) (fun b => kernel p b a) := by
  have he : (fun b : Port d r m => kernel p b a) =
      (fun b => mix (fun c : Port d r l => kernel p b c) (fun c => kernel p c a)) :=
    funext fun b => ext_compose B n l m h h' b a
  unfold pushWt
  rw [he]
  exact mix_bind (w m) (fun b c => kernel p b c) (fun c => kernel p c a)

private theorem push_val (B : Basics d r p) (w : Weights d r) {n m : ℕ} (h : n ≤ m)
    (A : Sites d) (hA : (↑A : Set (Lattice d)) ⊆ box d n) :
    valueAt p w A m = mix (pushWt p w n m) (fun b => testHit p b A) := by
  have he : (fun b : Port d r m => testHit p b A) =
      (fun b => mix (fun c : Port d r n => kernel p b c) (fun c => testHit p c A)) :=
    funext fun b => ext_project B n m h b A hA
  unfold valueAt pushWt
  rw [he]
  exact mix_bind (w m) (fun b c => kernel p b c) (fun c => testHit p c A)

private theorem consistent_mix {u : Flow d r} (hu : Valid p u) {n m : ℕ} (h : n ≤ m)
    (a : Port d r n) : mix (u.wt m) (fun b => kernel p b a) = u.wt n a :=
  (hu.consistent n m h a).symm

private theorem eval_mix {u : Flow d r} (hu : Valid p u) {n : ℕ} {A : Sites d}
    (hA : (↑A : Set (Lattice d)) ⊆ box d n) :
    mix (u.wt n) (fun b => testHit p b A) = u.h A :=
  (hu.eval n A hA).symm

private theorem one_in {x : Lattice d} {n : ℕ} (hx : x ∈ box d n) :
    (↑({x} : Sites d) : Set (Lattice d)) ⊆ box d n := by
  simpa using hx

private theorem site_mix {u : Flow d r} (hu : Valid p u) {n : ℕ} {x : Lattice d}
    (hx : x ∈ box d n) :
    mix (u.wt n) (fun b => testHit p b {x}) = site u x :=
  eval_mix hu (one_in hx)

private theorem site_nonneg {u : Flow d r} (hu : Valid p u) (x : Lattice d) :
    0 ≤ site u x := by
  obtain ⟨n,hn⟩ := (in_box_eventually x).exists
  rw [← site_mix hu hn]
  exact mix_nonneg (hu.nonneg n) (fun _ => ENNReal.toReal_nonneg)

private theorem h_mono {u v : Flow d r} (hu : Valid p u) (hv : Valid p v) (h : u.wt ≤ v.wt)
    (A : Sites d) : u.h A ≤ v.h A := by
  obtain ⟨n,hn⟩ := covers A
  rw [← eval_mix hu hn, ← eval_mix hv hn]
  exact mix_mono (h n) (fun _ => ENNReal.toReal_nonneg)


-- Project coordinate minima down from finer levels. The projections
-- decrease at every fixed earlier coordinate.
private theorem make_flow (B : Basics d r p) {k : Flow d r} (hk : Valid p k)
    (w : Weights d r) (hw : ∀ n a, 0 ≤ w n a) (hle : w ≤ k.wt)
    (hc : ∀ n m, n ≤ m → ∀ a, pushWt p w n m a = w n a) :
    ∃ u : Flow d r, Valid p u ∧ u.wt = w := by
  have he : ∀ A : Sites d, ∀ n, (↑A : Set (Lattice d)) ⊆ box d n →
      Tendsto (valueAt p w A) atTop (𝓝 (valueAt p w A n)) := by
    intro A n hn
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [push_val B w hm A hn, show pushWt p w n m = w n from funext (hc n m hm)]
    rfl
  have all : ∀ A, ∃ t : ℝ, Tendsto (valueAt p w A) atTop (𝓝 t) := by
    intro A
    obtain ⟨n,hn⟩ := covers A
    exact ⟨_,he A n hn⟩
  choose f hf using all
  have ev : ∀ n (A : Sites d), (↑A : Set (Lattice d)) ⊆ box d n → f A = valueAt p w A n :=
    fun n A hn => tendsto_nhds_unique (hf A) (he A n hn)
  refine ⟨⟨w,f⟩,⟨hw,fun n m h a => (hc n m h a).symm,ev,?_⟩,rfl⟩
  obtain ⟨M,hM⟩ := hk.bounded
  refine ⟨M,fun x => le_trans ?_ (hM x)⟩
  obtain ⟨n,hn⟩ := (in_box_eventually x).exists
  change f {x} ≤ _
  rw [ev n _ (one_in hn),← site_mix hk hn]
  exact mix_mono (hle n) (fun _ => ENNReal.toReal_nonneg)

private def cutWt (u v : Flow d r) (t : ℝ) : Weights d r :=
  fun n a => min (u.wt n a) (t * v.wt n a)

private def fromCut (p : UnitInterval) (u v : Flow d r) (t : ℝ) (w : Flow d r) : Prop :=
  Valid p w ∧ w.wt ≤ cutWt u v t ∧
  ∀ n a, Tendsto (fun m => pushWt p (cutWt u v t) n m a) atTop (𝓝 (w.wt n a))

private theorem push_cut {u v : Flow d r} (hu : Valid p u) (hv : Valid p v)
    {t : ℝ} {n m : ℕ} (h : n ≤ m) (a : Port d r n) :
    pushWt p (cutWt u v t) n m a ≤ cutWt u v t n a := by
  apply le_min
  · rw [← consistent_mix hu h a]
    exact mix_mono (fun b => min_le_left _ _) (fun _ => ENNReal.toReal_nonneg)
  · rw [← consistent_mix hv h a,← mix_mul]
    exact mix_mono (fun b => min_le_right _ _) (fun _ => ENNReal.toReal_nonneg)

private theorem form_cut (B : Basics d r p) {u v : Flow d r}
    (hu : Valid p u) (hv : Valid p v) (t : ℝ) (ht : 0 ≤ t) :
    ∃ w : Flow d r, fromCut p u v t w := by
  let C := cutWt u v t
  have pos : ∀ n m a, 0 ≤ pushWt p C n m a := by
    intro n m a
    exact mix_nonneg (fun b => le_min (hu.nonneg m b) (mul_nonneg ht (hv.nonneg m b)))
      (fun _ => ENNReal.toReal_nonneg)
  have ex : ∀ n a, ∃ z, Tendsto (fun m => pushWt p C n m a) atTop (𝓝 z) := by
    intro n a
    let f := fun m => pushWt p C n (m+n) a
    have ha : Antitone f := by
      intro i j h
      unfold f
      rw [push_push B C (show n ≤ i+n by omega) (show i+n ≤ j+n by omega)]
      exact mix_mono (push_cut hu hv (by omega)) (fun _ => ENNReal.toReal_nonneg)
    have hb : BddBelow (Set.range f) := by
      refine ⟨0,?_⟩
      rintro _ ⟨m,rfl⟩
      exact pos n _ a
    exact ⟨_,(tendsto_add_atTop_iff_nat n).mp (tendsto_atTop_ciInf ha hb)⟩
  choose w hw using ex
  have hn : ∀ n a, 0 ≤ w n a :=
    fun n a => ge_of_tendsto (hw n a) (Eventually.of_forall (fun m => pos n m a))
  have hle : w ≤ C := by
    intro n a
    apply le_of_tendsto (hw n a)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact push_cut hu hv hm a
  have hc : ∀ n m, n ≤ m → ∀ a, pushWt p w n m a = w n a := by
    intro n m h a
    apply tendsto_nhds_unique _ (hw n a)
    apply (mix_lim (w := pushWt p C m) (hw m) (fun b => kernel p b a)).congr'
    filter_upwards [eventually_ge_atTop m] with k hk
    exact (push_push B C h hk a).symm
  obtain ⟨z,hz,he⟩ := make_flow B hu w hn
    (fun n a => (hle n a).trans (min_le_left _ _)) hc
  refine ⟨z,hz,?_,?_⟩
  · rw [he]
    exact hle
  · rw [he]
    exact hw

private theorem cut_lim (B : Basics d r p) {u v w : Flow d r} {t : ℝ}
    (h : fromCut p u v t w) (x : Lattice d) :
    Tendsto (valueAt p (cutWt u v t) {x}) atTop (𝓝 (site w x)) := by
  obtain ⟨n,hn⟩ := (in_box_eventually x).exists
  rw [← site_mix h.1 hn]
  apply (mix_lim (w := pushWt p (cutWt u v t) n) (h.2.2 n) (fun b => testHit p b {x})).congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (push_val B _ hm {x} (one_in hn)).symm

private theorem cut_mono {u v w z : Flow d r} {t s : ℝ}
    (hv : Valid p v) (h : fromCut p u v t w) (g : fromCut p u v s z) (ht : t ≤ s) :
    w.wt ≤ z.wt := by
  intro n a
  apply le_of_tendsto_of_tendsto (h.2.2 n a) (g.2.2 n a)
  apply Eventually.of_forall
  intro m
  exact mix_mono (fun b => min_le_min le_rfl
    (mul_le_mul_of_nonneg_right ht (hv.nonneg m b))) (fun _ => ENNReal.toReal_nonneg)


-- A finite witness supplied by tau gives a uniform comparison for each
-- displacement. It need only fit inside some sufficiently large refill.
private theorem finite_bridge (B : Basics d r p) (z : Lattice d) :
    ∃ s : Finset (Bond d), connected r (↑s : Configuration d) 0 z := by
  have ex : ∃ ω : Configuration d, connected r ω 0 z := by
    by_contra bad
    have he : {ω : Configuration d | connected r ω 0 z} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred, Set.notMem_empty, iff_false]
      exact fun h => bad ⟨ω,h⟩
    have h := B.tau z
    simp [twoPoint,he] at h
  obtain ⟨ω,hω⟩ := ex
  obtain ⟨s,_,hs⟩ := finite_path hω
  exact ⟨s,hs⟩

private theorem force_wit (s : Finset (Bond d)) :
    witnessed {ω : Configuration d | (↑s : Configuration d) ⊆ ω} := by
  intro ω
  exact ⟨fun h => ⟨s,h,fun _ a => a⟩,fun ⟨_,h,g⟩ => Set.Subset.trans g h⟩

private theorem force_mass (B : Basics d r p) (s : Finset (Bond d)) :
    mass p {ω : Configuration d | (↑s : Configuration d) ⊆ ω} = (p : ℝ) ^ s.card := by
  simpa using B.bits s ∅ (by simp)

private theorem force_large (t : Finset (Bond d)) :
    ∀ᶠ n : ℕ in atTop, (↑t : Configuration d) ⊆ inner 0 n := by
  change ∀ᶠ n : ℕ in atTop, ∀ e ∈ t, e ∈ inner (0 : Lattice d) n
  apply (eventually_all_finset t).mpr
  intro e _
  induction e using Sym2.inductionOn with
  | _ x y =>
    filter_upwards [in_box_eventually x,in_box_eventually y] with n hx hy
    exact ⟨x,hx,y,hy,by simp⟩

private theorem bridge_test (B : Basics d r p) {z : Lattice d} {s : Finset (Bond d)}
    (hs : connected r (↑s : Configuration d) 0 z) (y : Lattice d) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Port d r n,
      (p : ℝ) ^ s.card * testHit p a {y} ≤ testHit p a {y+z} := by
  classical
  let t := s.image (Sym2.map (fun x => y+x))
  let E := {ω : Configuration d | (↑s : Configuration d) ⊆ ω}
  have he : moveConfig y ⁻¹' E = {ω : Configuration d | (↑t : Configuration d) ⊆ ω} := by
    ext ω
    constructor
    · intro h e he
      obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp he
      exact h he'
    · intro h e he
      exact h (Finset.mem_image.mpr ⟨e,he,rfl⟩)
  have mass_t := B.move y E (B.meas _ (force_wit s))
  rw [he,show mass p E = _ from force_mass B s] at mass_t
  filter_upwards [force_large t] with n hn
  intro a
  rw [← mass_t]
  refine (B.fkg _ _ (force_wit t)
    (patch_hit ((realize a).2 \ inner 0 n) (inner 0 n) (realize a).1 {y})).trans ?_
  apply mass_le
  rintro ω ⟨hw,b,hb,hc⟩
  have eb : b = y := Finset.mem_singleton.mp hb
  subst b
  have sub : (↑s : Configuration d) ⊆ moveConfig y (refill a ω) := by
    change refill a ω ∈ moveConfig y ⁻¹' E
    rw [he]
    exact fun _ h => Or.inr ⟨hw h,hn h⟩
  have cy := conn_move (enlarge sub hs)
  rw [add_zero] at cy
  exact ⟨y+z,Finset.mem_singleton_self _,Relation.ReflTransGen.trans hc cy⟩

private theorem bridge (B : Basics d r p) (z : Lattice d) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Flow d r, Valid p u → ∀ y, c * site u y ≤ site u (y+z) := by
  obtain ⟨s,hs⟩ := finite_bridge B z
  refine ⟨(p : ℝ)^s.card,pow_pos B.param.1 _,?_⟩
  intro u hu y
  obtain ⟨n,hy,hz,ht⟩ := ((in_box_eventually y).and
    ((in_box_eventually (y+z)).and (bridge_test B hs y))).exists
  rw [← site_mix hu hy,← site_mix hu hz]
  simp only [mix,tsum_fintype,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ht a) (hu.nonneg n a)

private theorem marked_hit (p : UnitInterval) {n : ℕ} (a : Port d r n) :
    ∃ x ∈ box d n, testHit p a {x} = 1 := by
  have : IsProbabilityMeasure (bondLaw d p) := by unfold bondLaw; infer_instance
  have h := (actual a).2.2
  rw [← (actual a).2.1] at h
  obtain ⟨x,hx,hc⟩ := h
  refine ⟨x,hx,?_⟩
  have he : {ω | refill a ω ∈ hitEvent r (realize a).1 {x}} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    exact ⟨x,Finset.mem_singleton_self _,enlarge Set.subset_union_left hc⟩
  simp [testHit,he,mass]

private theorem zero_weights (B : Basics d r p) {u : Flow d r} (hu : Valid p u)
    (hz : site u 0 ≤ 0) (n : ℕ) (a : Port d r n) : u.wt n a = 0 := by
  obtain ⟨x,hx,ht⟩ := marked_hit p a
  obtain ⟨c,hc,hm⟩ := bridge B (-x)
  have h := hm u hu x
  rw [add_neg_cancel] at h
  have hle : site u x ≤ 0 := le_of_mul_le_mul_left (by rw [mul_zero]; exact h.trans hz) hc
  rw [← site_mix hu hx,mix,tsum_fintype] at hle
  have h' : u.wt n a * testHit p a {x} ≤ 0 :=
    (Finset.single_le_sum (f := fun b => u.wt n b * testHit p b {x})
      (fun b _ => mul_nonneg (hu.nonneg n b) ENNReal.toReal_nonneg)
        (Finset.mem_univ a)).trans hle
  rw [ht,mul_one] at h'
  exact le_antisymm h' (hu.nonneg n a)

private theorem zero_profile (B : Basics d r p) {u : Flow d r} (hu : Valid p u)
    (hz : site u 0 ≤ 0) (A : Sites d) : u.h A = 0 := by
  obtain ⟨n,hn⟩ := covers A
  rw [hu.eval n A hn]
  simp [zero_weights B hu hz]


-- Subtract the same projected minimum from two flows with equal value
-- at zero. The resulting level overlaps tend to zero.
private def times (t : ℝ) (u : Flow d r) : Flow d r :=
  ⟨fun n a => t * u.wt n a, fun A => t * u.h A⟩

private def minus (u v : Flow d r) : Flow d r :=
  ⟨fun n a => u.wt n a - v.wt n a, fun A => u.h A - v.h A⟩

private theorem times_valid {t : ℝ} (ht : 0 ≤ t) {u : Flow d r} (hu : Valid p u) :
    Valid p (times t u) := by
  refine ⟨fun n a => mul_nonneg ht (hu.nonneg n a),?_,?_,?_⟩
  · intro n m hn a
    change t * u.wt n a = mix (fun b => t * u.wt m b) (fun b => kernel p b a)
    rw [mix_mul,consistent_mix hu hn]
  · intro n A hA
    change t * u.h A = mix (fun b => t * u.wt n b) (fun b => testHit p b A)
    rw [mix_mul,eval_mix hu hA]
  · obtain ⟨M,hM⟩ := hu.bounded
    exact ⟨t*M,fun x => mul_le_mul_of_nonneg_left (hM x) ht⟩

private theorem minus_valid {u v : Flow d r} (hu : Valid p u) (hv : Valid p v)
    (hle : v.wt ≤ u.wt) : Valid p (minus u v) := by
  refine ⟨fun n a => sub_nonneg.mpr (hle n a),?_,?_,?_⟩
  · intro n m hn a
    change u.wt n a - v.wt n a = mix (fun b => u.wt m b - v.wt m b) (fun b => kernel p b a)
    rw [mix_sub,consistent_mix hu hn,consistent_mix hv hn]
  · intro n A hA
    change u.h A - v.h A = mix (fun b => u.wt n b - v.wt n b) (fun b => testHit p b A)
    rw [mix_sub,eval_mix hu hA,eval_mix hv hA]
  · obtain ⟨M,hM⟩ := hu.bounded
    exact ⟨M,fun x => (sub_le_self _ (site_nonneg hv x)).trans (hM x)⟩

private theorem base_limited {k : Flow d r} (hk : Base p k) : Limited p k :=
  ⟨hk.1,fun x => by rw [hk.2]; exact ⟨zero_le_one,le_rfl⟩⟩

private theorem minus_limited {u v : Flow d r} (hu : Limited p u) (hv : Valid p v)
    (hle : v.wt ≤ u.wt) : Limited p (minus u v) := by
  have h := minus_valid hu.1 hv hle
  exact ⟨h,fun x => ⟨site_nonneg h x,
    (sub_le_self _ (site_nonneg hv x)).trans (hu.2 x).2⟩⟩

private theorem normalize_flow {u : Flow d r} (hu : Valid p u) :
    ∃ c : ℝ, 0 < c ∧ Limited p (times c u) := by
  obtain ⟨M,hM⟩ := hu.bounded
  let L := max 1 M
  have hp : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hc := inv_pos.mpr hp
  refine ⟨L⁻¹,hc,times_valid hc.le hu,fun x => ⟨mul_nonneg hc.le (site_nonneg hu x),?_⟩⟩
  change L⁻¹ * site u x ≤ 1
  exact (mul_le_mul_of_nonneg_left ((hM x).trans (le_max_right 1 M)) hc.le).trans
    (inv_mul_cancel₀ hp.ne').le

private def vanishes (p : UnitInterval) (u v : Flow d r) :=
  ∀ x, Tendsto (fun n => overlap p u v n x) atTop (𝓝 0)

private theorem vanishes_sep {u v : Flow d r} (h : vanishes p u v) : Separate p u v := by
  intro x ε he
  obtain ⟨n,hn,h'⟩ := ((in_box_eventually x).and ((h x).eventually (gt_mem_nhds he))).exists
  exact ⟨n,hn,le_of_lt h'⟩

private theorem vanish_cut (B : Basics d r p) {u k w : Flow d r} {t : ℝ}
    (hw : fromCut p u k t w) : vanishes p (minus u w) (minus (times t k) w) := by
  intro x
  have h := (cut_lim B hw x).sub (tendsto_const_nhds (x := site w x))
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [in_box_eventually x] with n hn
  change valueAt p (cutWt u k t) {x} n - site w x =
    mix (fun a => min (u.wt n a - w.wt n a) (t * k.wt n a - w.wt n a))
      (fun a => testHit p a {x})
  rw [← site_mix hw.1 hn]
  unfold valueAt
  rw [← mix_sub]
  congr 1
  funext a
  simp only [cutWt]
  rcases le_total (u.wt n a) (t*k.wt n a) with h' | h'
  · rw [min_eq_left h',min_eq_left (sub_le_sub h' le_rfl)]
  · rw [min_eq_right h',min_eq_right (sub_le_sub h' le_rfl)]

private theorem two_flows (B : Basics d r p) (bad : ¬ UniqueFlow d r p) :
    ∃ k u v : Flow d r, Base p k ∧ Limited p u ∧ Limited p v ∧ 0 < site u 0 ∧ 0 < site v 0 ∧
      v.wt ≤ k.wt ∧ vanishes p u v := by
  unfold UniqueFlow at bad
  push Not at bad
  obtain ⟨k,hk,z,hz,A,hA⟩ := bad
  obtain ⟨c,hc,hu⟩ := normalize_flow hz
  let u := times c z
  let t := site u 0
  have ht : 0 ≤ t := (hu.2 0).1
  have htk : Limited p (times t k) := by
    refine ⟨times_valid ht hk.1,fun x => ?_⟩
    change 0 ≤ t * site k x ∧ t * site k x ≤ 1
    rw [hk.2,mul_one]
    exact hu.2 0
  obtain ⟨w,hw⟩ := form_cut B hu.1 hk.1 t ht
  have hu' : Limited p (minus u w) := minus_limited hu hw.1
    (fun n a => (hw.2.1 n a).trans (min_le_left _ _))
  have hv' : Limited p (minus (times t k) w) := minus_limited htk hw.1
    (fun n a => (hw.2.1 n a).trans (min_le_right _ _))
  have he : site (minus (times t k) w) 0 = site (minus u w) 0 := by
    change t * site k 0 - site w 0 = t - site w 0
    rw [hk.2,mul_one]
  have hp : 0 < site (minus u w) 0 := by
    by_contra! h
    have hx := zero_profile B hu'.1 h A
    have hy := zero_profile B hv'.1 (he.le.trans h) A
    change c * z.h A - w.h A = 0 at hx
    change c * site z 0 * k.h A - w.h A = 0 at hy
    apply hA
    apply mul_left_cancel₀ hc.ne'
    rw [mul_comm (k.h A),← mul_assoc]
    exact (sub_eq_zero.mp hx).trans (sub_eq_zero.mp hy).symm
  refine ⟨k,minus u w,_,hk,hu',hv',hp,hp.trans_eq he.symm,?_,vanish_cut B hw⟩
  intro n a
  exact (sub_le_self (t * k.wt n a) (hw.1.nonneg n a)).trans
    (mul_le_of_le_one_left (hk.1.nonneg n a) (hu.2 0).2)


-- Grow the part of the base supported by one of the two remainders.
-- The estimate with j and 2j yields separation from the complement.
private theorem grow_limit (B : Basics d r p) {k u : Flow d r} (hk : Base p k)
    (hu : Valid p u) {w : ℕ → Flow d r} (hw : ∀ j : ℕ, fromCut p k u j (w j)) :
    ∃ a : Flow d r, Limited p a ∧ a.wt ≤ k.wt ∧ (∀ j, (w j).wt ≤ a.wt) ∧
      ∀ x, Tendsto (fun j => site (w j) x) atTop (𝓝 (site a x)) := by
  have hm : Monotone (fun j => (w j).wt) :=
    fun i j h => cut_mono hu (hw i) (hw j) (Nat.cast_le.mpr h)
  have hl : ∀ j, (w j).wt ≤ k.wt :=
    fun j n b => ((hw j).2.1 n b).trans (min_le_left _ _)
  have he : ∀ n b, ∃ y, Tendsto (fun j => (w j).wt n b) atTop (𝓝 y) := by
    intro n b
    have h : Monotone (fun j => (w j).wt n b) := fun _ _ hij => hm hij n b
    have hb : BddAbove (Set.range (fun j => (w j).wt n b)) := by
      refine ⟨k.wt n b,?_⟩
      rintro _ ⟨j,rfl⟩
      exact hl j n b
    exact ⟨_,tendsto_atTop_ciSup h hb⟩
  choose W hW using he
  have hl' : W ≤ k.wt :=
    fun n b => le_of_tendsto (hW n b) (Eventually.of_forall (fun j => hl j n b))
  have hw' : ∀ j, (w j).wt ≤ W := by
    intro j n b
    exact ge_of_tendsto (hW n b) ((eventually_ge_atTop j).mono fun _ h => hm h n b)
  have hc : ∀ n m, n ≤ m → ∀ b, pushWt p W n m b = W n b := by
    intro n m h b
    apply tendsto_nhds_unique _ (hW n b)
    apply (mix_lim (w := fun j => (w j).wt m) (hW m) (fun c => kernel p c b)).congr'
    exact Eventually.of_forall fun j => consistent_mix (hw j).1 h b
  obtain ⟨a,ha,ea⟩ := make_flow B hk.1 W
    (fun n b => ((hw 0).1.nonneg n b).trans (hw' 0 n b)) hl' hc
  have hle : a.wt ≤ k.wt := ea ▸ hl'
  refine ⟨a,⟨ha,fun x => ⟨site_nonneg ha x,(h_mono ha hk.1 hle {x}).trans (hk.2 x).le⟩⟩,
    hle,?_,?_⟩
  · rw [ea]
    exact hw'
  · intro x
    obtain ⟨n,hn⟩ := (in_box_eventually x).exists
    rw [← site_mix ha hn,ea]
    apply (mix_lim (w := fun j => (w j).wt n) (hW n) (fun c => testHit p c {x})).congr'
    exact Eventually.of_forall fun j => site_mix (hw j).1 hn

private theorem sum_bound {k u v w : Flow d r} (hk : Base p k)
    (hv : Valid p v) (hle : v.wt ≤ k.wt)
    (hz : vanishes p u v) {t : ℝ} (ht : 1 ≤ t) (hw : fromCut p k u t w) :
    site w 0 + site v 0 ≤ 1 := by
  have lim := (tendsto_const_nhds (x := site k 0)).add
    ((tendsto_const_nhds (x := t)).mul (hz 0))
  rw [mul_zero,add_zero,hk.2] at lim
  apply ge_of_tendsto lim
  filter_upwards [in_box_eventually (0 : Lattice d)] with n hn
  change _ ≤ 1 + t * mix (fun b => min (u.wt n b) (v.wt n b)) (fun b => testHit p b {0})
  rw [← hk.2 0, ← site_mix hk.1 hn, ← site_mix hw.1 hn, ← site_mix hv hn,
    ← mix_mul, ← mix_add, ← mix_add]
  apply mix_mono _ (fun _ => ENNReal.toReal_nonneg)
  intro b
  have hb := hw.2.1 n b
  unfold cutWt at hb
  rcases le_total (u.wt n b) (v.wt n b) with h | h
  · rw [min_eq_left h,add_comm (k.wt n b)]
    exact add_le_add (hb.trans (min_le_right _ _)) (hle n b)
  · rw [min_eq_right h]
    exact add_le_add (hb.trans (min_le_left _ _))
      (le_mul_of_one_le_left (hv.nonneg n b) ht)

private theorem split_ineq (k a w u t : ℝ)
    (hwa : w ≤ a) (hwu : w ≤ t*u) :
    min a (k-a) ≤ a - w + (min k ((t+t)*u) - w) := by
  rw [add_mul]
  rcases le_total k (t*u + t*u) with h | h
  · rw [min_eq_left h]
    linarith only [hwa,min_le_right a (k-a)]
  · rw [min_eq_right h]
    linarith only [hwu,min_le_left a (k-a)]

private theorem split_sep (B : Basics d r p) {k u a : Flow d r}
    {w : ℕ → Flow d r} (hw : ∀ j : ℕ, fromCut p k u j (w j))
    (ha : Valid p a) (hle : ∀ j, (w j).wt ≤ a.wt)
    (hlim : ∀ x, Tendsto (fun j => site (w j) x) atTop (𝓝 (site a x))) :
    Separate p a (minus k a) := by
  intro x ε he
  obtain ⟨j,hj⟩ := ((hlim x).eventually (lt_mem_nhds
    (show site a x - ε/2 < site a x by linarith))).exists
  have h₂ : site (w (j+j)) x ≤ site a x :=
    h_mono (hw (j+j)).1 ha (hle (j+j)) {x}
  have ht : site a x - site (w j) x + (site (w (j+j)) x - site (w j) x) < ε := by
    change site a x - ε/2 < site (w j) x at hj
    linarith
  have h := cut_lim B (hw (j+j)) x
  rw [Nat.cast_add] at h
  have hv := tendsto_const_nhds (x := site a x - site (w j) x) |>.add
    (h.sub (tendsto_const_nhds (x := site (w j) x)))
  obtain ⟨n,hn,h'⟩ := ((in_box_eventually x).and (hv.eventually (gt_mem_nhds ht))).exists
  refine ⟨n,hn,le_trans ?_ (le_of_lt h')⟩
  change mix (fun b => min (a.wt n b) (k.wt n b - a.wt n b)) (fun b => testHit p b {x}) ≤
    site a x - site (w j) x + (valueAt p (cutWt k u (↑j+↑j)) {x} n - site (w j) x)
  rw [← site_mix ha hn,← site_mix (hw j).1 hn]
  unfold valueAt
  rw [← mix_sub,← mix_sub,← mix_add]
  exact mix_mono (fun b => split_ineq _ _ _ _ _ (hle j n b)
    (((hw j).2.1 n b).trans (min_le_right _ _))) (fun _ => ENNReal.toReal_nonneg)


-- A nontrivial split has singleton profiles summing to one. If the
-- growing part vanished, the first remainder was separate from the base.
private theorem split_moves (B : Basics d r p) {k a : Flow d r}
    (hk : Base p k) (ha : Limited p a) (hb : Limited p (minus k a)) :
    Moves a (minus k a) := by
  intro z
  obtain ⟨c,hc,h⟩ := bridge B (-z)
  let D := max 1 c⁻¹
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D,zero_lt_one.trans_le hD,?_⟩
  intro y
  unfold common
  rcases le_total (site a y) (site (minus k a) y) with h' | h'
  · rw [min_eq_left h']
    exact (le_mul_of_one_le_left (ha.2 y).1 hD).trans (le_add_of_nonneg_left (ha.2 _).1)
  · rw [min_eq_right h']
    have h₁ := h _ hb.1 (y+z)
    rw [add_neg_cancel_right] at h₁
    have h₂ : site (minus k a) (y+z) ≤ D * site (minus k a) y := by
      calc
        _ = c⁻¹ * (c * site (minus k a) (y+z)) := (inv_mul_cancel_left₀ hc.ne' _).symm
        _ ≤ c⁻¹ * site (minus k a) y := mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hc).le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hb.2 _).1
    have e : site (minus k a) (y+z) = 1 - site a (y+z) := by
      change site k (y+z) - _ = _
      rw [hk.2]
      rfl
    rw [e] at h₂
    linarith only [(ha.2 y).2,h₂]

private theorem ext_alternative (B : Basics d r p) (bad : ¬ UniqueFlow d r p)
    (_base : ∃ k : Flow d r, Base p k) :
    ∃ u v : Flow d r, Limited p u ∧ Limited p v ∧ Separate p u v ∧
      0 < site u 0 ∧ 0 < site v 0 ∧ Moves u v := by
  obtain ⟨k,u,v,hk,hu,hv,hpu,hpv,hvk,hz⟩ := two_flows B bad
  have ex : ∀ j : ℕ, ∃ w, fromCut p k u (j : ℝ) w :=
    fun j => form_cut B hk.1 hu.1 _ (Nat.cast_nonneg j)
  choose w hw using ex
  obtain ⟨a,ha,hak,hle,hlim⟩ := grow_limit B hk hu.1 hw
  by_cases hpa : 0 < site a 0
  · have ht : site a 0 + site v 0 ≤ 1 := by
      apply le_of_tendsto ((hlim 0).add (tendsto_const_nhds (x := site v 0)))
      filter_upwards [eventually_ge_atTop 1] with j hj
      exact sum_bound hk hv.1 hvk hz (t := (j : ℝ)) (by exact_mod_cast hj) (hw j)
    have hb := minus_limited (base_limited hk) ha.1 hak
    refine ⟨a,minus k a,ha,hb,split_sep B hw ha.1 hle hlim,hpa,?_,split_moves B hk ha hb⟩
    change 0 < site k 0 - site a 0
    rw [hk.2]
    linarith
  · have hzero := (h_mono (hw 1).1 ha.1 (hle 1) {0}).trans (le_of_not_gt hpa)
    have hvan : vanishes p u k := by
      intro x
      have h := cut_lim B (hw 1) x
      have hx : site (w 1) x = 0 := zero_profile B (hw 1).1 hzero {x}
      rw [hx] at h
      apply h.congr'
      apply Eventually.of_forall
      intro n
      simp only [valueAt,cutWt,mix,overlap,Nat.cast_one,one_mul,min_comm]
    refine ⟨u,k,hu,base_limited hk,vanishes_sep hvan,hpu,by rw [hk.2]; exact zero_lt_one,?_⟩
    intro z
    refine ⟨1,zero_lt_one,fun y => ?_⟩
    rw [common,hk.2,min_eq_left (hu.2 y).2,one_mul]
    exact le_add_of_nonneg_left (hu.2 _).1

end

theorem exterior_system (hr : 1 ≤ r) (b : Basics d r p) : Exterior d r p := by
  clear hr
  exact ⟨port_finite d r, ext_compose b, ext_project b, ext_extract b, ext_alternative b⟩

/- Bounded walks allow a stationary step, so every shorter walk qualifies.
The average uses the ordinary probabilities from zero, supported in a finite box. -/

private def pwStep (r : ℝ) (ω : Configuration d) (x y : Lattice d) : Prop :=
  x ≠ y ∧ euclideanNorm (y - x) ≤ r ∧ s(x, y) ∈ ω

private def pwShort (r : ℝ) (ω : Configuration d) (x : Lattice d) :
    ℕ → Lattice d → Prop
  | 0, y => x = y
  | n + 1, y => ∃ z, pwShort r ω x n z ∧ (z = y ∨ pwStep r ω z y)

private theorem pwMono {ω ω' : Configuration d} (sub : ω ⊆ ω') {x y : Lattice d}
    {n : ℕ} (h : pwShort r ω x n y) : pwShort r ω' x n y := by
  induction n generalizing y with
  | zero => exact h
  | succ n ih =>
    obtain ⟨z, hz, he⟩ := h
    refine ⟨z, ih hz, he.imp_right ?_⟩
    exact fun a => ⟨a.1, a.2.1, sub a.2.2⟩

private theorem pwPad {ω : Configuration d} {x y : Lattice d}
    {n m : ℕ} (h : pwShort r ω x n y) (le : n ≤ m) : pwShort r ω x m y := by
  induction le with
  | refl => exact h
  | step _ ih => exact ⟨y, ih, Or.inl rfl⟩

private theorem pwConnect {ω : Configuration d} {x y : Lattice d}
    {n : ℕ} (h : pwShort r ω x n y) : connected r ω x y := by
  induction n generalizing y with
  | zero =>
    have : x = y := h
    subst y
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    obtain ⟨z, hz, rfl | hs⟩ := h
    · exact ih hz
    · exact Relation.ReflTransGen.tail (ih hz) hs

private theorem pwWitness (r : ℝ) (x y : Lattice d) (n : ℕ) :
    witnessed {ω | pwShort r ω x n y} := by
  classical
  intro ω
  constructor
  · change pwShort r ω x n y → _
    intro h
    induction n generalizing y with
    | zero => exact ⟨∅, by simp, show x = y from h⟩
    | succ n ih =>
      obtain ⟨z, hz, he⟩ := h
      obtain ⟨s, hsub, hp⟩ := ih z hz
      rcases he with rfl | hs
      · exact ⟨s, hsub, z, hp, Or.inl rfl⟩
      · refine ⟨insert s(z, y) s, ?_, z, pwMono ?_ (show pwShort r ↑s x n z from hp),
          Or.inr ⟨hs.1, hs.2.1, Finset.mem_insert_self _ _⟩⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hs.2.2
          · exact hsub ha
        · exact Finset.coe_subset.mpr (Finset.subset_insert _ _)
  · rintro ⟨s, hs, h⟩
    exact pwMono hs h

private theorem pwStepBox {k : ℕ} (hk : r ≤ (k : ℝ)) {x y : Lattice d}
    {n : ℕ} (hx : x ∈ box d n) (h : euclideanNorm (y - x) ≤ r) :
    y ∈ box d (n + k) := by
  intro i
  have sq : ((((y - x) i) : ℝ)) ^ 2 ≤ euclideanNorm (y - x) ^ 2 := by
    unfold euclideanNorm
    rw [Real.sq_sqrt (by positivity)]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (((y - x) j) : ℝ))
      (Finset.mem_univ i)
  have top := (h.trans hk)
  have pos : 0 ≤ euclideanNorm (y - x) := Real.sqrt_nonneg _
  have le : |(((y - x) i) : ℝ)| ≤ (k : ℝ) := by
    nlinarith [sq_abs (((y - x) i) : ℝ), abs_nonneg (((y - x) i) : ℝ)]
  have le' : |y i - x i| ≤ (k : ℤ) := by
    rw [Pi.sub_apply, Int.cast_sub] at le
    exact_mod_cast le
  have := abs_le.mp le'
  have := hx i
  omega

private theorem pwBoxMono {n m : ℕ} (h : n ≤ m) : box d n ⊆ box d m := by
  intro x hx i
  have := hx i
  omega

private theorem pwNear {k : ℕ} (hk : r ≤ (k : ℝ)) {ω : Configuration d}
    {x y : Lattice d} {n j : ℕ} (hx : x ∈ box d j) (h : pwShort r ω x n y) :
    y ∈ box d (j + n * k) := by
  induction n generalizing y with
  | zero =>
    have : x = y := h
    subst y
    simpa using hx
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    obtain ⟨z, hz, rfl | he⟩ := h
    · exact pwBoxMono (Nat.le_add_right _ _) (ih hz)
    · exact pwStepBox hk (ih hz) he.2.1

private theorem pwZero (n : ℕ) : (0 : Lattice d) ∈ box d n := by
  intro i
  simp

private theorem pwInBox (x : Lattice d) : ∃ n, x ∈ box d n := by
  refine ⟨∑ i, (x i).natAbs, fun i => ?_⟩
  have : (x i).natAbs ≤ ∑ j, (x j).natAbs :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (x j).natAbs) (Finset.mem_univ i)
  omega

private theorem pwBoxFin (d n : ℕ) : (box d n).Finite := by
  have h := Set.Finite.pi (ι := Fin d) (κ := fun _ => ℤ)
    (t := fun _ => Set.Icc (-(n : ℤ)) (n : ℤ)) (fun _ => Set.finite_Icc _ _)
  exact h.subset (fun _ hx i _ => hx i)

private def pwBall (d k N : ℕ) : Sites d := (pwBoxFin d (N * k)).toFinset

private theorem pwMem {k : ℕ} (hk : r ≤ (k : ℝ)) {ω : Configuration d}
    {y : Lattice d} {n N : ℕ} (h : pwShort r ω 0 n y) (hN : n ≤ N) :
    y ∈ pwBall d k N := by
  apply (Set.Finite.mem_toFinset _).mpr
  simpa using pwNear hk (pwZero 0) (pwPad h hN)

private def pwT (r : ℝ) (p : UnitInterval) (n : ℕ) (y : Lattice d) : ℝ :=
  mass p {ω | pwShort r ω 0 n y}

private def pwAvg (r : ℝ) (p : UnitInterval) (k N : ℕ) (f : Lattice d → ℝ) : ℝ :=
  (∑ y ∈ pwBall d k N, pwT r p N y * f y) / (N : ℝ)

private theorem pwPos (E : Event d) : 0 ≤ mass p E := ENNReal.toReal_nonneg

private theorem pwScale (k N : ℕ) (f g : Lattice d → ℝ) (a : ℝ)
    (h : ∀ y, a * f y ≤ g y) : a * pwAvg r p k N f ≤ pwAvg r p k N g := by
  unfold pwAvg
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun y _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h y) (pwPos _)

private theorem pwAdd (k N : ℕ) (f g h : Lattice d → ℝ) (a : ℝ)
    (he : ∀ y, f y ≤ g y + a * h y) :
    pwAvg r p k N f ≤ pwAvg r p k N g + a * pwAvg r p k N h := by
  unfold pwAvg
  rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun y _ => ?_
  rw [mul_left_comm a, ← mul_add]
  exact mul_le_mul_of_nonneg_left (he y) (pwPos _)

/- Remove the edges incident to each visited vertex. The first N vertices on
the remaining route give distinct disjoint occurrences in the refill experiment. -/

private def pwAway (ω : Configuration d) (x : Lattice d) : Configuration d :=
  {a | a ∈ ω ∧ x ∉ a}

private theorem pwFirst {ω : Configuration d} {x w : Lattice d}
    (h : connected r ω x w) (hne : x ≠ w) :
    ∃ y, pwStep r ω x y ∧ connected r (pwAway ω x) y w := by
  induction h with
  | refl => exact (hne rfl).elim
  | @tail a z _ hs ih =>
    by_cases ha : x = a
    · subst a
      exact ⟨z, hs, Relation.ReflTransGen.refl⟩
    obtain ⟨y, he, hy⟩ := ih ha
    exact ⟨y, he, Relation.ReflTransGen.tail hy ⟨hs.1, hs.2.1, hs.2.2,
      by simp [ha, hne]⟩⟩

private theorem pwInside {m : ℕ} {x y : Lattice d}
    (hx : x ∈ box d m) (hy : y ∈ box d m) : s(x, y) ∈ inner 0 m :=
  ⟨x, hx, y, hy, by simp⟩

private def pwTarget {m : ℕ} (b : Port d r m) (x : Lattice d) : Event d :=
  {ω | connected r (refill b ω) x (realize b).1}

private theorem pwTargetMass {m : ℕ} (b : Port d r m) (x : Lattice d) :
    mass p (pwTarget b x) = testHit p b {x} := by
  unfold testHit
  rw [singleton_event]
  apply congrArg (mass p)
  ext ω
  exact ⟨back, back⟩

private theorem pwRefillMono {m : ℕ} {b : Port d r m}
    {ω ω' : Configuration d} (sub : ω ⊆ ω') : refill b ω ⊆ refill b ω' := by
  rintro a (h | ⟨h, hm⟩)
  · exact Or.inl h
  · exact Or.inr ⟨sub h, hm⟩

private theorem pwTail {m : ℕ} {b : Port d r m} {x : Lattice d}
    {ω Ω : Configuration d} (sub : Ω ⊆ refill b ω)
    (h : connected r Ω x (realize b).1) :
    ∃ t : Finset (Bond d), (↑t : Configuration d) ⊆ ω ∧
      (↑t : Configuration d) ⊆ Ω ∧ (↑t : Configuration d) ∈ pwTarget b x := by
  classical
  obtain ⟨s, hs, hp⟩ := finite_path h
  let t := s.filter (fun a => a ∈ inner (0 : Lattice d) m)
  have mem : ∀ {a}, a ∈ t ↔ a ∈ s ∧ a ∈ inner (0 : Lattice d) m :=
    fun {_} => Finset.mem_filter
  refine ⟨t, ?_, fun a ha => hs (mem.mp ha).1, ?_⟩
  · intro a ha
    obtain ⟨ha, hi⟩ := mem.mp ha
    rcases sub (hs ha) with h | h
    · exact (h.2 hi).elim
    · exact h.1
  · refine enlarge ?_ hp
    intro a ha
    rcases sub (hs ha) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨mem.mpr ⟨ha, h.2⟩, h.2⟩

private theorem pwTargetW {m : ℕ} (b : Port d r m) (x : Lattice d) :
    witnessed (pwTarget b x) := by
  intro ω
  constructor
  · intro h
    obtain ⟨s, hs, _, ht⟩ := pwTail (b := b) (ω := ω) (Set.Subset.refl _) h
    exact ⟨s, hs, ht⟩
  · rintro ⟨s, hs, ht⟩
    exact enlarge (pwRefillMono hs) ht

private theorem pwApartW (E G : Event d) : witnessed (apartBits E G) := by
  classical
  intro ω
  constructor
  · rintro ⟨s, t, hs, ht, hd, he, hg⟩
    refine ⟨s ∪ t, ?_, s, t, ?_, ?_, hd, he, hg⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hs ht
    · exact Finset.coe_subset.mpr Finset.subset_union_left
    · exact Finset.coe_subset.mpr Finset.subset_union_right
  · rintro ⟨u, hu, s, t, hs, ht, hd, he, hg⟩
    exact ⟨s, t, hs.trans hu, ht.trans hu, hd, he, hg⟩

private def pwPair {m : ℕ} (b : Port d r m) (N : ℕ) (z : Lattice d) : Event d :=
  apartBits {ω | pwShort r ω 0 N z} (pwTarget b z)

private theorem pwMany {k N : ℕ} (hk : r ≤ (k : ℝ))
    (b : Port d r (N * k)) (ω : Configuration d)
    {l j : ℕ} (len : j + l ≤ N)
    {s : Finset (Bond d)} (hs : (↑s : Configuration d) ⊆ ω)
    {Ω : Configuration d} (sub : Ω ⊆ refill b ω)
    (unused : ∀ a ∈ s, a ∉ Ω)
    {x : Lattice d} (hpre : pwShort r ↑s 0 j x)
    (hpost : connected r Ω x (realize b).1) :
    ∃ A : Sites d, A.card = l ∧ ∀ z ∈ A, z ∈ pwBall d k N ∧
      ω ∈ pwPair b N z ∧ (z = x ∨ ∃ a ∈ Ω, z ∈ a) := by
  classical
  induction l generalizing j x s Ω with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ l ih =>
    have hx := pwMem hk hpre (show j ≤ N by omega)
    have hx' : x ∈ box d (N * k) := (Set.Finite.mem_toFinset _).mp hx
    have hne : x ≠ (realize b).1 := by
      intro eq
      exact (Classical.choose_spec b.property).1 (eq ▸ hx')
    obtain ⟨y, hy, htail⟩ := pwFirst hpost hne
    have hb : x ∈ box d (j * k) := (Set.Finite.mem_toFinset _).mp (pwMem hk hpre le_rfl)
    have hy' : y ∈ box d (N * k) := by
      apply pwBoxMono _ (pwStepBox hk hb hy.2.1)
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right k (by omega)
    have hopen : s(x,y) ∈ ω := by
      rcases sub hy.2.2 with h | h
      · exact (h.2 (pwInside hx' hy')).elim
      · exact h.1
    let t : Finset (Bond d) := insert s(x,y) s
    have ht : (↑t : Configuration d) ⊆ ω := by
      intro a ha
      rcases Finset.mem_insert.mp (show a ∈ t from ha) with rfl | hm
      · exact hopen
      · exact hs hm
    have step : pwShort r ↑t 0 (j+1) y :=
      ⟨x, pwMono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hpre,
        Or.inr ⟨hy.1, hy.2.1, Finset.mem_insert_self _ _⟩⟩
    have free : ∀ a ∈ t, a ∉ pwAway Ω x := by
      intro a ha h
      rcases Finset.mem_insert.mp ha with rfl | hm
      · exact h.2 (by simp)
      · exact unused a hm h.1
    obtain ⟨A, hcard, hall⟩ := ih (show j+1+l ≤ N by omega) ht
      (fun _ ha => sub ha.1) free step htail
    have notin : x ∉ A := by
      intro h
      rcases (hall x h).2.2 with heq | ⟨a, ha, hm⟩
      · exact hy.1 heq
      · exact ha.2 hm
    refine ⟨insert x A, by rw [Finset.card_insert_of_notMem notin, hcard], ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hm
    · obtain ⟨t', ht', hsub, hp⟩ := pwTail sub hpost
      exact ⟨hx, ⟨s, t', hs, ht', Finset.disjoint_left.mpr
        (fun {a} ha hh => unused a ha (hsub hh)), pwPad hpre (by omega), hp⟩, Or.inl rfl⟩
    · obtain ⟨hz, he, h⟩ := hall z hm
      refine ⟨hz, he, Or.inr ?_⟩
      rcases h with rfl | ⟨a, ha, hz⟩
      · exact ⟨s(x,z), hy.2.2, by simp⟩
      · exact ⟨a, ha.1, hz⟩

/- Integrate the multiplicity inequality by splitting on one event at a time.
The parameter a also allows the upper count, with a = -1. -/

private theorem pwSplit (p : UnitInterval) (E G : Event d) (hg : MeasurableSet G) :
    mass p (E ∩ G) + mass p (E \ G) = mass p E := by
  have : IsProbabilityMeasure (bondLaw d p) := by unfold bondLaw; infer_instance
  unfold mass
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    measure_inter_add_sdiff _ hg]

private theorem pwMassMono {E G : Event d} (sub : E ⊆ G) :
    mass p E ≤ mass p G := by
  have : IsProbabilityMeasure (bondLaw d p) := by unfold bondLaw; infer_instance
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono sub)

private theorem pwCount {α : Type} (A : α → Event d) (ha : ∀ i, MeasurableSet (A i))
    (s : Finset α) (E : Event d) (c a : ℝ)
    (h : ∀ ω ∈ E, c ≤ ∑ i ∈ s, (A i).indicator (fun _ => a) ω) :
    c * mass p E ≤ ∑ i ∈ s, a * mass p (E ∩ A i) := by
  classical
  induction s using Finset.induction_on generalizing E c with
  | empty =>
    rw [Finset.sum_empty]
    by_cases he : E.Nonempty
    · obtain ⟨ω, hω⟩ := he
      exact mul_nonpos_of_nonpos_of_nonneg (by simpa using h ω hω) (pwPos E)
    · rw [Set.not_nonempty_iff_eq_empty.mp he]
      simp [mass]
  | @insert i s hi ih =>
    have h₁ : (c - a) * mass p (E ∩ A i) ≤
        ∑ j ∈ s, a * mass p ((E ∩ A i) ∩ A j) := by
      apply ih
      intro ω hω
      have he := h ω hω.1
      rw [Finset.sum_insert hi, Set.indicator_of_mem hω.2] at he
      linarith
    have h₂ : c * mass p (E \ A i) ≤
        ∑ j ∈ s, a * mass p ((E \ A i) ∩ A j) := by
      apply ih
      intro ω hω
      have he := h ω hω.1
      rw [Finset.sum_insert hi, Set.indicator_of_notMem hω.2, zero_add] at he
      exact he
    have h₃ := add_le_add h₁ h₂
    rw [← Finset.sum_add_distrib] at h₃
    have heq : ∀ j, a * mass p ((E ∩ A i) ∩ A j) + a * mass p ((E \ A i) ∩ A j) =
        a * mass p (E ∩ A j) := by
      intro j
      have ha₁ : (E ∩ A i) ∩ A j = (E ∩ A j) ∩ A i := by ext; simp [and_right_comm]
      have ha₂ : (E \ A i) ∩ A j = (E ∩ A j) \ A i := by ext; simp [and_right_comm]
      rw [← mul_add, ha₁, ha₂, pwSplit p _ _ (ha i)]
    simp_rw [heq] at h₃
    rw [Finset.sum_insert hi]
    have hi' := congrArg (c * ·) (pwSplit p E _ (ha i))
    linarith only [hi', h₃]

private theorem pwFixed {k N : ℕ} (hk : r ≤ (k : ℝ))
    (b : Basics d r p) (c : Port d r (N * k)) :
    (N : ℝ) * testHit p c {0} ≤
      ∑ y ∈ pwBall d k N, pwT r p N y * testHit p c {y} := by
  classical
  rw [← pwTargetMass]
  refine le_trans (pwCount (p := p) (pwPair c N)
    (fun _ => b.meas _ (pwApartW _ _)) (pwBall d k N) (pwTarget c 0) N 1 ?_) ?_
  · intro ω hω
    obtain ⟨A, hc, ha⟩ := pwMany hk c ω (show 0+N ≤ N by omega)
      (s := ∅) (by simp) (Ω := refill c ω) (Set.Subset.refl _) (by simp)
      (x := 0) (show (0 : Lattice d) = 0 from rfl) hω
    calc
      (N : ℝ) = ∑ _y ∈ A, (1 : ℝ) := by simp [hc]
      _ = ∑ y ∈ A, (pwPair c N y).indicator (fun _ => (1 : ℝ)) ω := by
        exact Finset.sum_congr rfl fun y hy => (Set.indicator_of_mem (ha y hy).2.1 (fun _ => (1 : ℝ))).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => (ha y hy).1)
        (fun y _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · refine Finset.sum_le_sum fun y _ => ?_
    rw [one_mul, ← pwTargetMass]
    exact (pwMassMono Set.inter_subset_right).trans
      (b.bk _ _ (pwWitness r 0 y N) (pwTargetW c y))

private theorem pwSite {m : ℕ} (_e : Exterior d r p) {u : Flow d r}
    (hu : Valid p u) {x : Lattice d} (hx : x ∈ box d m)
    [Fintype (Port d r m)] :
    site u x = ∑ c : Port d r m, u.wt m c * testHit p c {x} := by
  have h : (↑({x} : Sites d) : Set (Lattice d)) ⊆ box d m := by simpa
  rw [site, hu.eval m _ h, tsum_fintype]

private theorem pwLower {k : ℕ} (hk : r ≤ (k : ℝ))
    (b : Basics d r p) (e : Exterior d r p)
    (u : Flow d r) (hu : Valid p u) (N : ℕ) (hn : 0 < N) :
    site u 0 ≤ pwAvg r p k N (site u) := by
  classical
  have := e.finite (N * k)
  let := Fintype.ofFinite (Port d r (N * k))
  rw [pwAvg, le_div_iff₀ (by positivity : (0 : ℝ) < N),
    pwSite e hu (pwZero (N * k)), Finset.sum_mul]
  calc
    _ ≤ ∑ c : Port d r (N * k), u.wt (N * k) c *
        (∑ y ∈ pwBall d k N, pwT r p N y * testHit p c {y}) := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [mul_assoc, mul_comm (testHit _ _ _)]
      exact mul_le_mul_of_nonneg_left (pwFixed hk b c) (hu.nonneg _ _)
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y ∈ box d (N * k) := (Set.Finite.mem_toFinset _).mp hy
      rw [pwSite e hu hy', Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/- Reduce the last two fields to one estimate uniform in the cut level and
the set of marks. The full mark set controls the total mass of the average.
Complementary choices of marks give the minimum of the two weight arrays. -/

private theorem pwShiftStep (v : Lattice d) (ω : Configuration d) (x y : Lattice d) :
    pwStep r (moveConfig v ω) x y ↔ pwStep r ω (v + x) (v + y) := by
  unfold pwStep moveConfig
  simp only [Set.mem_ofPred_eq, Sym2.map_mk, ne_eq, add_right_inj, add_sub_add_left_eq_sub]

private theorem pwShiftShort (v : Lattice d) (ω : Configuration d) (x y : Lattice d)
    (N : ℕ) : pwShort r (moveConfig v ω) x N y ↔ pwShort r ω (v+x) N (v+y) := by
  induction N generalizing y with
  | zero => simp [pwShort]
  | succ N ih =>
    rw [pwShort, pwShort]
    constructor
    · rintro ⟨z, hz, he⟩
      exact ⟨v+z, (ih z).mp hz, he.imp (congrArg (v + ·)) (pwShiftStep _ _ _ _).mp⟩
    · rintro ⟨z, hz, he⟩
      refine ⟨-v+z, (ih _).mpr (by simpa using hz), ?_⟩
      rcases he with he | he
      · exact Or.inl (by simp [he])
      · exact Or.inr ((pwShiftStep _ _ _ _).mpr (by simpa using he))

private theorem pwTShift (b : Basics d r p) (x y : Lattice d) (N : ℕ) :
    mass p {ω | pwShort r ω x N (x+y)} = pwT r p N y := by
  unfold pwT
  rw [← b.move x _ (b.meas _ (pwWitness r 0 y N))]
  apply congrArg (mass p)
  ext ω
  change pwShort r ω x N (x+y) ↔ pwShort r (moveConfig x ω) 0 N y
  rw [pwShiftShort, add_zero]

private def pwH (p : UnitInterval) (u : Flow d r) (n : ℕ) (x : Lattice d)
    (E : Set (Mark d)) : ℝ :=
  ∑' c, E.indicator (fun _ => u.wt n c * testHit p c {x}) c.val

private def pwW (r : ℝ) (p : UnitInterval) (n N : ℕ) (x y : Lattice d)
    (E : Set (Mark d)) : ℝ :=
  mass p {ω | pwShort r ω x N (x+y) ∧ readCut r n (x+y,ω) ∈ E}

private def pwMix (p : UnitInterval) (k N n : ℕ) (x s : Lattice d)
    (E : Set (Mark d)) (u : Flow d r) : ℝ :=
  (∑ y ∈ pwBall d k N, pwW r p n N x y E * site u (y + (x + s))) / (N : ℝ)

private def pwSize (d : ℕ) (r : ℝ) (p : UnitInterval) (k N : ℕ) : ℝ :=
  pwAvg r p k N (fun _ : Lattice d => 1)

private def pwReverse (d : ℕ) (r : ℝ) (p : UnitInterval) (k : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (s : Lattice d) (C : ℝ), 0 < C ∧
    ∀ (u : Flow d r), Limited p u → ∀ x n, x ∈ box d n → ∀ E : Set (Mark d),
      ∀ᶠ N in atTop, pwMix p k N n x s E u ≤
        C * pwH p u n x E + δ * pwSize d r p k N

private theorem pwWFull (b : Basics d r p) (x y : Lattice d) (n N : ℕ) :
    pwW r p n N x y Set.univ = pwT r p N y := by
  simpa [pwW] using pwTShift b x y N

private theorem pwFull (b : Basics d r p) (u : Flow d r)
    (k N n : ℕ) (x s : Lattice d) :
    pwMix p k N n x s Set.univ u =
      pwAvg r p k N (fun y => site u (y + (x + s))) := by
  simp only [pwMix, pwAvg, pwWFull b]

private theorem pwHFull {u : Flow d r} (hu : Valid p u) (x : Lattice d)
    (n : ℕ) (hx : x ∈ box d n) : pwH p u n x Set.univ = site u x := by
  have h : (↑({x} : Sites d) : Set (Lattice d)) ⊆ box d n := by simpa using hx
  rw [site, hu.eval n _ h]
  simp [pwH]

private theorem pwHMin (e : Exterior d r p) (u v : Flow d r) (n : ℕ)
    (x : Lattice d) : ∃ E : Set (Mark d),
      pwH p u n x E + pwH p v n x Eᶜ = overlap p u v n x := by
  classical
  have := e.finite n
  let := Fintype.ofFinite (Port d r n)
  let E : Set (Mark d) := {z | ∃ c : Port d r n, c.val = z ∧ u.wt n c ≤ v.wt n c}
  refine ⟨E, ?_⟩
  simp only [pwH, overlap, tsum_fintype]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have mem : c.val ∈ E ↔ u.wt n c ≤ v.wt n c := by
    constructor
    · rintro ⟨a, ha, h⟩
      exact (show a = c from Subtype.ext ha) ▸ h
    · exact fun h => ⟨c, rfl, h⟩
  by_cases h : c.val ∈ E
  · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (show c.val ∉ Eᶜ from fun t => t h),
      add_zero, min_eq_left (mem.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (show c.val ∈ Eᶜ from h),
      zero_add, min_eq_right (le_of_not_ge (mt mem.mpr h))]

private theorem pwUnion (p : UnitInterval) (E G : Event d) :
    mass p (E ∪ G) ≤ mass p E + mass p G := by
  have : IsProbabilityMeasure (bondLaw d p) := by unfold bondLaw; infer_instance
  unfold mass
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_union_le _ _)

private theorem pwWSum (b : Basics d r p) (x y : Lattice d) (n N : ℕ)
    (E : Set (Mark d)) :
    pwT r p N y ≤ pwW r p n N x y E + pwW r p n N x y Eᶜ := by
  rw [← pwTShift b x y N]
  unfold pwW
  refine le_trans (pwMassMono ?_) (pwUnion p _ _)
  intro ω h
  by_cases he : readCut r n (x+y,ω) ∈ E
  · exact Or.inl ⟨h, he⟩
  · exact Or.inr ⟨h, he⟩

private theorem pwMixMin (b : Basics d r p) {u v : Flow d r}
    (hu : Limited p u) (hv : Limited p v)
    (k N n : ℕ) (s : Lattice d) (E : Set (Mark d)) :
    pwAvg r p k N (common u v) ≤
      pwMix p k N n (-s) s E u + pwMix p k N n (-s) s Eᶜ v := by
  unfold pwAvg pwMix
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun y _ => ?_
  rw [neg_add_cancel, add_zero]
  have hc : 0 ≤ common u v y := le_min (hu.2 y).1 (hv.2 y).1
  refine le_trans (mul_le_mul_of_nonneg_right (pwWSum b (-s) y n N E) hc) ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (pwPos _))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (pwPos _))

private theorem pwBound {k : ℕ} (b : Basics d r p)
    (base : ∃ w : Flow d r, Base p w) (rev : pwReverse d r p k) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N in atTop, pwSize d r p k N ≤ M := by
  obtain ⟨w, hw, he⟩ := base
  have hl : Limited p w := ⟨hw, fun x => by rw [he x]; exact ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨s, C, hC, h⟩ := rev (1 / 2) (by norm_num)
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [h w hl 0 0 (pwZero 0) Set.univ] with N hN
  rw [pwFull b, pwHFull hw _ _ (pwZero 0)] at hN
  simp only [he, mul_one] at hN
  unfold pwSize at *
  linarith

private theorem pwAssemble {k : ℕ} (hk : r ≤ (k : ℝ))
    (b : Basics d r p) (e : Exterior d r p)
    (base : ∃ w : Flow d r, Base p w) (rev : pwReverse d r p k) :
    Nonempty (Averages d r p) := by
  obtain ⟨M, hM, bound⟩ := pwBound b base rev
  refine ⟨⟨pwAvg r p k, pwScale k, pwAdd k, ?_, ?_, ?_⟩⟩
  · intro u hu
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact pwLower hk b e u hu.1 N hN
  · intro u hu ε he
    obtain ⟨s, C, hC, h⟩ := rev (ε / M) (by positivity)
    refine ⟨s, C, hC, fun x => ?_⟩
    obtain ⟨n, hx⟩ := pwInBox x
    filter_upwards [h u hu x n hx Set.univ, bound] with N hN hB
    rw [pwFull b, pwHFull hu.1 _ _ hx] at hN
    refine hN.trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left hB (div_pos he hM).le).trans
      (div_mul_cancel₀ ε hM.ne').le
  · intro u v hu hv sep ε he
    obtain ⟨s, C, hC, h⟩ := rev (ε / 4 / M) (by positivity)
    obtain ⟨n, hx, hn⟩ := sep (-s) (ε / 2 / C) (by positivity)
    obtain ⟨E, hE⟩ := pwHMin e u v n (-s)
    filter_upwards [h u hu (-s) n hx E, h v hv (-s) n hx Eᶜ, bound] with N h₁ h₂ hB
    have err : ε / 4 / M * pwSize d r p k N ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ ε / 4 / M)).trans
        (div_mul_cancel₀ _ hM.ne').le
    have good := (le_div_iff₀ hC).mp hn
    rw [← hE] at good
    refine (pwMixMin b hu hv k N n s E).trans ((add_le_add h₁ h₂).trans ?_)
    linarith only [good, err]

/- Transport connections using the last interior edge. Given the smaller
mark, its interior can be refilled independently. This yields the required
upper bound for outputs in any prescribed set of smaller marks. -/

private theorem pwInnerEnds {m : ℕ} {x y : Lattice d} (h : s(x,y) ∈ inner 0 m) :
    x ∈ box d m ∧ y ∈ box d m := by
  obtain ⟨a, ha, z, hz, he⟩ := h
  rw [zero_add, zero_add] at he
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨ha,hz⟩
  · exact ⟨hz,ha⟩

private theorem pwInnerSub {n m : ℕ} (le : n ≤ m) :
    inner (0 : Lattice d) n ⊆ inner 0 m := by
  rintro e ⟨x,hx,y,hy,rfl⟩
  exact ⟨x, pwBoxMono le hx, y, pwBoxMono le hy, rfl⟩

private theorem pwInnerFin (d n : ℕ) : (inner (0 : Lattice d) n).Finite := by
  refine (((pwBoxFin d n).prod (pwBoxFin d n)).image
    (fun z => s(z.1,z.2))).subset ?_
  rintro e ⟨x,hx,y,hy,rfl⟩
  exact ⟨(x,y), ⟨hx,hy⟩, by simp⟩

private theorem pwCylinder (b : Basics d r p) {S : Configuration d} (hs : S.Finite)
    {E : Event d} (he : readsOnly S E) : MeasurableSet E := by
  classical
  have hb : ∀ a : Bond d, MeasurableSet {ω : Configuration d | a ∈ ω} := by
    intro a
    apply b.meas
    intro ω
    constructor
    · intro h
      exact ⟨{a}, by simpa using h, Finset.mem_singleton_self _⟩
    · rintro ⟨s, h, ha⟩
      exact h ha
  have fix : ∀ T : Configuration d, MeasurableSet {ω : Configuration d | ω ∩ S = T ∩ S} := by
    intro T
    have eq : {ω : Configuration d | ω ∩ S = T ∩ S} =
        ⋂ a ∈ S, {ω : Configuration d | a ∈ ω ↔ a ∈ T} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h a ha
        simpa [ha] using (Set.ext_iff.mp h a)
      · intro h
        ext a
        by_cases ha : a ∈ S
        · simp [ha, h a ha]
        · simp [ha]
    rw [eq]
    refine MeasurableSet.biInter hs.countable fun a _ => ?_
    by_cases ha : a ∈ T
    · simpa [ha] using hb a
    · simpa [ha, Set.compl_ofPred] using (hb a).compl
  have eq : E = ⋃ T ∈ (E ∩ 𝒫 S), {ω : Configuration d | ω ∩ S = T ∩ S} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h
      have hh : ω ∩ S = (ω ∩ S) ∩ S := by simp
      exact ⟨ω ∩ S, ⟨(he _ _ hh).mp h, Set.inter_subset_right⟩, hh⟩
    · rintro ⟨T,hT,h⟩
      exact (he _ _ h).mpr hT.1
  rw [eq]
  exact MeasurableSet.biUnion (hs.powerset.subset Set.inter_subset_right).countable
    fun T _ => fix T

private theorem pwLast {n : ℕ} {x y w w' : Lattice d} {ω ω' : Configuration d}
    (hx : x ∈ box d n) (hi : ω ∩ inner 0 n = ω' ∩ inner 0 n)
    (he : readCut r n (w,ω) = readCut r n (w',ω')) (h : connected r ω x y) :
    ∃ z ∈ box d n, connected r ω' x z ∧ connected r (ω \ inner 0 n) z y := by
  induction h with
  | refl => exact ⟨x,hx,Relation.ReflTransGen.refl,Relation.ReflTransGen.refl⟩
  | @tail a y _ hs ih =>
    obtain ⟨z,hz,hz',ha⟩ := ih
    by_cases hin : s(a,y) ∈ inner 0 n
    · obtain ⟨ha',hy⟩ := pwInnerEnds hin
      have eq : (z,a) ∈ (readCut r n (w',ω')).1 := by
        rw [← he]
        exact ⟨hz,ha',ha⟩
      have ho : s(a,y) ∈ ω' ∩ inner 0 n := by rw [← hi]; exact ⟨hs.2.2,hin⟩
      refine ⟨y,hy,?_,Relation.ReflTransGen.refl⟩
      exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.trans hz' (enlarge Set.sdiff_subset eq.2.2))
        ⟨hs.1, hs.2.1, ho.1⟩
    · exact ⟨z,hz,hz',Relation.ReflTransGen.tail ha ⟨hs.1, hs.2.1, hs.2.2,hin⟩⟩

private theorem pwTransport {n : ℕ} {x w w' : Lattice d} {ω ω' : Configuration d}
    (hx : x ∈ box d n) (hi : ω ∩ inner 0 n = ω' ∩ inner 0 n)
    (he : readCut r n (w,ω) = readCut r n (w',ω')) (h : connected r ω x w) :
    connected r ω' x w' := by
  obtain ⟨z,hz,hz',hw⟩ := pwLast hx hi he h
  have hz'' : z ∈ (readCut r n (w',ω')).2 := by rw [← he]; exact ⟨hz,back hw⟩
  exact Relation.ReflTransGen.trans hz' (back (enlarge Set.sdiff_subset hz''.2))

private def pwRead {m : ℕ} (c : Port d r m) (n : ℕ) (ω : Configuration d) : Mark d :=
  readCut r n ((realize c).1, refill c ω)

private theorem pwReadOwn {n : ℕ} (a : Port d r n) (ω : Configuration d) :
    pwRead a n ω = a.val := by
  have h : refill a ω \ inner 0 n = (realize a).2 \ inner 0 n := by
    ext e
    by_cases he : e ∈ inner (0 : Lattice d) n <;> simp [refill,he]
  have eq : pwRead a n ω = readCut r n (realize a) := by
    unfold pwRead readCut
    simp only [h]
  exact eq.trans (Classical.choose_spec a.property).2.1

private theorem pwReadOnly {m : ℕ} (c : Port d r m) (n : ℕ) (a : Port d r n) :
    readsOnly (inner 0 n)ᶜ {ω | pwRead c n ω = a.val} := by
  intro ω ω' he
  have h : refill c ω \ inner 0 n = refill c ω' \ inner 0 n := by
    ext e
    by_cases hi : e ∈ inner (0 : Lattice d) n
    · simp [hi]
    · have eq : e ∈ ω ↔ e ∈ ω' := by simpa [hi] using Set.ext_iff.mp he e
      simp [refill,eq]
  change pwRead c n ω = _ ↔ pwRead c n ω' = _
  unfold pwRead readCut
  simp only [h]

private theorem pwTargetOnly {n : ℕ} (a : Port d r n) (x : Lattice d) :
    readsOnly (inner 0 n) (pwTarget a x) := by
  intro ω ω' he
  change connected r (refill a ω) x _ ↔ connected r (refill a ω') x _
  rw [refill, refill, he]

private theorem pwProd {m n : ℕ} (b : Basics d r p) (le : n ≤ m)
    (c : Port d r m) (a : Port d r n) {x : Lattice d} (hx : x ∈ box d n) :
    mass p (pwTarget c x ∩ {ω | pwRead c n ω = a.val}) =
      kernel p c a * testHit p a {x} := by
  have eq : pwTarget c x ∩ {ω | pwRead c n ω = a.val} =
      pwTarget a x ∩ {ω | pwRead c n ω = a.val} := by
    ext ω
    have hi : refill c ω ∩ inner 0 n = refill a ω ∩ inner 0 n := by
      ext e
      by_cases hn : e ∈ inner (0 : Lattice d) n
      · simp [refill,hn,pwInnerSub le hn]
      · simp [hn]
    constructor
    · rintro ⟨h,he⟩
      exact ⟨pwTransport hx hi ((show pwRead c n ω = a.val from he).trans
        (pwReadOwn a ω).symm) h, he⟩
    · rintro ⟨h,he⟩
      exact ⟨pwTransport hx hi.symm ((pwReadOwn a ω).trans
        (show pwRead c n ω = a.val from he).symm) h, he⟩
  have hm : MeasurableSet {ω | pwRead c n ω = a.val} := by
    apply pwCylinder b (pwInnerFin d m)
    intro ω ω' he
    change pwRead c n ω = _ ↔ pwRead c n ω' = _
    unfold pwRead refill
    rw [he]
  rw [eq, b.indep _ _ _ (b.meas _ (pwTargetW a x)) hm
    (pwTargetOnly a x) (pwReadOnly c n a), pwTargetMass, mul_comm]
  rfl

private theorem pwCover {α : Type} (p : UnitInterval) (A : Event d) (s : Finset α)
    (G : α → Event d) (h : ∀ ω ∈ A, ∃ a ∈ s, ω ∈ G a) :
    mass p A ≤ ∑ a ∈ s, mass p (G a) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have he : A = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => by
      obtain ⟨a, ha, _⟩ := h ω hω
      exact Finset.notMem_empty a ha
    simp [he, mass]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (pwMassMono (G := G i ∪ (A \ G i)) ?_).trans
      ((pwUnion p _ _).trans (add_le_add le_rfl (ih _ ?_)))
    · intro ω hω
      exact or_iff_not_imp_left.mpr (fun hn => ⟨hω,hn⟩)
    · intro ω hω
      obtain ⟨a, ha, ha'⟩ := h ω hω.1
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact (hω.2 ha').elim
      · exact ⟨a,h,ha'⟩

private def pwOutput {m : ℕ} (c : Port d r m) (n : ℕ) (x : Lattice d)
    (E : Set (Mark d)) : Event d := pwTarget c x ∩ {ω | pwRead c n ω ∈ E}

private theorem pwOneOutput {m n : ℕ} (b : Basics d r p) (le : n ≤ m)
    [Fintype (Port d r n)] (c : Port d r m)
    {x : Lattice d} (hx : x ∈ box d n) (E : Set (Mark d)) :
    mass p (pwOutput c n x E) ≤ ∑ a : Port d r n, E.indicator
      (fun _ => kernel p c a * testHit p a {x}) a.val := by
  classical
  let G := fun a : Port d r n => if a.val ∈ E
    then pwTarget c x ∩ {ω | pwRead c n ω = a.val} else ∅
  refine le_trans (pwCover p _ Finset.univ G ?_) ?_
  · rintro ω ⟨h,he⟩
    obtain ⟨z,hz,_,hw⟩ := pwLast hx rfl
      (show readCut r n ((realize c).1,refill c ω) =
        readCut r n ((realize c).1,refill c ω) from rfl) h
    have hn : (realize c).1 ∉ box d n :=
      fun ht => (Classical.choose_spec c.property).1 (pwBoxMono le ht)
    let a : Port d r n := ⟨pwRead c n ω,
      ⟨((realize c).1,refill c ω),hn,rfl,z,hz,back hw⟩⟩
    refine ⟨a,Finset.mem_univ _,?_⟩
    dsimp only [G]
    rw [if_pos (show a.val ∈ E from he)]
    exact ⟨h,rfl⟩
  · refine Finset.sum_le_sum fun a _ => ?_
    dsimp only [G]
    by_cases ha : a.val ∈ E
    · rw [if_pos ha, Set.indicator_of_mem ha, pwProd b le c a hx]
    · simp [ha,mass]

private theorem pwOutputBound {m n : ℕ} (b : Basics d r p) (e : Exterior d r p)
    (le : n ≤ m) [Fintype (Port d r m)] {u : Flow d r} (hu : Valid p u)
    {x : Lattice d} (hx : x ∈ box d n) (E : Set (Mark d)) :
    (∑ c : Port d r m, u.wt m c * mass p (pwOutput c n x E)) ≤ pwH p u n x E := by
  classical
  have := e.finite n
  let := Fintype.ofFinite (Port d r n)
  refine le_trans (Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (pwOneOutput b le c hx E) (hu.nonneg m c)) ?_
  simp only [pwH, tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a.val ∈ E
  · simp only [Set.indicator_of_mem ha]
    rw [hu.consistent n m le a, tsum_fintype, Finset.sum_mul]
    exact Finset.sum_le_sum fun c _ => (mul_assoc _ _ _).symm.le
  · simp [ha]

/- Thin a walk to support disjoint prefix and suffix witnesses at each of
its vertices, retaining the bound on the prefix length. -/

private def pwRoute (r : ℝ) (ω : Configuration d) (x u : Lattice d) (N : ℕ) : Prop :=
  pwShort r ω x N u ∧ ∀ a ∈ ω, ∀ z ∈ a, ∃ P Q : Configuration d,
    P ⊆ ω ∧ Q ⊆ ω ∧ Disjoint P Q ∧ pwShort r P x N z ∧ connected r Q z u

private theorem pwShortHead {N : ℕ} {ω : Configuration d} {x y z : Lattice d}
    (e : pwStep r ω x y) (h : pwShort r ω y N z) : pwShort r ω x (N+1) z := by
  induction N generalizing z with
  | zero =>
    have : y = z := h
    subst z
    exact ⟨x, rfl, Or.inr e⟩
  | succ N ih =>
    obtain ⟨a,ha,hz⟩ := h
    exact ⟨a, ih ha, hz⟩

private theorem pwShortFirst {N : ℕ} {ω : Configuration d} {x u : Lattice d}
    (h : pwShort r ω x (N+1) u) (hne : x ≠ u) :
    ∃ y, pwStep r ω x y ∧ pwShort r (pwAway ω x) y N u := by
  induction N generalizing u with
  | zero =>
    obtain ⟨z,hz,he⟩ := h
    have : x = z := hz
    subst z
    exact ⟨u,he.resolve_left hne,rfl⟩
  | succ N ih =>
    obtain ⟨z,hz,he⟩ := h
    by_cases hx : x = z
    · subst z
      exact ⟨u,he.resolve_left hne,pwPad (n := 0) rfl (Nat.zero_le _)⟩
    obtain ⟨y,hy,ht⟩ := ih hz hx
    refine ⟨y,hy,z,ht,he.imp_right ?_⟩
    exact fun e => ⟨e.1,e.2.1,e.2.2,by simp [hx,hne]⟩

private theorem pwThin {N : ℕ} {ω : Configuration d} {x u : Lattice d}
    (h : pwShort r ω x N u) :
    ∃ P ⊆ ω, pwRoute r P x u N := by
  induction N generalizing x ω with
  | zero =>
    exact ⟨∅,Set.empty_subset _,show x = u from h,fun _ ha => (Set.notMem_empty _ ha).elim⟩
  | succ N ih =>
    by_cases he : x = u
    · exact ⟨∅,Set.empty_subset _,pwPad (n := 0) he (Nat.zero_le _),
        fun _ ha => (Set.notMem_empty _ ha).elim⟩
    obtain ⟨y,hy,ht⟩ := pwShortFirst h he
    obtain ⟨P,hP,hp,hs⟩ := ih ht
    let T := insert s(x,y) P
    have inc : P ⊆ T := Set.subset_insert _ _
    have step : pwStep r T x y := ⟨hy.1,hy.2.1,Set.mem_insert _ _⟩
    have all : pwShort r T x (N+1) u := pwShortHead step (pwMono inc hp)
    have join : ∀ z, ∀ A B : Configuration d, A ⊆ P → B ⊆ P → Disjoint A B →
        pwShort r A y N z → connected r B z u →
        ∃ R S : Configuration d, R ⊆ T ∧ S ⊆ T ∧ Disjoint R S ∧
          pwShort r R x (N+1) z ∧ connected r S z u := by
      intro z A B hA hB hd ha hb
      refine ⟨insert s(x,y) A,B,Set.insert_subset (Set.mem_insert _ _) (hA.trans inc),
        hB.trans inc, Set.disjoint_left.mpr ?_,
        pwShortHead ⟨hy.1,hy.2.1,Set.mem_insert _ _⟩
          (pwMono (Set.subset_insert _ _) ha),hb⟩
      intro e he' hh
      rcases he' with rfl | h'
      · exact (hP (hB hh)).2 (by simp)
      · exact Set.disjoint_left.mp hd h' hh
    refine ⟨T, Set.insert_subset hy.2.2 (fun e he' => (hP he').1),all,?_⟩
    intro e he' z hz
    rcases he' with rfl | hm
    · rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact ⟨∅,T,Set.empty_subset _,Set.Subset.refl _,by simp,
          pwPad (n := 0) rfl (Nat.zero_le _),pwConnect all⟩
      · exact join _ ∅ P (Set.empty_subset _) (Set.Subset.refl _) (by simp)
          (pwPad (n := 0) rfl (Nat.zero_le _)) (pwConnect hp)
    · obtain ⟨A,B,hA,hB,hd,ha,hb⟩ := hs e hm z hz
      exact join z A B hA hB hd ha hb

private theorem pwLen {ω : Configuration d} {x y : Lattice d}
    (h : connected r ω x y) : ∃ N, pwShort r ω x N y := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail _ hs ih =>
    obtain ⟨N,hN⟩ := ih
    exact ⟨N+1,_,hN,Or.inr hs⟩

private def pwCon (r : ℝ) (x y : Lattice d) : Event d :=
  {ω | connected r ω x y}

private theorem pwConW (r : ℝ) (x y : Lattice d) : witnessed (pwCon r x y) := by
  unfold pwCon
  rw [← singleton_event]
  exact hit_witness _ _

private theorem pwConMass (b : Basics d r p) (x y : Lattice d) :
    mass p (pwCon r x y) = twoPoint r p (y - x) := by
  change _ = mass p (pwCon r 0 (y-x))
  rw [← b.move x _ (b.meas _ (pwConW r 0 (y-x)))]
  apply congrArg (mass p)
  ext ω
  change connected r ω x y ↔ connected r (moveConfig x ω) 0 (y-x)
  constructor
  · intro h
    obtain ⟨N,hN⟩ := pwLen h
    exact pwConnect ((pwShiftShort _ _ _ _ N).mpr (by simpa using hN))
  · intro h
    obtain ⟨N,hN⟩ := pwLen h
    exact pwConnect (n := N) (by simpa using (pwShiftShort _ _ _ _ N).mp hN)

private theorem pwLift {E G : Event d} (he : witnessed E) (hg : witnessed G)
    {ω P Q : Configuration d} (hP : P ⊆ ω) (hQ : Q ⊆ ω) (hd : Disjoint P Q)
    (hp : P ∈ E) (hq : Q ∈ G) : ω ∈ apartBits E G := by
  obtain ⟨s,hs,h⟩ := (he P).mp hp
  obtain ⟨t,ht,h'⟩ := (hg Q).mp hq
  exact ⟨s,t,hs.trans hP,ht.trans hQ,Finset.disjoint_left.mpr
    (fun {_} ha hb => Set.disjoint_left.mp hd (hs ha) (ht hb)),h,h'⟩

private def pwVisits (r : ℝ) (x y z : Lattice d) : Event d :=
  apartBits (pwCon r x z) (pwCon r z y)

private theorem pwVisitsLe (b : Basics d r p) (x y z : Lattice d) :
    mass p (pwVisits r x y z) ≤ twoPoint r p (z-x) * twoPoint r p (y-z) := by
  rw [← pwConMass b, ← pwConMass b]
  exact b.bk _ _ (pwConW r x z) (pwConW r z y)

private theorem pwRouteVisit {ω P : Configuration d} {x u z : Lattice d} {N : ℕ}
    (sub : P ⊆ ω) (hp : pwRoute r P x u N) {a : Bond d} (ha : a ∈ P)
    (hz : z ∈ a) : ω ∈ pwVisits r x u z := by
  obtain ⟨A,B,hA,hB,hd,ha',hb⟩ := hp.2 a ha z hz
  exact pwLift (pwConW r x z) (pwConW r z u) (hA.trans sub) (hB.trans sub) hd
    (pwConnect ha') hb

/- Branch from a short route at the first contact when coming from v.
If there is no contact, use a separate path to the box. -/

private theorem pwTouch {ω P : Configuration d} {x v z : Lattice d}
    (h : connected r ω v z) :
    (∃ a, (a = x ∨ ∃ e ∈ P, a ∈ e) ∧ connected r (ω \ P) v a) ∨
    connected r (ω \ P) v z := by
  induction h with
  | refl => exact Or.inr Relation.ReflTransGen.refl
  | @tail y z _ he ih =>
    rcases ih with h|h
    · exact Or.inl h
    by_cases hp : s(y,z) ∈ P
    · exact Or.inl ⟨y,Or.inr ⟨_,hp,by simp⟩,h⟩
    · exact Or.inr (Relation.ReflTransGen.tail h ⟨he.1,he.2.1,he.2.2,hp⟩)

private theorem pwTouchSplit {ω P : Configuration d} {x u a : Lattice d} {N : ℕ}
    (sub : P ⊆ ω) (hp : pwRoute r P x u N) (ha : a = x ∨ ∃ e ∈ P, a ∈ e) :
    P ∈ apartBits {ω | pwShort r ω x N a} (pwCon r a u) ∧
    connected r ω x a := by
  have split : ∃ A B : Configuration d, A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧
      pwShort r A x N a ∧ connected r B a u := by
    rcases ha with rfl|⟨e,he,ha⟩
    · exact ⟨∅,P,Set.empty_subset _,Set.Subset.refl _,by simp,
        pwPad (n := 0) rfl (Nat.zero_le _),pwConnect hp.1⟩
    · exact hp.2 e he a ha
  obtain ⟨A,B,hA,hB,hd,ha',hb⟩ := split
  exact ⟨pwLift (pwWitness r x a N) (pwConW r a u) hA hB hd ha' hb,
    enlarge (hA.trans sub) (pwConnect ha')⟩

private def pwTree (r : ℝ) (x u v a : Lattice d) (N : ℕ) : Event d :=
  apartBits (apartBits {ω | pwShort r ω x N (x+a)} (pwCon r (x+a) u)) (pwCon r v (x+a))

private def pwCluster (r : ℝ) (n : ℕ) (ω : Configuration d) : Set (Lattice d) :=
  {v | ∃ q ∈ box d n, connected r ω v q}

private def pwMeeting (r : ℝ) (n N : ℕ) (x y v : Lattice d) : Event d :=
  {ω | pwShort r ω x N (x+y) ∧ v ∈ pwCluster r n ω}

private theorem pwTreeIn {k : ℕ} (hk : r ≤ (k : ℝ)) {N n : ℕ}
    {x y v : Lattice d} {ω : Configuration d} (h : ω ∈ pwMeeting r n N x y v) :
    (∃ a ∈ pwBall d k N, ω ∈ pwTree r x (x+y) v a N) ∨
    (∃ q ∈ box d n, ω ∈ apartBits {ω | pwShort r ω x N (x+y)} (pwCon r v q)) := by
  obtain ⟨hy,q,hq,hv⟩ := h
  obtain ⟨P,hP,hp⟩ := pwThin hy
  have hd : Disjoint P (ω \ P) := Set.disjoint_left.mpr (fun _ ha hh => hh.2 ha)
  rcases pwTouch (P := P) (x := x) hv with ⟨z,hz,hz'⟩ | hv'
  · obtain ⟨hs,_⟩ := pwTouchSplit hP hp hz
    let a := z - x
    have eq : x + a = z := by simp [a]
    have ha : pwShort r (moveConfig x P) 0 N a := by
      rw [pwShiftShort, add_zero, eq]
      obtain ⟨s,_,hs,_,_,h',_⟩ := hs
      exact pwMono hs h'
    refine Or.inl ⟨a,pwMem hk ha le_rfl,?_⟩
    rw [pwTree, eq]
    exact pwLift (pwApartW _ _) (pwConW r v z) hP Set.sdiff_subset hd hs hz'
  · exact Or.inr ⟨q,hq,pwLift (pwWitness r x (x+y) N) (pwConW r v q) hP
      Set.sdiff_subset hd hp.1 hv'⟩

private theorem pwTreeMass (b : Basics d r p) (x y v a : Lattice d) (N : ℕ) :
    mass p (pwTree r x (x+y) v a N) ≤
      pwT r p N a * twoPoint r p (y-a) * twoPoint r p (x+a-v) := by
  refine (b.bk _ _ (pwApartW _ _) (pwConW r v (x+a))).trans ?_
  have h := b.bk _ _ (pwWitness r x (x+a) N) (pwConW r (x+a) (x+y))
  rw [pwTShift b, pwConMass b, add_sub_add_left_eq_sub] at h
  rw [pwConMass b]
  exact mul_le_mul_of_nonneg_right h (b.tau _).le

private def pwCube (d n : ℕ) : Sites d := (pwBoxFin d n).toFinset

private theorem pwMeetingLe {k : ℕ} (hk : r ≤ (k : ℝ))
    (b : Basics d r p) (x y v : Lattice d) (n N : ℕ) :
    mass p (pwMeeting r n N x y v) ≤
      (∑ a ∈ pwBall d k N, pwT r p N a * twoPoint r p (y-a) * twoPoint r p (x+a-v)) +
      ∑ q ∈ pwCube d n, twoPoint r p y * twoPoint r p (q-v) := by
  let A : Event d := {ω | ∃ a ∈ pwBall d k N, ω ∈ pwTree r x (x+y) v a N}
  let B : Event d := {ω | ∃ q ∈ box d n, ω ∈ apartBits {ω | pwShort r ω x N (x+y)} (pwCon r v q)}
  refine (pwMassMono (G := A ∪ B) (fun _ h => pwTreeIn hk h)).trans
    ((pwUnion p A B).trans (add_le_add ?_ ?_))
  · exact (pwCover p A _ (fun a => pwTree r x (x+y) v a N) (fun _ h => h)).trans
      (Finset.sum_le_sum fun a _ => pwTreeMass b x y v a N)
  · refine le_trans (pwCover p B (pwCube d n)
      (fun q => apartBits {ω | pwShort r ω x N (x+y)} (pwCon r v q)) ?_) ?_
    · rintro ω ⟨q,hq,h⟩
      exact ⟨q, (Set.Finite.mem_toFinset _).mpr hq,h⟩
    · refine Finset.sum_le_sum fun q _ => ?_
      have h := b.bk _ _ (pwWitness r x (x+y) N) (pwConW r v q)
      have h' : mass p {ω | pwShort r ω x N (x+y)} ≤ mass p (pwCon r x (x+y)) :=
        pwMassMono (fun _ he => pwConnect he)
      rw [pwConMass b, add_sub_cancel_left] at h'
      rw [pwConMass b] at h
      exact h.trans (mul_le_mul_of_nonneg_right h' (b.tau _).le)

/- A gate is the only vertex of some region from which an open step can
leave. Two gates of equal distance must agree, since otherwise their
regions would have a closed union containing the start but missing the target. -/

private def pwGate (r : ℝ) (ω : Configuration d) (x w y : Lattice d) : Prop :=
  ∃ A : Set (Lattice d), x ∈ A ∧ w ∉ A ∧ ∀ a ∈ A, ∀ z, pwStep r ω a z → a ≠ y → z ∈ A

private theorem pwStay {ω : Configuration d} {x y : Lattice d} {A : Set (Lattice d)}
    (hx : x ∈ A) (ha : ∀ a ∈ A, ∀ z, pwStep r ω a z → z ∈ A)
    (h : connected r ω x y) : y ∈ A := by
  induction h with
  | refl => exact hx
  | tail _ he ih => exact ha _ ih _ he

private theorem pwGateEarly {ω : Configuration d} {x y z : Lattice d} {A : Set (Lattice d)}
    (hx : x ∈ A) (ha : ∀ a ∈ A, ∀ u, pwStep r ω a u → a ≠ y → u ∈ A)
    {i : ℕ} (h : pwShort r ω x i z) (hn : ∀ j, pwShort r ω x j y → i ≤ j) : z ∈ A := by
  induction i generalizing z with
  | zero =>
    have : x = z := h
    subst z
    exact hx
  | succ i ih =>
    obtain ⟨a,hh,he⟩ := h
    have hm := ih hh (fun j hj => Nat.le_of_succ_le (hn j hj))
    rcases he with rfl | he
    · exact hm
    · apply ha _ hm _ he
      intro e
      subst a
      exact Nat.not_succ_le_self _ (hn _ hh)

private theorem pwGateEq {ω : Configuration d} {x w y z : Lattice d}
    (h : connected r ω x w) (hy : pwGate r ω x w y) (hz : pwGate r ω x w z)
    {i : ℕ} (py : pwShort r ω x i y) (pz : pwShort r ω x i z)
    (ey : ∀ j, pwShort r ω x j y → i ≤ j)
    (ez : ∀ j, pwShort r ω x j z → i ≤ j) : y = z := by
  by_contra ne
  obtain ⟨A,hx,hw,ha⟩ := hy
  obtain ⟨B,hx',hw',hb⟩ := hz
  have hyb := pwGateEarly hx' hb py ez
  have hza := pwGateEarly hx ha pz ey
  have bad : w ∈ A ∪ B := by
    refine pwStay (Or.inl hx : x ∈ A ∪ B) ?_ h
    rintro a (hm|hm) u he
    · by_cases h' : a = y
      · subst a
        exact Or.inr (hb _ hyb _ he ne)
      · exact Or.inl (ha _ hm _ he h')
    · by_cases h' : a = z
      · subst a
        exact Or.inl (ha _ hza _ he (Ne.symm ne))
      · exact Or.inr (hb _ hm _ he h')
  exact bad.elim hw hw'

private def pwOut {m : ℕ} (c : Port d r m) (n N : ℕ) (x i y : Lattice d)
    (E : Set (Mark d)) : Event d :=
  {ω | ω ∈ pwOutput c n x E ∧ pwShort r (refill c ω) x N (x+y+i) ∧
    pwGate r (refill c ω) x (realize c).1 (x+y+i)}

private theorem pwOutCount {m : ℕ} (c : Port d r m) (n N : ℕ) (x i : Lattice d)
    (E : Set (Mark d)) (Y : Sites d) (ω : Configuration d) (h : ω ∈ pwOutput c n x E) :
    -((N : ℝ)+1) ≤
      ∑ y ∈ Y, (pwOut c n N x i y E).indicator (fun _ => (-1 : ℝ)) ω := by
  classical
  let S := Y.filter (fun y => ω ∈ pwOut c n N x i y E)
  have ex : ∀ y ∈ S, ∃ j, pwShort r (refill c ω) x j (x+y+i) :=
    fun _ hy => ⟨N,(show ω ∈ pwOut c n N x i _ E from (Finset.mem_filter.mp hy).2).2.1⟩
  let f : Lattice d → ℕ := fun y => if hy : y ∈ S then Nat.find (ex y hy) else 0
  have spec : ∀ y ∈ S, pwShort r (refill c ω) x (f y) (x+y+i) ∧
      ∀ j, pwShort r (refill c ω) x j (x+y+i) → f y ≤ j := by
    intro y hy
    dsimp only [f]
    rw [dif_pos hy]
    exact ⟨Nat.find_spec (ex y hy),fun _ hj => Nat.find_min' (ex y hy) hj⟩
  have cnt : S.card ≤ (Finset.range (N+1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro y hy
      have hm : ω ∈ pwOut c n N x i y E := (Finset.mem_filter.mp hy).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((spec y hy).2 N hm.2.1))
    · intro y hy z hz he
      have hm : ω ∈ pwOut c n N x i y E := (Finset.mem_filter.mp hy).2
      have hm' : ω ∈ pwOut c n N x i z E := (Finset.mem_filter.mp hz).2
      have hs := spec y hy
      rw [he] at hs
      have eq := pwGateEq h.1 hm.2.2 hm'.2.2 hs.1 (spec z hz).1 hs.2 (spec z hz).2
      exact add_left_cancel (add_right_cancel eq)
  rw [Finset.card_range] at cnt
  have eq : (∑ y ∈ Y, (pwOut c n N x i y E).indicator (fun _ => (-1 : ℝ)) ω) =
      ∑ _y ∈ S, (-1 : ℝ) := by
    unfold S
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ => by
      by_cases hm : ω ∈ pwOut c n N x i y E <;> simp [hm]
  rw [eq, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  exact neg_le_neg (by exact_mod_cast cnt)

private theorem pwOutBound {m : ℕ} (b : Basics d r p)
    (c : Port d r m) (n N : ℕ) (x i : Lattice d)
    (E : Set (Mark d)) (Y : Sites d) :
    (∑ y ∈ Y, mass p (pwOut c n N x i y E)) ≤
      ((N : ℝ)+1) * mass p (pwOutput c n x E) := by
  have hm : ∀ y, MeasurableSet (pwOut c n N x i y E) := by
    intro y
    apply pwCylinder b (pwInnerFin d m)
    intro ω ω' he
    have he' : refill c ω = refill c ω' := by unfold refill; rw [he]
    simp only [pwOut,pwOutput,pwTarget,pwRead,Set.mem_ofPred_eq,Set.mem_inter_iff,he']
  have ht := pwCount (p := p) (fun y => pwOut c n N x i y E) hm Y
    (pwOutput c n x E) (-((N : ℝ)+1)) (-1) (pwOutCount c n N x i E Y)
  have he : ∀ y, pwOutput c n x E ∩ pwOut c n N x i y E = pwOut c n N x i y E :=
    fun _ => Set.inter_eq_self_of_subset_right (fun _ h => h.1)
  simp only [he,neg_mul,one_mul,Finset.sum_neg_distrib,neg_le_neg_iff] at ht
  exact ht

/- Embed the two finite sums of nonnegative terms into the triangle sums
by injective changes of variables. This works for every finite truncation V. -/

private def pwD (t : Lattice d → ℝ) (s : Lattice d) : ℝ :=
  ∑' u, triangleTerm t s u

private theorem pwSumSub {α β : Type} {f : β → ℝ} (hf : Summable f)
    (hp : ∀ a, 0 ≤ f a) (g : α → β) (hg : Function.Injective g) (S : Finset α) :
    (∑ a ∈ S, f (g a)) ≤ ∑' b, f b := by
  classical
  have h := hf.sum_le_tsum (S.image g) (fun b _ => hp b)
  rw [Finset.sum_image hg.injOn] at h
  exact h

private theorem pwTriSum (b : Basics d r p) (s x a : Lattice d)
    (Y V : Sites d) :
    (∑ y ∈ Y, ∑ v ∈ V, twoPoint r p (y-a) *
      twoPoint r p (x+a-v) * twoPoint r p (x+y+s-v)) ≤ pwD (twoPoint r p) s := by
  let f := twoPoint (d := d) r p
  let g : Lattice d × Lattice d → Lattice d × Lattice d :=
    fun z => (a-z.1, z.2-(x+z.1))
  have inj : Function.Injective g := by
    rintro ⟨y,v⟩ ⟨z,w⟩ he
    simp [g] at he
    obtain ⟨rfl,eq⟩ := he
    simp_all
  obtain ⟨C,hC⟩ := b.diag.triangle
  have pos : ∀ z, 0 ≤ triangleTerm f s z := fun _ =>
    mul_nonneg (mul_nonneg (b.tau _).le (b.tau _).le) (b.tau _).le
  refine le_trans ?_ (pwSumSub (hC s).1 pos g inj (Y ×ˢ V))
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun v _ => ?_
  dsimp only [triangleTerm,g]
  rw [show v - (x + y) - (a - y) = -(x + a - v) by abel,
    show s - (v - (x + y)) = x + y + s - v by abel, b.diag.even,
    ← neg_sub y a, b.diag.even]

private theorem pwTriOther (b : Basics d r p) (s x q : Lattice d)
    (Y V : Sites d) :
    (∑ y ∈ Y, ∑ v ∈ V, twoPoint r p y *
      twoPoint r p (q-v) * twoPoint r p (x+y+s-v)) ≤
      pwD (twoPoint r p) (x+s-q) := by
  let g : Lattice d × Lattice d → Lattice d × Lattice d :=
    fun z => (-z.1, z.2-q-z.1)
  have inj : Function.Injective g := by
    rintro ⟨y,v⟩ ⟨z,w⟩ he
    simp [g] at he
    obtain ⟨rfl,eq⟩ := he
    simp_all
  obtain ⟨C,hC⟩ := b.diag.triangle
  have pos : ∀ z, 0 ≤ triangleTerm (twoPoint r p) (x+s-q) z := fun _ =>
    mul_nonneg (mul_nonneg (b.tau _).le (b.tau _).le) (b.tau _).le
  refine le_trans ?_ (pwSumSub (hC (x+s-q)).1 pos g inj (Y ×ˢ V))
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun v _ => ?_
  dsimp only [triangleTerm,g]
  rw [show v - q - y - -y = -(q - v) by abel,
    show x + s - q - (v - q - y) = x + y + s - v by abel, b.diag.even,
    b.diag.even]

private theorem pwExchange {α β γ : Type} (A : Finset α) (B : Finset β) (C : Finset γ)
    (f : α → β → γ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a b c) =
      ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, f a b c := by
  rw [Finset.sum_comm (s := C)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private def pwTotal (d : ℕ) (r : ℝ) (p : UnitInterval) (k N : ℕ) : ℝ :=
  ∑ y ∈ pwBall d k N, pwT r p N y

private theorem pwError {k : ℕ} (hk : r ≤ (k : ℝ))
    (b : Basics d r p) (s x : Lattice d) (n N : ℕ) (V : Sites d) :
    (∑ y ∈ pwBall d k N, ∑ v ∈ V, mass p (pwMeeting r n N x y v) *
      twoPoint r p (x+y+s-v)) ≤
      pwTotal d r p k N * pwD (twoPoint r p) s +
        ∑ q ∈ pwCube d n, pwD (twoPoint r p) (x+s-q) := by
  refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_right (pwMeetingLe hk b x y v n N) (b.tau _).le).trans ?_
  simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  refine add_le_add ?_ ?_
  · rw [pwExchange,pwTotal,Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have h := mul_le_mul_of_nonneg_left (pwTriSum b s x a (pwBall d k N) V)
      (show 0 ≤ pwT r p N a from pwPos _)
    simpa only [Finset.mul_sum,mul_assoc] using h
  · rw [pwExchange]
    exact Finset.sum_le_sum fun q _ => pwTriOther b s x q _ _

/- Choose the displacement before the observation box. Any bounded loss
then becomes negligible compared with the total weight, which is at least N. -/

private theorem pwTiny (hd : 6 < d) (b : Basics d r p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Lattice d, pwD (twoPoint r p) s ≤ δ := by
  have := b.nb
  obtain ⟨C,hC⟩ := b.diag.triangle
  have ht : Tendsto (@euclideanNorm d) (atInfinity d) atTop := tendsto_comap
  obtain ⟨s,hs⟩ := (ht.eventually (eventually_ge_atTop (|C| / δ))).exists
  refine ⟨s, (hC s).2.trans ?_⟩
  have he : (0 : ℝ) ≤ euclideanNorm s := Real.sqrt_nonneg _
  have ha : 1 ≤ 1 + euclideanNorm s := by linarith
  have hpow : powerWeight d 6 s ≤ (1 + euclideanNorm s)⁻¹ := by
    rw [powerWeight, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le ha
    have : (7 : ℝ) ≤ d := by exact_mod_cast (show 7 ≤ d from hd)
    linarith
  have hn : 0 ≤ powerWeight d 6 s := by unfold powerWeight; positivity
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) hn).trans
    ((mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans ?_)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have := (div_le_iff₀ hδ).mp hs
  linarith

private theorem pwTotalGe {k : ℕ} (hk : r ≤ (k : ℝ))
    (b : Basics d r p) (e : Exterior d r p)
    (base : ∃ w : Flow d r, Base p w) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ≤ pwTotal d r p k N := by
  obtain ⟨w,hw,he⟩ := base
  have h := pwLower hk b e w hw N hN
  simp only [he,pwAvg,mul_one] at h
  simpa only [one_mul,pwTotal] using (le_div_iff₀ (by positivity : 0 < (N : ℝ))).mp h

private def pwRaw (d : ℕ) (r : ℝ) (p : UnitInterval) (k : ℕ) : Prop :=
  ∀ s : Lattice d, ∃ C : ℝ, 0 < C ∧ ∀ u : Flow d r, Limited p u →
    ∀ x n, x ∈ box d n → ∀ E : Set (Mark d), ∃ B : ℝ, ∀ N : ℕ,
      (∑ y ∈ pwBall d k N, pwW r p n N x y E * site u (y + (x + s))) ≤
        C * ((N : ℝ)+1) * pwH p u n x E +
          pwTotal d r p k N * pwD (twoPoint r p) s + B

private theorem pwAbsorb {k : ℕ} (hk : r ≤ (k : ℝ))
    (hd : 6 < d) (b : Basics d r p) (e : Exterior d r p)
    (base : ∃ w : Flow d r, Base p w) (raw : pwRaw d r p k) : pwReverse d r p k := by
  intro δ hδ
  obtain ⟨s,hs⟩ := pwTiny hd b (half_pos hδ)
  obtain ⟨C,hC,h⟩ := raw s
  refine ⟨s,2*C,by positivity,?_⟩
  intro u hu x n hx E
  obtain ⟨B,hB⟩ := h u hu x n hx E
  obtain ⟨m,hm⟩ := exists_nat_gt (B / (δ/2))
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with N hn hN
  have hT := pwTotalGe hk b e base hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hH : 0 ≤ pwH p u n x E := by
    apply tsum_nonneg
    intro a
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg (hu.1.nonneg n a) (pwPos _)) _
  have err : B ≤ pwTotal d r p k N * (δ/2) :=
    (div_le_iff₀ (half_pos hδ)).mp
      (hm.le.trans ((show (m : ℝ) ≤ N by exact_mod_cast hn).trans hT))
  have h₁ := mul_le_mul_of_nonneg_left hs ((Nat.cast_nonneg N).trans hT)
  have h₂ := mul_le_mul_of_nonneg_right hN' (mul_nonneg hC.le hH)
  have h₃ : pwSize d r p k N = pwTotal d r p k N / N := by
    simp [pwSize,pwAvg,pwTotal]
  rw [h₃, pwMix, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < N)).mpr
  rw [add_mul,div_mul_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)]
  linarith only [err,h₁,h₂,hB N]

/- A fixed finite set I contains a walk from zero to the displacement.
Use its last contact with the selected short route. A clean configuration
has no disjoint connections from two box sites to the same translated point of I. -/

private def pwBlock (A : Set (Lattice d)) : Configuration d :=
  {e | ∀ z ∈ e, z ∈ A}

private theorem pwBlockEdge {A : Set (Lattice d)} {x y : Lattice d} (hx : x ∈ A)
    (hy : y ∈ A) : s(x,y) ∈ pwBlock A := by
  intro z hz
  rcases Sym2.mem_iff.mp hz with rfl|rfl
  · exact hx
  · exact hy

private def pwTranslate (u : Lattice d) (I : Sites d) : Set (Lattice d) :=
  {z | ∃ i ∈ I, z = u+i}

private def pwSpan (r : ℝ) (s : Lattice d) (I : Sites d) : Prop :=
  ∀ (u : Lattice d) (A : Set (Lattice d)), u ∈ A → u+s ∉ A →
    ∃ i ∈ I, u+i ∈ A ∧ connected r (pwBlock (insert (u+i) (pwTranslate u I \ A))) (u+i) (u+s)

private theorem pwSpanAux {k N : ℕ} (hk : r ≤ (k : ℝ)) {s : Lattice d}
    {ω : Configuration d} (hs : pwShort r ω 0 N s) (I : Sites d)
    (hi : pwBall d k N ⊆ I) : pwSpan r s I := by
  induction N generalizing s with
  | zero =>
    have he : (0 : Lattice d) = s := hs
    subst s
    exact fun u _ hu h => (h (by simpa)).elim
  | succ N ih =>
    obtain ⟨z,hz,he⟩ := hs
    have hs' : pwShort r ω 0 (N+1) s := ⟨z,hz,he⟩
    have sub : pwBall d k N ⊆ I := fun a ha => hi ((Set.Finite.mem_toFinset _).mpr
      (pwBoxMono (Nat.mul_le_mul_right k (Nat.le_succ N)) ((Set.Finite.mem_toFinset _).mp ha)))
    rcases he with rfl | he
    · exact ih hz sub
    intro u A hu hn
    have hm : u+s ∈ pwTranslate u I \ A := ⟨⟨s,hi (pwMem hk hs' le_rfl),rfl⟩,hn⟩
    have hd : euclideanNorm ((u+s)-(u+z)) ≤ r := by
      rw [add_sub_add_left_eq_sub]
      exact he.2.1
    have ne : u+z ≠ u+s := fun hh => he.1 (add_left_cancel hh)
    by_cases hb : u+z ∈ A
    · refine ⟨z,sub (pwMem hk hz le_rfl),hb,Relation.ReflTransGen.single ?_⟩
      exact ⟨ne,hd,pwBlockEdge (Set.mem_insert _ _) (Or.inr hm)⟩
    · obtain ⟨i,hi',ha,hc⟩ := ih hz sub u A hu hb
      exact ⟨i,hi',ha,Relation.ReflTransGen.tail hc
        ⟨ne,hd,pwBlockEdge (Or.inr ⟨⟨z,sub (pwMem hk hz le_rfl),rfl⟩,hb⟩) (Or.inr hm)⟩⟩

private theorem pwSpanExists {k : ℕ} (hk : r ≤ (k : ℝ))
    (b : Basics d r p) (s : Lattice d) : ∃ I : Sites d, pwSpan r s I := by
  have h : (pwCon r 0 s).Nonempty := by
    by_contra he
    have hp := b.tau s
    change 0 < mass p (pwCon r 0 s) at hp
    simp [Set.not_nonempty_iff_eq_empty.mp he,mass] at hp
  obtain ⟨ω,hω⟩ := h
  obtain ⟨N,hN⟩ := pwLen (show connected r ω 0 s from hω)
  exact ⟨_,pwSpanAux hk hN _ (Finset.Subset.refl _)⟩

private def pwClean (r : ℝ) (n : ℕ) (u : Lattice d) (I : Sites d) : Event d :=
  {ω | ∀ i ∈ I, ∀ a ∈ box d n, ∀ z ∈ box d n, ω ∉ pwVisits r a z (u+i)}

private theorem pwCleanOff {ω : Configuration d} {n : ℕ} {I : Sites d}
    {u : Lattice d} (hc : ω ∈ pwClean r n u I) {z : Lattice d}
    (hz : z ∈ pwTranslate u I) : z ∉ box d n := by
  rintro hm
  obtain ⟨i,hi,rfl⟩ := hz
  exact hc i hi _ hm _ hm (pwLift (pwConW r _ _) (pwConW r _ _) (Set.empty_subset _)
    (Set.empty_subset _) (by simp) Relation.ReflTransGen.refl Relation.ReflTransGen.refl)

private theorem pwOutside {ω : Configuration d} {n : ℕ} {x y : Lattice d}
    (h : connected r ω x y) :
    connected r (ω \ inner 0 n) x y ∨ ∃ q ∈ box d n, connected r ω x q := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail a y h he ih =>
    rcases ih with hp | hp
    · by_cases hi : s(a,y) ∈ inner 0 n
      · exact Or.inr ⟨a,(pwInnerEnds hi).1,h⟩
      · exact Or.inl (Relation.ReflTransGen.tail hp ⟨he.1,he.2.1,he.2.2,hi⟩)
    · exact Or.inr hp

private def pwNodes (x : Lattice d) (P : Configuration d) : Set (Lattice d) :=
  {z | z = x ∨ ∃ a ∈ P, z ∈ a}

private theorem pwNodesStart (x : Lattice d) (P : Configuration d) : x ∈ pwNodes x P :=
  Or.inl rfl

private theorem pwNodesEnd {x u : Lattice d} {P : Configuration d}
    (h : connected r P x u) : u ∈ pwNodes x P := by
  cases h with
  | refl => exact Or.inl rfl
  | tail _ he => exact Or.inr ⟨_,he.2.2,by simp⟩

private theorem pwGoodEnd {ω P : Configuration d} {x u y : Lattice d} {N n : ℕ}
    {I : Sites d} (hx : x ∈ box d n) (sub : P ⊆ ω) (hp : pwRoute r P x u N)
    (hc : ω ∈ pwClean r n u I) (hy : y ∈ pwTranslate u I) (hm : y ∈ pwNodes x P) :
    pwShort r P x N y ∧ connected r (P \ inner 0 n) y u := by
  obtain ⟨⟨s,t,hs,ht,hd,h,h'⟩,_⟩ := pwTouchSplit sub hp hm
  refine ⟨pwMono hs h, ?_⟩
  rcases pwOutside (n := n) (show connected r ↑t y u from h') with ht' | ⟨q,hq,hq'⟩
  · exact enlarge (Set.sdiff_subset_sdiff_left ht) ht'
  · obtain ⟨i,hi,rfl⟩ := hy
    exact (hc i hi x hx q hq ⟨s,t,hs.trans sub,ht.trans sub,hd,pwConnect h,hq'⟩).elim

/- Keep both sides of a cut internally unchanged and close crossing edges
in a finite neighborhood. Add all available connections on M. Only the gate
lies in both M and the retained side. Excursions through it add no interior
connections. Cleanness protects every old exterior connection between box sites. -/

private def pwLocal (r : ℝ) (S : Configuration d) (T : Set (Lattice d)) : Prop :=
  pwBlock T ⊆ S ∧ ∀ a, ∀ z ∈ T, euclideanNorm (z-a) ≤ r → s(a,z) ∈ S

private def pwEdit (S : Configuration d) (A M : Set (Lattice d)) (ω : Configuration d) :
    Configuration d :=
  (ω \ S) ∪ (ω ∩ (pwBlock A ∪ pwBlock Aᶜ)) ∪ pwBlock M

private theorem pwEditSame {S : Configuration d} {A M T : Set (Lattice d)}
    (hl : pwLocal r S T) (hm : M ⊆ T) (ω : Configuration d) :
    pwEdit S A M ω \ S = ω \ S := by
  ext e
  constructor
  · rintro ⟨((h | h) | h),he⟩
    · exact h
    · exact ⟨h.1,he⟩
    · exact (he (hl.1 (fun a ha => hm (h a ha)))).elim
  · exact fun h => ⟨Or.inl (Or.inl h), h.2⟩

private theorem pwEditRefill {S : Configuration d} {A M T : Set (Lattice d)}
    (hl : pwLocal r S T) (hm : M ⊆ T) {m : ℕ} (hs : S ⊆ inner 0 m)
    (c : Port d r m) (ω : Configuration d) :
    refill c (pwEdit S A M ω) = pwEdit S A M (refill c ω) := by
  ext e
  by_cases he : e ∈ inner (0 : Lattice d) m
  · simp [refill,pwEdit,he]
  · have he' : e ∉ S := fun h => he (hs h)
    have h' : e ∉ pwBlock M := fun h => he' (hl.1 (fun a ha => hm (h a ha)))
    simp [refill,pwEdit,he,he',h']
    exact fun h _ => h

private def pwClosed (r : ℝ) (ω : Configuration d) (C : Set (Lattice d)) : Prop :=
  ∀ a ∈ C, ∀ z, pwStep r ω a z → z ∈ C

private theorem pwClosedCluster (r : ℝ) (ω : Configuration d) (n : ℕ) :
    pwClosed r ω (pwCluster r n ω) := by
  rintro a ⟨q,hq,h⟩ z he
  exact ⟨q,hq,back (Relation.ReflTransGen.tail (back h) he)⟩

private theorem pwGateAt {C A M T : Set (Lattice d)} {S ω : Configuration d}
    {y : Lattice d} (hl : pwLocal r S T) (hc : pwClosed r ω C)
    (hac : A ⊆ C) (hd : C \ A ⊆ T) (hm : ∀ z ∈ A, z ∈ M → z = y)
    (a : Lattice d) (ha : a ∈ A) (z : Lattice d) (he : pwStep r (pwEdit S A M ω) a z)
    (ne : a ≠ y) : z ∈ A := by
  rcases he.2.2 with ((h|⟨_,h|h⟩)|h)
  · have hz := hc a (hac ha) z ⟨he.1,he.2.1,h.1⟩
    by_contra hn
    exact h.2 (hl.2 a z (hd ⟨hz,hn⟩) he.2.1)
  · exact h z (by simp)
  · exact (h a (by simp) ha).elim
  · exact (ne (hm a ha (h a (by simp)))).elim

private theorem pwDrop {ω S : Configuration d} {M A : Set (Lattice d)}
    {x z y : Lattice d} {F : Configuration d}
    (hm : ∀ a ∈ A, a ∈ M → a = y) (hx : x ∈ A)
    (hg : ∀ a ∈ A, ∀ t, pwStep r (pwEdit S A M ω) a t → a ≠ y → t ∈ A)
    (h : connected r (pwEdit S A M ω \ F) x z) :
    (z ∈ A → connected r (ω \ F) x z) ∧ (z ∉ A → connected r (ω \ F) x y) := by
  induction h with
  | refl => exact ⟨fun _ => Relation.ReflTransGen.refl,fun hn => (hn hx).elim⟩
  | @tail a z _ he ih =>
    have step : pwStep r (pwEdit S A M ω) a z := ⟨he.1,he.2.1,he.2.2.1⟩
    by_cases ha : a ∈ A
    · constructor
      · intro hz
        have ho : s(a,z) ∈ ω := by
          rcases step.2.2 with ((h|h)|h)
          · exact h.1
          · exact h.1
          · exact (he.1 ((hm a ha (h a (by simp))).trans (hm z hz (h z (by simp))).symm)).elim
        exact Relation.ReflTransGen.tail (ih.1 ha) ⟨he.1,he.2.1,ho,he.2.2.2⟩
      · intro hz
        have heq : a = y := by by_contra hn; exact hz (hg _ ha _ step hn)
        exact heq ▸ ih.1 ha
    · refine ⟨fun hz => ?_, fun _ => ih.2 ha⟩
      have hs : pwStep r (pwEdit S A M ω) z a :=
        ⟨he.1.symm,by rw [reverse_distance]; exact he.2.1,by rw [Sym2.eq_swap]; exact step.2.2⟩
      have heq : z = y := by by_contra hn; exact ha (hg _ hz _ hs hn)
      rw [heq]
      exact ih.2 ha

private theorem pwProtect {ω S : Configuration d} {A M : Set (Lattice d)}
    {x z u : Lattice d} {n : ℕ} {I : Sites d}
    (hc : ω ∈ pwClean r n u I) (hx : x ∈ box d n) (hz : z ∈ box d n)
    (ha : pwCluster r n ω \ A ⊆ pwTranslate u I)
    (h : connected r (ω \ inner 0 n) x z) :
    connected r (pwEdit S A M ω \ inner 0 n) x z := by
  obtain ⟨N,hN⟩ := pwLen h
  obtain ⟨P,hP,hp⟩ := pwThin hN
  have sub : P ⊆ ω := hP.trans Set.sdiff_subset
  refine enlarge ?_ (pwConnect hp.1)
  intro e he
  refine ⟨Or.inl (Or.inr ⟨sub he,Or.inl ?_⟩),(hP he).2⟩
  intro a he'
  have hm := (pwTouchSplit sub hp (a := a) (Or.inr ⟨e,he,he'⟩)).2
  by_contra hn
  obtain ⟨i,hi,eq⟩ := ha ⟨⟨x,hx,back hm⟩,hn⟩
  exact hc i hi x hx z hz (eq ▸ pwRouteVisit sub hp he he')

/- C is the union of ordinary clusters meeting the box. Keep the vertices V
of a short route and remove from C only the translated points outside V.
Joining at the last contact with V gives a gate within N steps of x and
preserves the mark read from the route endpoint. -/

private theorem pwCutAfter {ω S : Configuration d} {A M : Set (Lattice d)}
    {x y u w : Lattice d} {n : ℕ} {I : Sites d}
    (hc : ω ∈ pwClean r n u I) (hx : x ∈ box d n)
    (ha : pwCluster r n ω \ A ⊆ pwTranslate u I)
    (hm : ∀ a ∈ A, a ∈ M → a = y)
    (hg : ∀ a ∈ A, ∀ t, pwStep r (pwEdit S A M ω) a t → a ≠ y → t ∈ A)
    (hw : w ∉ A) (hwy : connected r (pwEdit S A M ω \ inner 0 n) w y)
    {P : Configuration d} (hP : P ⊆ ω) (hP' : P ⊆ pwEdit S A M ω)
    (hu : connected r P x u) (hyu : connected r (P \ inner 0 n) y u) :
    readCut r n (w, pwEdit S A M ω) = readCut r n (u,ω) := by
  have all : box d n ⊆ A := by
    intro a h
    by_contra h'
    exact pwCleanOff hc (ha ⟨⟨a,h,Relation.ReflTransGen.refl⟩,h'⟩) h
  have old : P \ inner 0 n ⊆ ω \ inner 0 n := fun _ h => ⟨hP h.1,h.2⟩
  have new : P \ inner 0 n ⊆ pwEdit S A M ω \ inner 0 n := fun _ h => ⟨hP' h.1,h.2⟩
  apply Prod.ext
  · ext ab
    constructor
    · rintro ⟨ha,hb,h⟩
      exact ⟨ha,hb,(pwDrop hm (all ha) hg h).1 (all hb)⟩
    · rintro ⟨ha',hb,h⟩
      exact ⟨ha',hb,pwProtect hc ha' hb ha h⟩
  · ext a
    constructor
    · rintro ⟨ha',h⟩
      have h' := (pwDrop hm (all ha') hg (back h)).2 hw
      exact ⟨ha',back (Relation.ReflTransGen.trans h' (enlarge old hyu))⟩
    · rintro ⟨ha',h⟩
      obtain ⟨q,hq,_,huq⟩ := pwLast hx rfl
        (show readCut r n (u,P) = readCut r n (u,P) from rfl) hu
      have hqa := Relation.ReflTransGen.trans (enlarge old huq)
        (show connected r (ω \ inner 0 n) u a from h)
      exact ⟨ha', Relation.ReflTransGen.trans hwy
        (Relation.ReflTransGen.trans (enlarge new hyu)
          (Relation.ReflTransGen.trans (back (enlarge new huq)) (pwProtect hc hq ha' ha hqa)))⟩

private def pwAvoid (r : ℝ) (ω : Configuration d) (C : Set (Lattice d))
    (t w : Lattice d) : Prop :=
  t ∉ C ∧ connected r (ω ∩ pwBlock Cᶜ) t w

private def pwFinal (r : ℝ) (ω : Configuration d) (x w z : Lattice d)
    (n N : ℕ) (E : Set (Mark d)) : Prop :=
  connected r ω x w ∧ readCut r n (w,ω) ∈ E ∧ pwShort r ω x N z ∧ pwGate r ω x w z

set_option maxHeartbeats 800000 in
private theorem pwPerform {ω S : Configuration d} {n N : ℕ} {x u w s : Lattice d}
    {E : Set (Mark d)} {I : Sites d} (hx : x ∈ box d n) (hs : pwSpan r s I)
    (hl : pwLocal r S (pwTranslate u I))
    (hp : pwShort r ω x N u) (hc : ω ∈ pwClean r n u I)
    (he : readCut r n (u,ω) ∈ E) (ht : pwAvoid r ω (pwCluster r n ω) (u+s) w) :
    ∃ i ∈ I, ∃ A M : Set (Lattice d), M ⊆ pwTranslate u I ∧
      pwFinal r (pwEdit S A M ω) x w (u+i) n N E := by
  obtain ⟨P,hP,route⟩ := pwThin hp
  let C := pwCluster r n ω
  let V := pwNodes x P
  let T := pwTranslate u I
  let A := C \ (T \ V)
  have sub : V ⊆ C := fun a ha => ⟨x,hx,back (pwTouchSplit hP route ha).2⟩
  have inside : V ⊆ A := fun a ha => ⟨sub ha,fun h => h.2 ha⟩
  have hx' : x ∈ A := inside (pwNodesStart _ _)
  have hu : u ∈ V := pwNodesEnd (pwConnect route.1)
  have hd : C \ A ⊆ T := by
    intro a ha
    by_contra hh
    exact ha.2 ⟨ha.1,fun h => hh h.1⟩
  obtain ⟨i,hi,hy,hyt⟩ := hs u V hu (fun h => ht.1 (sub h))
  let y := u+i
  let M := insert y (T \ V)
  have hm : M ⊆ T := by
    rintro a (rfl | h)
    · exact ⟨i,hi,rfl⟩
    · exact h.1
  have meet : ∀ a ∈ A, a ∈ M → a = y := by
    rintro a ha (h | h)
    · exact h
    · exact (ha.2 h).elim
  let Ψ := pwEdit S A M ω
  have keep : P ⊆ Ψ := by
    intro e ha
    exact Or.inl (Or.inr ⟨hP ha,Or.inl (fun z hz => inside (Or.inr ⟨e,ha,hz⟩))⟩)
  have gate := pwGateAt hl (pwClosedCluster r ω n) (show A ⊆ C from Set.sdiff_subset) hd meet
  have hq : box d n ⊆ C := fun a ha => ⟨a,ha,Relation.ReflTransGen.refl⟩
  have hw : w ∉ C := by
    apply pwStay (A := Cᶜ) ht.1 _ ht.2
    intro a _ z h
    exact h.2.2.2 z (by simp)
  have h₁ : pwBlock M ⊆ Ψ \ inner 0 n := by
    intro a ha
    refine ⟨Or.inr ha,?_⟩
    rintro ⟨v,hv,z,hz,rfl⟩
    exact pwCleanOff hc (hm (ha v (by simp))) hv
  have h₂ : ω ∩ pwBlock Cᶜ ⊆ Ψ \ inner 0 n := by
    intro a ha
    refine ⟨Or.inl (Or.inr ⟨ha.1,Or.inr (fun z hz h => ha.2 z hz h.1)⟩),?_⟩
    rintro ⟨v,hv,z,hz,rfl⟩
    exact ha.2 v (by simp) (hq hv)
  have hyw : connected r (Ψ \ inner 0 n) y w :=
    Relation.ReflTransGen.trans (enlarge h₁ hyt) (enlarge h₂ ht.2)
  have hw' : w ∉ A := fun h => hw h.1
  obtain ⟨hxy,hyu⟩ := pwGoodEnd hx hP route hc (show y ∈ T from ⟨i,hi,rfl⟩) hy
  have eq := pwCutAfter hc hx hd meet gate hw' (back hyw) hP keep (pwConnect route.1) hyu
  refine ⟨i,hi,A,M,hm,?_,?_,pwMono keep hxy,A,hx',hw',gate⟩
  · exact Relation.ReflTransGen.trans (enlarge keep (pwConnect hxy)) (enlarge Set.sdiff_subset hyw)
  · rw [eq]
    exact he

/- Bound the cost of allowing arbitrary edits on a finite support by
conditioning on one bit at a time. No measurable choice of an edit is needed. -/

private def pwAvail (S : Configuration d) (E : Event d) : Event d :=
  {ω | ∃ ξ ∈ E, ξ \ S = ω \ S}

private theorem pwAvailRead {S B : Configuration d} {E : Event d}
    (hr : readsOnly B E) : readsOnly B (pwAvail S E) := by
  have imp : ∀ ω ω', ω ∩ B = ω' ∩ B → ω ∈ pwAvail S E → ω' ∈ pwAvail S E := by
    rintro ω ω' he ⟨ξ,hξ,hs⟩
    refine ⟨(ξ ∩ S) ∪ (ω' \ S),(hr _ _ ?_).mp hξ,?_⟩
    · ext a
      by_cases ha : a ∈ S
      · simp [ha]
      · have hi : a ∈ ξ ↔ a ∈ ω := by simpa [ha] using Set.ext_iff.mp hs a
        simpa [ha,hi] using Set.ext_iff.mp he a
    · ext a
      by_cases ha : a ∈ S <;> simp [ha]
  exact fun ω ω' h => ⟨imp _ _ h,imp _ _ h.symm⟩

private def pwCost (p : UnitInterval) : ℝ := 1 / (p : ℝ) + 1 / (1 - (p : ℝ))

private theorem pwCostPos (b : Basics d r p) : 0 < pwCost p := by
  have h := b.param.1
  have h' := sub_pos.mpr b.param.2
  unfold pwCost
  positivity

private theorem pwBitPay (b : Basics d r p) {B : Configuration d} (hb : B.Finite)
    {E : Event d} (hr : readsOnly B E) (a : Bond d) :
    mass p (pwAvail {a} E) ≤ pwCost p * mass p E := by
  classical
  let F : Event d := {ω | a ∈ ω}
  let U : Event d := {ω | insert a ω ∈ E}
  let V : Event d := {ω | ω \ {a} ∈ E}
  have hu : readsOnly B U := by
    intro ω ω' he
    apply hr
    ext z
    by_cases hz : z = a
    · simp [hz]
    · simpa [hz] using Set.ext_iff.mp he z
  have hv : readsOnly B V := by
    intro ω ω' he
    apply hr
    ext z
    by_cases hz : z = a
    · simp [hz]
    · simpa [hz] using Set.ext_iff.mp he z
  have hf : readsOnly {a} F := by
    intro ω ω' he
    simpa [F] using Set.ext_iff.mp he a
  have hf' : readsOnly {a} Fᶜ := fun ω ω' h => not_congr (hf ω ω' h)
  have hu' : readsOnly ({a} : Configuration d)ᶜ U := by
    intro ω ω' he
    have eq : insert a ω = insert a ω' := by
      ext z
      by_cases hz : z = a
      · simp [hz]
      · simpa [hz] using Set.ext_iff.mp he z
    change insert a ω ∈ E ↔ insert a ω' ∈ E
    rw [eq]
  have hv' : readsOnly ({a} : Configuration d)ᶜ V := fun ω ω' h => by
    change ω \ {a} ∈ E ↔ ω' \ {a} ∈ E
    rw [show ω \ {a} = ω' \ {a} from h]
  have mf := pwCylinder b (Set.finite_singleton a) hf
  have ep : mass p F = (p : ℝ) := by
    simpa [F] using b.bits {a} ∅ (by simp)
  have ep' : mass p Fᶜ = 1 - (p : ℝ) := by
    have eq : Fᶜ = {ω : Configuration d | (↑(∅ : Finset (Bond d)) : Configuration d) ⊆ ω ∧
        Disjoint (↑({a} : Finset (Bond d)) : Configuration d) ω} := by
      ext ω
      simp [F]
    rw [eq,b.bits _ _ (by simp)]
    simp
  have payU : mass p U ≤ 1 / (p : ℝ) * mass p E := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ b.param.1,mul_comm,← ep,
      ← b.indep _ _ _ mf (pwCylinder b hb hu) hf hu']
    refine pwMassMono ?_
    rintro ω ⟨ha,h⟩
    change insert a ω ∈ E at h
    rwa [Set.insert_eq_of_mem (show a ∈ ω from ha)] at h
  have payV : mass p V ≤ 1 / (1 - (p : ℝ)) * mass p E := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (sub_pos.mpr b.param.2),mul_comm,← ep',
      ← b.indep _ _ _ mf.compl (pwCylinder b hb hv) hf' hv']
    refine pwMassMono ?_
    rintro ω ⟨ha,h⟩
    have eq : ω \ {a} = ω := by
      ext z
      by_cases hz : z = a
      · simp [hz,show a ∉ ω from ha]
      · simp [hz]
    change ω \ {a} ∈ E at h
    rwa [eq] at h
  rw [pwCost,add_mul]
  refine (pwMassMono ?_).trans ((pwUnion p U V).trans (add_le_add payU payV))
  rintro ω ⟨ξ,hξ,he⟩
  by_cases h : a ∈ ξ
  · left
    have eq : insert a ω = ξ := by
      ext z
      by_cases hz : z = a
      · simp [hz,h]
      · simpa [hz] using (Set.ext_iff.mp he z).symm
    change insert a ω ∈ E
    rwa [eq]
  · right
    have eq : ξ \ {a} = ξ := by
      ext z
      by_cases hz : z = a <;> simp [hz,h]
    change ω \ {a} ∈ E
    rwa [← he,eq]

private theorem pwPay (b : Basics d r p) {B : Configuration d} (hb : B.Finite)
    {E : Event d} (hr : readsOnly B E) (S : Finset (Bond d)) :
    mass p (pwAvail ↑S E) ≤ pwCost p ^ S.card * mass p E := by
  classical
  induction S using Finset.induction_on generalizing E with
  | empty =>
    simp [pwAvail]
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha,pow_succ,mul_assoc]
    refine le_trans (pwMassMono ?_)
      ((ih (pwAvailRead (S := {a}) hr)).trans (mul_le_mul_of_nonneg_left
        (pwBitPay b hb hr a) (pow_nonneg (pwCostPos b).le _)))
    rintro ω ⟨ξ,hξ,he⟩
    let T := (ξ ∩ (↑S : Configuration d)) ∪ (ω \ ↑S)
    refine ⟨T,⟨ξ,hξ,?_⟩,?_⟩
    · ext z
      by_cases hz : z = a
      · simp [hz]
      by_cases hs : z ∈ S
      · simp [T,hs,hz]
      · simpa [T,hz,hs] using Set.ext_iff.mp he z
    · ext z
      by_cases hs : z ∈ S <;> simp [T,hs]

/- Choose a translate of a fixed support covering all relevant edited bonds. -/

private theorem pwBig (s : Sites d) : ∀ᶠ m in atTop,
    (↑s : Set (Lattice d)) ⊆ box d m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    obtain ⟨n,hn⟩ := pwInBox a
    filter_upwards [ih,eventually_ge_atTop n] with m hm h
    rw [Finset.coe_insert]
    exact Set.insert_subset (pwBoxMono h hn) hm

private theorem pwBigInner (s : Finset (Bond d)) :
    ∀ᶠ m in atTop, (↑s : Configuration d) ⊆ inner 0 m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    induction a using Sym2.ind with
    | _ x y =>
      obtain ⟨n,hn⟩ := pwInBox x
      obtain ⟨l,hl⟩ := pwInBox y
      filter_upwards [ih,eventually_ge_atTop n,eventually_ge_atTop l] with m hm h h'
      rw [Finset.coe_insert]
      exact Set.insert_subset (pwInside (pwBoxMono h hn) (pwBoxMono h' hl)) hm

private theorem pwChooseLocal {k : ℕ} (hk : r ≤ (k : ℝ)) (I : Sites d) :
    ∃ (J : ℕ) (S : Lattice d → Finset (Bond d)), ∀ u, (S u).card = J ∧
      pwLocal r ↑(S u) (pwTranslate u I) := by
  classical
  obtain ⟨n,hn⟩ := (pwBig I).exists
  let F := (pwInnerFin d (n+k)).toFinset
  let g := fun (u : Lattice d) => Sym2.map (fun a => u + a)
  have hg : ∀ u, Function.Injective (g u) := by
    intro u
    apply Function.LeftInverse.injective (g := g (-u))
    intro a
    induction a using Sym2.ind with
    | _ x y => simp [g]
  refine ⟨F.card,fun u => F.image (g u),fun u => ⟨Finset.card_image_of_injective F (hg u),?_⟩⟩
  have h : ∀ x y : Lattice d, x-u ∈ box d (n+k) → y-u ∈ box d (n+k) →
      s(x,y) ∈ F.image (g u) := by
    intro x y hx hy
    exact Finset.mem_image.mpr ⟨s(x-u,y-u),(Set.Finite.mem_toFinset _).mpr
      (pwInside hx hy), by simp [g]⟩
  have inside : ∀ a ∈ pwTranslate u I, a-u ∈ box d n := by
    rintro a ⟨i,hi,rfl⟩
    simpa using hn hi
  constructor
  · intro a
    induction a using Sym2.ind with
    | _ x y =>
      intro ha
      exact h x y (pwBoxMono (Nat.le_add_right _ _) (inside _ (ha x (by simp))))
        (pwBoxMono (Nat.le_add_right _ _) (inside _ (ha y (by simp))))
  · intro a z hz hd
    apply h
    · apply pwStepBox hk (inside z hz)
      rw [sub_sub_sub_cancel_right, reverse_distance]
      exact hd
    · exact pwBoxMono (Nat.le_add_right _ _) (inside z hz)

private theorem pwOutRead {m : ℕ} (c : Port d r m) (n N : ℕ)
    (x i y : Lattice d) (E : Set (Mark d)) :
    readsOnly (inner 0 m) (pwOut c n N x i y E) := by
  intro ω ω' he
  have he' : refill c ω = refill c ω' := by unfold refill; rw [he]
  simp only [pwOut,pwOutput,pwTarget,pwRead,Set.mem_ofPred_eq,Set.mem_inter_iff,he']

private def pwTry {m : ℕ} (c : Port d r m) (n N : ℕ) (x y s : Lattice d)
    (I : Sites d) (E : Set (Mark d)) : Event d :=
  {ω | let ξ := refill c ω
       pwShort r ξ x N (x+y) ∧ ξ ∈ pwClean r n (x+y) I ∧
       readCut r n (x+y,ξ) ∈ E ∧ pwAvoid r ξ (pwCluster r n ξ) (x+y+s) (realize c).1}

private theorem pwTryPay (b : Basics d r p) {m n N : ℕ} {x y s : Lattice d}
    {I : Sites d} {E : Set (Mark d)} (hx : x ∈ box d n) (hs : pwSpan r s I)
    {S : Finset (Bond d)} (hl : pwLocal r ↑S (pwTranslate (x+y) I))
    (hm : (↑S : Configuration d) ⊆ inner 0 m) (c : Port d r m) :
    mass p (pwTry c n N x y s I E) ≤ ∑ i ∈ I,
      pwCost p ^ S.card * mass p (pwOut c n N x i y E) := by
  refine le_trans (pwCover p _ I (fun i => pwAvail ↑S (pwOut c n N x i y E)) ?_)
    (Finset.sum_le_sum fun i _ => pwPay b (pwInnerFin d m) (pwOutRead _ _ _ _ _ _ _) S)
  rintro ω ⟨hp,hc,he,ht⟩
  obtain ⟨i,hi,A,M,hM,h⟩ := pwPerform hx hs hl hp hc he ht
  refine ⟨i,hi,pwEdit ↑S A M ω,?_,pwEditSame hl hM ω⟩
  have hf : pwFinal r (refill c (pwEdit ↑S A M ω)) x (realize c).1 (x+y+i) n N E := by
    rw [pwEditRefill hl hM hm]
    exact h
  exact ⟨⟨hf.1,hf.2.1⟩,hf.2.2⟩

/- The ordinary probability of leaving a growing box tends to zero.
A path in a refill that touches a forbidden set splits at a visited vertex.
Its prefix either gives an ordinary connection or escapes a smaller box. -/

private def pwEscape (r : ℝ) (x : Lattice d) (j : ℕ) : Event d :=
  {ω | ∃ z, connected r ω x z ∧ z ∉ box d j}

private theorem pwEscapeW (r : ℝ) (x : Lattice d) (j : ℕ) :
    witnessed (pwEscape r x j) := by
  intro ω
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨s,hs,hz'⟩ := finite_path hz
    exact ⟨s,hs,z,hz',h⟩
  · rintro ⟨s,hs,z,hz,h⟩
    exact ⟨z,enlarge hs hz,h⟩

private theorem pwEscapeLim (b : Basics d r p) (x : Lattice d) :
    Tendsto (fun j => mass p (pwEscape r x j)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (bondLaw d p) := by unfold bondLaw; infer_instance
  have anti : Antitone (pwEscape r x) := by
    intro i j le ω h
    obtain ⟨z,hz,hn⟩ := h
    exact ⟨z,hz,fun hi => hn (pwBoxMono le hi)⟩
  have h := tendsto_measure_iInter_atTop (μ := bondLaw d p)
    (fun j => (b.meas _ (pwEscapeW r x j)).nullMeasurableSet) anti
    ⟨0,measure_ne_top _ _⟩
  have he : bondLaw d p (⋂ j, pwEscape r x j) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (b.finite x))
    intro ω h' hω
    obtain ⟨j,hj⟩ := (pwBig hω.toFinset).exists
    obtain ⟨z,hz,hn⟩ := Set.mem_iInter.mp h' j
    exact hn (hj ((Set.Finite.mem_toFinset _).mpr hz))
  rw [he] at h
  have ht := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp h
  rw [ENNReal.toReal_zero] at ht
  exact ht

private theorem pwOrW {E G : Event d} (he : witnessed E) (hg : witnessed G) :
    witnessed (E ∪ G) := by
  intro ω
  constructor
  · rintro (h|h)
    · obtain ⟨s,hs,h'⟩ := (he ω).mp h
      exact ⟨s,hs,Or.inl h'⟩
    · obtain ⟨s,hs,h'⟩ := (hg ω).mp h
      exact ⟨s,hs,Or.inr h'⟩
  · rintro ⟨s,hs,h|h⟩
    · exact Or.inl ((he ω).mpr ⟨s,hs,h⟩)
    · exact Or.inr ((hg ω).mpr ⟨s,hs,h⟩)

private theorem pwPrefix {k j m : ℕ} (hk : r ≤ (k : ℝ)) (hm : j+k ≤ m)
    {c : Port d r m} {ω P : Configuration d} {x v : Lattice d}
    (sub : P ⊆ refill c ω) (h : connected r P x v) :
    P ∩ ω ∈ pwCon r x v ∪ pwEscape r x j := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail a v _ he ih =>
    rcases ih with ha|ha
    · by_cases h : a ∈ box d j
      · have hv := pwBoxMono hm (pwStepBox hk h he.2.1)
        have hi := pwInside (pwBoxMono ((Nat.le_add_right j k).trans hm) h) hv
        have ho : s(a,v) ∈ ω := by
          rcases sub he.2.2 with h'|h'
          · exact (h'.2 hi).elim
          · exact h'.1
        exact Or.inl (Relation.ReflTransGen.tail ha ⟨he.1,he.2.1,he.2.2,ho⟩)
      · exact Or.inr ⟨a,ha,h⟩
    · exact Or.inr ha

private def pwSafe {m : ℕ} (c : Port d r m) (t : Lattice d) (C : Sites d) : Event d :=
  {ω | pwAvoid r (refill c ω) ↑C t (realize c).1}

private theorem pwLost {k j m : ℕ} (hk : r ≤ (k : ℝ)) (hm : j+k ≤ m)
    (c : Port d r m) (t : Lattice d) (C : Sites d) (ω : Configuration d)
    (h : ω ∈ pwTarget c t) (hn : ω ∉ pwSafe c t C) :
    ∃ v ∈ C, ω ∈ apartBits (pwCon r t v ∪ pwEscape r t j) (pwTarget c v) := by
  obtain ⟨N,hN⟩ := pwLen (show connected r (refill c ω) t (realize c).1 from h)
  obtain ⟨P,hP,hp⟩ := pwThin hN
  have ex : ∃ a ∈ pwNodes t P, a ∈ C := by
    by_contra none
    apply hn
    refine ⟨fun ht => none ⟨t,pwNodesStart _ _,ht⟩,enlarge ?_ (pwConnect hp.1)⟩
    exact fun e he => ⟨hP he,fun v hv h => none ⟨v,Or.inr ⟨e,he,hv⟩,h⟩⟩
  obtain ⟨v,hv,hC⟩ := ex
  obtain ⟨⟨s,u,hs,hu,hd,hs',hu'⟩,_⟩ := pwTouchSplit hP hp hv
  have sub : (↑u : Configuration d) ∩ ω ∈ pwTarget c v := by
    refine enlarge ?_ (show connected r ↑u v (realize c).1 from hu')
    intro a ha
    rcases hP (hu ha) with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨⟨ha,h'.1⟩,h'.2⟩
  have dis : Disjoint ((↑s : Configuration d) ∩ ω) ((↑u : Configuration d) ∩ ω) :=
    Set.disjoint_left.mpr fun _ ha hb => Finset.disjoint_left.mp hd ha.1 hb.1
  exact ⟨v,hC,pwLift (pwOrW (pwConW r t v) (pwEscapeW r t j)) (pwTargetW c v)
    Set.inter_subset_right Set.inter_subset_right dis
    (pwPrefix hk hm (hs.trans hP) (pwConnect hs')) sub⟩

private theorem pwSafeBound {k j m : ℕ} (hk : r ≤ (k : ℝ)) (hm : j+k ≤ m)
    (b : Basics d r p) (c : Port d r m) (t : Lattice d) (C : Sites d) :
    testHit p c {t} ≤ mass p (pwSafe c t C) +
      ∑ v ∈ C, (twoPoint r p (t-v) + mass p (pwEscape r t j)) * testHit p c {v} := by
  rw [← pwTargetMass]
  have h : pwTarget c t ⊆ pwSafe c t C ∪ (pwTarget c t \ pwSafe c t C) :=
    fun _ h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩
  refine (pwMassMono h).trans ((pwUnion p _ _).trans (add_le_add le_rfl ?_))
  refine (pwCover p _ C _ (fun ω h => pwLost hk hm c t C ω h.1 h.2)).trans ?_
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← pwTargetMass]
  refine (b.bk _ _ (pwOrW (pwConW r t v) (pwEscapeW r t j)) (pwTargetW c v)).trans
    (mul_le_mul_of_nonneg_right ((pwUnion p _ _).trans ?_) (pwPos _))
  rw [pwConMass b, ← neg_sub t v, b.diag.even]

/- The exact union C and all ordinary tests are determined by the bits
incident to C. An avoiding path reads only the complementary bits. -/

private def pwAgree (r : ℝ) (C : Set (Lattice d)) (ω ξ : Configuration d) : Prop :=
  ∀ a ∈ C, ∀ z, euclideanNorm (z-a) ≤ r → (s(a,z) ∈ ω ↔ s(a,z) ∈ ξ)

private theorem pwFlip {C : Set (Lattice d)} {ω ξ : Configuration d}
    (h : pwAgree r C ω ξ) : pwAgree r C ξ ω :=
  fun a ha z hz => (h a ha z hz).symm

private theorem pwClosedEq {C : Set (Lattice d)} {ω ξ : Configuration d}
    (h : pwAgree r C ω ξ) (hc : pwClosed r ω C) : pwClosed r ξ C :=
  fun a ha z hz => hc a ha z ⟨hz.1,hz.2.1,(h a ha z hz.2.1).mpr hz.2.2⟩

private theorem pwRestrict {C : Set (Lattice d)} {ω ξ P : Configuration d}
    {x z : Lattice d} (h : pwAgree r C ω ξ) (hc : pwClosed r ω C)
    (hx : x ∈ C) (sub : P ⊆ ω) (hp : connected r P x z) :
    connected r (P ∩ ξ) x z := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a z hp he ih =>
    have ha := pwStay hx hc (enlarge sub hp)
    exact Relation.ReflTransGen.tail ih
      ⟨he.1,he.2.1,he.2.2,(h a ha z he.2.1).mp (sub he.2.2)⟩

private theorem pwKeepShort {C : Set (Lattice d)} {ω ξ : Configuration d}
    {x z : Lattice d} {N : ℕ} (h : pwAgree r C ω ξ) (hc : pwClosed r ω C)
    (hx : x ∈ C) (hp : pwShort r ω x N z) :
    pwShort r ξ x N z := by
  induction N generalizing z with
  | zero => exact hp
  | succ N ih =>
    obtain ⟨a,ha,he⟩ := hp
    have hm := pwStay hx hc (pwConnect ha)
    refine ⟨a,ih ha,he.imp_right ?_⟩
    exact fun hz => ⟨hz.1,hz.2.1,(h a hm z hz.2.1).mp hz.2.2⟩

private theorem pwKeepVisit {C : Set (Lattice d)} {ω ξ : Configuration d}
    {x z v : Lattice d} (h : pwAgree r C ω ξ) (hc : pwClosed r ω C)
    (hx : x ∈ C) (hz : z ∈ C) (hp : ω ∈ pwVisits r x z v) :
    ξ ∈ pwVisits r x z v := by
  obtain ⟨s,t,hs,ht,hd,h₁,h₂⟩ := hp
  have dis : Disjoint ((↑s : Configuration d) ∩ ξ) ((↑t : Configuration d) ∩ ξ) :=
    Set.disjoint_left.mpr fun _ ha hb => Finset.disjoint_left.mp hd ha.1 hb.1
  exact pwLift (pwConW r x v) (pwConW r v z) Set.inter_subset_right Set.inter_subset_right dis
    (pwRestrict h hc hx hs h₁) (back (pwRestrict h hc hz ht (back h₂)))

private theorem pwKeepCut {C : Set (Lattice d)} {ω ξ : Configuration d} {n : ℕ}
    (h : pwAgree r C ω ξ) (hc : pwClosed r ω C) (hq : box d n ⊆ C) (u : Lattice d) :
    readCut r n (u,ω) = readCut r n (u,ξ) := by
  have aux : ∀ {P Q}, pwAgree r C P Q → pwClosed r P C →
      ∀ a ∈ box d n, ∀ z, connected r (P \ inner 0 n) a z →
        connected r (Q \ inner 0 n) a z := by
    intro P Q ag cl a ha z hp
    refine enlarge ?_ (pwRestrict ag cl (hq ha) Set.sdiff_subset hp)
    exact fun _ ht => ⟨ht.2,ht.1.2⟩
  have h₁ := aux h hc
  have h₂ := aux (pwFlip h) (pwClosedEq h hc)
  apply Prod.ext
  · ext z
    constructor
    · rintro ⟨ha,hb,hz⟩
      exact ⟨ha,hb,h₁ _ ha _ hz⟩
    · rintro ⟨ha,hb,hz⟩
      exact ⟨ha,hb,h₂ _ ha _ hz⟩
  · ext z
    constructor
    · rintro ⟨ha,hz⟩
      exact ⟨ha,back (h₁ _ ha _ (back hz))⟩
    · rintro ⟨ha,hz⟩
      exact ⟨ha,back (h₂ _ ha _ (back hz))⟩

private def pwData (r : ℝ) (n N : ℕ) (x y : Lattice d)
    (I : Sites d) (E : Set (Mark d)) : Event d :=
  {ω | pwShort r ω x N (x+y) ∧ ω ∈ pwClean r n (x+y) I ∧ readCut r n (x+y,ω) ∈ E}

private def pwHist (r : ℝ) (n N : ℕ) (x y : Lattice d)
    (I : Sites d) (E : Set (Mark d)) (C : Sites d) : Event d :=
  {ω | ω ∈ pwData r n N x y I E ∧ pwCluster r n ω = ↑C}

private theorem pwTransfer {n N : ℕ} {x y : Lattice d} {I C : Sites d}
    {E : Set (Mark d)} (hx : x ∈ box d n) {ω ξ : Configuration d}
    (h : pwAgree r ↑C ω ξ) (ho : ω ∈ pwHist r n N x y I E C) :
    ξ ∈ pwHist r n N x y I E C := by
  obtain ⟨⟨hp,hg,he⟩,eq⟩ := ho
  have hc : pwClosed r ω ↑C := eq ▸ pwClosedCluster r ω n
  have hq : box d n ⊆ (↑C : Set (Lattice d)) := by
    rw [← eq]
    exact fun a ha => ⟨a,ha,Relation.ReflTransGen.refl⟩
  have hc' := pwClosedEq h hc
  refine ⟨⟨pwKeepShort h hc (hq hx) hp,?_,?_⟩,?_⟩
  · intro i hi a ha z hz bad
    exact hg i hi a ha z hz (pwKeepVisit (pwFlip h) hc' (hq ha) (hq hz) bad)
  · rwa [← pwKeepCut h hc hq]
  · ext z
    constructor
    · rintro ⟨a,ha,hz⟩
      exact pwStay (hq ha) hc' (back hz)
    · intro hz
      rw [← eq] at hz
      obtain ⟨a,ha,hz⟩ := hz
      exact ⟨a,ha,back (enlarge Set.inter_subset_right
        (pwRestrict h hc (hq ha) (Set.Subset.refl _) (back hz)))⟩

private theorem pwNearEq {k l : ℕ} (hk : r ≤ (k : ℝ)) {C : Sites d}
    (hl : (↑C : Set (Lattice d)) ⊆ box d l) {ω ξ : Configuration d}
    (he : ω ∩ inner 0 (l+k) = ξ ∩ inner 0 (l+k)) : pwAgree r ↑C ω ξ := by
  intro a ha z hz
  have hi := pwInside (pwBoxMono (Nat.le_add_right l k) (hl ha)) (pwStepBox hk (hl ha) hz)
  simpa [hi] using Set.ext_iff.mp he s(a,z)

private theorem pwHistMeas {k : ℕ} (hk : r ≤ (k : ℝ)) (b : Basics d r p)
    {n N : ℕ} {x y : Lattice d} {I C : Sites d}
    {E : Set (Mark d)} (hx : x ∈ box d n) :
    MeasurableSet (pwHist r n N x y I E C) := by
  obtain ⟨l,hl⟩ := (pwBig C).exists
  apply pwCylinder b (pwInnerFin d (l+k))
  intro ω ξ he
  exact ⟨pwTransfer hx (pwNearEq hk hl he),pwTransfer hx (pwNearEq hk hl he.symm)⟩

private theorem pwSafeIndep {k : ℕ} (hk : r ≤ (k : ℝ)) (b : Basics d r p)
    {n N m : ℕ} {x y : Lattice d} {I C : Sites d}
    {E : Set (Mark d)} (hx : x ∈ box d n) (c : Port d r m) (t : Lattice d) :
    mass p (pwSafe c t C ∩ pwHist r n N x y I E C) =
      mass p (pwSafe c t C) * mass p (pwHist r n N x y I E C) := by
  have ms : MeasurableSet (pwSafe c t C) := by
    apply pwCylinder b (pwInnerFin d m)
    intro ω ξ he
    simp only [pwSafe,Set.mem_ofPred_eq,refill,he]
  apply b.indep (pwBlock (↑C : Set (Lattice d))ᶜ) _ _ ms (pwHistMeas hk b hx)
  · intro ω ξ he
    have eq : refill c ω ∩ pwBlock (↑C : Set (Lattice d))ᶜ =
        refill c ξ ∩ pwBlock (↑C : Set (Lattice d))ᶜ := by
      ext a
      by_cases ha : a ∈ pwBlock (↑C : Set (Lattice d))ᶜ
      · have he' : a ∈ ω ↔ a ∈ ξ := by simpa [ha] using Set.ext_iff.mp he a
        simp [refill,he']
      · simp [ha]
    simp only [pwSafe,Set.mem_ofPred_eq,pwAvoid,eq]
  · intro ω ξ he
    have h : pwAgree r ↑C ω ξ := by
      intro a ha z _
      have hn : s(a,z) ∉ pwBlock (↑C : Set (Lattice d))ᶜ := fun g => g a (by simp) ha
      simpa [hn] using Set.ext_iff.mp he s(a,z)
    exact ⟨pwTransfer hx h,pwTransfer hx (pwFlip h)⟩

/- Work with a finite list of possible values of C. Distinct histories
are disjoint. The cost charged at v is weighted by the meeting probability. -/

private theorem pwPartition {α : Type} (p : UnitInterval) (L : Finset α)
    (F : α → Event d) (hm : ∀ a, MeasurableSet (F a))
    (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    (∑ a ∈ L, mass p (F a)) = mass p (⋃ a ∈ L, F a) := by
  have : IsProbabilityMeasure (bondLaw d p) := by unfold bondLaw; infer_instance
  exact (measureReal_biUnion_finset (μ := bondLaw d p)
    (s := L) (f := F) (fun i _ j _ he => hd i j he) (fun i _ => hm i)).symm

private theorem pwOne (p : UnitInterval) (E : Event d) : mass p E ≤ 1 := by
  have : IsProbabilityMeasure (bondLaw d p) := by unfold bondLaw; infer_instance
  exact measureReal_le_one (μ := bondLaw d p) (s := E)

private theorem pwHistDis (r : ℝ) (n N : ℕ) (x y : Lattice d)
    (I : Sites d) (E : Set (Mark d)) (C D : Sites d) (ne : C ≠ D) :
    Disjoint (pwHist r n N x y I E C) (pwHist r n N x y I E D) :=
  Set.disjoint_left.mpr fun _ h h' => ne (Finset.coe_injective (h.2.symm.trans h'.2))

private theorem pwHistMeeting {k : ℕ} (hk : r ≤ (k : ℝ)) (b : Basics d r p)
    {n : ℕ} {x : Lattice d} (hx : x ∈ box d n) (N : ℕ) (y v : Lattice d)
    (I V : Sites d) (E : Set (Mark d)) :
    (∑ C ∈ V.powerset with v ∈ C, mass p (pwHist r n N x y I E C)) ≤
      mass p (pwMeeting r n N x y v) := by
  rw [pwPartition p _ _ (fun _ => pwHistMeas hk b hx) (pwHistDis _ _ _ _ _ _ _)]
  refine pwMassMono ?_
  intro ω h
  obtain ⟨C,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨hc,hω⟩ := Set.mem_iUnion.mp h
  exact ⟨hω.1.1,by rw [hω.2]; exact (Finset.mem_filter.mp hc).2⟩

private theorem pwFee {k : ℕ} (hk : r ≤ (k : ℝ)) (b : Basics d r p)
    {n : ℕ} {x : Lattice d} (hx : x ∈ box d n) (N : ℕ) (y : Lattice d)
    (I V : Sites d) (E : Set (Mark d)) (f : Lattice d → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ C ∈ V.powerset, mass p (pwHist r n N x y I E C) * ∑ v ∈ C, f v) ≤
      ∑ v ∈ V, mass p (pwMeeting r n N x y v) * f v := by
  classical
  let H := fun C => mass p (pwHist r n N x y I E C)
  calc
    _ = ∑ C ∈ V.powerset, ∑ v ∈ V, if v ∈ C then H C * f v else 0 := by
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [← Finset.sum_filter,Finset.mul_sum]
      have eq : V.filter (· ∈ C) = C := by
        ext v
        simp only [Finset.mem_filter,and_iff_right_iff_imp]
        exact fun h => Finset.mem_powerset.mp hC h
      rw [eq]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← Finset.sum_filter,← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (pwHistMeeting hk b hx N y v I V E) (hf v)

private theorem pwHistLower {k l m : ℕ} (hk : r ≤ (k : ℝ))
    (b : Basics d r p) {n N : ℕ} {x : Lattice d} (hx : x ∈ box d n)
    (hm : l+k ≤ m) (c : Port d r m) (y s : Lattice d) (I : Sites d) (E : Set (Mark d)) :
    (∑ C ∈ (pwCube d l).powerset,
      mass p (pwHist r n N x y I E C) * mass p (pwSafe c (x+y+s) C)) ≤
      mass p (pwTry c n N x y s I E) := by
  let F := fun C => pwSafe c (x+y+s) C ∩ pwHist r n N x y I E C
  have meas : ∀ C, MeasurableSet (F C) := by
    intro C
    refine MeasurableSet.inter ?_ (pwHistMeas hk b hx)
    apply pwCylinder b (pwInnerFin d m)
    intro ω ξ he
    simp only [pwSafe,Set.mem_ofPred_eq,refill,he]
  have dis : ∀ C D, C ≠ D → Disjoint (F C) (F D) := by
    intro C D ne
    exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      (pwHistDis _ _ _ _ _ _ _ C D ne)
  refine le_trans (b := ∑ C ∈ (pwCube d l).powerset, mass p (F C)) ?_ ?_
  · refine Finset.sum_le_sum fun C _ => ?_
    rw [mul_comm,← pwSafeIndep hk b hx]
  · rw [pwPartition p _ _ meas dis]
    refine pwMassMono ?_
    intro ω h
    obtain ⟨C,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hc,hω⟩ := Set.mem_iUnion.mp h
    have hl : (↑C : Set (Lattice d)) ⊆ box d l := fun _ ha =>
      (Set.Finite.mem_toFinset _).mp (Finset.mem_powerset.mp hc ha)
    have eq : pwAgree r ↑C ω (refill c ω) := by
      apply pwNearEq hk hl
      ext a
      by_cases ha : a ∈ inner (0 : Lattice d) (l+k)
      · simp [ha,refill,pwInnerSub hm ha]
      · simp [ha]
    obtain ⟨⟨hp,hg,he⟩,heq⟩ := pwTransfer hx eq hω.2
    exact ⟨hp,hg,he,by rw [heq]; exact hω.1⟩

/- Sum over port weights and exchange only finite sums. The cost of the
edits and the gate count are independent of the observation level. -/

private theorem pwSafeFlow {k j m : ℕ} (hk : r ≤ (k : ℝ)) (hm : j+k ≤ m)
    (b : Basics d r p) (e : Exterior d r p) {u : Flow d r} (hu : Limited p u)
    [Fintype (Port d r m)] {t : Lattice d} (ht : t ∈ box d m)
    {C : Sites d} (hc : (↑C : Set (Lattice d)) ⊆ box d m) :
    site u t ≤ (∑ c : Port d r m, u.wt m c * mass p (pwSafe c t C)) +
      ∑ v ∈ C, (twoPoint r p (t-v) + mass p (pwEscape r t j)) := by
  rw [pwSite e hu.1 ht]
  refine (Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (pwSafeBound hk hm b c t C) (hu.1.nonneg _ _)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  apply add_le_add le_rfl
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  have h := mul_le_mul_of_nonneg_left (hu.2 v).2
    (add_nonneg (b.tau (t-v)).le (pwPos (p := p) (pwEscape r t j)))
  rw [pwSite e hu.1 (hc hv),Finset.mul_sum,mul_one] at h
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private def pwJT (p : UnitInterval) (u : Flow d r) (m n N : ℕ)
    (x y s : Lattice d) (I : Sites d) (E : Set (Mark d)) : ℝ :=
  ∑' c, u.wt m c * mass p (pwTry c n N x y s I E)

private theorem pwIntegrate {k j l m : ℕ} (hk : r ≤ (k : ℝ)) (hm : j+k ≤ m)
    (hl : l+k ≤ m) (b : Basics d r p) (e : Exterior d r p)
    {u : Flow d r} (hu : Limited p u) {x y s : Lattice d}
    {n : ℕ} (hx : x ∈ box d n) (ht : x+y+s ∈ box d m)
    (N : ℕ) (I : Sites d) (E : Set (Mark d)) :
    (∑ C ∈ (pwCube d l).powerset, mass p (pwHist r n N x y I E C)) * site u (x+y+s) ≤
      pwJT p u m n N x y s I E +
      ∑ v ∈ pwCube d l, mass p (pwMeeting r n N x y v) *
        (twoPoint r p (x+y+s-v) + mass p (pwEscape r (x+y+s) j)) := by
  classical
  have := e.finite m
  let _ := Fintype.ofFinite (Port d r m)
  have all : ∀ C ∈ (pwCube d l).powerset, (↑C : Set (Lattice d)) ⊆ box d m := by
    intro C hc a ha
    exact pwBoxMono ((Nat.le_add_right l k).trans hl)
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_powerset.mp hc ha))
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun C hC => mul_le_mul_of_nonneg_left
    (pwSafeFlow hk hm b e hu ht (all C hC)) (pwPos _)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · simp only [Finset.mul_sum,pwJT,tsum_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    have h := mul_le_mul_of_nonneg_left (pwHistLower (N := N) hk b hx hl c y s I E)
      (hu.1.nonneg _ c)
    rw [Finset.mul_sum] at h
    refine le_trans (le_of_eq ?_) h
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · have h := pwFee hk b hx N y I (pwCube d l) E
      (fun v => twoPoint r p (x+y+s-v) + mass p (pwEscape r (x+y+s) j))
      (fun v => add_nonneg (b.tau _).le (pwPos _))
    simpa only [mul_add,Finset.sum_add_distrib] using h

private theorem pwJointBound
    (b : Basics d r p) (e : Exterior d r p) {u : Flow d r} (hu : Limited p u)
    {n N m J : ℕ} {x s : Lattice d} {I : Sites d} (hx : x ∈ box d n) (hm : n ≤ m)
    (hs : pwSpan r s I) (E : Set (Mark d)) (Y : Sites d)
    (S : Lattice d → Finset (Bond d))
    (hl : ∀ v, (S v).card = J ∧ pwLocal r ↑(S v) (pwTranslate v I))
    (ha : ∀ y ∈ Y, (↑(S (x+y)) : Configuration d) ⊆ inner 0 m) :
    (∑ y ∈ Y, pwJT p u m n N x y s I E) ≤
      ((I.card : ℝ) * pwCost p ^ J) * ((N : ℝ)+1) * pwH p u n x E := by
  classical
  have := e.finite m
  let _ := Fintype.ofFinite (Port d r m)
  simp only [pwJT,tsum_fintype]
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pwOutputBound b e hm hu.1 hx E)
    (by have := pwCostPos b; positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← Finset.mul_sum,mul_left_comm _ (u.wt m c)]
  apply mul_le_mul_of_nonneg_left _ (hu.1.nonneg _ _)
  refine (Finset.sum_le_sum fun y hy => pwTryPay (N := N) (E := E) b hx hs
    (hl (x+y)).2 (ha y hy) c).trans ?_
  simp only [fun v => (hl v).1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pwOutBound b c n N x i E Y) (pow_nonneg (pwCostPos b).le J)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

/- Failure of cleanness has a bounded total cost by the bubble sum.
A history outside the finite list requires escape from some box site. -/

private def pwBad (r : ℝ) (p : UnitInterval) (n : ℕ) (u : Lattice d) (I : Sites d) : ℝ :=
  mass p (pwClean r n u I)ᶜ

private theorem pwBadLe (b : Basics d r p) (n : ℕ) (u : Lattice d) (I : Sites d) :
    pwBad r p n u I ≤ ∑ i ∈ I, ∑ a ∈ pwCube d n, ∑ z ∈ pwCube d n,
      twoPoint r p (u+i-a) * twoPoint r p (z-(u+i)) := by
  classical
  let G := fun i a => {ω | ∃ z ∈ box d n, ω ∈ pwVisits r a z (u+i)}
  let F := fun i => {ω | ∃ a ∈ box d n, ω ∈ G i a}
  refine (pwCover p _ I F ?_).trans (Finset.sum_le_sum fun i _ => ?_)
  · intro ω h
    by_contra none
    apply h
    exact fun i hi a ha z hz hw => none ⟨i,hi,a,ha,z,hz,hw⟩
  · refine (pwCover p (F i) (pwCube d n) (G i) ?_).trans (Finset.sum_le_sum fun a _ => ?_)
    · rintro ω ⟨a,ha,h⟩
      exact ⟨a,(Set.Finite.mem_toFinset _).mpr ha,h⟩
    · refine (pwCover p _ (pwCube d n) (fun z => pwVisits r a z (u+i)) ?_).trans
        (Finset.sum_le_sum fun z _ => pwVisitsLe b a z (u+i))
      rintro ω ⟨z,hz,h⟩
      exact ⟨z,(Set.Finite.mem_toFinset _).mpr hz,h⟩

private def pwBubble (r : ℝ) (p : UnitInterval) (a z : Lattice d) : ℝ :=
  ∑' v, twoPoint r p v * twoPoint r p (z-a-v)

private theorem pwBubbleLe (b : Basics d r p) (x i a z : Lattice d) (Y : Sites d) :
    (∑ y ∈ Y, twoPoint r p (x+y+i-a) * twoPoint r p (z-(x+y+i))) ≤ pwBubble r p a z := by
  obtain ⟨_,h⟩ := b.diag.bubble
  have hi : Function.Injective (fun y => x+y+i-a) := by
    intro y y' he
    simpa using he
  refine le_trans ?_ (pwSumSub (h (z-a)).1 (fun _ => mul_nonneg (b.tau _).le (b.tau _).le)
    _ hi Y)
  refine Finset.sum_le_sum fun y _ => ?_
  rw [show z-a-(x+y+i-a) = z-(x+y+i) by abel]

private def pwFixedLoss (r : ℝ) (p : UnitInterval) (n : ℕ) (I : Sites d) : ℝ :=
  ∑ _i ∈ I, ∑ a ∈ pwCube d n, ∑ z ∈ pwCube d n, pwBubble r p a z

private theorem pwBadSum (b : Basics d r p) (n : ℕ) (x : Lattice d) (I Y : Sites d) :
    (∑ y ∈ Y, pwBad r p n (x+y) I) ≤ pwFixedLoss r p n I := by
  refine (Finset.sum_le_sum fun y _ => pwBadLe b n (x+y) I).trans ?_
  rw [pwFixedLoss,Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun z _ => pwBubbleLe b x i a z Y

private def pwLeak (d : ℕ) (r : ℝ) (p : UnitInterval) (n l : ℕ) : ℝ :=
  ∑ q ∈ pwCube d n, mass p (pwEscape r q l)

private theorem pwInput (r : ℝ) (p : UnitInterval) (n N l : ℕ)
    (x y : Lattice d) (I : Sites d) (E : Set (Mark d)) :
    pwW r p n N x y E ≤ pwBad r p n (x+y) I + pwLeak d r p n l +
      ∑ C ∈ (pwCube d l).powerset, mass p (pwHist r n N x y I E C) := by
  let G : Event d := {ω | ∃ q ∈ pwCube d n, ω ∈ pwEscape r q l}
  let H : Event d := {ω | ∃ C ∈ (pwCube d l).powerset, ω ∈ pwHist r n N x y I E C}
  have hG : mass p G ≤ pwLeak d r p n l :=
    pwCover p G (pwCube d n) (fun q => pwEscape r q l) (fun _ h => h)
  have hH := pwCover p H (pwCube d l).powerset (pwHist r n N x y I E) (fun _ h => h)
  refine (pwMassMono ?_).trans ((pwUnion p ((pwClean r n (x+y) I)ᶜ ∪ G) H).trans
    (add_le_add ((pwUnion p _ _).trans (add_le_add le_rfl hG)) hH))
  rintro ω ⟨hp,he⟩
  by_cases hc : ω ∈ pwClean r n (x+y) I
  · by_cases hg : ω ∈ G
    · exact Or.inl (Or.inr hg)
    · have sub : pwCluster r n ω ⊆ box d l := by
        rintro v ⟨q,hq,hv⟩
        by_contra hn
        exact hg ⟨q,(Set.Finite.mem_toFinset _).mpr hq,v,back hv,hn⟩
      have hf := (pwBoxFin d l).subset sub
      refine Or.inr ⟨hf.toFinset, Finset.mem_powerset.mpr ?_,⟨hp,hc,he⟩,by simp⟩
      exact fun z hz => (Set.Finite.mem_toFinset _).mpr (sub ((Set.Finite.mem_toFinset _).mp hz))
  · exact Or.inl (Or.inl hc)

/- At fixed N first truncate the histories, then make the avoidance
boundary error small, then take a refill box large enough for all tests.
The two discarded totals can each be bounded by one. -/

private theorem pwEach {k j l m : ℕ} (hk : r ≤ (k : ℝ)) (hm : j+k ≤ m)
    (hl : l+k ≤ m) (b : Basics d r p) (e : Exterior d r p)
    {u : Flow d r} (hu : Limited p u) {x y s : Lattice d}
    {n : ℕ} (hx : x ∈ box d n) (ht : x+y+s ∈ box d m)
    (N : ℕ) (I : Sites d) (E : Set (Mark d)) :
    pwW r p n N x y E * site u (y+(x+s)) ≤
      pwBad r p n (x+y) I + pwLeak d r p n l + pwJT p u m n N x y s I E +
      (∑ v ∈ pwCube d l, mass p (pwMeeting r n N x y v) * twoPoint r p (x+y+s-v)) +
      ∑ _v ∈ pwCube d l, mass p (pwEscape r (x+y+s) j) := by
  rw [show y+(x+s) = x+y+s by abel]
  have h₁ := mul_le_mul_of_nonneg_right (pwInput r p n N l x y I E) (hu.2 (x+y+s)).1
  rw [add_mul] at h₁
  have hp : 0 ≤ pwBad r p n (x+y) I + pwLeak d r p n l :=
    add_nonneg (pwPos _) (Finset.sum_nonneg fun _ _ => pwPos _)
  have h₂ := mul_le_of_le_one_right hp (hu.2 (x+y+s)).2
  have h₃ := pwIntegrate hk hm hl b e hu hx ht N I E
  simp only [mul_add,Finset.sum_add_distrib] at h₃
  have h₄ : (∑ v ∈ pwCube d l, mass p (pwMeeting r n N x y v) *
      mass p (pwEscape r (x+y+s) j)) ≤
      ∑ _v ∈ pwCube d l, mass p (pwEscape r (x+y+s) j) :=
    Finset.sum_le_sum fun v _ => mul_le_of_le_one_left (pwPos _) (pwOne _ _)
  linarith only [h₁,h₂,h₃,h₄]

private theorem pwSmallSum {α : Type} (Y : Finset α) (f : α → ℕ → ℝ)
    (h : ∀ a, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun j => ∑ a ∈ Y, f a j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Y (fun a _ => h a)

private theorem pwSmallLoss (b : Basics d r p) (Y : Sites d) (n : ℕ) :
    ∃ l, (∑ _y ∈ Y, pwLeak d r p n l) ≤ 1 := by
  have h : Tendsto (pwLeak d r p n) atTop (𝓝 0) :=
    pwSmallSum (pwCube d n) _ (pwEscapeLim b)
  exact ((pwSmallSum Y (fun _ => pwLeak d r p n) (fun _ => h)).eventually
    (ge_mem_nhds zero_lt_one)).exists

private theorem pwSmallEscape (b : Basics d r p) (Y V : Sites d) (x s : Lattice d) :
    ∃ j, (∑ y ∈ Y, ∑ _v ∈ V, mass p (pwEscape r (x+y+s) j)) ≤ 1 := by
  have h := pwSmallSum Y (fun y j => ∑ _v ∈ V, mass p (pwEscape r (x+y+s) j))
    (fun y => pwSmallSum V (fun _ j => mass p (pwEscape r (x+y+s) j))
      (fun _ => pwEscapeLim b (x+y+s)))
  exact (h.eventually (ge_mem_nhds zero_lt_one)).exists

private theorem pwVolume (Y : Sites d) (x s : Lattice d) (S : Lattice d → Finset (Bond d)) :
    ∀ᶠ m in atTop, ∀ y ∈ Y, x+y+s ∈ box d m ∧
      (↑(S (x+y)) : Configuration d) ⊆ inner 0 m := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert a Y _ ih =>
    obtain ⟨l,hl⟩ := pwInBox (x+a+s)
    filter_upwards [ih,pwBigInner (S (x+a)),eventually_ge_atTop l] with m hm hs h
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact ⟨pwBoxMono h hl,hs⟩
    · exact hm y hy

private theorem pwRawProof {k : ℕ} (hk : r ≤ (k : ℝ)) (b : Basics d r p)
    (e : Exterior d r p) : pwRaw d r p k := by
  intro s
  obtain ⟨I,hs⟩ := pwSpanExists hk b s
  obtain ⟨J,S,hS⟩ := pwChooseLocal hk I
  let K := (I.card : ℝ) * pwCost p ^ J
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (pwCostPos b).le _)
  refine ⟨K+1,by linarith,?_⟩
  intro u hu x n hx E
  refine ⟨pwFixedLoss r p n I +
    (∑ q ∈ pwCube d n, pwD (twoPoint r p) (x+s-q)) + 2,fun N => ?_⟩
  let Y := pwBall d k N
  obtain ⟨l,h₁⟩ := pwSmallLoss b Y n
  obtain ⟨j,h₂⟩ := pwSmallEscape b Y (pwCube d l) x s
  obtain ⟨m,hm,hn,hj,hl⟩ := ((pwVolume Y x s S).and ((eventually_ge_atTop n).and
    ((eventually_ge_atTop (j+k)).and (eventually_ge_atTop (l+k))))).exists
  have h₃ := pwJointBound (N := N) b e hu hx hn hs E Y S hS (fun y hy => (hm y hy).2)
  have h₄ := pwBadSum b n x I Y
  have h₅ := pwError hk b s x n N (pwCube d l)
  have h₆ := Finset.sum_le_sum (s := Y) fun y hy =>
    pwEach hk hj hl b e hu hx (hm y hy).1 N I E
  simp only [Finset.sum_add_distrib] at h₆
  have hH : 0 ≤ pwH p u n x E := by
    apply tsum_nonneg
    intro a
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg (hu.1.nonneg n a) (pwPos _)) _
  have h₇ := mul_nonneg (show 0 ≤ (N : ℝ) + 1 by positivity) hH
  dsimp only [K,Y] at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem path_estimates (hd : 6 < d) (hr : 1 ≤ r) (b : Basics d r p)
    (e : Exterior d r p) (base : ∃ k : Flow d r, Base p k) :
    Nonempty (Averages d r p) := by
  obtain ⟨k,hk⟩ := exists_nat_gt r
  exact pwAssemble hk.le b e base (pwAbsorb hk.le hd b e base (pwRawProof hk.le b e))

/- Remote probes. Start with paths and disjoint occurrence.
A path carries a set S of vertices. At each member of S the path admits
two disjoint witnesses going back to its endpoints. Stopping a third
path on first entering the chosen edges gives the three-arm upper bound. -/

private def rmL (r : ℝ) (x y : Lattice d) : Event d :=
  {ω | connected r ω x y}

private theorem rmW (x y : Lattice d) : witnessed (rmL r x y) := by
  rw [show rmL r x y = hitEvent r x {y} from (singleton_event x y).symm]
  exact hit_witness x {y}

private theorem rmRefl {ω : Configuration d} {x : Lattice d} : connected r ω x x :=
  Relation.ReflTransGen.refl

private theorem rmTrans {ω : Configuration d} {x y z : Lattice d}
    (h : connected r ω x y) (g : connected r ω y z) : connected r ω x z :=
  Relation.ReflTransGen.trans h g

private def rmInc (S : Set (Lattice d)) : Configuration d :=
  {e | ∃ x ∈ S, ∃ y, e = s(x,y)}

private theorem rmIncPair {S : Set (Lattice d)} {x y : Lattice d} :
    s(x,y) ∈ rmInc S ↔ x ∈ S ∨ y ∈ S := by
  constructor
  · rintro ⟨a, ha, c, eq⟩
    rcases Sym2.eq_iff.mp eq with h | h
    · exact .inl (h.1.symm ▸ ha)
    · exact .inr (h.2.symm ▸ ha)
  · rintro (h | h)
    · exact ⟨x, h, y, rfl⟩
    · exact ⟨y, h, x, Sym2.eq_swap⟩

private def rmAvoid (r : ℝ) (S : Set (Lattice d)) (x y : Lattice d) : Event d :=
  {ω | x ∉ S ∧ connected r (ω \ rmInc S) x y}

private theorem rmStop {ω : Configuration d} {x y : Lattice d}
    (h : connected r ω x y) (D : Configuration d) :
    connected r (ω \ D) x y ∨ ∃ u v, s(u,v) ∈ D ∧ s(u,v) ∈ ω ∧
      u ≠ v ∧ euclideanNorm (v - u) ≤ r ∧ connected r (ω \ D) x u := by
  induction h with
  | refl => exact .inl rmRefl
  | @tail a c _ step ih =>
    rcases ih with ha | ha
    · by_cases hd : s(a,c) ∈ D
      · exact .inr ⟨a, c, hd, step.2.2, step.1, step.2.1, ha⟩
      · exact .inl (Relation.ReflTransGen.tail ha ⟨step.1, step.2.1, step.2.2, hd⟩)
    · exact .inr ha

private def rmGood (r : ℝ) (x y : Lattice d) (ω : Configuration d) (S : Set (Lattice d)) :=
  x ∈ S ∧ y ∈ S ∧ (∀ u v, s(u,v) ∈ ω → u ∈ S ∧ v ∈ S) ∧
  ∀ v ∈ S, ∃ A B : Configuration d, A ⊆ ω ∧ B ⊆ ω ∧ Disjoint A B ∧
    connected r A x v ∧ connected r B y v

private theorem rmGoodConn {x y : Lattice d} {ω : Configuration d} {S : Set (Lattice d)}
    (h : rmGood r x y ω S) : connected r ω x y := by
  obtain ⟨_, _, ha, hc, _, pth, qth⟩ := h.2.2.2 y h.2.1
  exact enlarge ha pth

private theorem rmPathFin {x y : Lattice d} (s : Finset (Bond d)) (h : connected r ↑s x y) :
    ∃ (P : Configuration d) (S : Set (Lattice d)), P ⊆ ↑s ∧ rmGood r x y P S := by
  classical
  induction s using Finset.strongInductionOn generalizing y with
  | _ s ih =>
    rcases Relation.ReflTransGen.cases_tail h with eq | ⟨u, hx, step⟩
    · subst y
      exact ⟨∅, {x}, Set.empty_subset _, Set.mem_singleton _, Set.mem_singleton _,
        fun _ _ h => False.elim h, fun v hv => by
          rw [Set.mem_singleton_iff.mp hv]
          exact ⟨∅, ∅, Set.empty_subset _, Set.empty_subset _, by simp, rmRefl, rmRefl⟩⟩
    let e := s(u,y)
    have he : e ∈ s := step.2.2
    have sub := Finset.erase_ssubset he
    have inc : (↑(s.erase e) : Configuration d) ⊆ ↑s := Finset.coe_subset.mpr (Finset.erase_subset _ _)
    by_cases old : connected r ↑(s.erase e) x y
    · obtain ⟨P, S, hp, g⟩ := ih _ sub old
      exact ⟨P, S, hp.trans inc, g⟩
    have hu : connected r ↑(s.erase e) x u := by
      have incl : (↑s : Configuration d) \ {e} ⊆ ↑(s.erase e) := by
        intro t ht
        exact Finset.mem_erase.mpr ⟨ht.2, ht.1⟩
      rcases rmStop hx {e} with v | ⟨a, c, eq, _, _, _, path⟩
      · exact enlarge incl v
      change s(a,c) = s(u,y) at eq
      rcases Sym2.eq_iff.mp eq with q | q
      · rw [← q.1]
        exact enlarge incl path
      · exact False.elim (old (q.1 ▸ enlarge incl path))
    obtain ⟨P, S, hp, g⟩ := ih _ sub hu
    have fresh : e ∉ P := fun hP => (Finset.mem_erase.mp (hp hP)).1 rfl
    have Psub : P ⊆ insert e P := Set.subset_insert _ _
    have py : connected r (insert e P) u y :=
      Relation.ReflTransGen.single ⟨step.1, step.2.1, Set.mem_insert _ _⟩
    refine ⟨insert e P, insert y S, Set.insert_subset he (hp.trans inc),
      .inr g.1, .inl rfl, ?_, ?_⟩
    · intro a c hac
      rcases hac with eq | hP
      · change s(a,c) = s(u,y) at eq
        rcases Sym2.eq_iff.mp eq with q | q
        · rw [q.1, q.2]
          exact ⟨.inr g.2.1, .inl rfl⟩
        · rw [q.1, q.2]
          exact ⟨.inl rfl, .inr g.2.1⟩
      · exact ⟨.inr (g.2.2.1 _ _ hP).1, .inr (g.2.2.1 _ _ hP).2⟩
    · intro a ha
      rcases ha with eq | hs
      · subst a
        exact ⟨_, ∅, Set.Subset.rfl, Set.empty_subset _, by simp,
          rmTrans (enlarge Psub (rmGoodConn g)) py, rmRefl⟩
      obtain ⟨A,B,hA,hB,dis,ax,bu⟩ := g.2.2.2 a hs
      refine ⟨A, insert e B, hA.trans Psub, Set.insert_subset (Set.mem_insert _ _) (hB.trans Psub),
        Set.disjoint_left.mpr ?_, ax, ?_⟩
      · intro t ht ht'
        rcases ht' with eq | h'
        · subst t
          exact fresh (hA ht)
        · exact Set.disjoint_left.mp dis ht h'
      · have uy : connected r (insert e B) u y :=
          Relation.ReflTransGen.single ⟨step.1, step.2.1, Set.mem_insert _ _⟩
        exact rmTrans (back uy) (enlarge (Set.subset_insert _ _) bu)

private theorem rmPath {x y : Lattice d} {ω : Configuration d} (h : connected r ω x y) :
    ∃ (P : Configuration d) (S : Set (Lattice d)), P ⊆ ω ∧ rmGood r x y P S := by
  obtain ⟨s, hs, h'⟩ := finite_path h
  obtain ⟨P,S,hP,g⟩ := rmPathFin s h'
  exact ⟨P,S,hP.trans hs,g⟩

private theorem rmApartW {E G : Event d} : witnessed (apartBits E G) := by
  classical
  intro ω
  constructor
  · rintro ⟨s,t,hs,ht,dis,es,gt⟩
    refine ⟨s ∪ t, ?_, s,t,?_,?_,dis,es,gt⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hs ht
    · rw [Finset.coe_union]
      exact Set.subset_union_left
    · rw [Finset.coe_union]
      exact Set.subset_union_right
  · rintro ⟨_, sub, s,t,hs,ht,dis,es,gt⟩
    exact ⟨s,t,hs.trans sub,ht.trans sub,dis,es,gt⟩

private theorem rmApart {E G : Event d} (we : witnessed E) (wg : witnessed G)
    {ω A B : Configuration d} (a : A ⊆ ω) (c : B ⊆ ω) (dis : Disjoint A B)
    (ea : A ∈ E) (gb : B ∈ G) : ω ∈ apartBits E G := by
  obtain ⟨s,hs,es⟩ := (we A).mp ea
  obtain ⟨t,ht,gt⟩ := (wg B).mp gb
  exact ⟨s,t,hs.trans a,ht.trans c,Finset.disjoint_left.mpr
    (fun _ u v => Set.disjoint_left.mp dis (hs u) (ht v)),es,gt⟩

private theorem rmHas {S : Set (Lattice d)} {x y : Lattice d} {ω : Configuration d}
    (h : connected r ω x y) (bad : ω ∉ rmAvoid r S x y) :
    ∃ v ∈ S, ω ∈ apartBits (rmL r x v) (rmL r y v) := by
  obtain ⟨P,T,hP,g⟩ := rmPath h
  by_cases hit : ∃ v ∈ T, v ∈ S
  · obtain ⟨v,ht,hs⟩ := hit
    obtain ⟨A,B,a,c,dis,ax,by'⟩ := g.2.2.2 v ht
    exact ⟨v,hs,rmApart (rmW _ _) (rmW _ _) (a.trans hP) (c.trans hP) dis ax by'⟩
  exfalso
  apply bad
  refine ⟨fun hx => hit ⟨x,g.1,hx⟩, enlarge ?_ (rmGoodConn g)⟩
  intro e he
  refine ⟨hP he, ?_⟩
  rintro ⟨u,hu,v,rfl⟩
  exact hit ⟨u,(g.2.2.1 _ _ he).1,hu⟩

private def rmTree (r : ℝ) (x y z v : Lattice d) : Event d :=
  apartBits (apartBits (rmL r x v) (rmL r y v)) (rmL r z v)

private theorem rmBranch {x y z : Lattice d} {ω : Configuration d}
    (hx : connected r ω x y) (hz : connected r ω x z) :
    ∃ v, ω ∈ rmTree r x y z v := by
  obtain ⟨P,S,hP,g⟩ := rmPath hx
  have hit : ∃ v ∈ S, connected r (ω \ P) z v := by
    rcases rmStop (back hz) P with a | ⟨u,v,he,_,_,_,path⟩
    · exact ⟨x,g.1,a⟩
    · exact ⟨u,(g.2.2.1 _ _ he).1,path⟩
  obtain ⟨v,hv,path⟩ := hit
  obtain ⟨A,B,a,c,dis,ax,by'⟩ := g.2.2.2 v hv
  exact ⟨v,rmApart rmApartW (rmW _ _) hP Set.sdiff_subset
    (Set.disjoint_left.mpr fun _ h q => q.2 h)
    (rmApart (rmW _ _) (rmW _ _) a c dis ax by') path⟩

/- Probability bounds. rmCover uses only uniform bounds on finite sums.
rmExtend allows each term of a finite sum to be estimated in this way
while using the same finite index set for all the inner sums. -/

private theorem rmProb (d : ℕ) (p : UnitInterval) : IsProbabilityMeasure (bondLaw d p) := by
  unfold bondLaw
  infer_instance

private theorem rmNN (p : UnitInterval) (E : Event d) : 0 ≤ mass p E :=
  ENNReal.toReal_nonneg

private theorem rmMono {E F : Event d} (h : E ⊆ F) : mass p E ≤ mass p F := by
  have := rmProb d p
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

private theorem rmUnion {E F G : Event d} (h : E ⊆ F ∪ G) :
    mass p E ≤ mass p F + mass p G := by
  have := rmProb d p
  exact (rmMono h).trans (measureReal_union_le _ _)

private theorem rmCover {α : Type} [Countable α] {E : Event d} {F : α → Event d} {a : ℝ}
    (cov : ∀ ω ∈ E, ∃ i, ω ∈ F i)
    (bd : ∀ s : Finset α, ∑ i ∈ s, mass p (F i) ≤ a) :
    mass p E ≤ a := by
  have := rmProb d p
  have sm := summable_of_sum_le (fun i => rmNN p (F i)) bd
  have hc : E ⊆ ⋃ i, F i := fun ω h => Set.mem_iUnion.mpr (cov ω h)
  have hh : bondLaw d p E ≤ ENNReal.ofReal (∑' i, mass p (F i)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i => rmNN p (F i)) sm]
    simp only [mass, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact (measure_mono hc).trans (measure_iUnion_le _)
  have nn : 0 ≤ ∑' i, mass p (F i) := tsum_nonneg (fun i => rmNN p (F i))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans
    (by rw [ENNReal.toReal_ofReal nn]; exact le_of_tendsto sm.hasSum (Eventually.of_forall bd))

private theorem rmFin {α : Type} {E : Event d} {F : α → Event d} {s : Finset α}
    (cov : ∀ ω ∈ E, ∃ i ∈ s, ω ∈ F i) :
    mass p E ≤ ∑ i ∈ s, mass p (F i) := by
  classical
  have := rmProb d p
  have hc : E ⊆ ⋃ i ∈ s, F i := by
    intro ω h
    obtain ⟨i,hi,hf⟩ := cov ω h
    exact Set.mem_iUnion₂.mpr ⟨i,hi,hf⟩
  exact (rmMono hc).trans (measureReal_biUnion_finset_le _ _)

private theorem rmDisj {α : Type} {E : Event d} {F : α → Event d} (s : Finset α)
    (sub : ∀ i ∈ s, F i ⊆ E) (meas : ∀ i ∈ s, MeasurableSet (F i))
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (F i) (F j)) :
    ∑ i ∈ s, mass p (F i) ≤ mass p E := by
  classical
  have := rmProb d p
  have hc : (⋃ i ∈ s, F i) ⊆ E := Set.iUnion₂_subset sub
  have h := rmMono (p := p) hc
  change (bondLaw d p).real (⋃ i ∈ s, F i) ≤ _ at h
  rw [measureReal_biUnion_finset (fun i hi j hj ne => dis i hi j hj ne) meas] at h
  exact h

private theorem rmExtend {α β : Type} (s : Finset α) (m : α → ℝ) (f : α → β → ℝ)
    (nn : ∀ i j, 0 ≤ f i j)
    (cmp : ∀ i a, (∀ t : Finset β, ∑ j ∈ t, f i j ≤ a) → m i ≤ a)
    (a : ℝ) (bd : ∀ t : Finset β, ∑ i ∈ s, ∑ j ∈ t, f i j ≤ a) :
    ∑ i ∈ s, m i ≤ a := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simpa using bd ∅
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm, ← le_sub_iff_add_le]
    apply ih
    intro t
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    apply cmp
    intro u
    rw [le_sub_iff_add_le]
    have h := bd (u ∪ t)
    rw [Finset.sum_insert hi] at h
    exact le_trans (add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun j _ _ => nn i j))
      (Finset.sum_le_sum (fun k _ => Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_right (fun j _ _ => nn k j)))) h

private theorem rmMove1 (a : Lattice d) {ω : Configuration d} {x y : Lattice d}
    (h : connected r (moveConfig a ω) x y) : connected r ω (a + x) (a + y) := by
  induction h with
  | refl => exact rmRefl
  | tail _ step ih =>
    exact Relation.ReflTransGen.tail ih ⟨fun e => step.1 (add_left_cancel e),
      by rw [add_sub_add_left_eq_sub]; exact step.2.1, step.2.2⟩

private theorem rmMove2 (a : Lattice d) {ω : Configuration d} {x y : Lattice d}
    (h : connected r ω x y) : connected r (moveConfig a ω) (x - a) (y - a) := by
  induction h with
  | refl => exact rmRefl
  | @tail u v _ step ih =>
    refine Relation.ReflTransGen.tail ih ⟨fun e => step.1 (sub_left_inj.mp e), ?_, ?_⟩
    · rw [sub_sub_sub_cancel_right]
      exact step.2.1
    · change s(a + (u - a), a + (v - a)) ∈ ω
      rw [add_sub_cancel, add_sub_cancel]
      exact step.2.2

private def rmT (r : ℝ) (p : UnitInterval) (x y : Lattice d) := twoPoint r p (y - x)

private theorem rmP (b : Basics d r p) (x y : Lattice d) : 0 < rmT r p x y :=
  b.tau _

private theorem rmSym (b : Basics d r p) (x y : Lattice d) :
    rmT r p x y = rmT r p y x := by
  unfold rmT
  rw [← neg_sub y x, b.diag.even]

private theorem rmMass (b : Basics d r p) (x y : Lattice d) :
    mass p (rmL r x y) = rmT r p x y := by
  have eq : rmL r x y = moveConfig x ⁻¹' rmL r 0 (y-x) := by
    ext ω
    constructor
    · intro h
      have t := rmMove2 x (show connected r ω x y from h)
      rw [sub_self] at t
      exact t
    · intro h
      have t := rmMove1 x (show connected r (moveConfig x ω) 0 (y-x) from h)
      rw [add_zero, add_sub_cancel] at t
      exact t
  rw [eq, b.move _ _ (b.meas _ (rmW _ _))]
  rfl

private theorem rmChain (b : Basics d r p) (x y z : Lattice d) :
    rmT r p x y * rmT r p y z ≤ rmT r p x z := by
  rw [← rmMass b, ← rmMass b, ← rmMass b]
  exact (b.fkg _ _ (rmW _ _) (rmW _ _)).trans (rmMono fun _ h => rmTrans h.1 h.2)

private theorem rmTwo (b : Basics d r p) (x y v : Lattice d) :
    mass p (apartBits (rmL r x v) (rmL r y v)) ≤ rmT r p x v * rmT r p y v := by
  have h := b.bk _ _ (rmW (r := r) x v) (rmW (r := r) y v)
  rw [rmMass b, rmMass b] at h
  exact h

private theorem rmThree (b : Basics d r p) (x y z v : Lattice d) :
    mass p (rmTree r x y z v) ≤ rmT r p x v * rmT r p y v * rmT r p z v := by
  have h := b.bk _ _ (rmApartW (E := rmL r x v) (G := rmL r y v)) (rmW (r := r) z v)
  rw [rmMass b] at h
  exact h.trans (mul_le_mul_of_nonneg_right (rmTwo b _ _ _) (rmP b _ _).le)

private theorem rmOne (b : Basics d r p) (x : Lattice d) :
    Tendsto (fun w => rmT r p x w / twoPoint r p w) (atInfinity d) (𝓝 1) := by
  apply (b.single x).congr'
  apply Eventually.of_forall
  intro w
  change capacityRatio r p {x} w = rmT r p x w / twoPoint r p w
  unfold capacityRatio
  rw [singleton_event, rmSym b x, ← rmMass b]
  rfl

private theorem rmOneBd (b : Basics d r p) (x : Lattice d) :
    ∀ᶠ w in atInfinity d, twoPoint r p w ≤ 2 * rmT r p x w ∧
      rmT r p x w ≤ 2 * twoPoint r p w := by
  have l := (rmOne b x).eventually (Ioi_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  have u := (rmOne b x).eventually (Iio_mem_nhds (show (1:ℝ) < 2 by norm_num))
  filter_upwards [l,u] with w h k
  have lo : 1/2 < rmT r p x w / twoPoint r p w := h
  have hi : rmT r p x w / twoPoint r p w < 2 := k
  exact ⟨by linarith only [(lt_div_iff₀ (b.tau w)).mp lo], ((div_lt_iff₀ (b.tau w)).mp hi).le⟩

/- Finite sets and the escape filter. Injective maps preserve escape. -/

private theorem rmBox (d n : ℕ) : (box d n).Finite := by
  classical
  let f : box d n → (Fin d → ↥(Finset.Icc (-(n:ℤ)) (n:ℤ))) :=
    fun x i => ⟨x.val i, Finset.mem_Icc.mpr (x.property i)⟩
  exact Finite.of_injective f (fun x y h => Subtype.ext
    (funext fun i => congrArg Subtype.val (congrFun h i)))

private theorem rmBall (d : ℕ) (R : ℝ) : {x : Lattice d | euclideanNorm x ≤ R}.Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt R
  apply (rmBox d n).subset
  intro x hx i
  have hi : |(x i : ℝ)| ≤ euclideanNorm x := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun j => (x j : ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hh := abs_le.mp (hi.trans ((show euclideanNorm x ≤ R from hx).trans hn.le))
  exact_mod_cast hh

private theorem rmOut (S : Set (Lattice d)) (h : S.Finite) :
    ∀ᶠ x in atInfinity d, x ∉ S := by
  obtain ⟨R,hR⟩ := (h.image euclideanNorm).bddAbove
  exact (tendsto_comap.eventually (eventually_gt_atTop R)).mono
    (fun x hx hxS => (not_le_of_gt hx) (hR (Set.mem_image_of_mem _ hxS)))

private theorem rmFinite {P : Lattice d → Prop} (h : ∀ᶠ x in atInfinity d, P x) :
    {x | ¬ P x}.Finite := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (eventually_comap.mp h)
  apply (rmBall d R).subset
  intro x hx
  exact le_of_not_ge (fun hge => hx (hR _ hge x rfl))

private theorem rmEscape (f : Lattice d → Lattice d) (inj : Function.Injective f) :
    Tendsto f (atInfinity d) (atInfinity d) := by
  rw [tendsto_def]
  intro S hS
  have hf := (rmFinite (P := fun x => x ∈ S) hS).preimage inj.injOn
  exact (rmOut _ hf).mono (fun _ h => not_not.mp h)

private theorem rmAll {α β : Type} {F : Filter β} (s : Finset α) {P : α → β → Prop}
    (h : ∀ i, ∀ᶠ x in F, P i x) : ∀ᶠ x in F, ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    filter_upwards [h i,ih] with x hx hs j hj
    rcases Finset.mem_insert.mp hj with eq | mem
    · exact eq.symm ▸ hx
    · exact hs j mem

private theorem rmWeight (hd : 6 < d) :
    Tendsto (powerWeight d 6) (atInfinity d) (𝓝 0) := by
  have hh : (6:ℝ) - (d:ℝ) ≤ -1 := by
    have : (7:ℝ) ≤ d := by exact_mod_cast (show 7 ≤ d from hd)
    linarith
  have lim : Tendsto (fun x : Lattice d => 1 + euclideanNorm x) (atInfinity d) atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_comap
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp lim)
  · exact fun x => Real.rpow_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) _
  · intro x
    change _ ≤ (1 + euclideanNorm x)⁻¹
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hh

/- Overlap cost for two pairs. After the two splitting inequalities the
remaining sums are four translates of the triangle diagram. A single
finite exceptional set of endpoint differences suffices. -/

private def rmSep (S : Set (Lattice d)) (x y a c : Lattice d) : Prop :=
  a - x ∉ S ∧ c - x ∉ S ∧ a - y ∉ S ∧ c - y ∉ S

private def rmCost (r : ℝ) (p : UnitInterval) (x y a c u v : Lattice d) : ℝ :=
  rmT r p x u * rmT r p y u * rmT r p v u * (rmT r p a v * rmT r p c v)

private def rmSmall (r : ℝ) (p : UnitInterval) (S : Set (Lattice d)) : Prop :=
  ∀ x y a c, rmSep S x y a c → ∀ U V : Sites d,
    ∑ v ∈ V, ∑ u ∈ U, rmCost r p x y a c u v ≤ rmT r p x y * rmT r p a c / 8

private def rmD (r : ℝ) (p : UnitInterval) (x y u v : Lattice d) : ℝ :=
  rmT r p x u * rmT r p v u * rmT r p y v

private theorem rmDSum (b : Basics d r p) (x y : Lattice d) (U V : Sites d) :
    ∑ v ∈ V, ∑ u ∈ U, rmD r p x y u v ≤
      ∑' q, triangleTerm (twoPoint r p) (y - x) q := by
  classical
  let f : Lattice d × Lattice d → Lattice d × Lattice d :=
    fun q => (q.2 - x, q.1 - x)
  have inj : Function.Injective f := by
    intro a c h
    exact Prod.ext (sub_left_inj.mp (congrArg Prod.snd h)) (sub_left_inj.mp (congrArg Prod.fst h))
  obtain ⟨_,h⟩ := b.diag.triangle
  have bd := (h (y-x)).1.sum_le_tsum ((V ×ˢ U).image f)
    (fun q _ => mul_nonneg (mul_nonneg (b.tau _).le (b.tau _).le) (b.tau _).le)
  rw [Finset.sum_image inj.injOn, Finset.sum_product] at bd
  apply le_trans _ bd
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  rw [rmD, rmSym b v u, rmSym b y v]
  simp only [rmT,f,sub_sub_sub_cancel_right]

private theorem rmPrices (hd : 6 < d) (b : Basics d r p) :
    ∃ S : Set (Lattice d), S.Finite ∧ rmSmall r p S := by
  obtain ⟨K,hK⟩ := b.diag.split
  have kp : 0 < K := by
    have h := hK 0 0
    rw [sub_self] at h
    have k := lt_of_lt_of_le (mul_pos (b.tau _) (b.tau _)) h
    exact pos_of_mul_pos_left (pos_of_mul_pos_left k (add_nonneg (b.tau _).le (b.tau _).le))
      (b.tau _).le
  have sp (x y u : Lattice d) :
      rmT r p x u * rmT r p y u ≤ K * rmT r p x y * (rmT r p x u + rmT r p y u) := by
    have h := hK (u-x) (u-y)
    rw [sub_sub_sub_cancel_left] at h
    exact h
  obtain ⟨C,hC⟩ := b.diag.triangle
  let δ := 1 / (32 * (K * K))
  have dp : 0 < δ := by unfold δ; positivity
  have lim : Tendsto (fun t => C * powerWeight d 6 t) (atInfinity d) (𝓝 0) := by
    simpa using (rmWeight hd).const_mul C
  let S := {t | ¬ C * powerWeight d 6 t < δ}
  refine ⟨S,rmFinite (P := fun t => C * powerWeight d 6 t < δ)
    (lim.eventually (Iio_mem_nhds dp)), ?_⟩
  intro x y a c sep U V
  have bd (i j : Lattice d) (h : j - i ∉ S) : ∑ v ∈ V, ∑ u ∈ U, rmD r p i j u v ≤ δ :=
    (rmDSum b i j U V).trans (((hC (j-i)).2).trans (not_not.mp h).le)
  let A := K * rmT r p x y * (K * rmT r p a c)
  have ap : 0 < A := mul_pos (mul_pos kp (rmP b _ _)) (mul_pos kp (rmP b _ _))
  calc
    _ ≤ ∑ v ∈ V, ∑ u ∈ U, A * (rmD r p x a u v + rmD r p x c u v +
        rmD r p y a u v + rmD r p y c u v) := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro u _
      have h := mul_le_mul (mul_le_mul_of_nonneg_right (sp x y u) (rmP b v u).le) (sp a c v)
        (mul_nonneg (rmP b _ _).le (rmP b _ _).le)
        (mul_nonneg (mul_nonneg (mul_nonneg kp.le (rmP b _ _).le)
          (add_nonneg (rmP b _ _).le (rmP b _ _).le)) (rmP b _ _).le)
      exact h.trans_eq (by unfold A rmD; ring)
    _ ≤ A * (δ + δ + δ + δ) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
        (bd x a sep.1) (bd x c sep.2.1)) (bd y a sep.2.2.1)) (bd y c sep.2.2.2)) ap.le
    _ = _ := by
      unfold A δ
      field_simp
      ring

/- Expose the union of the clusters of x and z. These roots may coincide.
The state also records success of the previous connections. The incident
bits determine the state, leaving independent bits for the new pair.
The error is charged once for each possible vertex of contact. -/

private def rmSeen (r : ℝ) (x z : Lattice d) (ω : Configuration d) : Set (Lattice d) :=
  {v | connected r ω x v ∨ connected r ω z v}

private def rmState (r : ℝ) (x z : Lattice d) (E : Event d) (s : Sites d) : Event d :=
  {ω | ω ∈ E ∧ rmSeen r x z ω = ↑s}

private def rmKnown (r : ℝ) (x z : Lattice d) (E : Event d) : Prop :=
  ∀ ω ω' : Configuration d, (∀ v, connected r ω x v ↔ connected r ω' x v) →
    (∀ v, connected r ω z v ↔ connected r ω' z v) → (ω ∈ E ↔ ω' ∈ E)

private theorem rmStateMeas (b : Basics d r p) (x z : Lattice d) {E : Event d}
    (m : MeasurableSet E) (s : Sites d) : MeasurableSet (rmState r x z E s) := by
  classical
  let H (v : Lattice d) := rmL r x v ∪ rmL r z v
  have h (v : Lattice d) : MeasurableSet (H v) :=
    (b.meas _ (rmW x v)).union (b.meas _ (rmW z v))
  have eq : rmState r x z E s = E ∩ ⋂ v, if v ∈ s then H v else (H v)ᶜ := by
    ext ω
    change (ω ∈ E ∧ rmSeen r x z ω = ↑s) ↔ _
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.ext_iff, Finset.mem_coe]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro v
    by_cases hv : v ∈ s
    · rw [if_pos hv, iff_true_intro hv, iff_true]
      rfl
    · rw [if_neg hv, iff_false_intro hv, iff_false]
      rfl
  rw [eq]
  apply m.inter
  apply MeasurableSet.iInter
  intro v
  split
  · exact h v
  · exact (h v).compl

private theorem rmMatch {ω ω' : Configuration d} {S : Set (Lattice d)} {x : Lattice d}
    (sub : ∀ v, connected r ω x v → v ∈ S)
    (eq : ω ∩ rmInc S = ω' ∩ rmInc S) (v : Lattice d) :
    connected r ω x v ↔ connected r ω' x v := by
  constructor
  · intro h
    induction h with
    | refl => exact rmRefl
    | @tail a c old step ih =>
      have t : s(a,c) ∈ ω ∩ rmInc S := ⟨step.2.2,rmIncPair.mpr (.inl (sub a old))⟩
      rw [eq] at t
      exact Relation.ReflTransGen.tail ih ⟨step.1,step.2.1,t.1⟩
  · intro h
    induction h with
    | refl => exact rmRefl
    | @tail a c _ step ih =>
      have t : s(a,c) ∈ ω' ∩ rmInc S := ⟨step.2.2,rmIncPair.mpr (.inl (sub a ih))⟩
      rw [← eq] at t
      exact Relation.ReflTransGen.tail ih ⟨step.1,step.2.1,t.1⟩

private theorem rmStateRead {x z : Lattice d} {E : Event d}
    (kn : rmKnown r x z E) (s : Sites d) : readsOnly (rmInc ↑s) (rmState r x z E s) := by
  have go (ω ω' : Configuration d) (eq : ω ∩ rmInc ↑s = ω' ∩ rmInc ↑s)
      (h : ω ∈ rmState r x z E s) : ω' ∈ rmState r x z E s := by
    have sx : ∀ v, connected r ω x v → v ∈ (↑s : Set (Lattice d)) := by
      rw [← h.2]
      exact fun _ hv => Or.inl hv
    have sz : ∀ v, connected r ω z v → v ∈ (↑s : Set (Lattice d)) := by
      rw [← h.2]
      exact fun _ hv => Or.inr hv
    have a := rmMatch sx eq
    have c := rmMatch sz eq
    refine ⟨(kn ω ω' a c).mp h.1, ?_⟩
    rw [← h.2]
    exact Set.ext (fun v => (or_congr (a v) (c v)).symm)
  exact fun ω ω' eq => ⟨go ω ω' eq, go ω' ω eq.symm⟩

private theorem rmAvoidW (S : Set (Lattice d)) (a c : Lattice d) :
    witnessed (rmAvoid r S a c) := by
  intro ω
  constructor
  · rintro ⟨ha,hc⟩
    obtain ⟨s,hs,h⟩ := finite_path hc
    exact ⟨s, fun _ he => (hs he).1, ha, enlarge (ω' := (↑s : Configuration d) \ rmInc S) (fun _ he => ⟨he,(hs he).2⟩) h⟩
  · rintro ⟨s,hs,ha,hc⟩
    exact ⟨ha,enlarge (ω := (↑s : Configuration d) \ rmInc S) (ω' := ω \ rmInc S) (fun _ he => ⟨hs he.1,he.2⟩) hc⟩

private theorem rmAvoidRead (S : Set (Lattice d)) (a c : Lattice d) :
    readsOnly (rmInc S)ᶜ (rmAvoid r S a c) := by
  intro ω ω' eq
  change ω \ rmInc S = ω' \ rmInc S at eq
  simp only [rmAvoid, Set.mem_ofPred_eq, eq]

private theorem rmAvoidBd (b : Basics d r p) (s : Sites d) (a c : Lattice d) :
    rmT r p a c ≤ mass p (rmAvoid r ↑s a c) + ∑ v ∈ s, rmT r p a v * rmT r p c v := by
  rw [← rmMass b a c]
  apply le_trans (rmUnion (G := rmL r a c \ rmAvoid r ↑s a c)
    (fun ω h => or_iff_not_imp_left.mpr fun n => ⟨h,n⟩))
  apply add_le_add le_rfl
  exact (rmFin (F := fun v => apartBits (rmL r a v) (rmL r c v)) (s := s)
    (fun _ h => rmHas h.1 h.2)).trans (Finset.sum_le_sum (fun v _ => rmTwo b a c v))

private def rmNext (r : ℝ) (x z : Lattice d) (E : Event d) (a c : Lattice d) : Event d :=
  {ω | ω ∈ E ∧ connected r ω a c ∧ a ∉ rmSeen r x z ω}

private def rmTouch (r : ℝ) (x z : Lattice d) (E : Event d) (v : Lattice d) : Event d :=
  {ω | ω ∈ E ∧ v ∈ rmSeen r x z ω}

private theorem rmExpose (b : Basics d r p) (x z : Lattice d) (E : Event d)
    (m : MeasurableSet E) (kn : rmKnown r x z E) (a c : Lattice d) (M : ℝ)
    (cost : ∀ V : Sites d, ∑ v ∈ V, mass p (rmTouch r x z E v) *
      (rmT r p a v * rmT r p c v) ≤ M) :
    mass p E * rmT r p a c ≤ mass p (rmNext r x z E a c) + M := by
  classical
  have := rmProb d p
  let A := rmState r x z E
  let G (s : Sites d) := rmAvoid r ↑s a c
  have ma (s : Sites d) : MeasurableSet (A s) := rmStateMeas b x z m s
  have mg (s : Sites d) : MeasurableSet (G s) := b.meas _ (rmAvoidW _ _ _)
  have dis (s t : Sites d) (ne : s ≠ t) : Disjoint (A s) (A t) :=
    Set.disjoint_left.mpr (fun _ u v => ne (Finset.coe_injective (u.2.symm.trans v.2)))
  let D : Event d := {ω | ω ∈ E ∧ (rmSeen r x z ω).Finite}
  have red : mass p E ≤ mass p D := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [b.finite x, b.finite z] with ω hx hz he
    exact ⟨he,hx.union hz⟩
  apply le_trans (mul_le_mul_of_nonneg_right red (rmP b a c).le)
  rw [← le_div_iff₀ (rmP b a c)]
  apply rmCover (F := A)
  · rintro ω ⟨he,hf⟩
    exact ⟨hf.toFinset,he,hf.coe_toFinset.symm⟩
  intro T
  rw [le_div_iff₀ (rmP b a c), Finset.sum_mul]
  let f (v : Lattice d) := rmT r p a v * rmT r p c v
  let V := T.biUnion id
  calc
    _ ≤ ∑ s ∈ T, (mass p (A s ∩ G s) + ∑ v ∈ V, if v ∈ s then mass p (A s) * f v else 0) := by
      apply Finset.sum_le_sum
      intro s hs
      have ind := b.indep (rmInc ↑s) (A s) (G s) (ma s) (mg s)
        (rmStateRead kn s) (rmAvoidRead _ _ _)
      have sub : s ⊆ V := fun v hv => Finset.mem_biUnion.mpr ⟨s,hs,hv⟩
      have eq : V.filter (fun v => v ∈ s) = s := by
        ext v
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h => sub h
      rw [ind, ← Finset.sum_filter, eq, ← Finset.mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left (rmAvoidBd b s a c) (rmNN p _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply add_le_add
      · apply rmDisj
        · rintro s _ ω ⟨hA,ha,hc⟩
          exact ⟨hA.1,enlarge Set.sdiff_subset hc,by rw [hA.2]; exact ha⟩
        · exact fun s _ => (ma s).inter (mg s)
        · exact fun s _ t _ ne => (dis s t ne).mono Set.inter_subset_left Set.inter_subset_left
      · rw [Finset.sum_comm]
        apply le_trans _ (cost V)
        apply Finset.sum_le_sum
        intro v _
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (rmP b _ _).le (rmP b _ _).le)
        apply rmDisj
        · intro s hs ω ha
          exact ⟨ha.1,by rw [ha.2]; exact (Finset.mem_filter.mp hs).2⟩
        · exact fun s _ => ma s
        · exact fun s _ t _ ne => dis s t ne

/- Three successful pairs in distinct clusters. For the second exposure,
a contact with either previous cluster has witnesses disjoint from the
other pair. This preserves the other pair's small probability factor. -/

private def rmJoint (r : ℝ) (x y v : Lattice d) : Event d :=
  rmL r x y ∩ rmL r x v

private theorem rmJointW (x y v : Lattice d) : witnessed (rmJoint r x y v) := by
  classical
  intro ω
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨s,hs,ps⟩ := finite_path h
    obtain ⟨t,ht,pt⟩ := finite_path k
    refine ⟨s ∪ t, ?_⟩
    rw [Finset.coe_union]
    exact ⟨Set.union_subset hs ht,enlarge Set.subset_union_left ps,enlarge Set.subset_union_right pt⟩
  · rintro ⟨s,hs,h,k⟩
    exact ⟨enlarge hs h,enlarge hs k⟩

private theorem rmPrice (b : Basics d r p) {S : Set (Lattice d)} (sm : rmSmall r p S)
    (x y a c : Lattice d) (sep : rmSep S x y a c) (V : Sites d) :
    ∑ v ∈ V, mass p (rmJoint r x y v) * (rmT r p a v * rmT r p c v) ≤
      rmT r p x y * rmT r p a c / 8 := by
  apply rmExtend V _ (fun v u => rmCost r p x y a c u v) _ _ _ (fun U => sm _ _ _ _ sep U V)
  · intro v u
    exact mul_nonneg (mul_nonneg (mul_nonneg (rmP b _ _).le (rmP b _ _).le)
      (rmP b _ _).le) (mul_nonneg (rmP b _ _).le (rmP b _ _).le)
  · intro v M bd
    rw [← le_div_iff₀ (mul_pos (rmP b _ _) (rmP b _ _))]
    apply rmCover (F := rmTree r x y v) (fun _ h => rmBranch h.1 h.2)
    intro U
    rw [le_div_iff₀ (mul_pos (rmP b _ _) (rmP b _ _)), Finset.sum_mul]
    exact le_trans (Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_right
      (rmThree b x y v u) (mul_nonneg (rmP b a v).le (rmP b c v).le))) (bd U)

private def rmPair (r : ℝ) (x y z t : Lattice d) : Event d :=
  {ω | connected r ω x y ∧ connected r ω z t ∧ ¬ connected r ω x z}

private theorem rmPairBd (b : Basics d r p) {S : Set (Lattice d)} (sm : rmSmall r p S)
    (x y z t : Lattice d) (sep : rmSep S x y z t) :
    rmT r p x y * rmT r p z t - rmT r p x y * rmT r p z t / 8 ≤
      mass p (rmPair r x y z t) := by
  have eq : rmNext r x x (rmL r x y) z t = rmPair r x y z t := by
    ext ω
    simp only [rmNext,rmSeen,rmPair,rmL,Set.mem_ofPred_eq,or_self]
  have he := rmExpose b x x (rmL r x y) (b.meas _ (rmW _ _))
    (fun _ _ hx _ => hx y) z t (rmT r p x y * rmT r p z t / 8) (by
      intro V
      apply le_trans _ (rmPrice b sm _ _ _ _ sep V)
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_right (rmMono fun _ h => ⟨h.1,h.2.elim id id⟩)
        (mul_nonneg (rmP b _ _).le (rmP b _ _).le))
  rw [eq, rmMass b] at he
  exact sub_le_iff_le_add.mpr he

private theorem rmOff {ω : Configuration d} {x z t : Lattice d}
    (ne : ¬ connected r ω x z) (h : connected r ω z t) :
    connected r (ω \ rmInc {v | connected r ω x v}) z t := by
  induction h with
  | refl => exact rmRefl
  | @tail u v old step ih =>
    refine Relation.ReflTransGen.tail ih ⟨step.1,step.2.1,step.2.2,?_⟩
    intro e
    rcases rmIncPair.mp e with hu | hv
    · exact ne (rmTrans hu (back old))
    · exact ne (rmTrans hv (back (Relation.ReflTransGen.tail old step)))

private theorem rmIn {ω : Configuration d} {x y : Lattice d} (h : connected r ω x y) :
    connected r (ω ∩ rmInc {v | connected r ω x v}) x y := by
  induction h with
  | refl => exact rmRefl
  | tail old step ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨step.1,step.2.1,step.2.2,rmIncPair.mpr (.inl old)⟩

private theorem rmOwn {ω : Configuration d} {x y v z t : Lattice d}
    (xy : connected r ω x y) (xv : connected r ω x v)
    (zt : connected r ω z t) (ne : ¬ connected r ω x z) :
    ω ∈ apartBits (rmJoint r x y v) (rmL r z t) :=
  rmApart (rmJointW _ _ _) (rmW _ _) Set.inter_subset_left Set.sdiff_subset
    (Set.disjoint_left.mpr fun _ h g => g.2 h.2) ⟨rmIn xy,rmIn xv⟩ (rmOff ne zt)

private theorem rmTouchBd (b : Basics d r p) (x y z t v : Lattice d) :
    mass p (rmTouch r x z (rmPair r x y z t) v) ≤
      mass p (rmJoint r x y v) * rmT r p z t + mass p (rmJoint r z t v) * rmT r p x y := by
  rw [← rmMass b z t, ← rmMass b x y]
  apply le_trans _ (add_le_add (b.bk _ _ (rmJointW _ _ _) (rmW _ _))
    (b.bk _ _ (rmJointW _ _ _) (rmW _ _)))
  apply rmUnion
  rintro ω ⟨⟨xy,zt,ne⟩,xv | zv⟩
  · exact .inl (rmOwn xy xv zt ne)
  · exact .inr (rmOwn zt zv xy (fun zx => ne (back zx)))

private def rmThreePairs (r : ℝ) (x y z t a c : Lattice d) : Event d :=
  rmNext r x z (rmPair r x y z t) a c

private theorem rmSeparated (b : Basics d r p) {S : Set (Lattice d)} (sm : rmSmall r p S)
    (x y z t a c : Lattice d) (h₁ : rmSep S x y z t) (h₂ : rmSep S x y a c)
    (h₃ : rmSep S z t a c) :
    rmT r p x y * rmT r p z t * rmT r p a c / 2 ≤
      mass p (rmThreePairs r x y z t a c) := by
  have m : MeasurableSet (rmPair r x y z t) :=
    (b.meas _ (rmW x y)).inter ((b.meas _ (rmW z t)).inter (b.meas _ (rmW x z)).compl)
  have kn : rmKnown r x z (rmPair r x y z t) := fun _ _ hx hz =>
    and_congr (hx y) (and_congr (hz t) (not_congr (hx z)))
  have h := rmExpose b x z _ m kn a c
    (rmT r p x y * rmT r p a c / 8 * rmT r p z t +
     rmT r p z t * rmT r p a c / 8 * rmT r p x y) (by
      intro V
      apply le_trans _ (add_le_add
        (mul_le_mul_of_nonneg_right (rmPrice b sm _ _ _ _ h₂ V) (rmP b z t).le)
        (mul_le_mul_of_nonneg_right (rmPrice b sm _ _ _ _ h₃ V) (rmP b x y).le))
      rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro v _
      apply le_trans (mul_le_mul_of_nonneg_right (rmTouchBd b x y z t v)
        (mul_nonneg (rmP b a v).le (rmP b c v).le))
      exact le_of_eq (by ring))
  unfold rmThreePairs
  linarith only [h, mul_le_mul_of_nonneg_right (rmPairBd b sm _ _ _ _ h₁) (rmP b a c).le,
    mul_pos (mul_pos (rmP b x y) (rmP b z t)) (rmP b a c)]

/- Finite connected sets for joining the three pairs. Positivity of the
two-point function supplies such sets. Open all internal bits. The test
that this joins the three roots and that deleting those bits separates
them reads only the external bits. -/

private def rmInside (Q : Sites d) : Finset (Bond d) :=
  (Q ×ˢ Q).image fun a => s(a.1,a.2)

private theorem rmIns {Q : Sites d} {x y : Lattice d} :
    s(x,y) ∈ rmInside Q ↔ x ∈ Q ∧ y ∈ Q := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hm,he⟩ := Finset.mem_image.mp h
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hm
    change s(u,v) = s(x,y) at he
    rcases Sym2.eq_iff.mp he with e | e
    · exact ⟨e.1 ▸ hu, e.2 ▸ hv⟩
    · exact ⟨e.2 ▸ hv, e.1 ▸ hu⟩
  · intro h
    exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr h, rfl⟩

private theorem rmInsSub {Q R : Sites d} (h : Q ⊆ R) :
    (↑(rmInside Q) : Configuration d) ⊆ ↑(rmInside R) := by
  intro e he
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
  have hs := Finset.mem_product.mp hq
  exact rmIns.mpr ⟨h hs.1,h hs.2⟩

private def rmSpan (r : ℝ) (Q : Sites d) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, connected r ↑(rmInside Q) x y

private theorem rmSpan0 {Q : Sites d} {o : Lattice d}
    (h : ∀ x ∈ Q, connected r ↑(rmInside Q) o x) : rmSpan r Q :=
  fun _ hx _ hy => rmTrans (back (h _ hx)) (h _ hy)

private theorem rmSpanJoin {Q R : Sites d} {o : Lattice d} (q : rmSpan r Q)
    (t : rmSpan r R) (u : o ∈ Q) (v : o ∈ R) : rmSpan r (Q ∪ R) := by
  apply rmSpan0 (o := o)
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact enlarge (rmInsSub Finset.subset_union_left) (q _ u _ h)
  · exact enlarge (rmInsSub Finset.subset_union_right) (t _ v _ h)

private theorem rmSpanPath {ω : Configuration d} {x y : Lattice d} (h : connected r ω x y) :
    ∃ Q : Sites d, x ∈ Q ∧ y ∈ Q ∧ rmSpan r Q := by
  classical
  induction h with
  | refl =>
    exact ⟨{x}, Finset.mem_singleton_self _,Finset.mem_singleton_self _,
      rmSpan0 (o := x) (fun v hv => by rw [Finset.mem_singleton.mp hv]; exact rmRefl)⟩
  | @tail a c _ step ih =>
    obtain ⟨Q,hx,ha,q⟩ := ih
    refine ⟨insert c Q,Finset.mem_insert_of_mem hx,Finset.mem_insert_self _ _,rmSpan0 (o := a) ?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with he | hq
    · subst v
      exact Relation.ReflTransGen.single ⟨step.1,step.2.1,rmIns.mpr
        ⟨Finset.mem_insert_of_mem ha,Finset.mem_insert_self _ _⟩⟩
    · exact enlarge (rmInsSub (Finset.subset_insert _ _)) (q a ha v hq)

private theorem rmSpanGet (b : Basics d r p) (y : Lattice d) :
    ∃ Q : Sites d, 0 ∈ Q ∧ y ∈ Q ∧ rmSpan r Q := by
  have h : (rmL r 0 y).Nonempty := by
    by_contra e
    have hh := rmP b 0 y
    rw [← rmMass b,Set.not_nonempty_iff_eq_empty.mp e] at hh
    simp [mass] at hh
  obtain ⟨ω,hω⟩ := h
  exact rmSpanPath hω

private theorem rmShift (v : Lattice d) {Q : Sites d} (q : rmSpan r Q) :
    rmSpan r (shift v Q) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
  apply rmMove1
  apply enlarge _ (q a ha c hc)
  intro e he
  obtain ⟨⟨u,t⟩,hm,rfl⟩ := Finset.mem_image.mp he
  have hh := Finset.mem_product.mp hm
  change s(v+u,v+t) ∈ rmInside (shift v Q)
  exact rmIns.mpr ⟨Finset.mem_image_of_mem _ hh.1,Finset.mem_image_of_mem _ hh.2⟩

private def rmForce (r : ℝ) (D : Configuration d) (x y : Lattice d) : Event d :=
  {ω | connected r (ω ∪ D) x y}

private def rmErase (r : ℝ) (D : Configuration d) (x y : Lattice d) : Event d :=
  {ω | connected r (ω \ D) x y}

private theorem rmForceW (D : Configuration d) (x y : Lattice d) :
    witnessed (rmForce r D x y) := by
  classical
  intro ω
  constructor
  · intro h
    obtain ⟨s,hs,hc⟩ := finite_path (show connected r (ω ∪ D) x y from h)
    refine ⟨s.filter (fun e => e ∈ ω), fun _ he => (Finset.mem_filter.mp he).2,
      enlarge ?_ hc⟩
    intro e he
    exact (hs he).imp (fun h => Finset.mem_filter.mpr ⟨he,h⟩) id
  · rintro ⟨s,hs,hc⟩
    exact enlarge (fun _ he => Or.imp (fun h => hs h) id he) hc

private theorem rmEraseW (D : Configuration d) (x y : Lattice d) :
    witnessed (rmErase r D x y) := by
  intro ω
  constructor
  · intro h
    obtain ⟨s,hs,hc⟩ := finite_path (show connected r (ω \ D) x y from h)
    exact ⟨s, fun _ he => (hs he).1,enlarge (ω' := (↑s : Configuration d) \ D) (fun _ he => ⟨he,(hs he).2⟩) hc⟩
  · rintro ⟨s,hs,hc⟩
    exact enlarge (ω := (↑s : Configuration d) \ D) (ω' := ω \ D) (fun _ he => ⟨hs he.1,he.2⟩) hc

private def rmInput (r : ℝ) (D : Configuration d) (x z a : Lattice d) : Event d :=
  rmForce r D x z ∩ rmForce r D x a ∩
    (rmErase r D x z ∪ rmErase r D x a ∪ rmErase r D z a)ᶜ

private def rmOpen (D : Finset (Bond d)) : Event d :=
  {ω | (↑D : Configuration d) ⊆ ω}

private def rmOutput (r : ℝ) (Q : Sites d) (x z a : Lattice d) : Event d :=
  rmOpen (rmInside Q) ∩ rmInput r ↑(rmInside Q) x z a

private theorem rmOpenW (D : Finset (Bond d)) : witnessed (rmOpen D) :=
  fun _ => ⟨fun h => ⟨D,h,fun _ t => t⟩, fun ⟨_,h,g⟩ => Set.Subset.trans g h⟩

private theorem rmInputM (b : Basics d r p) (D : Configuration d) (x z a : Lattice d) :
    MeasurableSet (rmInput r D x z a) :=
  ((b.meas _ (rmForceW _ _ _)).inter (b.meas _ (rmForceW _ _ _))).inter
    (((b.meas _ (rmEraseW _ _ _)).union (b.meas _ (rmEraseW _ _ _))).union
      (b.meas _ (rmEraseW _ _ _))).compl

private theorem rmInputR (D : Configuration d) (x z a : Lattice d) :
    readsOnly Dᶜ (rmInput r D x z a) := by
  intro ω ω' h
  change ω \ D = ω' \ D at h
  have e : ω ∪ D = ω' ∪ D := by
    rw [← Set.sdiff_union_self, h, Set.sdiff_union_self]
  simp only [rmInput,rmErase,rmForce,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_union,
    Set.mem_ofPred_eq,h,e]

private theorem rmOutputMass (b : Basics d r p) (Q : Sites d) (x z a : Lattice d) :
    mass p (rmOutput r Q x z a) =
      (p : ℝ) ^ (rmInside Q).card * mass p (rmInput r ↑(rmInside Q) x z a) := by
  let D := rmInside Q
  have op : readsOnly ↑D (rmOpen D) := by
    intro ω ω' eq
    constructor
    · intro h e he
      have t : e ∈ ω ∩ (↑D : Configuration d) := ⟨h he,he⟩
      rw [eq] at t
      exact t.1
    · intro h e he
      have t : e ∈ ω' ∩ (↑D : Configuration d) := ⟨h he,he⟩
      rw [← eq] at t
      exact t.1
  have prob : mass p (rmOpen D) = (p : ℝ)^D.card := by
    simpa [rmOpen] using b.bits D ∅ (by simp)
  unfold rmOutput
  rw [b.indep ↑D _ _ (b.meas _ (rmOpenW D)) (rmInputM b _ _ _ _) op (rmInputR _ _ _ _),prob]

/- Outputs for disjoint sets cannot coexist. With both sets of internal
bits deleted, each of the three roots still reaches one of the sets.
Two reach the same one. Reopening that one alone contradicts separation
by deletion of the other. -/

private theorem rmPermit {x y z t a c : Lattice d} {Q : Sites d} (q : rmSpan r Q)
    (hy : y ∈ Q) (ht : t ∈ Q) (hc : c ∈ Q) :
    rmThreePairs r x y z t a c ⊆ rmInput r ↑(rmInside Q) x z a := by
  rintro ω ⟨⟨xy,zt,ne⟩,ac,ns⟩
  have link {i j k l : Lattice d} (h : connected r ω i j) (g : connected r ω k l)
      (hj : j ∈ Q) (hl : l ∈ Q) : connected r (ω ∪ ↑(rmInside Q)) i k :=
    rmTrans (enlarge Set.subset_union_left h)
      (rmTrans (enlarge Set.subset_union_right (q j hj l hl))
        (enlarge Set.subset_union_left (back g)))
  refine ⟨⟨link xy zt hy ht,link xy ac hy hc⟩,?_⟩
  rintro ((e | e) | e)
  · exact ne (enlarge Set.sdiff_subset e)
  · exact ns (.inl (enlarge Set.sdiff_subset e))
  · exact ns (.inr (enlarge Set.sdiff_subset e))

private theorem rmOutputSub (Q : Sites d) (x z a : Lattice d) :
    rmOutput r Q x z a ⊆ rmJoint r x z a := by
  rintro ω ⟨h,⟨xz,xa⟩,_⟩
  have sub : ω ∪ ↑(rmInside Q) ⊆ ω := Set.union_subset (fun _ he => he) h
  exact ⟨enlarge sub xz,enlarge sub xa⟩

private def rmTo (r : ℝ) (ω : Configuration d) (Q : Sites d) (i : Lattice d) : Prop :=
  ∃ u ∈ Q, connected r ω i u

private theorem rmChoose {Q R : Sites d} {ω : Configuration d} {i j : Lattice d}
    (h : connected r ω i j) (ne : ¬ connected r (ω \ ↑(rmInside Q)) i j) :
    rmTo r (ω \ (↑(rmInside Q) ∪ ↑(rmInside R))) Q i ∨
    rmTo r (ω \ (↑(rmInside Q) ∪ ↑(rmInside R))) R i := by
  rcases rmStop h (↑(rmInside Q) ∪ ↑(rmInside R)) with a | ⟨u,v,he,_,_,_,p⟩
  · exact False.elim (ne (enlarge (ω' := ω \ ↑(rmInside Q)) (fun _ g => ⟨g.1,fun b => g.2 (.inl b)⟩) a))
  · rcases he with e | e
    · exact .inl ⟨u,(rmIns.mp e).1,p⟩
    · exact .inr ⟨u,(rmIns.mp e).1,p⟩

private theorem rmJoin {Q R : Sites d} (q : rmSpan r Q) (dis : Disjoint Q R)
    {ω B : Configuration d} (op : ↑(rmInside Q) ⊆ ω) (sub : B ⊆ ω \ ↑(rmInside R))
    {i j : Lattice d} (a : rmTo r B Q i) (c : rmTo r B Q j) :
    connected r (ω \ ↑(rmInside R)) i j := by
  obtain ⟨u,hu,iu⟩ := a
  obtain ⟨v,hv,jv⟩ := c
  have incl : (↑(rmInside Q) : Configuration d) ⊆ ω \ ↑(rmInside R) := by
    intro e he
    refine ⟨op he,?_⟩
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
    exact fun h => Finset.disjoint_left.mp dis (Finset.mem_product.mp hw).1 (rmIns.mp h).1
  exact rmTrans (enlarge sub iu) (rmTrans (enlarge incl (q _ hu _ hv)) (back (enlarge sub jv)))

private theorem rmNoTwo {Q R : Sites d} {ω B : Configuration d}
    {x z a : Lattice d} (q : rmSpan r Q) (dis : Disjoint Q R)
    (op : ↑(rmInside Q) ⊆ ω) (sub : B ⊆ ω \ ↑(rmInside R))
    (h : ω ∈ rmOutput r R x z a) :
    ¬ ((rmTo r B Q x ∧ rmTo r B Q z) ∨ (rmTo r B Q x ∧ rmTo r B Q a) ∨
        (rmTo r B Q z ∧ rmTo r B Q a)) := by
  rintro (⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩)
  · exact h.2.2 (.inl (.inl (rmJoin q dis op sub u v)))
  · exact h.2.2 (.inl (.inr (rmJoin q dis op sub u v)))
  · exact h.2.2 (.inr (rmJoin q dis op sub u v))

private theorem rmNoBoth {Q R : Sites d} (q : rmSpan r Q) (t : rmSpan r R)
    (dis : Disjoint Q R) (x z a : Lattice d) :
    Disjoint (rmOutput r Q x z a) (rmOutput r R x z a) := by
  apply Set.disjoint_left.mpr
  intro ω h k
  let B : Configuration d := ω \ (↑(rmInside Q) ∪ ↑(rmInside R))
  have noQ := rmNoTwo (B := B) q dis h.1 (fun _ g => ⟨g.1,fun e => g.2 (.inr e)⟩) k
  have noR := rmNoTwo (B := B) t dis.symm k.1 (fun _ g => ⟨g.1,fun e => g.2 (.inl e)⟩) h
  obtain ⟨xz,xa⟩ := rmOutputSub Q x z a h
  have nxz : ¬ connected r (ω \ ↑(rmInside Q)) x z := fun e => h.2.2 (.inl (.inl e))
  have nxa : ¬ connected r (ω \ ↑(rmInside Q)) x a := fun e => h.2.2 (.inl (.inr e))
  have i := rmChoose (R := R) xz nxz
  have j := rmChoose (Q := Q) (R := R) (back xz) (fun e => nxz (back e))
  have l := rmChoose (Q := Q) (R := R) (back xa) (fun e => nxa (back e))
  change rmTo r B Q x ∨ rmTo r B R x at i
  change rmTo r B Q z ∨ rmTo r B R z at j
  change rmTo r B Q a ∨ rmTo r B R a at l
  rcases i with u | u <;> rcases j with v | v <;> rcases l with w | w
  all_goals first
    | exact noQ (.inl ⟨u,v⟩)
    | exact noR (.inl ⟨u,v⟩)
    | exact noQ (.inr (.inl ⟨u,w⟩))
    | exact noR (.inr (.inl ⟨u,w⟩))
    | exact noQ (.inr (.inr ⟨v,w⟩))
    | exact noR (.inr (.inr ⟨v,w⟩))

/- Sum over translates. Greedily remove a translate of maximum mass and
all its neighbors. At most |Q|^2 translates are removed per step. -/

private theorem rmPack (b : Basics d r p) {Q : Sites d} (q : rmSpan r Q) (q0 : 0 ∈ Q)
    (x z a : Lattice d) (V : Sites d) :
    ∑ v ∈ V, mass p (rmOutput r (shift v Q) x z a) ≤
      ((Q ×ˢ Q).card : ℝ) * mass p (rmJoint r x z a) := by
  classical
  have := rmProb d p
  let F (v : Lattice d) := rmOutput r (shift v Q) x z a
  let N := (Q ×ˢ Q).card
  have ms (v : Lattice d) : MeasurableSet (F v) :=
    (b.meas _ (rmOpenW _)).inter (rmInputM b _ _ _ _)
  suffices ∀ E : Event d, (∀ v ∈ V, F v ⊆ E) →
      ∑ v ∈ V, mass p (F v) ≤ (N : ℝ) * mass p E from
    this _ (fun _ _ => rmOutputSub _ _ _ _)
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro E sub
    rcases V.eq_empty_or_nonempty with e | ne
    · rw [e, Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg _) (rmNN p _)
    obtain ⟨v,hv,maxv⟩ := Finset.exists_max_image V (fun i => mass p (F i)) ne
    let H := (Q ×ˢ Q).image (fun t => v + t.1 - t.2)
    have vh : v ∈ H := Finset.mem_image.mpr
      ⟨(0,0),Finset.mem_product.mpr ⟨q0,q0⟩,by simp⟩
    have subVH : V ∩ H ⊆ V := Finset.inter_subset_left
    have recBd := ih (V \ (V ∩ H)) (Finset.sdiff_ssubset subVH ⟨v,Finset.mem_inter.mpr ⟨hv,vh⟩⟩) (E \ F v) (by
      intro u hu ω he
      obtain ⟨hu,notin⟩ := Finset.mem_sdiff.mp hu
      have dis : Disjoint (shift v Q) (shift u Q) := by
        apply Finset.disjoint_left.mpr
        intro m hm hm'
        obtain ⟨s,hs,hs'⟩ := Finset.mem_image.mp hm
        obtain ⟨t,ht,ht'⟩ := Finset.mem_image.mp hm'
        apply notin
        apply Finset.mem_inter.mpr
        refine ⟨hu,?_⟩
        refine Finset.mem_image.mpr ⟨(s,t),Finset.mem_product.mpr ⟨hs,ht⟩,?_⟩
        change v + s - t = u
        rw [hs',← ht',add_sub_cancel_right]
      exact ⟨sub u hu he,fun h => Set.disjoint_left.mp
        (rmNoBoth (rmShift v q) (rmShift u q) dis x z a) h he⟩)
    have cnt : ((V ∩ H).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast ((Finset.card_le_card (Finset.inter_subset_right : V ∩ H ⊆ H)).trans
        Finset.card_image_le : (V ∩ H).card ≤ N)
    have loc : ∑ u ∈ V ∩ H, mass p (F u) ≤ (N:ℝ) * mass p (F v) := by
      apply le_trans (Finset.sum_le_sum (s := V ∩ H)
        (fun u hu => maxv u (Finset.mem_inter.mp hu).1))
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cnt (rmNN p _)
    have eq : mass p (E \ F v) = mass p E - mass p (F v) :=
      measureReal_sdiff (sub v hv) (ms v)
    rw [eq] at recBd
    rw [← Finset.sum_sdiff (f := fun i => mass p (F i)) subVH]
    exact (add_le_add recBd loc).trans_eq (by ring)

private def rmProd (r : ℝ) (p : UnitInterval) (x z w v : Lattice d) : ℝ :=
  rmT r p x v * rmT r p z v * rmT r p w v

private theorem rmTiny (b : Basics d r p) (x z w v : Lattice d) :
    rmProd r p x z w v ≤ mass p (rmJoint r x z w) := by
  unfold rmProd
  rw [rmSym b z v,← rmMass b x v,← rmMass b v z,← rmMass b w v]
  apply le_trans (mul_le_mul_of_nonneg_right (b.fkg _ _ (rmW _ _) (rmW _ _)) (rmNN p _))
  have eq : rmL r x v ∩ rmL r v z = rmJoint r v x z := by
    ext ω
    exact ⟨fun h => ⟨back h.1,h.2⟩,fun h => ⟨back h.1,h.2⟩⟩
  rw [eq]
  apply le_trans (b.fkg _ _ (rmJointW _ _ _) (rmW _ _))
  exact rmMono fun _ h => ⟨rmTrans (back h.1.1) h.1.2,rmTrans (back h.1.1) (back h.2)⟩

private theorem rmTriple (z w : Lattice d) :
    triple r p z w = mass p (rmJoint r 0 z w) := by
  rw [triple,both,three_event,singleton_event,singleton_event]
  rfl

private theorem rmBase (b : Basics d r p) (z w : Lattice d) :
    twoPoint r p z * twoPoint r p w ≤ triple r p z w := by
  rw [rmTriple]
  exact b.fkg _ _ (rmW _ _) (rmW _ _)

private theorem rmPositive (b : Basics d r p) (z w : Lattice d) :
    0 < triple r p z w := (mul_pos (b.tau _) (b.tau _)).trans_le (rmBase b _ _)

private theorem rmRest {Q : Sites d} {S : Set (Lattice d)} (sm : rmSmall r p S)
    (b : Basics d r p) (q : rmSpan r Q) {i j : Lattice d} (q0 : 0 ∈ Q)
    (qi : i ∈ Q) (qj : j ∈ Q)
    (z w v : Lattice d) (h : rmSep S 0 v z (v+i) ∧ rmSep S 0 v w (v+j) ∧
      rmSep S z (v+i) w (v+j)) :
    ((p : ℝ)^((Q ×ˢ Q).card) * twoPoint r p i * twoPoint r p j / 2) *
      rmProd r p 0 z w v ≤ mass p (rmOutput r (shift v Q) 0 z w) := by
  have hv : v ∈ shift v Q := Finset.mem_image.mpr ⟨0,q0,add_zero _⟩
  have hi : v+i ∈ shift v Q := Finset.mem_image_of_mem _ qi
  have hj : v+j ∈ shift v Q := Finset.mem_image_of_mem _ qj
  have inp := (rmSeparated b sm _ _ _ _ _ _ h.1 h.2.1 h.2.2).trans
    (rmMono (rmPermit (rmShift v q) hv hi hj))
  have ci : rmT r p z v * twoPoint r p i ≤ rmT r p z (v+i) := by
    simpa only [rmT,add_sub_cancel_left] using rmChain b z v (v+i)
  have cj : rmT r p w v * twoPoint r p j ≤ rmT r p w (v+j) := by
    simpa only [rmT,add_sub_cancel_left] using rmChain b w v (v+j)
  have ct : (rmInside (shift v Q)).card ≤ (Q ×ˢ Q).card := by
    apply Finset.card_image_le.trans
    rw [Finset.card_product,Finset.card_product]
    exact Nat.mul_le_mul Finset.card_image_le Finset.card_image_le
  rw [rmOutputMass b]
  have prod := mul_le_mul (mul_le_mul_of_nonneg_left ci (rmP b 0 v).le) cj
    (mul_nonneg (rmP b _ _).le (b.tau _).le)
    (mul_nonneg (rmP b _ _).le (rmP b _ _).le)
  have estimate := mul_le_mul
    (pow_le_pow_of_le_one b.param.1.le b.param.2.le ct)
    ((div_le_div_of_nonneg_right prod (show (0:ℝ) ≤ 2 by norm_num)).trans inp)
    (div_nonneg (mul_nonneg (mul_nonneg (rmP b 0 v).le
      (mul_nonneg (rmP b z v).le (b.tau i).le)) (mul_nonneg (rmP b w v).le (b.tau j).le))
      (by norm_num)) (pow_nonneg b.param.1.le _)
  exact le_trans (le_of_eq (by unfold rmProd; ring)) estimate

/- Compare the entire three-arm sum with the actual triple probability.
Only boundedly many positions near the roots fail the separation tests.
Charge those individually by positive association. -/

private theorem rmCull (f : Lattice d → ℝ) (V : Sites d) (a : Lattice d) (T : Sites d)
    (M : ℝ) (nn : 0 ≤ M) (bd : ∀ v, v-a ∈ T → f v ≤ M) :
    ∃ U : Sites d, U ⊆ V ∧ (∀ v ∈ U, v-a ∉ T) ∧
      ∑ v ∈ V, f v ≤ ∑ v ∈ U, f v + T.card * M := by
  classical
  let W := V.filter (fun v => v-a ∈ T)
  have sub : W.image (fun v => v-a) ⊆ T := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hv).2
  have ct := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)] at ct
  refine ⟨V \ W,Finset.sdiff_subset,?_,?_⟩
  · intro v hv hh
    have t := Finset.mem_sdiff.mp hv
    exact t.2 (Finset.mem_filter.mpr ⟨t.1,hh⟩)
  · have eq := Finset.sum_sdiff (f := f) (show W ⊆ V from Finset.filter_subset _ _)
    rw [← eq]
    apply add_le_add le_rfl
    apply le_trans (Finset.sum_le_sum (s := W) (fun v hv => bd v (Finset.mem_filter.mp hv).2))
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ct) nn

private def rmControl {d : ℕ} (r : ℝ) (p : UnitInterval) (C : ℝ) : Prop :=
  ∀ᶠ zw in escapesTwice d, ∀ V : Sites d,
    ∑ v ∈ V, rmProd r p 0 zw.1 zw.2 v ≤ C * triple r p zw.1 zw.2

private theorem rmLower (hd : 6 < d) (b : Basics d r p) :
    ∃ C : ℝ, 0 < C ∧ rmControl (d := d) r p C := by
  classical
  have nb := b.nb
  obtain ⟨S,fs,sm⟩ := rmPrices hd b
  have out := rmOut S fs
  obtain ⟨i,ni⟩ := out.exists
  obtain ⟨j,nj,nji⟩ := (out.and ((rmEscape (fun t => t-i)
    (fun _ _ e => sub_left_inj.mp e)).eventually out)).exists
  obtain ⟨Q₁,o₁,i₁,s₁⟩ := rmSpanGet b i
  obtain ⟨Q₂,o₂,j₂,s₂⟩ := rmSpanGet b j
  let Q := Q₁ ∪ Q₂
  have q : rmSpan r Q := rmSpanJoin s₁ s₂ o₁ o₂
  have q0 : 0 ∈ Q := Finset.mem_union_left _ o₁
  have qi : i ∈ Q := Finset.mem_union_left _ i₁
  have qj : j ∈ Q := Finset.mem_union_right _ j₂
  let G (t : Lattice d) := -t ∉ S ∧ t+i ∉ S ∧ t+j ∉ S ∧ -(t+i) ∉ S
  have hg : ∀ᶠ t in atInfinity d, G t :=
    ((rmEscape (fun t => -t) neg_injective).eventually out).and
      (((rmEscape (fun t => t+i) (fun _ _ e => add_right_cancel e)).eventually out).and
        (((rmEscape (fun t => t+j) (fun _ _ e => add_right_cancel e)).eventually out).and
        ((rmEscape (fun t => -(t+i)) (fun _ _ e => add_right_cancel (neg_injective e))).eventually out)))
  let T := (rmFinite hg).toFinset
  have ok (t) (h : t ∉ T) : G t := by
    by_contra he
    exact h ((rmFinite hg).mem_toFinset.mpr he)
  let N : ℝ := (Q ×ˢ Q).card
  let A := (p : ℝ) ^ (Q ×ˢ Q).card * twoPoint r p i * twoPoint r p j / 2
  have ap : 0 < A := half_pos (mul_pos (mul_pos (pow_pos b.param.1 _) (b.tau i)) (b.tau j))
  have np : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N/A + 3 * T.card + 1,by positivity,?_⟩
  change ∀ᶠ z in atInfinity d, ∀ᶠ w in atInfinity d, ∀ V : Sites d,
    ∑ v ∈ V, rmProd r p 0 z w v ≤ (N/A + 3 * T.card + 1) * triple r p z w
  filter_upwards [out] with z nz
  filter_upwards [out, (rmEscape (fun t => t-z) (fun _ _ e => sub_left_inj.mp e)).eventually out]
    with w nw nwz
  intro V
  have nn := (rmPositive b z w).le
  have tiny (v) : rmProd r p 0 z w v ≤ triple r p z w := by
    rw [rmTriple]
    exact rmTiny b _ _ _ _
  have cut (U : Sites d) (a : Lattice d) :=
    rmCull (rmProd r p 0 z w) U a T _ nn (fun v _ => tiny v)
  obtain ⟨V₁,_,h₁,c₁⟩ := cut V 0
  obtain ⟨V₂,s₂',h₂,c₂⟩ := cut V₁ z
  obtain ⟨V₃,s₃,h₃,c₃⟩ := cut V₂ w
  have bd : A * ∑ v ∈ V₃, rmProd r p 0 z w v ≤ N * triple r p z w := by
    rw [Finset.mul_sum, rmTriple]
    apply le_trans _ (rmPack b q q0 0 z w V₃)
    apply Finset.sum_le_sum
    intro v hv
    have g₁ := ok _ (h₁ v (s₂' (s₃ hv)))
    have g₂ := ok _ (h₂ v (s₃ hv))
    have g₃ := ok _ (h₃ v hv)
    simp only [sub_zero] at g₁
    apply rmRest sm b q q0 qi qj
    refine ⟨⟨by simpa using nz,by simpa using g₁.2.1,?_,by simpa using ni⟩,
      ⟨by simpa using nw,by simpa using g₁.2.2.1,?_,by simpa using nj⟩,
      ⟨nwz,?_,?_,?_⟩⟩
    · rw [← neg_sub]
      exact g₂.1
    · rw [← neg_sub]
      exact g₃.1
    · rw [show v+j-z = v-z+j by abel]
      exact g₂.2.2.1
    · rw [show w-(v+i) = -(v-w+i) by abel]
      exact g₃.2.2.2
    · rw [add_sub_add_left_eq_sub]
      exact nji
  rw [mul_comm A] at bd
  have h := (le_div_iff₀ ap).mpr bd
  rw [mul_div_right_comm] at h
  linarith only [h,c₁,c₂,c₃,nn]

/- Every finite region has an outer boundary carrying at least 1/2 in
two-point mass. Hence finite sums grow without bound. Combined with the
three-arm comparison this makes the two-point product negligible. -/

private theorem rmRing (b : Basics d r p) (V : Sites d) :
    ∃ W : Sites d, Disjoint V W ∧ (1:ℝ)/2 ≤ ∑ v ∈ W, twoPoint r p v := by
  classical
  have nb := b.nb
  let H := insert 0 V
  let U := (rmBall d r).toFinset
  let W := H.biUnion (fun v => shift v U) \ H
  have hit {x y : Lattice d} (hx : x ∈ H) (hy : y ∉ H)
      (st : euclideanNorm (y-x) ≤ r) : y ∈ W := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hx,?_⟩,hy⟩
    exact Finset.mem_image.mpr ⟨y-x,(rmBall d r).mem_toFinset.mpr st,add_sub_cancel _ _⟩
  have keep {ω : Configuration d} {x : Lattice d}
      (h : connected r (ω \ rmInc ↑W) 0 x) : x ∈ H := by
    induction h with
    | refl => exact Finset.mem_insert_self _ _
    | tail _ step ih =>
      by_contra no
      exact step.2.2.2 (rmIncPair.mpr (.inr (hit ih no step.2.1)))
  obtain ⟨w,nw,bds⟩ := ((rmOut _ H.finite_toSet).and (rmAll W (rmOneBd b))).exists
  have upper : twoPoint r p w ≤ (∑ v ∈ W, twoPoint r p v) * (2 * twoPoint r p w) := by
    have eq : twoPoint r p w = mass p (rmL r 0 w) := rfl
    calc
      _ = mass p (rmL r 0 w) := eq
      _ ≤ ∑ v ∈ W, mass p (apartBits (rmL r 0 v) (rmL r w v)) := by
        apply rmFin
        intro ω h
        exact rmHas (S := ↑W) h (fun a => nw (keep a.2))
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro v hv
        apply le_trans (rmTwo b _ _ _)
        rw [rmSym b w v]
        have e : rmT r p 0 v = twoPoint r p v := by simp [rmT]
        rw [e]
        exact mul_le_mul_of_nonneg_left (bds v hv).2 (b.tau v).le
  refine ⟨W,Finset.disjoint_left.mpr (fun _ h he =>
    (Finset.mem_sdiff.mp he).2 (Finset.mem_insert_of_mem h)),?_⟩
  apply le_of_mul_le_mul_right _ (mul_pos (show (0:ℝ) < 2 by norm_num) (b.tau w))
  exact le_trans (le_of_eq (by ring)) upper

private theorem rmGrow (b : Basics d r p) (L : ℝ) :
    ∃ V : Sites d, L ≤ ∑ v ∈ V, twoPoint r p v := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * L)
  suffices ∀ m : ℕ, ∃ V : Sites d, (m : ℝ) / 2 ≤ ∑ v ∈ V, twoPoint r p v by
    obtain ⟨V,h⟩ := this n
    exact ⟨V,le_trans (by linarith only [hn]) h⟩
  intro m
  induction m with
  | zero => exact ⟨∅,by simp⟩
  | succ m ih =>
    obtain ⟨V,hv⟩ := ih
    obtain ⟨W,dis,hw⟩ := rmRing b V
    refine ⟨V ∪ W,?_⟩
    rw [Finset.sum_union dis, Nat.cast_succ]
    linarith only [hv, hw]

private theorem rmGain (b : Basics d r p) {C : ℝ} (cp : 0 < C)
    (ctl : rmControl (d := d) r p C) (L : ℝ) :
    ∀ᶠ zw in escapesTwice d,
      L * (twoPoint r p zw.1 * twoPoint r p zw.2) ≤ triple r p zw.1 zw.2 := by
  obtain ⟨V,hv⟩ := rmGrow b (4 * C * L)
  have bound : ∀ᶠ zw in escapesTwice d, ∀ v ∈ V, twoPoint r p zw.1 ≤ 2 * rmT r p v zw.1 ∧
      twoPoint r p zw.2 ≤ 2 * rmT r p v zw.2 := by
    apply rmAll
    intro v
    change ∀ᶠ z in atInfinity d, ∀ᶠ w in atInfinity d,
      twoPoint r p z ≤ 2 * rmT r p v z ∧ twoPoint r p w ≤ 2 * rmT r p v w
    filter_upwards [rmOneBd b v] with z hz
    filter_upwards [rmOneBd b v] with w hw
    exact ⟨hz.1,hw.1⟩
  filter_upwards [ctl,bound] with zw bd hh
  apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ)<4 by norm_num) cp)
  calc
    _ = (4*C*L) * (twoPoint r p zw.1 * twoPoint r p zw.2) := by ring
    _ ≤ (∑ v ∈ V, twoPoint r p v) * (twoPoint r p zw.1 * twoPoint r p zw.2) :=
      mul_le_mul_of_nonneg_right hv (mul_pos (b.tau _) (b.tau _)).le
    _ ≤ 4 * (∑ v ∈ V, rmProd r p 0 zw.1 zw.2 v) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v vV
      obtain ⟨h,k⟩ := hh v vV
      have e : rmT r p 0 v = twoPoint r p v := by simp [rmT]
      rw [rmProd,e,rmSym b zw.1 v,rmSym b zw.2 v]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul h k (b.tau _).le
        ((b.tau _).le.trans h)) (b.tau v).le)
      exact le_of_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (bd V) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

private theorem rmNegligible (b : Basics d r p) {C : ℝ} (cp : 0 < C)
    (ctl : rmControl (d := d) r p C) (L ε : ℝ) (he : 0 < ε) :
    ∀ᶠ zw in escapesTwice d,
      L * (twoPoint r p zw.1 * twoPoint r p zw.2) ≤ ε * triple r p zw.1 zw.2 := by
  filter_upwards [rmGain b cp ctl (L / ε)] with zw h
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at h
  rwa [mul_comm ε]

/- Fixed shifts of the terminals. Away from two finite exceptional sets,
the shifted summand is at most four times the original one. The exceptional
terms are bounded by a constant times the negligible product. -/

private theorem rmAt (b : Basics d r p) (a c : Lattice d) :
    ∀ᶠ z in atInfinity d, rmT r p a (z+c) ≤ 2 * twoPoint r p z := by
  filter_upwards [rmOneBd b (a-c)] with z h
  simpa only [rmT,show z-(a-c) = z+c-a by abel] using h.2

private theorem rmToW (b : Basics d r p) (f : Lattice d → Lattice d) :
    ∀ᶠ zw in escapesTwice d, rmT r p (f zw.1) zw.2 ≤ 2 * twoPoint r p zw.2 := by
  change ∀ᶠ z in atInfinity d, ∀ᶠ w in atInfinity d,
    rmT r p (f z) w ≤ 2 * twoPoint r p w
  exact Eventually.of_forall fun z => (rmOneBd b (f z)).mono fun _ h => h.2

private theorem rmOuter {P : Lattice d → Prop} (h : ∀ᶠ z in atInfinity d, P z) :
    ∀ᶠ zw in escapesTwice d, P zw.1 := by
  change ∀ᶠ z in atInfinity d, ∀ᶠ _w in atInfinity d, P z
  exact h.mono fun _ hz => Eventually.of_forall fun _ => hz

private theorem rmLeOne (b : Basics d r p) (x v : Lattice d) : rmT r p x v ≤ 1 := by
  have := rmProb d p
  rw [← rmMass b]
  exact measureReal_le_one

private theorem rmNear (b : Basics d r p) (x y t : Lattice d) :
    ∀ᶠ zw in escapesTwice d,
      rmProd r p x (zw.1+y) zw.2 t ≤ 4 * (twoPoint r p zw.1 * twoPoint r p zw.2) ∧
      rmProd r p x (zw.1+y) zw.2 (zw.1+t) ≤ 4 * (twoPoint r p zw.1 * twoPoint r p zw.2) := by
  filter_upwards [rmOuter (rmAt b t y),rmOuter (rmAt b x t),rmToW b (fun _ => t),
    rmToW b (fun z => z+t)] with zw ht hx hw hw'
  have bound {l v : Lattice d} (h : rmT r p l v ≤ 2 * twoPoint r p zw.1)
      (k : rmT r p v zw.2 ≤ 2 * twoPoint r p zw.2) :
      rmT r p l v * rmT r p zw.2 v ≤ 4 * (twoPoint r p zw.1 * twoPoint r p zw.2) := by
    rw [rmSym b zw.2 v]
    exact (mul_le_mul h k (rmP b _ _).le ((rmP b _ _).le.trans h)).trans_eq (by ring)
  constructor
  · rw [rmSym b t (zw.1+y)] at ht
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (rmP b _ _).le (rmLeOne b x t)) (rmP b _ _).le) (bound ht hw)
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (rmP b _ _).le (rmLeOne b _ _)) (rmP b _ _).le) (bound hx hw')

private theorem rmFarSet (b : Basics d r p) (x : Lattice d) :
    ∃ S : Sites d, ∀ u ∉ S, rmT r p x u ≤ 2 * twoPoint r p u := by
  classical
  have h := rmFinite (P := fun u => rmT r p x u ≤ 2 * twoPoint r p u)
    ((rmOneBd b x).mono (fun _ a => a.2))
  exact ⟨h.toFinset,fun _ e => not_not.mp (fun ne => e (h.mem_toFinset.mpr ne))⟩

private theorem rmUpper (b : Basics d r p) {C : ℝ} (cp : 0 < C)
    (ctl : rmControl (d := d) r p C) (x y : Lattice d) :
    ∀ᶠ zw in escapesTwice d, mass p (rmJoint r x (zw.1+y) zw.2) ≤
      (4*C+1) * triple r p zw.1 zw.2 := by
  obtain ⟨S,hs⟩ := rmFarSet b x
  obtain ⟨T,ht⟩ := rmFarSet b y
  filter_upwards [rmAll S (rmNear b x y),rmAll T (rmNear b x y),ctl,
    rmGain b cp ctl (4 * (S.card + (T.card:ℝ)))] with zw ns nt base gain
  apply rmCover (F := rmTree r x (zw.1+y) zw.2) (fun _ h => rmBranch h.1 h.2)
  intro V
  apply le_trans (Finset.sum_le_sum (s := V) (fun v _ => rmThree b x (zw.1+y) zw.2 v))
  let f := rmProd r p x (zw.1+y) zw.2
  let M := 4 * (twoPoint r p zw.1 * twoPoint r p zw.2)
  have nn : 0 ≤ M := mul_nonneg (by norm_num) (mul_pos (b.tau _) (b.tau _)).le
  obtain ⟨W,_,hW,cW⟩ := rmCull f V 0 S M nn (by
    intro v hv
    rw [sub_zero] at hv
    exact (ns v hv).1)
  obtain ⟨U,sub,hU,cU⟩ := rmCull f W zw.1 T M nn (by
    intro v hv
    simpa only [add_sub_cancel] using (nt (v-zw.1) hv).2)
  have far : ∑ v ∈ U, f v ≤ 4 * (C * triple r p zw.1 zw.2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (base U) (by norm_num : (0:ℝ) ≤ 4))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have e := hW v (sub hv)
    rw [sub_zero] at e
    have ax : rmT r p x v ≤ 2 * rmT r p 0 v := by simpa [rmT] using hs v e
    have ay : rmT r p (zw.1+y) v ≤ 2 * rmT r p zw.1 v := by
      simpa only [rmT,sub_add_eq_sub_sub] using ht (v-zw.1) (hU v hv)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul ax ay (rmP b _ _).le
      ((rmP b _ _).le.trans ax)) (rmP b zw.2 v).le).trans_eq (by unfold rmProd; ring)
  change ∑ v ∈ V, f v ≤ _
  unfold M at cW cU
  linarith only [far,cW,cU,gain]

/- A single probe construction covers both choices of center. For a
remote hit lost on deleting a box, split a path at a vertex of the box
and use the two disjoint witnesses. -/

private def rmSides (o h : Lattice d → Lattice d) : Prop :=
  ∀ z, (o z = 0 ∧ h z = z) ∨ (o z = z ∧ h z = 0)

private def rmProbe (r : ℝ) (p : UnitInterval) (o h : Lattice d → Lattice d)
    (B : Sites d) : Probe d (Lattice d × Lattice d) :=
  ⟨fun i => o i.1,Prod.snd,fun i => shift (h i.1) B,fun i => triple r p i.1 i.2⟩

private theorem rmBounded (b : Basics d r p) {C : ℝ} (cp : 0 < C)
    (ctl : rmControl (d := d) r p C) {o h : Lattice d → Lattice d} (oh : rmSides o h)
    (x y : Lattice d) :
    ∀ᶠ zw in escapesTwice d, mass p (rmJoint r (o zw.1+x) (h zw.1+y) zw.2) ≤
      (4*C+1) * triple r p zw.1 zw.2 := by
  filter_upwards [rmUpper b cp ctl x y,rmUpper b cp ctl y x] with zw h₁ h₂
  rcases oh zw.1 with ⟨ho,hh⟩ | ⟨ho,hh⟩
  · rw [ho,hh,zero_add]
    exact h₁
  · rw [ho,hh,zero_add]
    have eq (a c w : Lattice d) : rmJoint r a c w = rmJoint r c a w := by
      ext ω
      exact ⟨fun t => ⟨back t.1,rmTrans (back t.1) t.2⟩,
        fun t => ⟨back t.1,rmTrans (back t.1) t.2⟩⟩
    rw [eq]
    exact h₂

private theorem rmScore (b : Basics d r p) {C : ℝ} (cp : 0 < C)
    (ctl : rmControl (d := d) r p C) {o h : Lattice d → Lattice d} (oh : rmSides o h)
    (B : Sites d) (x : Lattice d) :
    ∀ᶠ zw in escapesTwice d, score r p (rmProbe r p o h B) {x} zw ≤
      B.card * (4*C+1) := by
  filter_upwards [rmAll B (rmBounded b cp ctl oh x)] with zw bd
  change both r p (shift (o zw.1) {x}) (shift (h zw.1) B) zw.2 /
    triple r p zw.1 zw.2 ≤ _
  rw [div_le_iff₀ (rmPositive b _ _),both]
  apply le_trans (rmFin (s := B) (F := fun y => rmJoint r (o zw.1+x) (h zw.1+y) zw.2) ?_)
  · apply le_trans (Finset.sum_le_sum bd)
    rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
  · rintro ω ⟨⟨a,ha,wa⟩,⟨c,hc,wc⟩⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_singleton.mp hu] at wa
    exact ⟨y,hy,rmTrans (back wa) wc,back wa⟩

private theorem rmLost (b : Basics d r p) (o h w : Lattice d) (B W : Sites d) (n : ℕ)
    (eq : (↑W : Set (Lattice d)) = box d n) :
    mass p {ω | ω ∈ hitEvent r w (shift h B) ∧
      ω \ inner o n ∉ hitEvent r w (shift h B)} ≤
      ∑ q ∈ W ×ˢ B, rmT r p w (o+q.1) * rmT r p (h+q.2) (o+q.1) := by
  apply le_trans (rmFin (s := W ×ˢ B)
    (F := fun q => apartBits (rmL r w (o+q.1)) (rmL r (h+q.2) (o+q.1))) ?_)
  · exact Finset.sum_le_sum (fun q _ => rmTwo b _ _ _)
  rintro ω ⟨⟨c,hc,wc⟩,no⟩
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc
  have neg : ω ∉ rmAvoid r ↑(shift o W) w (h+y) := by
    intro yes
    refine no ⟨h+y,Finset.mem_image_of_mem _ hy,enlarge ?_ yes.2⟩
    intro e he
    refine ⟨he.1,?_⟩
    rintro ⟨u,hu,v,_,rfl⟩
    rw [← eq] at hu
    exact he.2 (rmIncPair.mpr (.inl (Finset.mem_image_of_mem _ hu)))
  obtain ⟨a,ha,hit⟩ := rmHas wc neg
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,hit⟩

private theorem rmLostBd (b : Basics d r p) {o h : Lattice d → Lattice d} (oh : rmSides o h)
    (q : Lattice d × Lattice d) :
    ∀ᶠ zw in escapesTwice d, rmT r p zw.2 (o zw.1+q.1) * rmT r p (h zw.1+q.2) (o zw.1+q.1) ≤
      4 * (twoPoint r p zw.1 * twoPoint r p zw.2) := by
  filter_upwards [rmToW b (fun z => o z + q.1),rmOuter (rmAt b q.1 q.2),rmOuter (rmAt b q.2 q.1)]
    with zw hw h₁ h₂
  have ht : rmT r p (h zw.1+q.2) (o zw.1+q.1) ≤ 2 * twoPoint r p zw.1 := by
    rcases oh zw.1 with ⟨ho,hh⟩ | ⟨ho,hh⟩
    · rw [ho,hh,zero_add,rmSym b]
      exact h₁
    · rw [ho,hh,zero_add]
      exact h₂
  rw [rmSym b zw.2]
  exact (mul_le_mul hw ht (rmP b _ _).le ((rmP b _ _).le.trans hw)).trans_eq (by ring)

private theorem rmLoss (b : Basics d r p) {C : ℝ} (cp : 0 < C)
    (ctl : rmControl (d := d) r p C) {o h : Lattice d → Lattice d} (oh : rmSides o h)
    (B : Sites d) (n : ℕ) :
    Tendsto (loss r p (rmProbe r p o h B) n) (escapesTwice d) (𝓝 0) := by
  classical
  let W := (rmBox d n).toFinset
  rw [tendsto_order]
  constructor
  · intro ε he
    exact Eventually.of_forall (fun zw => he.trans_le (div_nonneg (rmNN p _)
      (rmPositive b zw.1 zw.2).le))
  intro ε he
  filter_upwards [rmAll (W ×ˢ B) (rmLostBd b oh),
    rmNegligible b cp ctl (((W ×ˢ B).card : ℝ) * 4) (ε/2) (half_pos he)] with zw bd sm
  apply lt_of_le_of_lt _ (half_lt_self he)
  change mass p {ω | ω ∈ hitEvent r zw.2 (shift (h zw.1) B) ∧
      ω \ inner (o zw.1) n ∉ hitEvent r zw.2 (shift (h zw.1) B)} /
      triple r p zw.1 zw.2 ≤ ε / 2
  rw [div_le_iff₀ (rmPositive b _ _)]
  apply le_trans (rmLost b _ _ _ _ W _ (rmBox d n).coe_toFinset)
  apply le_trans (Finset.sum_le_sum bd)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact sm

private theorem rmRegular (b : Basics d r p) {C : ℝ} (cp : 0 < C)
    (ctl : rmControl (d := d) r p C) {o h : Lattice d → Lattice d} (oh : rmSides o h)
    (B : Sites d) : Regular r p (escapesTwice d) (rmProbe r p o h B) := by
  refine ⟨?_,Eventually.of_forall (fun zw => rmPositive b zw.1 zw.2),
    ⟨B.card * (4*C+1),rmScore b cp ctl oh B⟩,rmLoss b cp ctl oh B⟩
  intro n
  change ∀ᶠ z in atInfinity d, ∀ᶠ w in atInfinity d, w - o z ∉ box d n
  exact Eventually.of_forall (fun z =>
    (rmEscape (fun w => w - o z) (fun _ _ e => sub_left_inj.mp e)).eventually
      (rmOut _ (rmBox d n)))

theorem remote_estimates (hd : 6 < d) (hr : 1 ≤ r) (b : Basics d r p) :
    Remote d r p := by
  obtain ⟨C,cp,ctl⟩ := rmLower hd b
  constructor
  · have h := rmRegular b cp ctl (o := id) (h := fun _ => 0)
      (fun _ => Or.inr ⟨rfl,rfl⟩) {0}
    simpa only [rmProbe, rightProbe, id_eq, shift, Finset.image_singleton, zero_add] using h
  · exact fun B => rmRegular b cp ctl (o := fun _ => 0) (h := id)
      (fun _ => Or.inl ⟨rfl,rfl⟩) B

theorem rigidity (e : Exterior d r p) (base : ∃ k : Flow d r, Base p k)
    (avg : Nonempty (Averages d r p)) : UniqueFlow d r p := by
  by_contra bad
  obtain ⟨T⟩ := avg
  obtain ⟨u, v, hu, hv, sep, a, b, mv⟩ := e.alternative bad base
  have small := T.small u v hu hv sep
  obtain ⟨s, C, hC, top⟩ := T.upper u hu (site u 0 / 4) (by positivity)
  let t := min 1 (site u 0 / 2 / C)
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have infimum : ∀ x, t ≤ site u x := by
    intro x
    obtain ⟨D, hD, move⟩ := mv (x + s)
    obtain ⟨N, lo, hi, near⟩ :=
      ((T.lower u hu).and ((top x).and
        (small (site u 0 / 4 / D) (by positivity)))).exists
    have shift_le := T.add N (site u) (fun y => site u (y + (x + s))) (common u v) D move
    have err : T.T N (common u v) * D ≤ site u 0 / 4 := (le_div_iff₀ hD).mp near
    apply le_trans (min_le_right _ _)
    apply (div_le_iff₀ hC).mpr
    linarith only [lo, hi, err, shift_le]
  have cmp : ∀ y, t * site v y ≤ common u v y := by
    intro y
    apply le_min
    · exact le_trans (mul_le_of_le_one_right ht.le (hv.2 y).2) (infimum y)
    · exact mul_le_of_le_one_left (hv.2 y).1 (min_le_left _ _)
  obtain ⟨N, lo, hi⟩ :=
    ((T.lower v hv).and (small (t * site v 0 / 2) (by positivity))).exists
  have h := (mul_le_mul_of_nonneg_left lo ht.le).trans
    ((T.scale N (site v) (common u v) t cmp).trans hi)
  linarith only [h, mul_pos ht b]

theorem sublimit {F : Filter ι} {f : ι → ℝ} {a : ℝ}
    (h : ∀ G : Filter ι, G ≤ F → G.NeBot →
      ∃ H : Filter ι, H ≤ G ∧ H.NeBot ∧ Tendsto f H (𝓝 a)) :
    Tendsto f F (𝓝 a) := by
  rw [tendsto_def]
  intro S hS
  by_contra bad
  have hf : ∃ᶠ i in F, f i ∉ S := by
    show ¬ ∀ᶠ i in F, ¬ f i ∉ S
    simpa only [not_not] using (show ¬ ∀ᶠ i in F, f i ∈ S from bad)
  have hn : (F ⊓ Filter.principal {i | f i ∉ S}).NeBot := frequently_iff_neBot.mp hf
  obtain ⟨H, hH, nb, lim⟩ := h _ inf_le_left hn
  have yes : ∀ᶠ i in H, f i ∈ S := lim hS
  have no : ∀ᶠ i in H, f i ∉ S :=
    (show H ≤ Filter.principal {i | f i ∉ S} from hH.trans inf_le_right)
      (show {i | f i ∉ S} ∈ Filter.principal {i | f i ∉ S} from
        (show {i | f i ∉ S} ⊆ {i | f i ∉ S} from by
          intro j hj
          exact hj))
  obtain ⟨i, h₁, h₂⟩ := (yes.and no).exists
  exact h₂ h₁

theorem Regular.restrict {F G : Filter ι} {q : Probe d ι}
    (hq : Regular r p F q) (h : G ≤ F) : Regular r p G q := by
  obtain ⟨M, hm⟩ := hq.bound
  exact ⟨fun n => (hq.far n).filter_mono h, hq.pos.filter_mono h,
    ⟨M, fun x => (hm x).filter_mono h⟩, fun n => (hq.del n).mono_left h⟩

theorem transfer {F : Filter ι} {q : Probe d ι} {k : Flow d r} {a : ℝ}
    (e : Extracts d r p) (un : UniqueFlow d r p) (hk : Base p k)
    (hq : Regular r p F q) (zero : Tendsto (score r p q {0}) F (𝓝 a)) (A : Sites d) :
    Tendsto (score r p q A) F (𝓝 (k.h A * a)) := by
  apply sublimit
  intro G hG nbG
  obtain ⟨H, hH, nbH, u, hu, lim⟩ := e G nbG q (hq.restrict hG)
  refine ⟨H, hH, nbH, ?_⟩
  have hz : site u 0 = a :=
    tendsto_nhds_unique (lim {0}) (zero.mono_left (hH.trans hG))
  rw [← hz, ← un k hk u hu A]
  exact lim A

theorem shift_zero (A : Sites d) : shift 0 A = A := by
  simp [shift]

theorem shift_single (z : Lattice d) : shift z {0} = {z} := by
  simp [shift]

theorem plain_score (A : Sites d) :
    score r p (simpleProbe d r p) A = capacityRatio r p A := by
  funext w
  have he : hitEvent r w {w} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    exact ⟨w, Finset.mem_singleton_self _, Relation.ReflTransGen.refl⟩
  change both r p (shift 0 A) {w} w / twoPoint r p w = _
  rw [shift_zero, both, he, Set.inter_univ]
  rfl

theorem base_exists (b : Basics d r p) (e : Extracts d r p) :
    ∃ k : Flow d r, Base p k := by
  obtain ⟨G, hg, nb, k, hk, lim⟩ := e _ b.nb _ b.ordinary
  refine ⟨k, hk, ?_⟩
  intro x
  have h := lim {x}
  rw [plain_score] at h
  exact tendsto_nhds_unique h ((b.single x).mono_left hg)

def joint (r : ℝ) (p : UnitInterval) (A B : Sites d) (i : Lattice d × Lattice d) : ℝ :=
  both r p A (shift i.1 B) i.2 / triple r p i.1 i.2

theorem joint_limit {k : Flow d r} (e : Extracts d r p) (un : UniqueFlow d r p)
    (hk : Base p k) (remote : Remote d r p) (A B : Sites d) :
    Tendsto (joint r p A B) (escapesTwice d) (𝓝 (k.h A * k.h B)) := by
  have hz : Tendsto (score r p (rightProbe d r p) {0}) (escapesTwice d) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [remote.right.pos] with i hi
    change (1 : ℝ) = both r p (shift i.1 {0}) {0} i.2 / triple r p i.1 i.2
    rw [shift_single]
    exact (div_self (ne_of_gt hi)).symm
  have hr := transfer e un hk remote.right hz B
  rw [mul_one] at hr
  have eq : score r p (leftProbe r p B) {0} = score r p (rightProbe d r p) B := by
    funext i
    change both r p (shift 0 {0}) (shift i.1 B) i.2 / triple r p i.1 i.2 =
      both r p (shift i.1 B) {0} i.2 / triple r p i.1 i.2
    rw [shift_zero, both, both, Set.inter_comm]
  rw [← eq] at hr
  have eq' : joint r p A B = score r p (leftProbe r p B) A := by
    funext i
    change _ = both r p (shift 0 A) (shift i.1 B) i.2 / triple r p i.1 i.2
    rw [shift_zero]
    rfl
  rw [eq']
  exact transfer e un hk (remote.left B) hr A

def iic (c : Profile d) (z : Lattice d) : ℝ :=
  c {z} + c {0} - c ({z} ∪ {0})

theorem pair_limits {c : Profile d} (b : Basics d r p)
    (hc : ∀ A, Tendsto (capacityRatio r p A) (atInfinity d) (𝓝 (c A))) (z : Lattice d) :
    Tendsto (conditionalTwoPoint r p z) (atInfinity d) (𝓝 (iic c z)) ∧
    0 < iic c z := by
  have lim : Tendsto (conditionalTwoPoint r p z) (atInfinity d) (𝓝 (iic c z)) := by
    apply (((hc {z}).add (hc {0})).sub (hc ({z} ∪ {0}))).congr'
    exact Eventually.of_forall (fun w => (b.incl {z} {0} w).symm.trans (b.cond z w))
  have nb := b.nb
  exact ⟨lim, (b.tau z).trans_le (ge_of_tendsto lim (Eventually.of_forall (b.lower z)))⟩

theorem pass_inner {f : Lattice d × Lattice d → ℝ} {g : Lattice d → ℝ} {a : ℝ}
    (nb : (atInfinity d).NeBot) (h : Tendsto f (escapesTwice d) (𝓝 a))
    (hg : ∀ z, Tendsto (fun w => f (z, w)) (atInfinity d) (𝓝 (g z))) :
    Tendsto g (atInfinity d) (𝓝 a) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε he
  have close : ∀ᶠ z in atInfinity d, ∀ᶠ w in atInfinity d, dist (f (z, w)) a < ε / 2 :=
    h (ε / 2) (half_pos he)
  filter_upwards [close] with z hz
  have bound : dist (g z) a ≤ ε / 2 :=
    le_of_tendsto ((hg z).dist tendsto_const_nhds) (hz.mono fun _ hw => hw.le)
  exact bound.trans_lt (half_lt_self he)

theorem finish {k : Flow d r} (b : Basics d r p) (e : Extracts d r p)
    (un : UniqueFlow d r p) (hk : Base p k) (remote : Remote d r p) :
    (∀ A, Tendsto (capacityRatio r p A) (atInfinity d) (𝓝 (k.h A))) ∧
    (∀ z, Tendsto (conditionalTwoPoint r p z) (atInfinity d) (𝓝 (iic k.h z))) ∧
    ∀ A B : Sites d, Tendsto
      (fun z => (k.h A + k.h B - k.h (A ∪ shift z B)) / iic k.h z)
      (atInfinity d) (𝓝 (k.h A * k.h B)) := by
  have hz : Tendsto (score r p (simpleProbe d r p) {0}) (atInfinity d) (𝓝 1) := by
    rw [plain_score]
    exact b.single 0
  have hc : ∀ A, Tendsto (capacityRatio r p A) (atInfinity d) (𝓝 (k.h A)) := by
    intro A
    have ha := transfer e un hk b.ordinary hz A
    rw [plain_score, mul_one] at ha
    exact ha
  refine ⟨hc, fun z => (pair_limits b hc z).1, ?_⟩
  intro A B
  apply pass_inner b.nb (joint_limit e un hk remote A B)
  intro z
  obtain ⟨lim, pos⟩ := pair_limits b hc z
  have num := ((hc A).add (b.translate z B _ (hc B))).sub (hc (A ∪ shift z B))
  apply (num.div lim pos.ne').congr'
  apply Eventually.of_forall
  intro w
  change (capacityRatio r p A w + capacityRatio r p (shift z B) w -
    capacityRatio r p (A ∪ shift z B) w) / conditionalTwoPoint r p z w =
      both r p A (shift z B) w / triple r p z w
  rw [← b.incl, ← b.cond]
  exact div_div_div_cancel_right₀ (b.tau w).ne' _ _

theorem main_proof : type_of% @OMA.S_arxiv_2511_01424.main := by
  intro d hd r hr p _ ha
  have b := foundation hd hr (p := p) ha
  have e := exterior_system hr b
  have base := base_exists b e.extract
  have un := rigidity e base (path_estimates hd hr b e base)
  obtain ⟨k, hk⟩ := base
  exact ⟨k.h, iic k.h, finish b e.extract un hk (remote_estimates hd hr b)⟩

end

end OMA.S_arxiv_2511_01424
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_01424.main := OMA.S_arxiv_2511_01424.main_proof
