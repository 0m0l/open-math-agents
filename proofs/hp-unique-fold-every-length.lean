import OMAStatements.S_hp_unique_fold_every_length

open OMA.S_hp_unique_fold_every_length

namespace HpFoldProof

abbrev Pt := ℤ × ℤ
abbrev Path := ℕ → Pt

def Goal (n : ℕ) : Prop :=
  ∃ s : Fin n → Monomer, ∃ f : Fin n → Pt,
    IsOptimal s f ∧ ∀ g : Fin n → Pt, IsOptimal s g → SameShape f g

set_option maxHeartbeats 1000000 in
lemma squares (a b : ℕ) :
    a ^ 2 + b ^ 2 = 1 ↔ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  constructor
  · simp only [pow_two]
    intro h
    have ha := Nat.le_mul_self a
    have hb := Nat.le_mul_self b
    by_cases e : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := e
      simp at h
    · omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

set_option maxHeartbeats 1000000 in
lemma unit (p q : Pt) :
    adj p q ↔
      (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ q.2 = p.2 - 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) := by
  simp only [adj, sqDist, squares, Int.natAbs_eq_iff]
  omega

lemma adjRev {p q : Pt} (h : adj p q) : adj q p := by
  rw [unit] at h ⊢
  omega

lemma adjNe {p q : Pt} (h : adj p q) : p ≠ q := by
  rw [unit] at h
  rw [Ne, Prod.ext_iff]
  omega

structure Motion where
  perm : Pt ≃ Pt
  law : ∀ p q : Pt, sqDist (perm p) (perm q) = sqDist p q

def Motion.chain (u v : Motion) : Motion where
  perm := u.perm.trans v.perm
  law p q := (v.law (u.perm p) (u.perm q)).trans (u.law p q)

def Motion.id : Motion where
  perm := Equiv.refl Pt
  law _ _ := rfl

def exchange : Motion where
  perm := ⟨Prod.swap, Prod.swap, Prod.swap_swap, Prod.swap_swap⟩
  law p q := Nat.add_comm _ _

def mirrorX : Motion where
  perm := ⟨fun p => (-p.1, p.2), fun p => (-p.1, p.2),
    by intro p; simp, by intro p; simp⟩
  law p q := by
    change (-p.1 - -q.1).natAbs ^ 2 + (p.2 - q.2).natAbs ^ 2 = sqDist p q
    rw [show -p.1 - -q.1 = -(p.1 - q.1) by omega, Int.natAbs_neg] <;> rfl

def mirrorY : Motion where
  perm := ⟨fun p => (p.1, -p.2), fun p => (p.1, -p.2),
    by intro p; simp, by intro p; simp⟩
  law p q := by
    change (p.1 - q.1).natAbs ^ 2 + (-p.2 - -q.2).natAbs ^ 2 = sqDist p q
    rw [show -p.2 - -q.2 = -(p.2 - q.2) by omega, Int.natAbs_neg] <;> rfl

def moveOrigin (p : Pt) : Motion where
  perm := ⟨fun q => (q.1 - p.1, q.2 - p.2), fun q => (q.1 + p.1, q.2 + p.2),
    by intro q; simp, by intro q; simp⟩
  law q r := by
    change (q.1 - p.1 - (r.1 - p.1)).natAbs ^ 2 +
      (q.2 - p.2 - (r.2 - p.2)).natAbs ^ 2 = sqDist q r
    rw [show q.1 - p.1 - (r.1 - p.1) = q.1 - r.1 by omega,
        show q.2 - p.2 - (r.2 - p.2) = q.2 - r.2 by omega] <;> rfl

lemma Motion.unit_iff (u : Motion) (p q : Pt) : adj (u.perm p) (u.perm q) ↔ adj p q := by
  unfold adj
  rw [u.law]

lemma Motion.undo (u : Motion) (p q : Pt) :
    sqDist (u.perm.symm p) (u.perm.symm q) = sqDist p q := by
  simpa only [Equiv.apply_symm_apply] using
    (u.law (u.perm.symm p) (u.perm.symm q)).symm

structure Walk (n : ℕ) (g : Path) : Prop where
  inj : ∀ {i j : ℕ}, i < n → j < n → g i = g j → i = j
  step : ∀ i : ℕ, i + 1 < n → adj (g i) (g (i + 1))

def Covers (n : ℕ) (h : ℕ → Prop) (g : Path) : Prop :=
  ∀ i : ℕ, i < n → h i → ∀ q : Pt, adj (g i) q →
    ∃ j : ℕ, j < n ∧ g j = q ∧ (h j ∨ i + 1 = j ∨ j + 1 = i)

def Fits (n : ℕ) (f g : Path) : Prop :=
  ∃ u : Motion, ∀ i : ℕ, i < n → u.perm (g i) = f i

variable {n : ℕ} {f g : Path}

lemma Walk.move (w : Walk n g) (u : Motion) : Walk n (u.perm ∘ g) where
  inj := by
    intro i j hi hj h
    exact w.inj hi hj (u.perm.injective h)
  step i hi := (u.unit_iff _ _).mpr (w.step i hi)

lemma Walk.ne (w : Walk n g) {i j : ℕ} (hi : i < n) (hj : j < n) (h : i ≠ j) :
    g i ≠ g j := fun e => h (w.inj hi hj e)

lemma Walk.link (w : Walk n g) {i j : ℕ} (hi : i < n) (hj : j < n)
    (e : i + 1 = j ∨ j + 1 = i) : adj (g i) (g j) := by
  rcases e with e | e
  · subst j
    exact w.step i hj
  · subst i
    exact adjRev (w.step j hi)

lemma Covers.move {h : ℕ → Prop} (c : Covers n h g) (u : Motion) :
    Covers n h (u.perm ∘ g) := by
  intro i hi hh q hq
  have he : adj (g i) (u.perm.symm q) := by
    apply (u.unit_iff _ _).mp
    rw [Equiv.apply_symm_apply]
    exact hq
  obtain ⟨j, hj, r, a⟩ := c i hi hh _ he
  refine ⟨j, hj, ?_, a⟩
  change u.perm (g j) = q
  rw [r, Equiv.apply_symm_apply]

def restrictTo (n : ℕ) (g : Path) : Fin n → Pt := fun i => g i.val

def extendTo {m : ℕ} (v : Fin m → Pt) : Path :=
  fun i => if h : i < m then v ⟨i, h⟩ else (0, 0)

lemma extend_eq (v : Fin n → Pt) (i : ℕ) (hi : i < n) :
    extendTo v i = v ⟨i, hi⟩ := by simp [extendTo, hi]

lemma Walk.fold (w : Walk n g) : IsFold (restrictTo n g) :=
  ⟨fun i j e => Fin.ext (w.inj i.isLt j.isLt e), fun i hi => w.step i.val hi⟩

lemma walk_of_fold {v : Fin n → Pt} (w : IsFold v) : Walk n (extendTo v) := by
  constructor
  · intro i j hi hj e
    rw [extend_eq v i hi, extend_eq v j hj] at e
    exact congrArg Fin.val (w.1 e)
  · intro i hi
    have h : i < n := by omega
    rw [extend_eq v i h, extend_eq v (i + 1) hi]
    exact w.2 ⟨i, h⟩ hi

lemma fitsShape {v : Fin n → Pt} (e : Fits n f (extendTo v)) :
    SameShape (restrictTo n f) v := by
  obtain ⟨u, hu⟩ := e
  refine ⟨u.perm.symm, u.undo, ?_⟩
  intro i
  have a := hu i.val i.isLt
  rw [extend_eq v i.val i.isLt] at a
  change u.perm (v i) = f i.val at a
  change v i = u.perm.symm (f i.val)
  rw [← a, Equiv.symm_apply_apply]

lemma shapeScore {s : Fin n → Monomer} {u v : Fin n → Pt} (e : SameShape u v) :
    contacts s u = contacts s v := by
  obtain ⟨t, ht, h⟩ := e
  unfold contacts
  apply congrArg Finset.card
  apply Finset.ext
  intro r
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [adj, h, ht]

lemma fromThreshold (s : Fin n → Monomer) (w : Walk n f)
    (uniq : ∀ v : Fin n → Pt, IsFold v →
      contacts s (restrictTo n f) ≤ contacts s v → Fits n f (extendTo v)) : Goal n := by
  refine ⟨s, restrictTo n f, ⟨w.fold, ?_⟩, ?_⟩
  · intro v hv
    by_cases he : contacts s (restrictTo n f) ≤ contacts s v
    · exact (shapeScore (s := s) (fitsShape (uniq v hv he))).symm.le
    · omega
  · intro v hv
    exact fitsShape (uniq v hv.1 (hv.2 _ w.fold))

section Scores

variable {s : Fin n → Monomer} {u v : Fin n → Pt}

def hits (s : Fin n → Monomer) (v : Fin n → Pt) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1.val + 1 < p.2.val ∧
    s p.1 = Monomer.H ∧ s p.2 = Monomer.H ∧ adj (v p.1) (v p.2)

def backbone (s : Fin n → Monomer) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => s p.1 = Monomer.H ∧
    (p.1.val + 1 = p.2.val ∨ p.2.val + 1 = p.1.val)

def arcs (s : Fin n → Monomer) (v : Fin n → Pt) : Finset (Fin n × Fin n) :=
  backbone s ∪ (hits s v ∪ (hits s v).image Prod.swap)

lemma memHits {i j : Fin n} :
    (i, j) ∈ hits s v ↔ i.val + 1 < j.val ∧
      s i = Monomer.H ∧ s j = Monomer.H ∧ adj (v i) (v j) := by
  simp [hits]

lemma memBack {i j : Fin n} :
    (i, j) ∈ backbone s ↔ s i = Monomer.H ∧
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  simp [backbone]

lemma memOther {i j : Fin n} :
    (i, j) ∈ (hits s v).image Prod.swap ↔ (j, i) ∈ hits s v := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hm, e⟩ := Finset.mem_image.mp h
    change (b, a) = (i, j) at e
    have ea : a = j := congrArg Prod.snd e
    have eb : b = i := congrArg Prod.fst e
    rw [← ea, ← eb]
    exact hm
  · intro h
    exact Finset.mem_image.mpr ⟨(j, i), h, rfl⟩

lemma arcCount (s : Fin n → Monomer) (v : Fin n → Pt) :
    (arcs s v).card = (backbone s).card + (contacts s v + contacts s v) := by
  have h₁ : Disjoint (hits s v) ((hits s v).image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i, j⟩ l r
    have a := (memHits.mp l).1
    have b := (memHits.mp (memOther.mp r)).1
    omega
  have h₂ : Disjoint (backbone s) (hits s v ∪ (hits s v).image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i, j⟩ l r
    have a := (memBack.mp l).2
    rcases Finset.mem_union.mp r with r | r
    · have b := (memHits.mp r).1
      omega
    · have b := (memHits.mp (memOther.mp r)).1
      omega
  have hinj : Function.Injective (Prod.swap : Fin n × Fin n → Fin n × Fin n) := by
    intro a b h
    simpa only [Prod.swap_swap] using congrArg Prod.swap h
  unfold arcs
  rw [Finset.card_union_of_disjoint h₂, Finset.card_union_of_disjoint h₁,
      Finset.card_image_of_injective (hits s v) hinj] <;> rfl

lemma memArc (hv : IsFold v) {i j : Fin n} :
    (i, j) ∈ arcs s v ↔ s i = Monomer.H ∧ adj (v i) (v j) ∧
      (s j = Monomer.H ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  rw [arcs, Finset.mem_union, Finset.mem_union, memBack, memOther, memHits, memHits]
  constructor
  · rintro (⟨hi, he⟩ | ⟨_, hi, hj, ha⟩ | ⟨_, hj, hi, ha⟩)
    · refine ⟨hi, ?_, Or.inr he⟩
      rcases he with e | e
      · have h : i.val + 1 < n := by omega
        have eq : (⟨i.val + 1, h⟩ : Fin n) = j := Fin.ext e
        rw [← eq]
        exact hv.2 i h
      · have h : j.val + 1 < n := by omega
        have eq : (⟨j.val + 1, h⟩ : Fin n) = i := Fin.ext e
        rw [← eq]
        exact adjRev (hv.2 j h)
    · exact ⟨hi, ha, Or.inl hj⟩
    · exact ⟨hi, adjRev ha, Or.inl hj⟩
  · rintro ⟨hi, ha, hj⟩
    by_cases he : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · exact Or.inl ⟨hi, he⟩
    have h := hj.resolve_right he
    have ne : i.val ≠ j.val := fun e => adjNe ha (congrArg v (Fin.ext e))
    rcases (show i.val + 1 < j.val ∨ j.val + 1 < i.val by omega) with l | l
    · exact Or.inr (Or.inl ⟨l, hi, h, ha⟩)
    · exact Or.inr (Or.inr ⟨l, h, hi, adjRev ha⟩)

def dirs (s : Fin n → Monomer) (v : Fin n → Pt) : Finset (Fin n × Pt) :=
  (arcs s v).image fun p => (p.1, ((v p.2).1 - (v p.1).1, (v p.2).2 - (v p.1).2))

lemma dirsCard (s : Fin n → Monomer) (hv : IsFold v) :
    (dirs s v).card = (backbone s).card + (contacts s v + contacts s v) := by
  rw [← arcCount]
  unfold dirs
  apply Finset.card_image_of_injective
  rintro ⟨i, j⟩ ⟨k, l⟩ he
  simp only [Prod.ext_iff] at he
  obtain ⟨rfl, hx, hy⟩ := he
  have e : v j = v l := Prod.ext (by omega) (by omega)
  exact Prod.ext rfl (hv.1 e)

def Full (s : Fin n → Monomer) (v : Fin n → Pt) : Prop :=
  ∀ i : Fin n, s i = Monomer.H → ∀ q : Pt, adj (v i) q →
    ∃ j : Fin n, v j = q ∧
      (s j = Monomer.H ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)

set_option maxHeartbeats 1000000 in
lemma dirsMem (hv : IsFold v) {i : Fin n} {d : Pt} :
    (i, d) ∈ dirs s v ↔
      s i = Monomer.H ∧ adj (0, 0) d ∧
      ∃ j : Fin n, v j = ((v i).1 + d.1, (v i).2 + d.2) ∧
        (s j = Monomer.H ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  unfold dirs
  constructor
  · intro he
    obtain ⟨⟨k, j⟩, hm, e⟩ := Finset.mem_image.mp he
    simp only [Prod.ext_iff] at e
    obtain ⟨rfl, hx, hy⟩ := e
    obtain ⟨hk, ha, hj⟩ := (memArc hv).mp hm
    rw [unit] at ha
    refine ⟨hk, ?_, j, Prod.ext (by omega) (by omega), hj⟩
    rw [unit]
    omega
  · rintro ⟨hi, hd, j, e, hj⟩
    rw [unit] at hd
    rw [Prod.ext_iff] at e
    refine Finset.mem_image.mpr ⟨(i, j), (memArc hv).mpr ⟨hi, ?_, hj⟩, ?_⟩
    · rw [unit]
      omega
    · simp only [Prod.ext_iff]
      exact ⟨trivial, by omega, by omega⟩

lemma dirsFull (hu : IsFold u) (c : Full s u) (i : Fin n) (d : Pt)
    (hi : s i = Monomer.H) (hd : adj (0, 0) d) : (i, d) ∈ dirs s u := by
  refine (dirsMem hu).mpr ⟨hi, hd, c i hi _ ?_⟩
  rw [unit] at hd ⊢
  omega

set_option maxHeartbeats 1000000 in
lemma fullTransfer (hu : IsFold u) (hv : IsFold v) (c : Full s u)
    (h : contacts s u ≤ contacts s v) : Full s v := by
  have sub : dirs s v ⊆ dirs s u := by
    rintro ⟨i, d⟩ hm
    obtain ⟨hi, hd, _⟩ := (dirsMem hv).mp hm
    exact dirsFull hu c i d hi hd
  have e : dirs s v = dirs s u := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [dirsCard s hu, dirsCard s hv]
    omega
  intro i hi q hq
  let d : Pt := (q.1 - (v i).1, q.2 - (v i).2)
  have hm : (i, d) ∈ dirs s v := by
    rw [e]
    apply dirsFull hu c i d hi
    change adj (0, 0) (q.1 - (v i).1, q.2 - (v i).2)
    rw [unit] at hq ⊢
    omega
  obtain ⟨_, _, j, hj, r⟩ := (dirsMem hv).mp hm
  refine ⟨j, ?_, r⟩
  simp only [d, Prod.ext_iff] at hj ⊢
  omega

end Scores

noncomputable def letters (n : ℕ) (h : ℕ → Prop) : Fin n → Monomer := by
  classical
  exact fun i => if h i.val then Monomer.H else Monomer.P

lemma lettersH (h : ℕ → Prop) (i : Fin n) : letters n h i = Monomer.H ↔ h i.val := by
  classical
  by_cases a : h i.val <;> simp [letters, a]

lemma saturatedCase (h : ℕ → Prop) (w : Walk n f) (c : Covers n h f)
    (uniq : ∀ g : Path, Walk n g → Covers n h g → Fits n f g) : Goal n := by
  have cf : Full (letters n h) (restrictTo n f) := by
    intro i hi q hq
    obtain ⟨j, hj, he, ht⟩ := c i.val i.isLt ((lettersH h i).mp hi) q hq
    refine ⟨⟨j, hj⟩, he, ?_⟩
    rw [lettersH]
    exact ht
  apply fromThreshold (letters n h) w
  intro v hv hscore
  have cv := fullTransfer w.fold hv cf hscore
  apply uniq (extendTo v) (walk_of_fold hv)
  intro i hi hh q hq
  rw [extend_eq v i hi] at hq
  obtain ⟨j, he, ht⟩ := cv ⟨i, hi⟩ ((lettersH h ⟨i, hi⟩).mpr hh) q hq
  rw [lettersH] at ht
  exact ⟨j.val, j.isLt, (extend_eq v j.val j.isLt).trans he, ht⟩

 -- The parameters name the two top corners l and b, the first row r to
 -- construct, its first index a, the number k of full blocks, and the
 -- two bottom corner indices d and z. The chain has z + 2 letters.

structure Design where
  a : ℕ
  r : ℕ
  l : ℕ
  b : ℕ
  k : ℕ
  d : ℕ
  z : ℕ
  cap : (a = 7 ∧ r = 1 ∧ l = 1 ∧ b = 4) ∨ (a = 14 ∧ r = 2 ∧ l = 8 ∧ b = 5)
  rows : d = a + 4 * k
  tail : z = d + 3 ∨ z = d + 5

namespace Design

variable (p : Design)

def hot (i : ℕ) : Prop :=
  i = p.l ∨ i = p.b ∨ i = p.z ∨ (p.a = 14 ∧ (i = 1 ∨ i = 2)) ∨
    (p.a ≤ i ∧ i ≤ p.d ∧ (i + p.r) % 4 ≤ 1)

def corner (i : ℕ) : Prop := i = p.l ∨ i = p.b ∨ i = p.d ∨ i = p.z

lemma limits : 0 < p.l ∧ p.l < p.a ∧ 0 < p.b ∧ p.b < p.a ∧ p.l ≠ p.b ∧
    7 ≤ p.a ∧ p.a ≤ p.d ∧ p.d + 3 ≤ p.z ∧ 1 ≤ p.r := by
  have := p.cap
  have h := p.rows
  have h' := p.tail
  omega

lemma hotBound {i : ℕ} (h : p.hot i) : 0 < i ∧ i < p.z + 2 := by
  have := p.limits
  unfold hot at h
  omega

lemma hotL : p.hot p.l := Or.inl rfl

lemma hotB : p.hot p.b := Or.inr (Or.inl rfl)

lemma hotZ : p.hot p.z := Or.inr (Or.inr (Or.inl rfl))

lemma hotRow (j : ℕ) (h : j ≤ p.k) : p.hot (p.a + 4 * j) := by
  have c := p.cap
  have d := p.rows
  unfold hot
  omega

lemma hotD : p.hot p.d := by
  rw [p.rows]
  exact p.hotRow p.k (le_refl _)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
lemma rowInfo (j : ℕ) (h : j < p.k) :
    p.hot (p.a + 4 * j) ∧ p.hot (p.a + 4 * j + 1) ∧
    ¬ p.hot (p.a + 4 * j + 2) ∧ ¬ p.hot (p.a + 4 * j + 3) ∧
    ¬ p.corner (p.a + 4 * j) ∧ ¬ p.corner (p.a + 4 * j + 1) := by
  have c := p.cap
  have d := p.rows
  have t := p.tail
  unfold hot corner
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
lemma single {i : ℕ} (hi : p.hot i) (hm : ¬ p.hot (i - 1)) (hp : ¬ p.hot (i + 1)) :
    p.corner i := by
  have c := p.cap
  have d := p.rows
  have t := p.tail
  unfold hot at hi hm hp
  unfold corner
  omega

lemma cornerHot {i : ℕ} (h : p.corner i) : p.hot i := by
  rcases h with e | e | e | e
  · exact e.symm ▸ p.hotL
  · exact e.symm ▸ p.hotB
  · exact e.symm ▸ p.hotD
  · exact e.symm ▸ p.hotZ

def col (j : ℕ) : ℤ := ((p.r : ℤ) + j) % 2

def level (j : ℕ) : ℤ := (p.r : ℤ) + j

lemma colBounds (j : ℕ) : 0 ≤ p.col j ∧ p.col j ≤ 1 := by
  unfold col
  omega

lemma colNext (j : ℕ) : p.col (j + 1) = 1 - p.col j := by
  unfold col
  omega

lemma levelNext (j : ℕ) : p.level (j + 1) = p.level j + 1 := by
  unfold level
  omega

end Design

set_option maxHeartbeats 1000000 in
lemma Design.inBlock (p : Design) {i : ℕ} (hi : p.hot i)
    (lo : p.a ≤ i) (up : i < p.d) :
    ∃ m, m < p.k ∧ (i = p.a + 4 * m ∨ i = p.a + 4 * m + 1) := by
  have lim := p.limits
  have rep := p.rows
  have cap := p.cap
  unfold Design.hot at hi
  refine ⟨(i - p.a) / 4, ?_, ?_⟩ <;> omega

def topE : Path
  | 0 => (-1, 0)
  | 1 => (0, 0)
  | 2 => (0, -1)
  | 3 => (1, -1)
  | 4 => (1, 0)
  | 5 => (2, 0)
  | _ => (2, 1)

def topO : Path
  | 0 => (-1, 1)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (2, 1)
  | 4 => (2, 0)
  | 5 => (1, 0)
  | 6 => (1, -1)
  | 7 => (0, -1)
  | 8 => (0, 0)
  | 9 => (-1, 0)
  | 10 => (-2, 0)
  | 11 => (-2, 1)
  | 12 => (-2, 2)
  | _ => (-1, 2)

def middle (x y : ℤ) : Path
  | 0 => (x, y)
  | 1 => (1 - x, y)
  | 2 => (2 - 3 * x, y)
  | _ => (2 - 3 * x, y + 1)

def bottom (x y : ℤ) (len i : ℕ) : Pt :=
  if i = 0 then (x, y) else
  if i = 1 then (x, y + 1) else
  if i + 1 = len then (1 - x, y + 1) else
  if i = len then (1 - x, y) else
  if i = len + 1 then (2 - 3 * x, y) else
  if i = 2 then (x, y + 2) else (1 - x, y + 2)

def model (p : Design) (i : ℕ) : Pt :=
  if i < p.a then (if p.a = 7 then topE i else topO i) else
  if i < p.d then
    let j := (i - p.a) / 4
    middle (p.col j) (p.level j) ((i - p.a) % 4)
  else bottom (p.col p.k) (p.level p.k) (p.z - p.d) (i - p.d)

def Block (g : Path) (i : ℕ) (x y : ℤ) : Prop :=
  g i = (x, y) ∧ g (i + 1) = (1 - x, y) ∧
  g (i + 2) = (2 - 3 * x, y) ∧ g (i + 3) = (2 - 3 * x, y + 1)

def Last (g : Path) (d z : ℕ) (x y : ℤ) : Prop :=
  g d = (x, y) ∧ g (d + 1) = (x, y + 1) ∧
  g (z - 1) = (1 - x, y + 1) ∧ g z = (1 - x, y) ∧
  g (z + 1) = (2 - 3 * x, y) ∧
  (z = d + 5 → g (d + 2) = (x, y + 2) ∧ g (d + 3) = (1 - x, y + 2))

lemma modelEven {p : Design} (e : p.a = 7) {i : ℕ} (hi : i < 7) :
    model p i = topE i := by
  simp [model, e, hi]

lemma modelOdd {p : Design} (e : p.a = 14) {i : ℕ} (hi : i < 14) :
    model p i = topO i := by
  simp [model, e, hi]

lemma modelBlock (p : Design) (j : ℕ) (hj : j < p.k) :
    Block (model p) (p.a + 4 * j) (p.col j) (p.level j) := by
  have d := p.rows
  have atOffset (m : ℕ) (hm : m < 4) :
      model p (p.a + 4 * j + m) = middle (p.col j) (p.level j) m := by
    have lo : ¬ p.a + 4 * j + m < p.a := by omega
    have hi : p.a + 4 * j + m < p.d := by omega
    have q : (p.a + 4 * j + m - p.a) / 4 = j := by omega
    have r : (p.a + 4 * j + m - p.a) % 4 = m := by omega
    simp only [model, if_neg lo, if_pos hi, q, r]
  exact ⟨atOffset 0 (by decide), atOffset 1 (by decide),
    atOffset 2 (by decide), atOffset 3 (by decide)⟩

set_option maxHeartbeats 1000000 in
lemma modelLast (p : Design) :
    Last (model p) p.d p.z (p.col p.k) (p.level p.k) := by
  have h := p.limits
  have atOffset (m : ℕ) :
      model p (p.d + m) = bottom (p.col p.k) (p.level p.k) (p.z - p.d) m := by
    have lo : ¬ p.d + m < p.a := by omega
    have hi : ¬ p.d + m < p.d := by omega
    have r : p.d + m - p.d = m := by omega
    simp only [model, if_neg lo, if_neg hi, r]
  rcases p.tail with e | e
  · have l : p.z - p.d = 3 := by omega
    have h0 := atOffset 0
    have h1 := atOffset 1
    have h2 := atOffset 2
    have h3 := atOffset 3
    have h4 := atOffset 4
    rw [l] at h0 h1 h2 h3 h4
    have a : p.z - 1 = p.d + 2 := by omega
    unfold Last
    rw [a, e]
    exact ⟨h0, h1, h2, h3, h4, fun he => by omega⟩
  · have l : p.z - p.d = 5 := by omega
    have h0 := atOffset 0
    have h1 := atOffset 1
    have h2 := atOffset 2
    have h3 := atOffset 3
    have h4 := atOffset 4
    have h5 := atOffset 5
    have h6 := atOffset 6
    rw [l] at h0 h1 h2 h3 h4 h5 h6
    have a : p.z - 1 = p.d + 4 := by omega
    unfold Last
    rw [a, e]
    exact ⟨h0, h1, h4, h5, h6, fun _ => ⟨h2, h3⟩⟩

 -- A finite check on a fixed table. It is also used for the short words.

abbrev TableWalk (m : ℕ) (v : Path) : Prop :=
  ∀ i j : Fin m, (v i.val = v j.val → i.val = j.val) ∧
    (i.val + 1 = j.val → adj (v i.val) (v j.val))

lemma tableWalk {m : ℕ} {v : Path} (h : TableWalk m v) : Walk m v := by
  constructor
  · intro i j hi hj e
    exact (h ⟨i, hi⟩ ⟨j, hj⟩).1 e
  · intro i hi
    exact (h ⟨i, by omega⟩ ⟨i + 1, hi⟩).2 rfl

lemma Walk.copy {m : ℕ} (h : Walk m f) (e : ∀ i, i < m → g i = f i) :
    Walk m g := by
  constructor
  · intro i j hi hj a
    rw [e i hi, e j hj] at a
    exact h.inj hi hj a
  · intro i hi
    rw [e i (by omega), e (i + 1) hi]
    exact h.step i hi

lemma Walk.addPart {i m : ℕ} (w : Walk i g) (hi : 0 < i) (r : ℕ → Pt → Prop)
    (fill : ∀ j, i ≤ j → j < m → r j (g j))
    (fresh : ∀ j, j < i → ∀ k, r k (g j) → False)
    (uniq : ∀ j k q, r j q → r k q → j = k)
    (join : adj (g (i - 1)) (g i))
    (links : ∀ j a b, r j a → r (j + 1) b → adj a b) : Walk m g := by
  constructor
  · intro j k hj hk e
    by_cases a : j < i
    · by_cases b : k < i
      · exact w.inj a b e
      · exact (fresh j a k (e.symm ▸ fill k (by omega) hk)).elim
    · by_cases b : k < i
      · exact (fresh k b j (e ▸ fill j (by omega) hj)).elim
      · exact uniq j k (g k) (e ▸ fill j (by omega) hj) (fill k (by omega) hk)
  · intro j hj
    by_cases a : j + 1 < i
    · exact w.step j a
    by_cases b : j + 1 = i
    · rw [b, show j = i - 1 by omega]
      exact join
    exact links j _ _ (fill j (by omega) (by omega)) (fill (j + 1) (by omega) hj)

structure Clear (g : Path) (i : ℕ) (x y : ℤ) : Prop where
  walk : Walk i g
  prev : g (i - 1) = (3 * x - 1, y)
  sep : ∀ j, j < i → (g j).1 < -1 ∨ (g j).2 < y ∨ g j = (3 * x - 1, y)

def rowSites (i : ℕ) (x y : ℤ) (j : ℕ) (q : Pt) : Prop :=
  (j = i ∧ q = (x, y)) ∨ (j = i + 1 ∧ q = (1 - x, y)) ∨
  (j = i + 2 ∧ q = (2 - 3 * x, y)) ∨ (j = i + 3 ∧ q = (2 - 3 * x, y + 1))

lemma rowFill {i : ℕ} {x y : ℤ} (b : Block g i x y) :
    ∀ j, i ≤ j → j < i + 4 → rowSites i x y j (g j) := by
  obtain ⟨h0, h1, h2, h3⟩ := b
  intro j lo hi
  rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with e | e | e | e
  · exact Or.inl ⟨e, e.symm ▸ h0⟩
  · exact Or.inr (Or.inl ⟨e, e.symm ▸ h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, e.symm ▸ h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e, e.symm ▸ h3⟩))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma Clear.next {i : ℕ} {x y : ℤ} (c : Clear g i x y)
    (hi : 0 < i) (hx : 0 ≤ x ∧ x ≤ 1) (b : Block g i x y) :
    Clear g (i + 4) (1 - x) (y + 1) := by
  constructor
  · apply c.walk.addPart hi (rowSites i x y) (rowFill b)
    · intro j h k r
      have hs := c.sep j h
      simp only [rowSites, Prod.ext_iff] at r hs
      omega
    · intro j k q s t
      simp only [rowSites, Prod.ext_iff] at s t
      omega
    · rw [c.prev, b.1, unit]
      omega
    · intro j a d s t
      simp only [rowSites, Prod.ext_iff] at s t
      rw [unit]
      omega
  · rw [show i + 4 - 1 = i + 3 by omega, b.2.2.2, Prod.ext_iff]
    omega
  · intro j hj
    by_cases h : j < i
    · have hs := c.sep j h
      simp only [Prod.ext_iff] at hs ⊢
      omega
    · have hs := rowFill b j (by omega) hj
      simp only [rowSites, Prod.ext_iff] at hs ⊢
      omega

def lastSites (d z : ℕ) (x y : ℤ) (j : ℕ) (q : Pt) : Prop :=
  (j = d ∧ q = (x, y)) ∨ (j = d + 1 ∧ q = (x, y + 1)) ∨
  (j = z - 1 ∧ q = (1 - x, y + 1)) ∨ (j = z ∧ q = (1 - x, y)) ∨
  (j = z + 1 ∧ q = (2 - 3 * x, y)) ∨
  (z = d + 5 ∧ ((j = d + 2 ∧ q = (x, y + 2)) ∨ (j = d + 3 ∧ q = (1 - x, y + 2))))

set_option maxHeartbeats 1000000 in
lemma lastFill {d z : ℕ} {x y : ℤ} (b : Last g d z x y) (hz : z = d + 3 ∨ z = d + 5) :
    ∀ j, d ≤ j → j < z + 2 → lastSites d z x y j (g j) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := b
  intro j lo hi
  by_cases e : j = d
  · exact Or.inl ⟨e, e.symm ▸ h0⟩
  apply Or.inr
  by_cases a : j = d + 1
  · exact Or.inl ⟨a, a.symm ▸ h1⟩
  apply Or.inr
  by_cases u : j = z - 1
  · exact Or.inl ⟨u, u.symm ▸ h2⟩
  apply Or.inr
  by_cases v : j = z
  · exact Or.inl ⟨v, v.symm ▸ h3⟩
  apply Or.inr
  by_cases t : j = z + 1
  · exact Or.inl ⟨t, t.symm ▸ h4⟩
  have he : z = d + 5 := by omega
  refine Or.inr ⟨he, ?_⟩
  rcases (show j = d + 2 ∨ j = d + 3 by omega) with hj | hj
  · exact Or.inl ⟨hj, hj.symm ▸ (h5 he).1⟩
  · exact Or.inr ⟨hj, hj.symm ▸ (h5 he).2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma Clear.finish {d z : ℕ} {x y : ℤ} (c : Clear g d x y)
    (hd : 0 < d) (hx : 0 ≤ x ∧ x ≤ 1) (b : Last g d z x y) (hz : z = d + 3 ∨ z = d + 5) :
    Walk (z + 2) g := by
  apply c.walk.addPart hd (lastSites d z x y) (lastFill b hz)
  · intro j h k r
    have hs := c.sep j h
    simp only [lastSites, Prod.ext_iff] at r hs
    omega
  · intro j k q s t
    simp only [lastSites, Prod.ext_iff] at s t
    omega
  · rw [c.prev, b.1, unit]
    omega
  · intro j a u s t
    simp only [lastSites, Prod.ext_iff] at s t
    rw [unit]
    omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma clearE : Clear topE 7 1 1 := by
  refine ⟨tableWalk (m := 7) (v := topE) (by decide +kernel), rfl, ?_⟩
  intro j hj
  interval_cases j <;> decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma clearO : Clear topO 14 0 2 := by
  refine ⟨tableWalk (m := 14) (v := topO) (by decide +kernel), rfl, ?_⟩
  intro j hj
  interval_cases j <;> decide

lemma Clear.copy {i : ℕ} {x y : ℤ} (c : Clear f i x y)
    (hi : 0 < i) (e : ∀ j, j < i → g j = f j) : Clear g i x y := by
  refine ⟨c.walk.copy e, (e (i - 1) (by omega)).trans c.prev, ?_⟩
  intro j hj
  rw [e j hj]
  exact c.sep j hj

set_option maxHeartbeats 1000000 in
lemma modelClear (p : Design) (j : ℕ) (hj : j ≤ p.k) :
    Clear (model p) (p.a + 4 * j) (p.col j) (p.level j) := by
  induction j with
  | zero =>
    change Clear (model p) p.a (p.col 0) (p.level 0)
    rcases p.cap with ⟨a, r, _, _⟩ | ⟨a, r, _, _⟩
    · have x : p.col 0 = 1 := by unfold Design.col; rw [r] <;> decide
      have y : p.level 0 = 1 := by unfold Design.level; omega
      rw [a, x, y]
      exact clearE.copy (by decide) (fun _ hi => modelEven a hi)
    · have x : p.col 0 = 0 := by unfold Design.col; rw [r] <;> decide
      have y : p.level 0 = 2 := by unfold Design.level; omega
      rw [a, x, y]
      exact clearO.copy (by decide) (fun _ hi => modelOdd a hi)
  | succ j ih =>
    have lim := p.limits
    have h := (ih (by omega)).next (by omega) (p.colBounds j) (modelBlock p j (by omega))
    change Clear (model p) (p.a + 4 * (j + 1)) (p.col (j + 1)) (p.level (j + 1))
    rw [p.colNext, p.levelNext, show p.a + 4 * (j + 1) = p.a + 4 * j + 4 by omega]
    exact h

lemma modelWalk (p : Design) : Walk (p.z + 2) (model p) := by
  have c := modelClear p p.k (le_refl _)
  rw [← p.rows] at c
  have lim := p.limits
  exact c.finish (by omega) (p.colBounds p.k) (modelLast p) p.tail

 -- Check the four neighbors of each H in the constructed walk.

section Witness

variable {p : Design} {i j : ℕ} {x y : ℤ} {q : Pt}

def Supplied (p : Design) (i : ℕ) (q : Pt) : Prop :=
  ∃ j, j < p.z + 2 ∧ model p j = q ∧ (p.hot j ∨ i + 1 = j ∨ j + 1 = i)

def Complete (p : Design) (i : ℕ) : Prop :=
  ∀ q, adj (model p i) q → Supplied p i q

def Line (p : Design) (y : ℤ) : Prop :=
  ∀ x : ℤ, 0 ≤ x ∧ x ≤ 1 → ∃ j, p.hot j ∧ model p j = (x, y)

lemma Line.gives (l : Line p y) (hx : 0 ≤ x ∧ x ≤ 1) : Supplied p i (x, y) := by
  obtain ⟨k, h, e⟩ := l x hx
  exact ⟨k, (p.hotBound h).2, e, Or.inl h⟩

lemma byStep (p : Design) (i j : ℕ) (hj : j < p.z + 2)
    (e : model p j = q) (h : i + 1 = j ∨ j + 1 = i) : Supplied p i q :=
  ⟨j, hj, e, Or.inr h⟩

lemma twoInLine (hi : p.hot i) (hj : p.hot j)
    (e : model p i = (x, y)) (u : model p j = (1 - x, y))
    (hx : 0 ≤ x ∧ x ≤ 1) : Line p y := by
  intro v hv
  rcases (show v = x ∨ v = 1 - x by omega) with a | a
  · exact ⟨i, hi, by rw [a, e]⟩
  · exact ⟨j, hj, by rw [a, u]⟩

lemma fourSites (e : model p i = (x, y)) (hx : 0 ≤ x ∧ x ≤ 1) (l : Line p y)
    (side : Supplied p i (3 * x - 1, y)) (up : Supplied p i (x, y - 1))
    (down : Supplied p i (x, y + 1)) : Complete p i := by
  intro q a
  rw [e, unit] at a
  have h : q = (3 * x - 1, y) ∨ q = (1 - x, y) ∨
      q = (x, y - 1) ∨ q = (x, y + 1) := by
    simp only [Prod.ext_iff]
    omega
  rcases h with rfl | rfl | rfl | rfl
  · exact side
  · exact l.gives (by omega)
  · exact up
  · exact down

lemma modelLine (p : Design) (j : ℕ) (hj : j ≤ p.k) : Line p (p.level j) := by
  rcases lt_or_eq_of_le hj with h | h
  · have b := modelBlock p j h
    have r := p.rowInfo j h
    exact twoInLine r.1 r.2.1 b.1 b.2.1 (p.colBounds j)
  · subst j
    have b := modelLast p
    exact twoInLine p.hotD p.hotZ b.1 b.2.2.2.1 (p.colBounds p.k)

lemma lineE (e : p.a = 7) : Line p 0 := by
  have c := p.cap
  have u : p.hot 1 := by unfold Design.hot; omega
  have v : p.hot 4 := by unfold Design.hot; omega
  exact twoInLine (x := 0) (y := 0) u v (modelEven e (i := 1) (by decide))
    (modelEven e (i := 4) (by decide)) (by decide)

lemma linesO (e : p.a = 14) : Line p 0 ∧ Line p 1 := by
  have c := p.cap
  have u : p.hot 8 := by unfold Design.hot; omega
  have v : p.hot 5 := by unfold Design.hot; omega
  have w : p.hot 1 := by unfold Design.hot; omega
  have t : p.hot 2 := by unfold Design.hot; omega
  exact ⟨twoInLine (x := 0) (y := 0) u v (modelOdd e (i := 8) (by decide))
      (modelOdd e (i := 5) (by decide)) (by decide),
    twoInLine (x := 0) (y := 1) w t (modelOdd e (i := 1) (by decide))
      (modelOdd e (i := 2) (by decide)) (by decide)⟩

lemma prevLine (p : Design) (j : ℕ) (hj : j ≤ p.k) : Line p (p.level j - 1) := by
  cases j with
  | zero =>
    rcases p.cap with ⟨e, r, _, _⟩ | ⟨e, r, _, _⟩
    · rw [show p.level 0 - 1 = 0 by unfold Design.level; omega]
      exact lineE e
    · rw [show p.level 0 - 1 = 1 by unfold Design.level; omega]
      exact (linesO e).2
  | succ j =>
    change Line p (p.level (j + 1) - 1)
    rw [show p.level (j + 1) - 1 = p.level j by unfold Design.level; omega]
    exact modelLine p j (by omega)

set_option maxHeartbeats 1000000 in
lemma headComplete {i : ℕ} (h : p.hot i) (hi : i < p.a) : Complete p i := by
  have lim := p.limits
  have belowHead := modelLine p 0 (Nat.zero_le p.k)
  unfold Design.hot at h
  rcases p.cap with ⟨e, r, l, b⟩ | ⟨e, r, l, b⟩
  · have top := lineE e
    rw [show p.level 0 = 1 by unfold Design.level; omega] at belowHead
    rcases (show i = 1 ∨ i = 4 by omega) with rfl | rfl
    · apply fourSites (x := 0) (y := 0) (modelEven e (i := 1) (by decide)) (by decide) top
      · exact byStep p 1 0 (by omega) (modelEven e (i := 0) (by decide)) (by decide)
      · exact byStep p 1 2 (by omega) (modelEven e (i := 2) (by decide)) (by decide)
      · exact belowHead.gives (by decide)
    · apply fourSites (x := 1) (y := 0) (modelEven e (i := 4) (by decide)) (by decide) top
      · exact byStep p 4 5 (by omega) (modelEven e (i := 5) (by decide)) (by decide)
      · exact byStep p 4 3 (by omega) (modelEven e (i := 3) (by decide)) (by decide)
      · exact belowHead.gives (by decide)
  · obtain ⟨top, below⟩ := linesO e
    rw [show p.level 0 = 2 by unfold Design.level; omega] at belowHead
    rcases (show i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 8 by omega) with rfl | rfl | rfl | rfl
    · apply fourSites (x := 0) (y := 1) (modelOdd e (i := 1) (by decide)) (by decide) below
      · exact byStep p 1 0 (by omega) (modelOdd e (i := 0) (by decide)) (by decide)
      · exact top.gives (by decide)
      · exact belowHead.gives (by decide)
    · apply fourSites (x := 1) (y := 1) (modelOdd e (i := 2) (by decide)) (by decide) below
      · exact byStep p 2 3 (by omega) (modelOdd e (i := 3) (by decide)) (by decide)
      · exact top.gives (by decide)
      · exact belowHead.gives (by decide)
    · apply fourSites (x := 1) (y := 0) (modelOdd e (i := 5) (by decide)) (by decide) top
      · exact byStep p 5 4 (by omega) (modelOdd e (i := 4) (by decide)) (by decide)
      · exact byStep p 5 6 (by omega) (modelOdd e (i := 6) (by decide)) (by decide)
      · exact below.gives (by decide)
    · apply fourSites (x := 0) (y := 0) (modelOdd e (i := 8) (by decide)) (by decide) top
      · exact byStep p 8 9 (by omega) (modelOdd e (i := 9) (by decide)) (by decide)
      · exact byStep p 8 7 (by omega) (modelOdd e (i := 7) (by decide)) (by decide)
      · exact below.gives (by decide)

set_option maxHeartbeats 1000000 in
lemma blockComplete (p : Design) (j : ℕ) (hj : j < p.k) :
    Complete p (p.a + 4 * j) ∧ Complete p (p.a + 4 * j + 1) := by
  have lim := p.limits
  have rep := p.rows
  have w := modelClear p j (by omega)
  have h := modelBlock p j hj
  have l := modelLine p j (by omega)
  have up := prevLine p j (by omega)
  have down := modelLine p (j + 1) hj
  rw [p.levelNext] at down
  have x := p.colBounds j
  constructor
  · apply fourSites h.1 x l
    · exact byStep p (p.a + 4 * j) (p.a + 4 * j - 1) (by omega) w.prev (by omega)
    · exact up.gives x
    · exact down.gives x
  · apply fourSites h.2.1 (by omega) l
    · rw [show 3 * (1 - p.col j) - 1 = 2 - 3 * p.col j by omega]
      exact byStep p (p.a + 4 * j + 1) (p.a + 4 * j + 2) (by omega) h.2.2.1 (by omega)
    · exact up.gives (by omega)
    · exact down.gives (by omega)

set_option maxHeartbeats 1000000 in
lemma lastComplete (p : Design) : Complete p p.d ∧ Complete p p.z := by
  have lim := p.limits
  have w := modelClear p p.k (le_refl _)
  rw [← p.rows] at w
  have h := modelLast p
  have l := modelLine p p.k (le_refl _)
  have up := prevLine p p.k (le_refl _)
  have x := p.colBounds p.k
  constructor
  · apply fourSites h.1 x l
    · exact byStep p p.d (p.d - 1) (by omega) w.prev (by omega)
    · exact up.gives x
    · exact byStep p p.d (p.d + 1) (by omega) h.2.1 (by omega)
  · apply fourSites h.2.2.2.1 (by omega) l
    · rw [show 3 * (1 - p.col p.k) - 1 = 2 - 3 * p.col p.k by omega]
      exact byStep p p.z (p.z + 1) (by omega) h.2.2.2.2.1 (by omega)
    · exact up.gives (by omega)
    · exact byStep p p.z (p.z - 1) (by omega) h.2.2.1 (by omega)

set_option maxHeartbeats 1000000 in
lemma modelCovers (p : Design) : Covers (p.z + 2) p.hot (model p) := by
  intro i hi h
  change Complete p i
  by_cases e : i < p.a
  · exact headComplete h e
  by_cases a : i = p.d
  · exact a.symm ▸ (lastComplete p).1
  by_cases b : i = p.z
  · exact b.symm ▸ (lastComplete p).2
  have lim := p.limits
  have up : i < p.d := by
    unfold Design.hot at h
    omega
  obtain ⟨j, hj, pos⟩ := p.inBlock h (by omega) up
  rcases pos with t | t
  · rw [t]
    exact (blockComplete p j hj).1
  · rw [t]
    exact (blockComplete p j hj).2

end Witness

 -- Missing neighbors and the four distinguished sites.

structure Packed (p : Design) (g : Path) : Prop where
  walk : Walk (p.z + 2) g
  full : Covers (p.z + 2) p.hot g

def Has (p : Design) (g : Path) (q : Pt) : Prop :=
  ∃ j, p.hot j ∧ g j = q

variable {p : Design}

lemma Packed.move (c : Packed p g) (u : Motion) : Packed p (u.perm ∘ g) :=
  ⟨c.walk.move u, c.full.move u⟩

lemma Packed.absent (c : Packed p g) {i : ℕ} (hi : i < p.z + 2) (hp : ¬ p.hot i) :
    ¬ Has p g (g i) := by
  rintro ⟨j, hj, e⟩
  have h := c.walk.inj (p.hotBound hj).2 hi e
  exact hp (h ▸ hj)

lemma Packed.lost (c : Packed p g) {i : ℕ} (hi : p.hot i) {q : Pt}
    (a : adj (g i) q) (m : ¬ Has p g q) :
    ∃ j, j < p.z + 2 ∧ g j = q ∧ ¬ p.hot j ∧ (i + 1 = j ∨ j + 1 = i) := by
  obtain ⟨j, hj, e, r⟩ := c.full i (p.hotBound hi).2 hi q a
  have no : ¬ p.hot j := fun h => m ⟨j, h, e⟩
  exact ⟨j, hj, e, no, r.resolve_left no⟩

lemma Packed.touches (c : Packed p g) {i j : ℕ} (hi : p.hot i)
    (hj : j < p.z + 2) (hp : ¬ p.hot j) (a : adj (g i) (g j)) :
    i + 1 = j ∨ j + 1 = i := by
  obtain ⟨k, hk, e, _, r⟩ := c.lost hi a (c.absent hj hp)
  have eq := c.walk.inj hk hj e
  exact eq ▸ r

lemma Packed.pairLost (c : Packed p g) {i : ℕ} (hi : p.hot i) {q r : Pt}
    (aq : adj (g i) q) (ar : adj (g i) r) (mq : ¬ Has p g q) (mr : ¬ Has p g r)
    (ne : q ≠ r) : p.corner i := by
  obtain ⟨j, _, e, nj, a⟩ := c.lost hi aq mq
  obtain ⟨k, _, f', nk, b⟩ := c.lost hi ar mr
  have jk : j ≠ k := fun t => ne (e.symm.trans ((congrArg g t).trans f'))
  apply p.single hi
  · rcases (show i - 1 = j ∨ i - 1 = k by omega) with h | h
    · rw [h]
      exact nj
    · rw [h]
      exact nk
  · rcases (show i + 1 = j ∨ i + 1 = k by omega) with h | h
    · rw [h]
      exact nj
    · rw [h]
      exact nk

lemma Packed.three (c : Packed p g) {i : ℕ} (hi : p.hot i) {q r s : Pt}
    (aq : adj (g i) q) (ar : adj (g i) r) (as' : adj (g i) s)
    (mq : ¬ Has p g q) (mr : ¬ Has p g r) (ms : ¬ Has p g s) :
    q = r ∨ q = s ∨ r = s := by
  obtain ⟨j, _, e, _, a⟩ := c.lost hi aq mq
  obtain ⟨k, _, h, _, b⟩ := c.lost hi ar mr
  obtain ⟨l, _, t, _, d⟩ := c.lost hi as' ms
  rw [← e, ← h, ← t]
  rcases (show j = k ∨ j = l ∨ k = l by omega) with u | u | u
  · exact Or.inl (congrArg g u)
  · exact Or.inr (Or.inl (congrArg g u))
  · exact Or.inr (Or.inr (congrArg g u))

def Sign (x : ℤ) : Prop := x = -1 ∨ x = 1

def rankAt (d x : ℤ) : ℤ := if d = 1 then x else -x

lemma rankMinus (x : ℤ) : rankAt (-1) x = -x := by
  unfold rankAt
  exact if_neg (by decide : (-1 : ℤ) ≠ 1)

lemma rankPlus (x : ℤ) : rankAt 1 x = x := by
  unfold rankAt
  exact if_pos rfl

lemma growing {d : ℤ} (s : Sign d) (x : ℤ) : rankAt d x < rankAt d (x + d) := by
  rcases s with rfl | rfl <;> simp only [rankMinus, rankPlus] <;> omega

structure Mark (p : Design) (g : Path) (i : ℕ) (u v : ℤ) : Prop where
  hot : p.hot i
  sx : Sign u
  sy : Sign v
  mx : ¬ Has p g ((g i).1 + u, (g i).2)
  my : ¬ Has p g ((g i).1, (g i).2 + v)

namespace Mark

variable {i j : ℕ} {u v u' v' : ℤ}

lemma ax (a : Mark p g i u v) : adj (g i) ((g i).1 + u, (g i).2) := by
  have s := a.sx
  unfold Sign at s
  rw [unit]
  omega

lemma ay (a : Mark p g i u v) : adj (g i) ((g i).1, (g i).2 + v) := by
  have s := a.sy
  unfold Sign at s
  rw [unit]
  omega

lemma tip (a : Mark p g i u v) (c : Packed p g) : p.corner i := by
  have s := a.sx
  unfold Sign at s
  apply c.pairLost a.hot a.ax a.ay a.mx a.my
  rw [Ne, Prod.ext_iff]
  omega

lemma diff (a : Mark p g i u v) (b : Mark p g j u' v') (c : Packed p g)
    (h : u ≠ u' ∨ v ≠ v') : i ≠ j := by
  intro e
  subst j
  have sx := a.sx
  have sy := a.sy
  unfold Sign at sx sy
  rcases h with h | h
  · have m := c.three a.hot a.ax a.ay b.ax a.mx a.my b.mx
    simp only [Prod.ext_iff] at m
    omega
  · have m := c.three a.hot a.ax a.ay b.ay a.mx a.my b.my
    simp only [Prod.ext_iff] at m
    omega

end Mark

lemma fourMarks {a b d e i : ℕ} (c : Packed p g)
    (ma : Mark p g a (-1) (-1)) (mb : Mark p g b 1 (-1))
    (md : Mark p g d (-1) 1) (me : Mark p g e 1 1) (hi : p.corner i) :
    i = a ∨ i = b ∨ i = d ∨ i = e := by
  have ab := ma.diff mb c (by decide)
  have ad := ma.diff md c (by decide)
  have ae := ma.diff me c (by decide)
  have bd := mb.diff md c (by decide)
  have be := mb.diff me c (by decide)
  have de := md.diff me c (by decide)
  have anot : a ∉ ({b, d, e} : Finset ℕ) := by simp [ab, ad, ae]
  have three : ({b, d, e} : Finset ℕ).card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨bd, be, de⟩
  have size : ({a, b, d, e} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem anot, three] <;> decide
  have sub : ({a, b, d, e} : Finset ℕ) ⊆ {p.l, p.b, p.d, p.z} := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    rcases hk with rfl | rfl | rfl | rfl
    · exact ma.tip c
    · exact mb.tip c
    · exact md.tip c
    · exact me.tip c
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [size]; exact Finset.card_le_four)
  have hm : i ∈ ({p.l, p.b, p.d, p.z} : Finset ℕ) := by
    simpa only [Design.corner, Finset.mem_insert, Finset.mem_singleton] using hi
  rw [← eq] at hm
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hm

lemma lexTop (p : Design) (f₁ f₂ : ℕ → ℤ) :
    ∃ i, p.hot i ∧ (∀ j, p.hot j → f₁ j ≤ f₁ i) ∧
      ∀ j, p.hot j → f₁ j = f₁ i → f₂ j ≤ f₂ i := by
  classical
  let s := (Finset.range (p.z + 2)).filter p.hot
  have mem (i : ℕ) : i ∈ s ↔ p.hot i := by
    simp only [s, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨(p.hotBound h).2, h⟩⟩
  obtain ⟨a, ha, hu⟩ := s.exists_max_image f₁ ⟨p.l, (mem p.l).mpr p.hotL⟩
  let t := s.filter fun j => f₁ j = f₁ a
  have hta : a ∈ t := Finset.mem_filter.mpr ⟨ha, rfl⟩
  obtain ⟨i, hi, hv⟩ := t.exists_max_image f₂ ⟨a, hta⟩
  have info : i ∈ s ∧ f₁ i = f₁ a := Finset.mem_filter.mp hi
  obtain ⟨hmem, same⟩ := info
  refine ⟨i, (mem i).mp hmem, ?_, ?_⟩
  · intro j hj
    rw [same]
    exact hu j ((mem j).mpr hj)
  · intro j hj e
    exact hv j (Finset.mem_filter.mpr ⟨(mem j).mpr hj, e.trans same⟩)

def HighX (p : Design) (g : Path) (i : ℕ) (u : ℤ) : Prop :=
  ∀ j, p.hot j → rankAt u (g j).1 ≤ rankAt u (g i).1

def HighY (p : Design) (g : Path) (i : ℕ) (v : ℤ) : Prop :=
  ∀ j, p.hot j → rankAt v (g j).2 ≤ rankAt v (g i).2

lemma pickX (p : Design) (g : Path) (u v : ℤ) (su : Sign u) (sv : Sign v) :
    ∃ i, Mark p g i u v ∧ HighX p g i u := by
  obtain ⟨i, hi, hx, hy⟩ :=
    lexTop p (fun j => rankAt u (g j).1) (fun j => rankAt v (g j).2)
  refine ⟨i, ⟨hi, su, sv, ?_, ?_⟩, hx⟩
  · rintro ⟨j, hj, e⟩
    have a : rankAt u (g j).1 ≤ rankAt u (g i).1 := hx j hj
    rw [e] at a
    exact (not_le_of_gt (growing su _)) a
  · rintro ⟨j, hj, e⟩
    have b : rankAt u (g j).1 = rankAt u (g i).1 := by rw [e]
    have a : rankAt v (g j).2 ≤ rankAt v (g i).2 := hy j hj b
    rw [e] at a
    exact (not_le_of_gt (growing sv _)) a

lemma pickY (p : Design) (g : Path) (u v : ℤ) (su : Sign u) (sv : Sign v) :
    ∃ i, Mark p g i u v ∧ HighY p g i v := by
  obtain ⟨i, hi, hy, hx⟩ :=
    lexTop p (fun j => rankAt v (g j).2) (fun j => rankAt u (g j).1)
  refine ⟨i, ⟨hi, su, sv, ?_, ?_⟩, hy⟩
  · rintro ⟨j, hj, e⟩
    have b : rankAt v (g j).2 = rankAt v (g i).2 := by rw [e]
    have a : rankAt u (g j).1 ≤ rankAt u (g i).1 := hx j hj b
    rw [e] at a
    exact (not_le_of_gt (growing su _)) a
  · rintro ⟨j, hj, e⟩
    have a : rankAt v (g j).2 ≤ rankAt v (g i).2 := hy j hj
    rw [e] at a
    exact (not_le_of_gt (growing sv _)) a

lemma Packed.extremes (c : Packed p g) {i : ℕ} (hi : p.corner i) :
    ((∀ j, p.hot j → (g i).1 ≤ (g j).1) ∨ (∀ j, p.hot j → (g j).1 ≤ (g i).1)) ∧
    ((∀ j, p.hot j → (g i).2 ≤ (g j).2) ∨ (∀ j, p.hot j → (g j).2 ≤ (g i).2)) := by
  have neg : Sign (-1) := Or.inl rfl
  have pos : Sign 1 := Or.inr rfl
  constructor
  · obtain ⟨a, ma, ha⟩ := pickX p g (-1) (-1) neg neg
    obtain ⟨b, mb, hb⟩ := pickX p g 1 (-1) pos neg
    obtain ⟨d, md, hd⟩ := pickX p g (-1) 1 neg pos
    obtain ⟨e, me, he⟩ := pickX p g 1 1 pos pos
    rcases fourMarks c ma mb md me hi with h | h | h | h
    · left
      rw [h]
      simpa only [HighX, rankMinus, rankPlus, Int.neg_le_neg_iff] using ha
    · right
      rw [h]
      simpa only [HighX, rankMinus, rankPlus, Int.neg_le_neg_iff] using hb
    · left
      rw [h]
      simpa only [HighX, rankMinus, rankPlus, Int.neg_le_neg_iff] using hd
    · right
      rw [h]
      simpa only [HighX, rankMinus, rankPlus, Int.neg_le_neg_iff] using he
  · obtain ⟨a, ma, ha⟩ := pickY p g (-1) (-1) neg neg
    obtain ⟨b, mb, hb⟩ := pickY p g 1 (-1) pos neg
    obtain ⟨d, md, hd⟩ := pickY p g (-1) 1 neg pos
    obtain ⟨e, me, he⟩ := pickY p g 1 1 pos pos
    rcases fourMarks c ma mb md me hi with h | h | h | h
    · left
      rw [h]
      simpa only [HighY, rankMinus, rankPlus, Int.neg_le_neg_iff] using ha
    · left
      rw [h]
      simpa only [HighY, rankMinus, rankPlus, Int.neg_le_neg_iff] using hb
    · right
      rw [h]
      simpa only [HighY, rankMinus, rankPlus, Int.neg_le_neg_iff] using hd
    · right
      rw [h]
      simpa only [HighY, rankMinus, rankPlus, Int.neg_le_neg_iff] using he

def Quadrant (p : Design) (g : Path) : Prop :=
  g p.l = (0, 0) ∧ ∀ j, p.hot j → 0 ≤ (g j).1 ∧ 0 ≤ (g j).2

set_option maxHeartbeats 1000000 in
lemma Packed.toQuadrant (c : Packed p g) :
    ∃ u : Motion, Quadrant p (u.perm ∘ g) := by
  obtain ⟨hx, hy⟩ := c.extremes (i := p.l) (Or.inl rfl)
  let t := moveOrigin (g p.l)
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · refine ⟨t, ?_, ?_⟩
    · change ((g p.l).1 - (g p.l).1, (g p.l).2 - (g p.l).2) = ((0, 0) : Pt)
      exact Prod.ext (by omega) (by omega)
    · intro j hj
      change 0 ≤ (g j).1 - (g p.l).1 ∧ 0 ≤ (g j).2 - (g p.l).2
      have := hx j hj
      have h := hy j hj
      omega
  · refine ⟨t.chain mirrorY, ?_, ?_⟩
    · change ((g p.l).1 - (g p.l).1, -((g p.l).2 - (g p.l).2)) = ((0, 0) : Pt)
      exact Prod.ext (by omega) (by omega)
    · intro j hj
      change 0 ≤ (g j).1 - (g p.l).1 ∧ 0 ≤ -((g j).2 - (g p.l).2)
      have := hx j hj
      have h := hy j hj
      omega
  · refine ⟨t.chain mirrorX, ?_, ?_⟩
    · change (-((g p.l).1 - (g p.l).1), (g p.l).2 - (g p.l).2) = ((0, 0) : Pt)
      exact Prod.ext (by omega) (by omega)
    · intro j hj
      change 0 ≤ -((g j).1 - (g p.l).1) ∧ 0 ≤ (g j).2 - (g p.l).2
      have := hx j hj
      have h := hy j hj
      omega
  · refine ⟨(t.chain mirrorX).chain mirrorY, ?_, ?_⟩
    · change (-((g p.l).1 - (g p.l).1), -((g p.l).2 - (g p.l).2)) = ((0, 0) : Pt)
      exact Prod.ext (by omega) (by omega)
    · intro j hj
      change 0 ≤ -((g j).1 - (g p.l).1) ∧ 0 ≤ -((g j).2 - (g p.l).2)
      have := hx j hj
      have h := hy j hj
      omega

lemma Packed.pointUp (c : Packed p g) (h : Quadrant p g) {i : ℕ}
    (hi : i < p.z + 2) (hp : ¬ p.hot i) (a : adj (g p.l) (g i)) :
    ∃ v : Motion, Quadrant p (v.perm ∘ g) ∧ v.perm (g i) = (0, -1) := by
  have a₁ : adj (g p.l) (-1, 0) := by rw [h.1] <;> decide
  have a₂ : adj (g p.l) (0, -1) := by rw [h.1] <;> decide
  have m₁ : ¬ Has p g (-1, 0) := by
    rintro ⟨j, hj, e⟩
    have := h.2 j hj
    rw [e] at this
    omega
  have m₂ : ¬ Has p g (0, -1) := by
    rintro ⟨j, hj, e⟩
    have := h.2 j hj
    rw [e] at this
    omega
  have e := c.three p.hotL a a₁ a₂ (c.absent hi hp) m₁ m₂
  rcases e with e | e | e
  · refine ⟨exchange, ⟨?_, ?_⟩, ?_⟩
    · change Prod.swap (g p.l) = (0, 0)
      rw [h.1] <;> rfl
    · intro j hj
      exact ⟨(h.2 j hj).2, (h.2 j hj).1⟩
    · rw [e] <;> rfl
  · exact ⟨Motion.id, h, e⟩
  · exact ((by decide : ((-1, 0) : Pt) ≠ (0, -1)) e).elim

structure Aligned (p : Design) (g : Path) : Prop where
  pack : Packed p g
  quad : Quadrant p g
  right : g p.b = (1, 0)
  even : p.a = 7 → g 2 = (0, -1) ∧ g 3 = (1, -1)
  odd : p.a = 14 → g 7 = (0, -1) ∧ g 6 = (1, -1)

lemma placeSecond {a b : Pt} (e : adj (0, -1) a) (u : adj a b)
    (hb : 0 ≤ b.1 ∧ 0 ≤ b.2) (ne : b ≠ (0, 0)) (na : a ≠ (0, 0)) :
    a = (1, -1) ∧ b = (1, 0) := by
  simp only [unit, Ne, Prod.ext_iff] at e u ne na ⊢
  omega

set_option maxHeartbeats 1000000 in
lemma Packed.align (c : Packed p g) : ∃ t : Motion, Aligned p (t.perm ∘ g) := by
  let i : ℕ := if p.a = 7 then 2 else 7
  let j : ℕ := if p.a = 7 then 3 else 6
  have cap := p.cap
  have lim := p.limits
  have casesIJ : (p.a = 7 ∧ i = 2 ∧ j = 3) ∨ (p.a = 14 ∧ i = 7 ∧ j = 6) := by
    by_cases he : p.a = 7
    · simp [i, j, he]
    · have h14 : p.a = 14 := by omega
      simp [i, j, h14]
  have hi : i < p.z + 2 := by omega
  have hj : j < p.z + 2 := by omega
  have cold : ¬ p.hot i := by unfold Design.hot; omega
  obtain ⟨u, hu⟩ := c.toQuadrant
  have cu := c.move u
  have a := cu.walk.link (i := p.l) (by omega) hi (by omega)
  obtain ⟨v, hv, e⟩ := cu.pointUp hu hi cold a
  let w := (u.chain v).perm ∘ g
  have cw : Packed p w := c.move (u.chain v)
  have hw : Quadrant p w := hv
  have wi : w i = (0, -1) := e
  have ij := cw.walk.link hi hj (by omega)
  have jb := cw.walk.link (j := p.b) hj (by omega) (by omega)
  have ne := cw.walk.ne (i := p.b) (j := p.l) (by omega) (by omega) (by omega)
  rw [hw.1] at ne
  rw [wi] at ij
  have na := cw.walk.ne (i := j) (j := p.l) hj (by omega) (by omega)
  rw [hw.1] at na
  obtain ⟨wj, wb⟩ := placeSecond ij jb (hw.2 _ p.hotB) ne na
  refine ⟨u.chain v, cw, hw, wb, ?_, ?_⟩
  · intro he
    change w 2 = (0, -1) ∧ w 3 = (1, -1)
    rw [show 2 = i by omega, show 3 = j by omega]
    exact ⟨wi, wj⟩
  · intro he
    change w 7 = (0, -1) ∧ w 6 = (1, -1)
    rw [show 7 = i by omega, show 6 = j by omega]
    exact ⟨wi, wj⟩

 -- The strip need not be counted. Its last level is the ordinate of d.

def Inside (t : ℤ) (q : Pt) : Prop :=
  0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ t

structure Strip (p : Design) (g : Path) (t : ℤ) : Prop where
  start : Aligned p g
  ht : 1 ≤ t
  bounds : ∀ {i}, p.hot i → Inside t (g i)
  tips : ∀ {i}, p.corner i → (g i).2 = 0 ∨ (g i).2 = t

set_option maxHeartbeats 1000000 in
lemma Aligned.strip (a : Aligned p g) : ∃ t : ℤ, Strip p g t := by
  have h := a.pack
  have lim := p.limits
  have xmax : ∀ i, p.hot i → (g i).1 ≤ 1 := by
    rcases (h.extremes (i := p.b) (Or.inr (Or.inl rfl))).1 with lowerBound | upperBound
    · have e := lowerBound p.l p.hotL
      rw [a.right, a.quad.1] at e
      omega
    · intro i hi
      have e := upperBound i hi
      rw [a.right] at e
      exact e
  have yd : 1 ≤ (g p.d).2 := by
    have ne₁ := h.walk.ne (i := p.d) (j := p.l) (by omega) (by omega) (by omega)
    have ne₂ := h.walk.ne (i := p.d) (j := p.b) (by omega) (by omega) (by omega)
    rw [a.quad.1, Ne, Prod.ext_iff] at ne₁
    rw [a.right, Ne, Prod.ext_iff] at ne₂
    have u := xmax _ p.hotD
    have v := a.quad.2 _ p.hotD
    omega
  have ymax : ∀ i, p.hot i → (g i).2 ≤ (g p.d).2 := by
    rcases (h.extremes (i := p.d) (Or.inr (Or.inr (Or.inl rfl)))).2 with lowerBound | upperBound
    · have e := lowerBound p.l p.hotL
      rw [a.quad.1] at e
      omega
    · exact upperBound
  refine ⟨(g p.d).2, a, yd, ?_, ?_⟩
  · intro i hi
    have q := a.quad.2 i hi
    exact ⟨q.1, xmax i hi, q.2, ymax i hi⟩
  · intro i hi
    have hot := p.cornerHot hi
    rcases (h.extremes hi).2 with lowerBound | upperBound
    · have e := lowerBound p.l p.hotL
      rw [a.quad.1] at e
      have q := a.quad.2 i hot
      omega
    · have e := upperBound p.d p.hotD
      have v := ymax i hot
      omega

variable {t : ℤ}

def Port (t : ℤ) (h q : Pt) : Prop :=
  Inside t h ∧
    (q = (3 * h.1 - 1, h.2) ∨
      (h.2 = 0 ∧ q = (h.1, -1)) ∨ (h.2 = t ∧ q = (h.1, t + 1)))

namespace Strip

variable {i j : ℕ} {q : Pt}

lemma outside (s : Strip p g t) (h : ¬ Inside t q) : ¬ Has p g q := by
  rintro ⟨i, hi, rfl⟩
  exact h (s.bounds hi)

lemma side (s : Strip p g t) (hi : p.hot i) :
    adj (g i) (3 * (g i).1 - 1, (g i).2) ∧
      ¬ Inside t (3 * (g i).1 - 1, (g i).2) := by
  have b := s.bounds hi
  simp only [Inside, unit] at b ⊢
  rcases (show (g i).1 = 0 ∨ (g i).1 = 1 by omega) with hx | hx
  · exact ⟨Or.inl ⟨by omega, trivial⟩, by omega⟩
  · exact ⟨Or.inr (Or.inl ⟨by omega, trivial⟩), by omega⟩

lemma vertical (s : Strip p g t) (hi : p.hot i)
    (e : (g i).2 = 0 ∨ (g i).2 = t) :
    ∃ q, adj (g i) q ∧ ¬ Inside t q ∧ q.1 = (g i).1 := by
  rcases e with e | e
  · refine ⟨((g i).1, -1), ?_, ?_, rfl⟩
    · rw [unit]
      omega
    · simp only [Inside]
      omega
  · refine ⟨((g i).1, t + 1), ?_, ?_, rfl⟩
    · rw [unit]
      omega
    · simp only [Inside]
      omega

lemma endRow (s : Strip p g t) (hi : p.hot i)
    (e : (g i).2 = 0 ∨ (g i).2 = t) : p.corner i := by
  obtain ⟨v, av, ov, xv⟩ := s.vertical hi e
  obtain ⟨a, o⟩ := s.side hi
  apply s.start.pack.pairLost hi a av (s.outside o) (s.outside ov)
  have b := s.bounds hi
  unfold Inside at b
  rw [Ne, Prod.ext_iff]
  omega

lemma middleRow (s : Strip p g t) (hi : p.hot i) (h : ¬ p.corner i) :
    0 < (g i).2 ∧ (g i).2 < t := by
  have b := s.bounds hi
  unfold Inside at b
  have e : ¬ ((g i).2 = 0 ∨ (g i).2 = t) := fun a => h (s.endRow hi a)
  omega

lemma neighbor (s : Strip p g t) (hi : p.hot i) (a : adj (g i) q) (b : Inside t q) :
    Has p g q := by
  by_contra m
  obtain ⟨as', os⟩ := s.side hi
  have ms := s.outside os
  have ne : q ≠ (3 * (g i).1 - 1, (g i).2) := fun e => os (e ▸ b)
  have tip := s.start.pack.pairLost hi a as' m ms ne
  obtain ⟨v, av, ov, xv⟩ := s.vertical hi (s.tips tip)
  have u := s.start.pack.three hi a as' av m ms (s.outside ov)
  have nv : q ≠ v := fun e => ov (e ▸ b)
  have eq := (u.resolve_left ne).resolve_left nv
  have bb := s.bounds hi
  unfold Inside at bb
  rw [Prod.ext_iff] at eq
  omega

lemma port (s : Strip p g t) (hi : p.hot i) (hj : j < p.z + 2)
    (cold : ¬ p.hot j) (a : adj (g i) (g j)) : Port t (g i) (g j) := by
  have b := s.bounds hi
  have out : ¬ Inside t (g j) := fun u => s.start.pack.absent hj cold (s.neighbor hi a u)
  refine ⟨b, ?_⟩
  simp only [Inside, unit, Prod.ext_iff] at b out a ⊢
  omega

set_option maxHeartbeats 2000000 in
lemma nearPP (s : Strip p g t) (hi : p.hot i) (hj : p.hot j)
    (e : j = i + 3) (a : ¬ p.hot (i + 1)) (b : ¬ p.hot (i + 2)) :
    adj (g i) (g j) := by
  have u := (p.hotBound hj).2
  have w := s.start.pack.walk
  have h₁ := s.port hi (j := i + 1) (by omega) a (w.step i (by omega))
  have h₂ := s.port hj (j := i + 2) (by omega) b
    (w.link (i := j) (j := i + 2) u (by omega) (by omega))
  have v := w.step (i + 1) (by omega)
  change adj (g (i + 1)) (g (i + 2)) at v
  have ht := s.ht
  simp only [Port, Inside, Prod.ext_iff, unit] at h₁ h₂ v ⊢
  omega

end Strip

set_option maxHeartbeats 1000000 in
lemma offTop {a q : Pt} (ht : 1 ≤ t) (pa : Port t a q) (h : adj (2, 0) q) :
    q = (2, 1) ∧ a = (1, 1) := by
  simp only [Port, Inside, Prod.ext_iff, unit] at pa h ⊢
  omega

lemma topOutside {a b : Pt} (ht : 1 ≤ t)
    (pa : Port t (0, 0) a) (pb : Port t (1, 0) b)
    (na : a ≠ (0, -1)) (nb : b ≠ (1, -1)) :
    a = (-1, 0) ∧ b = (2, 0) := by
  simp only [Port, Inside, Ne, Prod.ext_iff] at pa pb na nb ⊢
  omega

set_option maxHeartbeats 1000000 in
lemma followSide {x y : ℤ} {a q : Pt} (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 < y ∧ y < t) (pa : Port t a q) (h : adj (3 * x - 1, y) q) :
    a.1 = x ∧ (a.2 = y - 1 ∨ a.2 = y + 1) ∧ q = (3 * x - 1, a.2) := by
  simp only [Port, Inside, Prod.ext_iff, unit] at pa h ⊢
  omega

 -- At a row entrance the earlier H indices are exactly the Hs above it.

structure Ready (p : Design) (g : Path) (i : ℕ) (x y : ℤ) : Prop where
  agree : ∀ j, j < i → g j = model p j
  enter : g i = (x, y)
  before : ∀ j, p.hot j → (j < i ↔ (g j).2 < y)

set_option maxHeartbeats 2000000 in
lemma Strip.evenStart (s : Strip p g t) (e : p.a = 7) :
    Ready p g 7 1 1 := by
  have a := s.start
  have w := a.pack.walk
  have cap := p.cap
  have lim := p.limits
  have hl : p.l = 1 := by omega
  have hb : p.b = 4 := by omega
  have h1 := a.quad.1
  have h4 := a.right
  rw [hl] at h1
  rw [hb] at h4
  obtain ⟨h2, h3⟩ := a.even e
  have p0 := s.port (i := 1) (by unfold Design.hot; omega) (j := 0)
    (by omega) (by unfold Design.hot; omega) (adjRev (w.step 0 (by omega)))
  have p5 := s.port (i := 4) (by unfold Design.hot; omega) (j := 5)
    (by omega) (by unfold Design.hot; omega) (w.step 4 (by omega))
  rw [h1] at p0
  rw [h4] at p5
  have ne0 := w.ne (i := 0) (j := 2) (by omega) (by omega) (by decide)
  have ne5 := w.ne (i := 5) (j := 3) (by omega) (by omega) (by decide)
  rw [h2] at ne0
  rw [h3] at ne5
  obtain ⟨h0, h5⟩ := topOutside s.ht p0 p5 ne0 ne5
  have p6 := s.port (i := 7) (by unfold Design.hot; omega) (j := 6)
    (by omega) (by unfold Design.hot; omega) (adjRev (w.step 6 (by omega)))
  have a56 : adj (g 5) (g 6) := w.step 5 (by omega)
  rw [h5] at a56
  obtain ⟨h6, h7⟩ := offTop s.ht p6 a56
  refine ⟨?_, h7, ?_⟩
  · intro j hj
    rw [modelEven e hj]
    interval_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  · intro j hj
    constructor
    · intro lt
      unfold Design.hot at hj
      rcases (show j = 1 ∨ j = 4 by omega) with rfl | rfl
      · rw [h1] <;> decide
      · rw [h4] <;> decide
    · intro lowerBound
      have b := s.bounds hj
      unfold Inside at b
      have v : g j = g 1 ∨ g j = g 4 := by
        rw [h1, h4]
        simp only [Prod.ext_iff]
        omega
      rcases v with v | v
      · have := w.inj (p.hotBound hj).2 (by omega : 1 < p.z + 2) v
        omega
      · have := w.inj (p.hotBound hj).2 (by omega : 4 < p.z + 2) v
        omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma bridgeRoute {a b c d h : Pt} (ht : 2 ≤ t)
    (e₁ : adj (-1, 0) a) (e₂ : adj a b) (e₃ : adj b c) (e₄ : adj c d)
    (a₀ : a ≠ (0, 0)) (a₁ : a ≠ (-1, 1)) (b₀ : b ≠ (-1, 0)) (c₁ : c ≠ (-1, 1))
    (ph : Port t h d) (lowerBound : 0 < h.2) :
    a = (-2, 0) ∧ b = (-2, 1) ∧ c = (-2, 2) ∧ d = (-1, 2) ∧ h = (0, 2) := by
  have initialStep : a = (-2, 0) ∨ a = (-1, -1) := by
    simp only [unit, Prod.ext_iff, Ne] at e₁ a₀ a₁ ⊢
    omega
  simp only [unit, Port, Inside, Prod.ext_iff, Ne] at initialStep e₂ e₃ e₄ b₀ c₁ ph ⊢
  omega

set_option maxHeartbeats 2000000 in
lemma Strip.lockPocket (s : Strip p g t) (ht : 2 ≤ t) (n : 14 < p.z + 2)
    (cell : Has p g (0, 1)) (h8 : g 8 = (0, 0)) (h9 : g 9 = (-1, 0))
    (h10 : g 10 = (-2, 0)) (h11 : g 11 = (-2, 1))
    (h12 : g 12 = (-2, 2)) (h13 : g 13 = (-1, 2)) (h14 : g 14 = (0, 2)) :
    g 0 = (-1, 1) ∧ g 1 = (0, 1) := by
  have w := s.start.pack.walk
  obtain ⟨i, hi, ei⟩ := cell
  have ai : adj (g i) (-1, 1) := by rw [ei] <;> decide
  have out : ¬ Inside t (-1, 1) := by unfold Inside; omega
  obtain ⟨j, hj, ej, _, linked⟩ := s.start.pack.lost hi ai (s.outside out)
  have n8 : j ≠ 8 := by intro h; rw [h, h8] at ej; rw [Prod.ext_iff] at ej; omega
  have n10 : j ≠ 10 := by intro h; rw [h, h10] at ej; rw [Prod.ext_iff] at ej; omega
  have n12 : j ≠ 12 := by intro h; rw [h, h12] at ej; rw [Prod.ext_iff] at ej; omega
  have n14 : j ≠ 14 := by intro h; rw [h, h14] at ej; rw [Prod.ext_iff] at ej; omega
  have soleNeighbor (k : ℕ) (hk : k < p.z + 2) (e : j + 1 = k ∨ k + 1 = j) : k = i := by
    have q := w.link hj hk e
    rw [ej, unit] at q
    have casesK : g k = g i ∨ g k = g 9 ∨ g k = g 11 ∨ g k = g 13 := by
      rw [ei, h9, h11, h13]
      simp only [Prod.ext_iff]
      omega
    rcases casesK with v | v | v | v
    · exact w.inj hk (p.hotBound hi).2 v
    · have := w.inj hk (by omega : 9 < p.z + 2) v
      omega
    · have := w.inj hk (by omega : 11 < p.z + 2) v
      omega
    · have := w.inj hk (by omega : 13 < p.z + 2) v
      omega
  have rangeI := p.hotBound hi
  have nz : i ≠ p.z := by
    intro eq
    have v := s.tips (i := i) (Or.inr (Or.inr (Or.inr eq)))
    rw [ei] at v
    omega
  have zero : j = 0 := by
    by_contra a
    have l := soleNeighbor (j - 1) (by omega) (by omega)
    have r := soleNeighbor (j + 1) (by omega) (by omega)
    omega
  have one : i = 1 := by omega
  exact ⟨zero ▸ ej, one ▸ ei⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma Strip.oddStart (s : Strip p g t) (e : p.a = 14) :
    Ready p g 14 0 2 := by
  have a := s.start
  have w := a.pack.walk
  have cap := p.cap
  have lim := p.limits
  have hl : p.l = 8 := by omega
  have hb : p.b = 5 := by omega
  have h8 := a.quad.1
  have h5 := a.right
  rw [hl] at h8
  rw [hb] at h5
  obtain ⟨h7, h6⟩ := a.odd e
  have hot8 : p.hot 8 := by unfold Design.hot; omega
  have hot2 : p.hot 2 := by unfold Design.hot; omega
  have hot14 : p.hot 14 := by unfold Design.hot; omega
  have p9 := s.port hot8 (j := 9) (by omega) (by unfold Design.hot; omega) (w.step 8 (by omega))
  have p4 := s.port (i := 5) (by unfold Design.hot; omega) (j := 4)
    (by omega) (by unfold Design.hot; omega) (adjRev (w.step 4 (by omega)))
  rw [h8] at p9
  rw [h5] at p4
  have ne9 := w.ne (i := 9) (j := 7) (by omega) (by omega) (by decide)
  have ne4 := w.ne (i := 4) (j := 6) (by omega) (by omega) (by decide)
  rw [h7] at ne9
  rw [h6] at ne4
  obtain ⟨h9, h4⟩ := topOutside s.ht p9 p4 ne9 ne4
  have p3 := s.port hot2 (j := 3) (by omega) (by unfold Design.hot; omega) (w.step 2 (by omega))
  have a43 : adj (g 4) (g 3) := adjRev (w.step 3 (by omega))
  rw [h4] at a43
  obtain ⟨h3, h2⟩ := offTop s.ht p3 a43
  have mrow := s.middleRow hot2 (by unfold Design.corner; omega)
  rw [h2] at mrow
  have ht : 2 ≤ t := by omega
  have cell : Has p g (0, 1) := by
    apply s.neighbor hot8
    · rw [h8] <;> decide
    · unfold Inside; omega
  have avoidCell (j : ℕ) (hj : j = 10 ∨ j = 12) : g j ≠ (-1, 1) := by
    intro eq
    obtain ⟨i, hi, ei⟩ := cell
    have touch : adj (g i) (g j) := by rw [eq, ei] <;> decide
    have res := a.pack.touches hi (by omega : j < p.z + 2)
      (by unfold Design.hot; omega) touch
    unfold Design.hot at hi
    omega
  have n10 := w.ne (i := 10) (j := 8) (by omega) (by omega) (by decide)
  have n11 := w.ne (i := 11) (j := 9) (by omega) (by omega) (by decide)
  rw [h8] at n10
  rw [h9] at n11
  have lowerBound : 0 < (g 14).2 := by
    have b := s.bounds hot14
    have n5 := w.ne (i := 14) (j := 5) (by omega) (by omega) (by decide)
    have n8 := w.ne (i := 14) (j := 8) (by omega) (by omega) (by decide)
    rw [h5, Ne, Prod.ext_iff] at n5
    rw [h8, Ne, Prod.ext_iff] at n8
    unfold Inside at b
    omega
  have p13 := s.port hot14 (j := 13) (by omega) (by unfold Design.hot; omega)
    (adjRev (w.step 13 (by omega)))
  have e9 : adj (g 9) (g 10) := w.step 9 (by omega)
  rw [h9] at e9
  obtain ⟨h10, h11, h12, h13, h14⟩ := bridgeRoute ht e9
    (w.step 10 (by omega)) (w.step 11 (by omega)) (w.step 12 (by omega))
    n10 (avoidCell 10 (by decide)) n11 (avoidCell 12 (by decide)) p13 lowerBound
  obtain ⟨h0, h1⟩ := s.lockPocket ht (by omega) cell h8 h9 h10 h11 h12 h13 h14
  refine ⟨?_, h14, ?_⟩
  · intro j hj
    rw [modelOdd e hj]
    interval_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
  · intro j hj
    constructor
    · intro lt
      unfold Design.hot at hj
      rcases (show j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 8 by omega) with rfl | rfl | rfl | rfl
      · rw [h1] <;> decide
      · rw [h2] <;> decide
      · rw [h5] <;> decide
      · rw [h8] <;> decide
    · intro lt
      have b := s.bounds hj
      unfold Inside at b
      have v : g j = g 1 ∨ g j = g 2 ∨ g j = g 5 ∨ g j = g 8 := by
        rw [h1, h2, h5, h8]
        simp only [Prod.ext_iff]
        omega
      rcases v with v | v | v | v
      · have := w.inj (p.hotBound hj).2 (by omega : 1 < p.z + 2) v
        omega
      · have := w.inj (p.hotBound hj).2 (by omega : 2 < p.z + 2) v
        omega
      · have := w.inj (p.hotBound hj).2 (by omega : 5 < p.z + 2) v
        omega
      · have := w.inj (p.hotBound hj).2 (by omega : 8 < p.z + 2) v
        omega

lemma Strip.startReady (s : Strip p g t) :
    Ready p g p.a (p.col 0) (p.level 0) := by
  rcases p.cap with ⟨e, r, _, _⟩ | ⟨e, r, _, _⟩
  · rw [e, show p.col 0 = 1 by unfold Design.col; omega,
      show p.level 0 = 1 by unfold Design.level; omega]
    exact s.evenStart e
  · rw [e, show p.col 0 = 0 by unfold Design.col; omega,
      show p.level 0 = 2 by unfold Design.level; omega]
    exact s.oddStart e

 -- A later H on an interior row must still have two neighbors
 -- in the list of H labels read in chain order.

set_option maxHeartbeats 1000000 in
lemma Strip.twoLater (s : Strip p g t) (j i : ℕ) (hi : p.hot i)
    (late : p.a + 4 * j + 1 < i) (nt : ¬ p.corner i) :
    ∃ k l, p.a + 4 * j < k ∧ p.a + 4 * j < l ∧ k ≠ l ∧
      p.hot k ∧ p.hot l ∧ adj (g i) (g k) ∧ adj (g i) (g l) := by
  have lim := p.limits
  have w := s.start.pack.walk
  have up : i < p.d := by
    unfold Design.hot at hi
    unfold Design.corner at nt
    omega
  obtain ⟨m, hm, index⟩ := p.inBlock hi (by omega) up
  have row := p.rowInfo m hm
  rcases index with e | e
  · have hprev := p.rowInfo (m - 1) (by omega)
    have adjPrev := s.nearPP hprev.2.1 hi (by omega) hprev.2.2.1 hprev.2.2.2.1
    refine ⟨p.a + 4 * (m - 1) + 1, p.a + 4 * m + 1, by omega, by omega, by omega,
      hprev.2.1, row.2.1, adjRev adjPrev, ?_⟩
    exact w.link (p.hotBound hi).2 (p.hotBound row.2.1).2 (by omega)
  · have nextH := p.hotRow (m + 1) hm
    have adjNext := s.nearPP row.2.1 nextH (by omega) row.2.2.1 row.2.2.2.1
    refine ⟨p.a + 4 * m, p.a + 4 * (m + 1), by omega, by omega, by omega,
      row.1, nextH, ?_, ?_⟩
    · exact w.link (p.hotBound hi).2 (p.hotBound row.1).2 (by omega)
    · rw [e]
      exact adjNext

section Rows

variable {i : ℕ} {x y : ℤ}

lemma Ready.later (r : Ready p g i x y) {j : ℕ} (hj : p.hot j) (h : i < j) :
    y ≤ (g j).2 := by
  have e := r.before j hj
  omega

lemma Ready.soleSite (r : Ready p g i x y) (s : Strip p g t)
    (hi : p.hot i) (hx : 0 ≤ x ∧ x ≤ 1)
    {j : ℕ} (hj : p.hot j) (h : i < j) (a : adj (1 - x, y) (g j)) :
    g j = (1 - x, y + 1) := by
  have lowerBound := r.later hj h
  have b := s.bounds hj
  have ne := s.start.pack.walk.ne (p.hotBound hj).2 (p.hotBound hi).2 (by omega)
  rw [r.enter] at ne
  simp only [unit, Inside, Ne, Prod.ext_iff] at a b ne ⊢
  omega

set_option maxHeartbeats 1000000 in
lemma Strip.across (s : Strip p g t) (m : ℕ) (hm : m < p.k)
    (r : Ready p g (p.a + 4 * m) x y) (hx : 0 ≤ x ∧ x ≤ 1) :
    g (p.a + 4 * m + 1) = (1 - x, y) := by
  have w := s.start.pack.walk
  have row := p.rowInfo m hm
  have h := s.middleRow row.1 row.2.2.2.2.1
  rw [r.enter] at h
  have near : adj (g (p.a + 4 * m)) (1 - x, y) := by
    rw [r.enter, unit]
    omega
  have b : Inside t (1 - x, y) := by unfold Inside; omega
  obtain ⟨j, hj, ej⟩ := s.neighbor row.1 near b
  have lo : p.a + 4 * m < j := by
    have u := r.before j hj
    rw [ej] at u
    have ne : j ≠ p.a + 4 * m := by
      intro e
      rw [e, r.enter, Prod.ext_iff] at ej
      omega
    omega
  by_cases e : j = p.a + 4 * m + 1
  · rw [← e]
    exact ej
  have nt : ¬ p.corner j := by
    intro u
    have te := s.tips u
    rw [ej] at te
    omega
  obtain ⟨k, l, hk, hl, ne, ck, cl, ak, al⟩ := s.twoLater m j hj (by omega) nt
  rw [ej] at ak al
  have vk := r.soleSite s row.1 hx ck hk ak
  have vl := r.soleSite s row.1 hx cl hl al
  exact (ne (w.inj (p.hotBound ck).2 (p.hotBound cl).2 (vk.trans vl.symm))).elim

set_option maxHeartbeats 1000000 in
lemma moveAlong (s : Strip p g t) (r : Ready p g i x y)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 < y ∧ y < t)
    (second : g (i + 1) = (1 - x, y))
    (h1 : p.hot (i + 1)) (h2 : ¬ p.hot (i + 2)) (h3 : ¬ p.hot (i + 3))
    (h4 : p.hot (i + 4)) : Block g i x y ∧ g (i + 4) = (1 - x, y + 1) := by
  have w := s.start.pack.walk
  have endB := (p.hotBound h4).2
  have m2 := s.port h1 (j := i + 2) (by omega) h2 (w.step (i + 1) (by omega))
  have m3 := s.port h4 (j := i + 3) (by omega) h3 (adjRev (w.step (i + 3) endB))
  rw [second] at m2
  have e2 : g (i + 2) = (3 * (1 - x) - 1, y) := by
    simp only [Port, Prod.ext_iff] at m2 ⊢
    omega
  have a : adj (g (i + 2)) (g (i + 3)) := w.step (i + 2) (by omega)
  rw [e2] at a
  obtain ⟨col, level, e3⟩ := followSide (by omega : 0 ≤ 1 - x ∧ 1 - x ≤ 1) hy m3 a
  have lo := r.later h4 (by omega)
  have ey : (g (i + 4)).2 = y + 1 := by omega
  rw [ey] at e3
  have lin : 3 * (1 - x) - 1 = 2 - 3 * x := by omega
  rw [lin] at e2 e3
  exact ⟨⟨r.enter, second, e2, e3⟩, Prod.ext col ey⟩

set_option maxHeartbeats 1000000 in
lemma Ready.advance (r : Ready p g i x y) (s : Strip p g t)
    (hi : p.hot i) (hj : p.hot (i + 1)) (h2 : ¬ p.hot (i + 2)) (h3 : ¬ p.hot (i + 3))
    (hx : 0 ≤ x ∧ x ≤ 1) (b : Block g i x y) (u : Block (model p) i x y)
    (e : g (i + 4) = (1 - x, y + 1)) : Ready p g (i + 4) (1 - x) (y + 1) := by
  refine ⟨?_, e, ?_⟩
  · intro j lt
    by_cases v : j < i
    · exact r.agree j v
    rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with eq | eq | eq | eq
    · rw [eq, b.1, u.1]
    · rw [eq, b.2.1, u.2.1]
    · rw [eq, b.2.2.1, u.2.2.1]
    · rw [eq, b.2.2.2, u.2.2.2]
  · intro j hot
    have prev := r.before j hot
    have n2 : j ≠ i + 2 := fun h => h2 (h ▸ hot)
    have n3 : j ≠ i + 3 := fun h => h3 (h ▸ hot)
    constructor
    · intro lt
      rcases (show j < i ∨ j = i ∨ j = i + 1 by omega) with a | a | a
      · omega
      · rw [a, b.1]
        omega
      · rw [a, b.2.1]
        omega
    · intro lowerBound
      by_cases a : j < i
      · omega
      have hq := s.bounds hot
      unfold Inside at hq
      have pos : g j = g i ∨ g j = g (i + 1) := by
        rw [b.1, b.2.1]
        simp only [Prod.ext_iff]
        omega
      have w := s.start.pack.walk
      rcases pos with pos | pos
      · have := w.inj (p.hotBound hot).2 (p.hotBound hi).2 pos
        omega
      · have := w.inj (p.hotBound hot).2 (p.hotBound hj).2 pos
        omega

set_option maxHeartbeats 1000000 in
lemma Strip.ready (s : Strip p g t) (j : ℕ) (hj : j ≤ p.k) :
    Ready p g (p.a + 4 * j) (p.col j) (p.level j) := by
  induction j with
  | zero => exact s.startReady
  | succ j ih =>
    have row := p.rowInfo j hj
    have r := ih (by omega)
    have x := p.colBounds j
    have y := s.middleRow row.1 row.2.2.2.2.1
    rw [r.enter] at y
    have nextHot := p.hotRow (j + 1) hj
    have shift : p.a + 4 * (j + 1) = p.a + 4 * j + 4 := by omega
    rw [shift] at nextHot
    have h1 := s.across j hj r x
    obtain ⟨b, e⟩ := moveAlong s r x y h1 row.2.1 row.2.2.1 row.2.2.2.1 nextHot
    change Ready p g (p.a + 4 * (j + 1)) (p.col (j + 1)) (p.level (j + 1))
    rw [shift, p.colNext, p.levelNext]
    exact r.advance s row.1 row.2.1 row.2.2.1 row.2.2.2.1 x b (modelBlock p j hj) e

end Rows

 -- The last turn has either two or four P sites.

set_option maxHeartbeats 1000000 in
lemma longTurn {x : ℤ} {a b c : Pt} (hx : 0 ≤ x ∧ x ≤ 1)
    (e : adj (x, t + 1) a) (u : adj a b) (v : adj b c)
    (na : a ≠ (x, t)) (nb : b ≠ (x, t + 1)) (blocked : ¬ adj (1 - x, t) a)
    (fin : c = (1 - x, t + 1) ∨ c = (2 - 3 * x, t)) :
    c = (1 - x, t + 1) ∧ a = (x, t + 2) ∧ b = (1 - x, t + 2) := by
  have hxb : x = 0 ∨ x = 1 := by omega
  simp only [unit, Ne, Prod.ext_iff] at e u v na nb blocked fin ⊢
  rcases hxb with rfl | rfl <;>
  · rcases e with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> omega

set_option maxHeartbeats 2000000 in
lemma Strip.turn (s : Strip p g t) {x : ℤ} (hx : 0 ≤ x ∧ x ≤ 1)
    (h0 : g p.d = (x, t)) (h1 : g (p.d + 1) = (x, t + 1))
    (hz : g p.z = (1 - x, t))
    (fin : g (p.z - 1) = (1 - x, t + 1) ∨ g (p.z - 1) = (2 - 3 * x, t)) :
    g (p.z - 1) = (1 - x, t + 1) ∧
      (p.z = p.d + 5 → g (p.d + 2) = (x, t + 2) ∧ g (p.d + 3) = (1 - x, t + 2)) := by
  have w := s.start.pack.walk
  have lim := p.limits
  rcases p.tail with short | long
  · have a := w.link (i := p.d + 1) (j := p.z - 1) (by omega) (by omega) (by omega)
    rw [h1] at a
    refine ⟨?_, fun he => by omega⟩
    simp only [unit, Prod.ext_iff] at fin a ⊢
    omega
  · have a : adj (g (p.d + 1)) (g (p.d + 2)) := w.step (p.d + 1) (by omega)
    have u : adj (g (p.d + 2)) (g (p.d + 3)) := w.step (p.d + 2) (by omega)
    have v := w.link (i := p.d + 3) (j := p.z - 1) (by omega) (by omega) (by omega)
    have na := w.ne (i := p.d + 2) (j := p.d) (by omega) (by omega) (by omega)
    have nb := w.ne (i := p.d + 3) (j := p.d + 1) (by omega) (by omega) (by omega)
    rw [h1] at a nb
    rw [h0] at na
    have blocked : ¬ adj (g p.z) (g (p.d + 2)) := by
      intro h
      have cold : ¬ p.hot (p.d + 2) := by unfold Design.hot; omega
      have h' := s.start.pack.touches p.hotZ (by omega) cold h
      omega
    rw [hz] at blocked
    have result := longTurn hx a u v na nb blocked fin
    exact ⟨result.1, fun _ => result.2⟩

set_option maxHeartbeats 2000000 in
lemma Strip.finalBlock (s : Strip p g t)
    (r : Ready p g p.d (p.col p.k) (p.level p.k)) :
    Last g p.d p.z (p.col p.k) (p.level p.k) := by
  have w := s.start.pack.walk
  have ht := s.ht
  have lim := p.limits
  have hx := p.colBounds p.k
  have y : p.level p.k = t := by
    have h := s.tips (i := p.d) (Or.inr (Or.inr (Or.inl rfl)))
    rw [r.enter] at h
    unfold Design.level at h ⊢
    omega
  have h0 := r.enter
  rw [y] at h0
  have hz : g p.z = (1 - p.col p.k, t) := by
    have lowerBound := r.later p.hotZ (by omega)
    have b := s.bounds p.hotZ
    have ne := w.ne (i := p.z) (j := p.d) (by omega) (by omega) (by omega)
    rw [h0] at ne
    simp only [Inside, Ne, Prod.ext_iff] at b ne ⊢
    omega
  have prev := modelClear p p.k (le_refl _)
  rw [← p.rows] at prev
  have pe := (r.agree (p.d - 1) (by omega)).trans prev.prev
  rw [y] at pe
  have h1 : g (p.d + 1) = (p.col p.k, t + 1) := by
    have u := s.port p.hotD (j := p.d + 1) (by omega)
      (by unfold Design.hot; omega) (w.step p.d (by omega))
    have ne := w.ne (i := p.d + 1) (j := p.d - 1) (by omega) (by omega) (by omega)
    rw [pe] at ne
    rw [h0] at u
    simp only [Port, Ne, Prod.ext_iff] at u ne ⊢
    omega
  have options (j : ℕ) (e : j = p.z - 1 ∨ j = p.z + 1) :
      g j = (1 - p.col p.k, t + 1) ∨ g j = (2 - 3 * p.col p.k, t) := by
    have u := s.port p.hotZ (j := j) (by omega)
      (by unfold Design.hot; omega) (w.link (i := p.z) (j := j) (by omega) (by omega) (by omega))
    rw [hz] at u
    simp only [Port, Prod.ext_iff] at u ⊢
    omega
  obtain ⟨h2, h5⟩ := s.turn hx h0 h1 hz (options (p.z - 1) (Or.inl rfl))
  have h4 : g (p.z + 1) = (2 - 3 * p.col p.k, t) := by
    apply (options (p.z + 1) (Or.inr rfl)).resolve_left
    rw [← h2]
    exact w.ne (i := p.z + 1) (j := p.z - 1) (by omega) (by omega) (by omega)
  rw [y]
  exact ⟨h0, h1, h2, hz, h4, h5⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma Strip.determined (s : Strip p g t) : ∀ j, j < p.z + 2 → g j = model p j := by
  have r := s.ready p.k (le_refl _)
  rw [← p.rows] at r
  have v := s.finalBlock r
  have u := modelLast p
  intro j hj
  by_cases lo : j < p.d
  · exact r.agree j lo
  have a := lastFill v p.tail j (by omega) hj
  have b := lastFill u p.tail j (by omega) hj
  have h := p.tail
  simp only [lastSites, Prod.ext_iff] at a b ⊢
  omega

lemma family (p : Design) : Goal (p.z + 2) := by
  apply saturatedCase p.hot (modelWalk p) (modelCovers p)
  intro g w c
  obtain ⟨u, a⟩ := Packed.align (p := p) (g := g) ⟨w, c⟩
  obtain ⟨t, s⟩ := a.strip
  exact ⟨u, s.determined⟩

lemma evenFamily (k e : ℕ) (he : e = 0 ∨ e = 2) : Goal (12 + 4 * k + e) := by
  let p : Design := ⟨7, 1, 1, 4, k, 7 + 4 * k, 7 + 4 * k + 3 + e,
    Or.inl ⟨rfl, rfl, rfl, rfl⟩, rfl, by omega⟩
  have eq : 12 + 4 * k + e = p.z + 2 := by dsimp [p]; omega
  rw [eq]
  exact family p

lemma oddFamily (k e : ℕ) (he : e = 0 ∨ e = 2) : Goal (19 + 4 * k + e) := by
  let p : Design := ⟨14, 2, 8, 5, k, 14 + 4 * k, 14 + 4 * k + 3 + e,
    Or.inr ⟨rfl, rfl, rfl, rfl⟩, rfl, by omega⟩
  have eq : 19 + 4 * k + e = p.z + 2 := by dsimp [p]; omega
  rw [eq]
  exact family p

 -- Short words. All possible contacts, with at most one exception, suffice.
 -- The finite search assigns labels in a convenient order. It branches over
 -- the four neighbors of one required predecessor and checks every earlier
 -- constraint. Only the first step is normalized, never the label order.

section Short

abbrev Candidate (s : Fin n → Monomer) (i j : Fin n) : Prop :=
  i.val + 1 < j.val ∧ i.val % 2 ≠ j.val % 2 ∧ s i = Monomer.H ∧ s j = Monomer.H

def potential (s : Fin n → Monomer) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => Candidate s e.1 e.2

lemma memPot {s : Fin n → Monomer} {i j : Fin n} :
    (i, j) ∈ potential s ↔ Candidate s i j := by simp [potential]

lemma Walk.color (w : Walk n g) (i : ℕ) (hi : i < n) :
    ∃ z : ℤ, (g i).1 + (g i).2 = (g 0).1 + (g 0).2 + i + 2 * z := by
  induction i with
  | zero => exact ⟨0, by omega⟩
  | succ i ih =>
    obtain ⟨z, hz⟩ := ih (by omega)
    have a := w.step i hi
    rw [unit] at a
    change ∃ u : ℤ, (g (i + 1)).1 + (g (i + 1)).2 =
      (g 0).1 + (g 0).2 + ((i + 1 : ℕ) : ℤ) + 2 * u
    rcases a with h | h | h | h
    · exact ⟨z - 1, by omega⟩
    · exact ⟨z, by omega⟩
    · exact ⟨z - 1, by omega⟩
    · exact ⟨z, by omega⟩

lemma hitsPot {s : Fin n → Monomer} {v : Fin n → Pt} (hv : IsFold v) :
    hits s v ⊆ potential s := by
  rintro ⟨i, j⟩ h
  obtain ⟨a, b, c, e⟩ := memHits.mp h
  apply memPot.mpr
  refine ⟨a, ?_, b, c⟩
  have w := walk_of_fold hv
  obtain ⟨u, hu⟩ := w.color i.val i.isLt
  obtain ⟨z, hz⟩ := w.color j.val j.isLt
  rw [extend_eq v i.val i.isLt] at hu
  rw [extend_eq v j.val j.isLt] at hz
  change (v i).1 + (v i).2 = _ at hu
  change (v j).1 + (v j).2 = _ at hz
  rw [unit] at e
  omega

lemma oneOmission {α : Type} [DecidableEq α] {a b c : Finset α} (x : α)
    (sub : b ⊆ c) (upperBound : a.card ≤ b.card)
    (enough : ∀ r ∈ c, r ≠ x → r ∈ a) :
    ∃ y, (y = x ∨ x ∈ c ∧ y ∈ c) ∧ ∀ r ∈ c, r ≠ y → r ∈ b := by
  by_cases missing : ∃ y, y ∈ c ∧ y ∉ b
  · obtain ⟨y, hy, ny⟩ := missing
    have xmem : x ∈ c := by
      by_contra out
      have sub' : c ⊆ a := fun r hr => enough r hr (fun e => out (e ▸ hr))
      have eq := Finset.eq_of_subset_of_card_le sub ((Finset.card_le_card sub').trans upperBound)
      exact ny (eq.symm ▸ hy)
    have up : c ⊆ insert x a := by
      intro r hr
      by_cases e : r = x
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert.mpr (Or.inr (enough r hr e))
    have eq : insert y b = c := by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hy sub)
      have h := (Finset.card_le_card up).trans (Finset.card_insert_le x a)
      rw [Finset.card_insert_of_notMem ny]
      omega
    refine ⟨y, Or.inr ⟨xmem, hy⟩, ?_⟩
    intro r hr ne
    rw [← eq] at hr
    exact (Finset.mem_insert.mp hr).resolve_left ne
  · refine ⟨x, Or.inl rfl, ?_⟩
    intro r hr _
    by_contra h
    exact missing ⟨r, hr, h⟩

lemma faceRight {a b : Pt} (h : adj a b) :
    ∃ u : Motion, u.perm a = (0, 0) ∧ u.perm b = (1, 0) := by
  let t := moveOrigin a
  have z : t.perm a = (0, 0) := by
    change (a.1 - a.1, a.2 - a.2) = ((0, 0) : Pt)
    simp
  have m := (t.unit_iff a b).mpr h
  rw [z, unit] at m
  have e : t.perm b = (1, 0) ∨ t.perm b = (-1, 0) ∨
      t.perm b = (0, 1) ∨ t.perm b = (0, -1) := by
    simp only [Prod.ext_iff]
    omega
  rcases e with e | e | e | e
  · exact ⟨t, z, e⟩
  · refine ⟨t.chain mirrorX, ?_, ?_⟩
    · change mirrorX.perm (t.perm a) = (0, 0)
      rw [z] <;> rfl
    · change mirrorX.perm (t.perm b) = (1, 0)
      rw [e] <;> rfl
  · refine ⟨t.chain exchange, ?_, ?_⟩
    · change exchange.perm (t.perm a) = (0, 0)
      rw [z] <;> rfl
    · change exchange.perm (t.perm b) = (1, 0)
      rw [e] <;> rfl
  · refine ⟨t.chain (exchange.chain mirrorX), ?_, ?_⟩
    · change mirrorX.perm (exchange.perm (t.perm a)) = (0, 0)
      rw [z] <;> rfl
    · change mirrorX.perm (exchange.perm (t.perm b)) = (1, 0)
      rw [e] <;> rfl

def optionsAt (a : Pt) : List Pt :=
  [(a.1 - 1, a.2), (a.1 + 1, a.2), (a.1, a.2 - 1), (a.1, a.2 + 1)]

lemma memOptions {a b : Pt} (h : adj a b) : b ∈ optionsAt a := by
  rw [unit] at h
  simp [optionsAt, Prod.ext_iff]
  omega

abbrev Need (s : Fin n → Monomer) (omitPair : Fin n × Fin n) (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
  (Candidate s i j ∧ (i, j) ≠ omitPair) ∨ (Candidate s j i ∧ (j, i) ≠ omitPair)

abbrev Assigned (n : ℕ) := List (Fin n × Pt)

def checkSite (s : Fin n → Monomer) (m : Fin n × Fin n)
    (used : Assigned n) (i : Fin n) (q : Pt) : Bool :=
  used.all fun b => decide ((i = b.1 ∨ q ≠ b.2) ∧ (Need s m i b.1 → adj q b.2))

def scan (s : Fin n → Monomer) (m : Fin n × Fin n) (ref : Fin n → Pt) :
    List (Fin n) → Assigned n → Bool
  | [], used => decide ((∀ i, (i, ref i) ∈ used) ∨
                       (∀ i, (i, mirrorY.perm (ref i)) ∈ used))
  | i :: todo, used =>
    match used.find? (fun b => decide (Need s m i b.1)) with
    | none => false
    | some a =>
      (optionsAt a.2).all fun q =>
        if checkSite s m used i q then scan s m ref todo ((i, q) :: used) else true

def Records (v : Fin n → Pt) (used : Assigned n) : Prop :=
  ∀ a ∈ used, v a.1 = a.2

lemma scanSound {s : Fin n → Monomer} {m : Fin n × Fin n} {ref v : Fin n → Pt}
    (inj : Function.Injective v)
    (links : ∀ i j, Need s m i j → adj (v i) (v j))
    (todo : List (Fin n)) (used : Assigned n) (recog : Records v used)
    (h : scan s m ref todo used = true) :
    (∀ i, v i = ref i) ∨ (∀ i, v i = mirrorY.perm (ref i)) := by
  induction todo generalizing used with
  | nil =>
    rw [scan] at h
    rcases of_decide_eq_true h with a | a
    · exact Or.inl (fun i => recog (i, ref i) (a i))
    · exact Or.inr (fun i => recog (i, mirrorY.perm (ref i)) (a i))
  | cons i todo ih =>
    rw [scan] at h
    cases e : used.find? (fun b => decide (Need s m i b.1)) with
    | none =>
      rw [e] at h
      change false = true at h
      cases h
    | some a =>
      have mem := List.mem_of_find?_eq_some e
      have req' := List.find?_some e
      have req : Need s m i a.1 := of_decide_eq_true req'
      have edge := adjRev (links i a.1 req)
      rw [recog a mem] at edge
      have ok : checkSite s m used i (v i) = true := by
        unfold checkSite
        apply List.all_eq_true.mpr
        intro b hb
        apply decide_eq_true
        rw [← recog b hb]
        refine ⟨?_, links i b.1⟩
        by_cases same : i = b.1
        · exact Or.inl same
        · exact Or.inr (fun eq => same (inj eq))
      rw [e] at h
      change ((optionsAt a.2).all fun q =>
        if checkSite s m used i q then scan s m ref todo ((i, q) :: used) else true) = true at h
      have pass := (List.all_eq_true.mp h) (v i) (memOptions edge)
      change (if checkSite s m used i (v i) then
        scan s m ref todo ((i, v i) :: used) else true) = true at pass
      rw [if_pos ok] at pass
      refine ih ((i, v i) :: used) ?_ pass
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact recog b hb

def trial (s : Fin n → Monomer) (m : Fin n × Fin n) (ref : Fin n → Pt)
    (order : List (Fin n)) (hn : 1 < n) : Bool :=
  scan s m ref order [(⟨1, hn⟩, (1, 0)), (⟨0, by omega⟩, (0, 0))]

set_option maxHeartbeats 1000000 in
lemma trialSound {s : Fin n → Monomer} {m : Fin n × Fin n} {v : Fin n → Pt}
    (hn : 1 < n) (hv : IsFold v)
    (allEdges : ∀ r ∈ potential s, r ≠ m → r ∈ hits s v)
    {order : List (Fin n)} (cert : trial s m (restrictTo n f) order hn = true) :
    Fits n f (extendTo v) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have firstEdge : adj (v i₀) (v i₁) := hv.2 i₀ hn
  obtain ⟨u, hu0, hu1⟩ := faceRight firstEdge
  let a : Fin n → Pt := u.perm ∘ v
  have inj : Function.Injective a := u.perm.injective.comp hv.1
  have links : ∀ i j, Need s m i j → adj (a i) (a j) := by
    intro i j h
    apply (u.unit_iff (v i) (v j)).mpr
    rcases h with h | h | ⟨h, ne⟩ | ⟨h, ne⟩
    · have e : (⟨i.val + 1, by omega⟩ : Fin n) = j := Fin.ext h
      rw [← e]
      exact hv.2 i (by omega)
    · have e : (⟨j.val + 1, by omega⟩ : Fin n) = i := Fin.ext h
      rw [← e]
      exact adjRev (hv.2 j (by omega))
    · exact (memHits.mp (allEdges (i, j) (memPot.mpr h) ne)).2.2.2
    · exact adjRev (memHits.mp (allEdges (j, i) (memPot.mpr h) ne)).2.2.2
  have initRec : Records a [(i₁, (1, 0)), (i₀, (0, 0))] := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hu1
    · exact hu0
  rcases scanSound (ref := restrictTo n f) inj links order _ initRec cert with h | h
  · refine ⟨u, ?_⟩
    intro i hi
    rw [extend_eq v i hi]
    exact h ⟨i, hi⟩
  · refine ⟨u.chain mirrorY, ?_⟩
    intro i hi
    rw [extend_eq v i hi]
    change mirrorY.perm (a ⟨i, hi⟩) = f i
    rw [h]
    change ((f i).1, - - (f i).2) = f i
    simp

lemma finiteCase (s : Fin n → Monomer) (walk : Path) (hn : 1 < n)
    (miss : Fin n × Fin n) (order : Fin n × Fin n → List (Fin n))
    (hw : TableWalk n walk)
    (full : ∀ i j, Candidate s i j → (i, j) ≠ miss → adj (walk i.val) (walk j.val))
    (mainCert : trial s miss (restrictTo n walk) (order miss) hn = true)
    (others : Candidate s miss.1 miss.2 → ∀ i j, Candidate s i j →
      trial s (i, j) (restrictTo n walk) (order (i, j)) hn = true) : Goal n := by
  apply fromThreshold s (tableWalk hw)
  intro v hv score
  have enough : ∀ r ∈ potential s, r ≠ miss → r ∈ hits s (restrictTo n walk) := by
    rintro ⟨i, j⟩ hm hne
    have c := memPot.mp hm
    exact memHits.mpr ⟨c.1, c.2.2.1, c.2.2.2, full i j c hne⟩
  have le : (hits s (restrictTo n walk)).card ≤ (hits s v).card := score
  obtain ⟨m, casesM, edges⟩ := oneOmission miss (hitsPot hv) le enough
  apply trialSound (order := order m) hn hv edges
  rcases casesM with h | ⟨hm, hp⟩
  · rw [h]
    exact mainCert
  · exact others ((memPot (s := s) (i := miss.1) (j := miss.2)).mp hm) m.1 m.2
      ((memPot (s := s) (i := m.1) (j := m.2)).mp hp)

def smallWord (n : ℕ) (hs : List ℕ) : Fin n → Monomer :=
  fun i => if i.val ∈ hs then Monomer.H else Monomer.P

end Short

def walk6 : Path
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (1, 2)
  | 4 => (0, 2)
  | _ => (0, 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma small6 : Goal 6 := by
  apply finiteCase (smallWord 6 [0, 2, 5]) walk6 (by decide)
    (0, 0) (fun _ => [2, 5, 3, 4])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def walk7 : Path
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (1, 2)
  | 4 => (0, 2)
  | 5 => (0, 1)
  | _ => (-1, 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma small7 : Goal 7 := by
  apply finiteCase (smallWord 7 [0, 2, 5]) walk7 (by decide)
    (0, 0) (fun _ => [5, 2, 3, 4, 6])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def walk8 : Path
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)
  | 4 => (-1, 1)
  | 5 => (-1, 0)
  | 6 => (-1, -1)
  | _ => (0, -1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma small8 : Goal 8 := by
  apply finiteCase (smallWord 8 [0, 1, 3, 5, 7]) walk8 (by decide)
    (0, 0) (fun _ => [3, 2, 5, 4, 7, 6])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def walk9 : Path
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)
  | 4 => (-1, 1)
  | 5 => (-2, 1)
  | 6 => (-2, 0)
  | 7 => (-1, 0)
  | _ => (-1, -1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma small9 : Goal 9 := by
  apply finiteCase (smallWord 9 [0, 3, 4, 7]) walk9 (by decide)
    (0, 0) (fun _ => [7, 3, 4, 2, 5, 6, 8])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def walk10 : Path
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (2, 1)
  | 4 => (2, 0)
  | 5 => (2, -1)
  | 6 => (2, -2)
  | 7 => (1, -2)
  | 8 => (1, -1)
  | _ => (0, -1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma small10 : Goal 10 := by
  apply finiteCase (smallWord 10 [1, 4, 5, 8]) walk10 (by decide)
    (0, 0) (fun _ => [8, 4, 5, 2, 3, 6, 7, 9])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def walk11 : Path
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)
  | 4 => (0, 2)
  | 5 => (-1, 2)
  | 6 => (-1, 1)
  | 7 => (-2, 1)
  | 8 => (-2, 0)
  | 9 => (-1, 0)
  | _ => (-1, -1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma small11 : Goal 11 := by
  apply finiteCase (smallWord 11 [0, 3, 6, 9]) walk11 (by decide)
    (0, 0) (fun _ => [3, 2, 6, 9, 4, 5, 7, 8, 10])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def walk13 : Path
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)
  | 4 => (0, 2)
  | 5 => (-1, 2)
  | 6 => (-1, 1)
  | 7 => (-2, 1)
  | 8 => (-3, 1)
  | 9 => (-3, 0)
  | 10 => (-2, 0)
  | 11 => (-1, 0)
  | _ => (-1, -1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma small13 : Goal 13 := by
  apply finiteCase (smallWord 13 [0, 3, 6, 11]) walk13 (by decide)
    (0, 0) (fun _ => [3, 2, 6, 11, 4, 5, 7, 8, 9, 10, 12])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def walk15 : Path
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)
  | 4 => (0, 2)
  | 5 => (0, 3)
  | 6 => (-1, 3)
  | 7 => (-1, 2)
  | 8 => (-1, 1)
  | 9 => (-2, 1)
  | 10 => (-3, 1)
  | 11 => (-3, 0)
  | 12 => (-2, 0)
  | 13 => (-1, 0)
  | _ => (-1, -1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma small15 : Goal 15 := by
  apply finiteCase (smallWord 15 [0, 3, 8, 13]) walk15 (by decide)
    (0, 0) (fun _ => [3, 2, 8, 13, 4, 5, 6, 7, 9, 10, 11, 12, 14])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def walk17 : Path
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (1, 2)
  | 4 => (2, 2)
  | 5 => (2, 1)
  | 6 => (2, 0)
  | 7 => (3, 0)
  | 8 => (3, -1)
  | 9 => (2, -1)
  | 10 => (1, -1)
  | 11 => (1, -2)
  | 12 => (1, -3)
  | 13 => (0, -3)
  | 14 => (0, -2)
  | 15 => (0, -1)
  | _ => (-1, -1)

def word17 : Fin 17 → Monomer := smallWord 17 [0, 1, 6, 10, 15]

def plan17 (m : Fin 17 × Fin 17) : List (Fin 17) :=
  if m.1.val = 0 then [6, 10, 15, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 16]
  else [15, 6, 10, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 16]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma test170 :
    trial word17 (0, 15) (restrictTo 17 walk17) (plan17 (0, 15)) (by decide) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma test171 :
    trial word17 (1, 6) (restrictTo 17 walk17) (plan17 (1, 6)) (by decide) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma test172 :
    trial word17 (1, 10) (restrictTo 17 walk17) (plan17 (1, 10)) (by decide) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma test173 :
    trial word17 (6, 15) (restrictTo 17 walk17) (plan17 (6, 15)) (by decide) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma test174 :
    trial word17 (10, 15) (restrictTo 17 walk17) (plan17 (10, 15)) (by decide) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma small17 : Goal 17 := by
  apply finiteCase word17 walk17 (by decide) (6, 15) plan17
  · decide +kernel
  · decide +kernel
  · exact test173
  · intro _ i j h
    have classification : ∀ u v : Fin 17, Candidate word17 u v →
        (u, v) = (0, 15) ∨ (u, v) = (1, 6) ∨ (u, v) = (1, 10) ∨
        (u, v) = (6, 15) ∨ (u, v) = (10, 15) := by decide +kernel
    rcases classification i j h with e | e | e | e | e
    · rw [e] <;> exact test170
    · rw [e] <;> exact test171
    · rw [e] <;> exact test172
    · rw [e] <;> exact test173
    · rw [e] <;> exact test174

set_option maxHeartbeats 1000000 in
lemma allLengths (n : ℕ) (hn : 6 ≤ n) : Goal n := by
  by_cases ev : n % 2 = 0
  · by_cases big : 12 ≤ n
    · have he : (n - 12) % 4 = 0 ∨ (n - 12) % 4 = 2 := by omega
      have e : n = 12 + 4 * ((n - 12) / 4) + (n - 12) % 4 := by omega
      rw [e]
      exact evenFamily _ _ he
    · rcases (show n = 6 ∨ n = 8 ∨ n = 10 by omega) with rfl | rfl | rfl
      · exact small6
      · exact small8
      · exact small10
  · by_cases big : 19 ≤ n
    · have he : (n - 19) % 4 = 0 ∨ (n - 19) % 4 = 2 := by omega
      have e : n = 19 + 4 * ((n - 19) / 4) + (n - 19) % 4 := by omega
      rw [e]
      exact oddFamily _ _ he
    · have choices : n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 := by omega
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl
      · exact small7
      · exact small9
      · exact small11
      · exact small13
      · exact small15
      · exact small17

end HpFoldProof

theorem OMA.solution : type_of% @OMA.S_hp_unique_fold_every_length.main :=
  HpFoldProof.allLengths
