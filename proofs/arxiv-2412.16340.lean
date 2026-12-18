import OMAStatements.S_arxiv_2412_16340

open OMA.S_arxiv_2412_16340

private theorem rawInject {R : Type*} [CommRing R] {A : ℕ → AddSubgroup R}
    [SetLike.GradedMul A] {k : ℕ} {x : A k} (hx : Periodic x)
    {n : ℕ} {a b : R} (ha : a ∈ A n) (hb : b ∈ A n)
    (h : (x : R) * a = (x : R) * b) : a = b := by
  have e := (hx.2 n).1 (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Subtype.ext h)
  exact congrArg Subtype.val e

private theorem rawSurj {R : Type*} [CommRing R] {A : ℕ → AddSubgroup R}
    [SetLike.GradedMul A] {k : ℕ} {x : A k} (hx : Periodic x)
    {n : ℕ} {t : R} (ht : t ∈ A (k + n)) :
    ∃ a : A n, (x : R) * (a : R) = t := by
  obtain ⟨a, ha⟩ := (hx.2 n).2 ⟨t, ht⟩
  exact ⟨a, congrArg Subtype.val ha⟩

private theorem periodicSquare {R : Type*} [CommRing R] {A : ℕ → AddSubgroup R}
    [SetLike.GradedMul A] {k : ℕ} {x : A k} (hx : Periodic x) :
    Periodic (⟨(x : R) * x, SetLike.mul_mem_graded x.property x.property⟩ : A (k+k)) := by
  constructor
  · change (x : R) * x ≠ 0
    intro h
    apply hx.1
    apply rawInject hx x.property (A k).zero_mem
    simpa using h
  · intro n
    constructor
    · intro a b h
      have e : ((x : R) * x) * a = ((x : R) * x) * b := congrArg Subtype.val h
      apply Subtype.ext
      apply rawInject hx a.property b.property
      apply rawInject hx (SetLike.mul_mem_graded x.property a.property)
        (SetLike.mul_mem_graded x.property b.property)
      simpa only [mul_assoc] using e
    · intro t
      have ht : (t : R) ∈ A (k + (k + n)) := by
        rw [← Nat.add_assoc]
        exact t.property
      obtain ⟨b, hb⟩ := rawSurj hx ht
      obtain ⟨a, ha⟩ := rawSurj hx b.property
      refine ⟨a, Subtype.ext ?_⟩
      change ((x : R) * x) * a = t
      rw [mul_assoc, ha, hb]

private theorem factorPeriodic {R : Type*} [CommRing R] {A : ℕ → AddSubgroup R}
    [SetLike.GradedMul A] {k i j : ℕ} {w : A k} (hw : Periodic w)
    (y : A i) (z : A j) (hd : i+j=k) (he : (y : R)*z=w) :
    Periodic y := by
  constructor
  · intro e
    apply hw.1
    rw [← he, e, zero_mul]
  · intro n
    constructor
    · intro a b h
      have e : (y : R)*a = (y : R)*b := congrArg Subtype.val h
      apply Subtype.ext
      apply rawInject hw a.property b.property
      rw [← he]
      calc
        (y : R) * z * a = (y * a) * z := by ring
        _ = (y * b) * z := by rw [e]
        _ = y * z * b := by ring
    · intro t
      have ht : (z : R)*t ∈ A (k+n) := by
        have h : (z : R)*t ∈ A (j+(i+n)) :=
          SetLike.mul_mem_graded z.property t.property
        have eq : j+(i+n) = k+n := by omega
        rw [eq] at h
        exact h
      obtain ⟨a, ha⟩ := rawSurj hw ht
      refine ⟨a, Subtype.ext ?_⟩
      change (y : R)*a = t
      apply rawInject hw (SetLike.mul_mem_graded y.property a.property) t.property
      calc
        (w : R) * (y * a) = y * (w * a) := by ring
        _ = y * (z * t) := by rw [ha]
        _ = w * t := by rw [← he, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16340.main := by
  intro R _ A _ k x hx hmin i j y z hi hik h
  apply hmin i hi hik y
  rcases h with ⟨hd, he⟩ | ⟨hd, he⟩
  · exact factorPeriodic hx y z hd he
  · apply factorPeriodic (periodicSquare hx) y z hd
    simpa only [pow_two] using he
