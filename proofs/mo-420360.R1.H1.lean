import OMAReductions.R_mo_420360_R1

open Set Metric Topology Filter


namespace SL

section Lists
variable {E E' R : Type*} [CommRing R]

/-- coboundary on list cochains -/
def dd : (List E → R) → List E → R
  | _, [] => 0
  | f, x :: l => f l - dd (fun m => f (x :: m)) l

@[simp] theorem dd_nil (f : List E → R) : dd f [] = 0 := rfl
theorem dd_cons (f : List E → R) (x : E) (l : List E) :
    dd f (x :: l) = f l - dd (fun m => f (x :: m)) l := rfl

theorem dd_congr {f g : List E → R} : ∀ {l : List E},
    (∀ m, m.Sublist l → m.length + 1 = l.length → f m = g m) → dd f l = dd g l := by
  intro l
  induction l generalizing f g with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    rw [dd_cons, dd_cons, h l (List.sublist_cons_self x l) (by simp)]
    congr 1
    exact ih fun m hm hl => h _ (hm.cons_cons x) (by simp [← hl])

theorem dd_zero (l : List E) : dd (fun _ => (0 : R)) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [dd_cons, ih, sub_zero]

theorem dd_eq_zero {f : List E → R} {l : List E}
    (h : ∀ m, m.Sublist l → m.length + 1 = l.length → f m = 0) : dd f l = 0 := by
  rw [dd_congr h, dd_zero]

theorem dd_add (f g : List E → R) (l : List E) : dd (f + g) l = dd f l + dd g l := by
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    have := ih (fun m => f (x :: m)) (fun m => g (x :: m))
    simp only [dd_cons, Pi.add_apply] at this ⊢
    change f l + g l - dd ((fun m => f (x :: m)) + fun m => g (x :: m)) l = _
    rw [ih]; ring

theorem dd_smul (c : R) (f : List E → R) (l : List E) : dd (c • f) l = c * dd f l := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [dd_cons]
    change c * f l - dd (c • fun m => f (x :: m)) l = _
    rw [ih, dd_cons]; ring

theorem dd_neg (f : List E → R) (l : List E) : dd (-f) l = - dd f l := by
  have := dd_smul (-1) f l
  simpa using this

theorem dd_sub (f g : List E → R) (l : List E) : dd (f - g) l = dd f l - dd g l := by
  rw [sub_eq_add_neg, dd_add, dd_neg, sub_eq_add_neg]

theorem dd_sum {ι : Type*} (s : Finset ι) (f : ι → List E → R) (l : List E) :
    dd (∑ i ∈ s, f i) l = ∑ i ∈ s, dd (f i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact dd_zero l
  | insert a s ha ih => rw [Finset.sum_insert ha, dd_add, ih, Finset.sum_insert ha]

theorem dd_dd (f : List E → R) (l : List E) : dd (dd f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [dd_cons]
    change dd f l - dd (f - dd fun m => f (x :: m)) l = 0
    rw [dd_sub, ih]; ring

/-- pullback -/
def pb (φ : E' → E) (f : List E → R) : List E' → R := fun l => f (l.map φ)

theorem pb_apply (φ : E' → E) (f : List E → R) (l : List E') : pb φ f l = f (l.map φ) := rfl

theorem dd_pb (φ : E' → E) (f : List E → R) (l : List E') : dd (pb φ f) l = dd f (l.map φ) := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [dd_cons, List.map_cons, dd_cons, ← ih]; rfl

/-- prism from the identity to a map -/
def pr (φ : E → E) : (List E → R) → List E → R
  | _, [] => 0
  | f, x :: l => f (x :: φ x :: l.map φ) - pr φ (fun m => f (x :: m)) l

theorem pr_cons (φ : E → E) (f : List E → R) (x : E) (l : List E) :
    pr φ f (x :: l) = f (x :: φ x :: l.map φ) - pr φ (fun m => f (x :: m)) l := rfl

theorem pr_sub (φ : E → E) (f g : List E → R) (l : List E) :
    pr φ (f - g) l = pr φ f l - pr φ g l := by
  induction l generalizing f g with
  | nil => simp [pr]
  | cons x l ih =>
    rw [pr_cons]
    change _ - pr φ ((fun m => f (x :: m)) - fun m => g (x :: m)) l = _
    rw [ih, pr_cons, pr_cons]; simp only [Pi.sub_apply]; ring

theorem prism (φ : E → E) (f : List E → R) (l : List E) :
    dd (pr φ f) l + pr φ (dd f) l = f (l.map φ) - f l := by
  induction l generalizing f with
  | nil => simp [pr]
  | cons x l ih =>
    have h1 : (fun m => pr φ f (x :: m)) =
        pb φ (fun m => f (x :: φ x :: m)) - pr φ (fun m => f (x :: m)) := by
      funext m; rw [pr_cons]; rfl
    have h2 : (fun m => dd f (x :: m)) = f - dd (fun m => f (x :: m)) := by
      funext m; rfl
    have h3 := ih (fun m => f (x :: m))
    rw [dd_cons, h1, dd_sub, dd_pb, pr_cons, h2, pr_sub, List.map_cons]
    simp only [dd_cons]
    linear_combination h3

/-- values of the prism depend on mixed lists -/
theorem pr_eq_zero (φ : E → E) {f : List E → R} : ∀ {l : List E},
    (∀ m, m.length = l.length + 1 → (∀ y ∈ m, ∃ x ∈ l, y = x ∨ y = φ x) →
      (∀ x ∈ l, x ∈ m ∨ φ x ∈ m) → f m = 0) → pr φ f l = 0 := by
  intro l
  induction l generalizing f with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    rw [pr_cons, h, ih, sub_zero]
    · intro m hl h1 h2
      refine h _ (by simp [hl]) ?_ ?_
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨y, by simp, Or.inl rfl⟩
        · obtain ⟨x', hx', h'⟩ := h1 y hy
          exact ⟨x', by simp [hx'], h'⟩
      · intro x' hx'
        rcases List.mem_cons.1 hx' with rfl | hx'
        · exact Or.inl (by simp)
        · exact (h2 x' hx').imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · simp
    · intro y hy
      simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | rfl | ⟨z, hz, rfl⟩
      · exact ⟨y, by simp, Or.inl rfl⟩
      · exact ⟨x, by simp, Or.inr rfl⟩
      · exact ⟨z, by simp [hz], Or.inr rfl⟩
    · intro x' hx'
      rcases List.mem_cons.1 hx' with rfl | hx'
      · exact Or.inl (by simp)
      · exact Or.inr (by simp only [List.mem_cons, List.mem_map]; exact Or.inr (Or.inr ⟨x', hx', rfl⟩))

theorem pr_pb (φ g : E → E) (h : ∀ x, φ (g x) = g (φ x)) (f : List E → R) (l : List E) :
    pr φ (pb g f) l = pr φ f (l.map g) := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, pr_cons, pr_cons, ← ih]
    have : (l.map φ).map g = (l.map g).map φ := by
      rw [List.map_map, List.map_map]; exact List.map_congr_left fun a _ => (h a).symm
    simp only [pb_apply, List.map_cons, h, this]
    rfl

end Lists
end SL

open Set Metric Topology Filter

namespace SL

section Base
variable {E R : Type*} [CommRing R] [MetricSpace E]

def Sm (A : Set E) (ε : ℝ) (l : List E) : Prop := (∀ x ∈ l, x ∈ A) ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y < ε

def Eqv (n : ℕ) (A : Set E) (f g : List E → R) : Prop :=
  ∃ ε > 0, ∀ l : List E, l.length = n → Sm A ε l → f l = g l

/-- weak compact support -/
def Cc (O : Set E) (f : List E → R) : Prop :=
  ∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ l, f l ≠ 0 → ∃ x ∈ l, x ∈ C

def Zc (k : ℕ) (A O : Set E) (z : List E → R) : Prop := Cc O z ∧ Eqv (k + 2) A (dd z) 0

def Bc (k : ℕ) (A O : Set E) (z : List E → R) : Prop :=
  ∃ u, Cc O u ∧ Eqv (k + 1) A z (dd u)

theorem Sm.mono {A B : Set E} {ε δ : ℝ} {l : List E} (h : Sm A ε l) (hAB : A ⊆ B) (hd : ε ≤ δ) :
    Sm B δ l := ⟨fun x hx => hAB (h.1 x hx), fun x hx y hy => (h.2 x hx y hy).trans_le hd⟩

theorem Sm.sub {A : Set E} {ε : ℝ} {l m : List E} (h : Sm A ε l) (hm : m ⊆ l) : Sm A ε m :=
  ⟨fun x hx => h.1 x (hm hx), fun x hx y hy => h.2 x (hm hx) y (hm hy)⟩

variable {n k : ℕ} {A B O O' : Set E} {f g h z z' u u' : List E → R}

theorem Eqv.of_eq (h : f = g) : Eqv n A f g := ⟨1, one_pos, fun l _ _ => by rw [h]⟩
theorem Eqv.rfl' : Eqv n A f f := Eqv.of_eq rfl
theorem Eqv.symm (h : Eqv n A f g) : Eqv n A g f := by
  obtain ⟨ε, he, h⟩ := h; exact ⟨ε, he, fun l hl hs => (h l hl hs).symm⟩

theorem Eqv.bin {f' g' : List E → R} (h1 : Eqv n A f f') (h2 : Eqv n A g g') (F : R → R → R) :
    Eqv n A (fun l => F (f l) (g l)) (fun l => F (f' l) (g' l)) := by
  obtain ⟨ε, he, h1⟩ := h1
  obtain ⟨δ, hd, h2⟩ := h2
  refine ⟨min ε δ, lt_min he hd, fun l hl hs => ?_⟩
  change F _ _ = F _ _
  rw [h1 l hl (hs.mono subset_rfl (min_le_left _ _)), h2 l hl (hs.mono subset_rfl (min_le_right _ _))]

theorem Eqv.trans (h1 : Eqv n A f g) (h2 : Eqv n A g h) : Eqv n A f h := by
  obtain ⟨ε, he, h1⟩ := h1
  obtain ⟨δ, hd, h2⟩ := h2
  refine ⟨min ε δ, lt_min he hd, fun l hl hs => ?_⟩
  rw [h1 l hl (hs.mono subset_rfl (min_le_left _ _)), h2 l hl (hs.mono subset_rfl (min_le_right _ _))]

theorem Eqv.add {f' g' : List E → R} (h1 : Eqv n A f f') (h2 : Eqv n A g g') :
    Eqv n A (f + g) (f' + g') := h1.bin h2 (· + ·)
theorem Eqv.sub {f' g' : List E → R} (h1 : Eqv n A f f') (h2 : Eqv n A g g') :
    Eqv n A (f - g) (f' - g') := h1.bin h2 (· - ·)
theorem Eqv.smul (c : R) (h1 : Eqv n A f g) : Eqv n A (c • f) (c • g) := h1.bin h1 (fun a _ => c * a)
theorem Eqv.mono (h : Eqv n A f g) (hBA : B ⊆ A) : Eqv n B f g := by
  obtain ⟨ε, he, h⟩ := h; exact ⟨ε, he, fun l hl hs => h l hl (hs.mono hBA le_rfl)⟩

theorem Eqv.dd (h : Eqv n A f g) : Eqv (n + 1) A (dd f) (dd g) := by
  obtain ⟨ε, he, h⟩ := h
  exact ⟨ε, he, fun l hl hs => dd_congr fun m hm hl' => h m (by omega) (hs.sub hm.subset)⟩

theorem Eqv.sum {ι : Type*} (s : Finset ι) {f g : ι → List E → R} (h : ∀ i ∈ s, Eqv n A (f i) (g i)) :
    Eqv n A (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eqv.rfl'
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem dd_add' (f g : List E → R) : dd (f + g) = dd f + dd g := funext fun l => dd_add f g l
theorem dd_sub' (f g : List E → R) : dd (f - g) = dd f - dd g := funext fun l => dd_sub f g l
theorem dd_smul' (c : R) (f : List E → R) : dd (c • f) = c • dd f := funext fun l => dd_smul c f l
theorem dd_dd' (f : List E → R) : dd (dd f) = 0 := funext fun l => dd_dd f l
theorem dd_zero' : dd (0 : List E → R) = 0 := funext fun l => dd_zero l
theorem dd_pb' {E' : Type*} (φ : E' → E) (f : List E → R) : dd (pb φ f) = pb φ (dd f) :=
  funext fun l => dd_pb φ f l

theorem Cc.zero : Cc O (0 : List E → R) := ⟨∅, isCompact_empty, empty_subset _, fun l h => absurd rfl h⟩
theorem Cc.mono (h : Cc O f) (hO : O ⊆ O') : Cc O' f := by
  obtain ⟨C, h1, h2, h3⟩ := h; exact ⟨C, h1, h2.trans hO, h3⟩
theorem Cc.bin (h1 : Cc O f) (h2 : Cc O g) (F : R → R → R) (hF : F 0 0 = 0) :
    Cc O (fun l => F (f l) (g l)) := by
  obtain ⟨C, hC, hO, h1⟩ := h1
  obtain ⟨D, hD, hO', h2⟩ := h2
  refine ⟨C ∪ D, hC.union hD, union_subset hO hO', fun l hl => ?_⟩
  by_cases hf : f l = 0
  · by_cases hg : g l = 0
    · exact absurd (by change F _ _ = 0; rw [hf, hg, hF]) hl
    · obtain ⟨x, hx, hx'⟩ := h2 l hg; exact ⟨x, hx, Or.inr hx'⟩
  · obtain ⟨x, hx, hx'⟩ := h1 l hf; exact ⟨x, hx, Or.inl hx'⟩
theorem Cc.add (h1 : Cc O f) (h2 : Cc O g) : Cc O (f + g) := h1.bin h2 (· + ·) (by simp)
theorem Cc.sub (h1 : Cc O f) (h2 : Cc O g) : Cc O (f - g) := h1.bin h2 (· - ·) (by simp)
theorem Cc.smul (c : R) (h1 : Cc O f) : Cc O (c • f) := h1.bin h1 (fun a _ => c * a) (by simp)
theorem Cc.sum {ι : Type*} (s : Finset ι) {f : ι → List E → R} (h : ∀ i ∈ s, Cc O (f i)) :
    Cc O (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Cc.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))
theorem Cc.of_le (h : Cc O f) (hg : ∀ l, g l ≠ 0 → f l ≠ 0) : Cc O g := by
  obtain ⟨C, h1, h2, h3⟩ := h; exact ⟨C, h1, h2, fun l hl => h3 l (hg l hl)⟩
theorem Cc.dd (h : Cc O f) : Cc O (dd f) := by
  obtain ⟨C, h1, h2, h3⟩ := h
  refine ⟨C, h1, h2, fun l hl => ?_⟩
  by_contra hcon
  push Not at hcon
  refine hl (dd_eq_zero fun m hm _ => ?_)
  by_contra hf
  obtain ⟨x, hx, hx'⟩ := h3 m hf
  exact hcon x (hm.subset hx) hx'
theorem Cc.nil (h : Cc O f) : f [] = 0 := by
  obtain ⟨C, h1, h2, h3⟩ := h
  by_contra hf
  obtain ⟨x, hx, -⟩ := h3 [] hf
  simp at hx

theorem Zc.add (h1 : Zc k A O z) (h2 : Zc k A O z') : Zc k A O (z + z') :=
  ⟨h1.1.add h2.1, by rw [dd_add']; simpa using h1.2.add h2.2⟩
theorem Zc.sub (h1 : Zc k A O z) (h2 : Zc k A O z') : Zc k A O (z - z') :=
  ⟨h1.1.sub h2.1, by rw [dd_sub']; simpa using h1.2.sub h2.2⟩
theorem Zc.smul (c : R) (h1 : Zc k A O z) : Zc k A O (c • z) :=
  ⟨h1.1.smul c, by rw [dd_smul']; simpa using h1.2.smul c⟩
theorem Zc.mono (h1 : Zc k A O z) (hA : B ⊆ A) (hO : O ⊆ O') : Zc k B O' z :=
  ⟨h1.1.mono hO, h1.2.mono hA⟩
theorem Bc.add (h1 : Bc k A O z) (h2 : Bc k A O z') : Bc k A O (z + z') := by
  obtain ⟨u, hu, h1⟩ := h1
  obtain ⟨v, hv, h2⟩ := h2
  exact ⟨u + v, hu.add hv, by rw [dd_add']; exact h1.add h2⟩
theorem Bc.sub (h1 : Bc k A O z) (h2 : Bc k A O z') : Bc k A O (z - z') := by
  obtain ⟨u, hu, h1⟩ := h1
  obtain ⟨v, hv, h2⟩ := h2
  exact ⟨u - v, hu.sub hv, by rw [dd_sub']; exact h1.sub h2⟩
theorem Bc.smul (c : R) (h1 : Bc k A O z) : Bc k A O (c • z) := by
  obtain ⟨u, hu, h1⟩ := h1
  exact ⟨c • u, hu.smul c, by rw [dd_smul']; exact h1.smul c⟩
theorem Bc.mono (h1 : Bc k A O z) (hA : B ⊆ A) (hO : O ⊆ O') : Bc k B O' z := by
  obtain ⟨u, hu, h1⟩ := h1
  exact ⟨u, hu.mono hO, h1.mono hA⟩
theorem Bc.congr (h1 : Bc k A O z) (h : Eqv (k + 1) A z' z) : Bc k A O z' := by
  obtain ⟨u, hu, h1⟩ := h1
  exact ⟨u, hu, h.trans h1⟩
theorem Bc.zero : Bc k A O (0 : List E → R) := ⟨0, Cc.zero, by rw [dd_zero']; exact Eqv.rfl'⟩
theorem Bc.ofdd (hu : Cc O u) : Bc k A O (dd u) := ⟨u, hu, Eqv.rfl'⟩
theorem Bc.sum {ι : Type*} (s : Finset ι) {f : ι → List E → R} (h : ∀ i ∈ s, Bc k A O (f i)) :
    Bc k A O (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Bc.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))
theorem Bc.eqv_dd (h : Bc k A O z) : Eqv (k + 2) A (dd z) 0 := by
  obtain ⟨u, hu, h1⟩ := h
  have := h1.dd
  rwa [dd_dd'] at this
theorem Zc.ofdd (hu : Cc O u) : Zc k A O (dd u) := ⟨hu.dd, by rw [dd_dd']; exact Eqv.rfl'⟩
theorem Zc.sum {ι : Type*} (s : Finset ι) {f : ι → List E → R} (h : ∀ i ∈ s, Zc k A O (f i)) :
    Zc k A O (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Cc.zero, by rw [Finset.sum_empty, dd_zero']; exact Eqv.rfl'⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- homotopy to a nearby map -/
theorem hom {φ : E → E} {ε δ η : ℝ} (hz : ∀ l : List E, l.length = k + 2 → Sm B ε l → dd z l = 0)
    (hAB : A ⊆ B) (hφ : ∀ x ∈ A, φ x ∈ B) (hd : ∀ x ∈ A, dist x (φ x) ≤ η) (h : δ + 2 * η ≤ ε) (hη : 0 ≤ η)
    {l : List E} (hl : l.length = k + 1) (hs : Sm A δ l) :
    z l = z (l.map φ) - dd (pr φ z) l := by
  have h1 := prism φ z l
  have h2 : pr φ (dd z) l = 0 := by
    refine pr_eq_zero φ fun m hm h1 h2 => hz m (by omega) ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl | rfl⟩ := h1 y hy
      · exact hAB (hs.1 _ hx)
      · exact hφ x (hs.1 _ hx)
    · intro y hy y' hy'
      have key : ∀ y ∈ m, ∃ x ∈ l, dist y x ≤ η := by
        intro y hy
        obtain ⟨x, hx, rfl | rfl⟩ := h1 y hy
        · exact ⟨y, hx, by simpa using hη⟩
        · exact ⟨x, hx, by rw [dist_comm]; exact hd x (hs.1 _ hx)⟩
      obtain ⟨x, hx, h3⟩ := key y hy
      obtain ⟨x', hx', h4⟩ := key y' hy'
      have h5 := hs.2 x hx x' hx'
      have h6 := dist_triangle4 y x x' y'
      rw [dist_comm x' y'] at h6
      linarith
  rw [h2, add_zero] at h1
  rw [h1]; ring

theorem pr_supp {φ : E → E} {C : Set E} (hC : ∀ l, z l ≠ 0 → ∃ x ∈ l, x ∈ C) {l : List E}
    (h : pr φ z l ≠ 0) : ∃ x ∈ l, x ∈ C ∨ φ x ∈ C := by
  by_contra hcon
  push Not at hcon
  refine h (pr_eq_zero φ fun m _ h1 _ => ?_)
  by_contra hm
  obtain ⟨y, hy, hyC⟩ := hC m hm
  obtain ⟨x, hx, rfl | rfl⟩ := h1 y hy
  · exact (hcon _ hx).1 hyC
  · exact (hcon _ hx).2 hyC

open Classical in
/-- move points near A0 into A0 -/
noncomputable def nr (A0 : Set E) (η : ℝ) (x : E) : E :=
  if x ∈ A0 then x else if h : ∃ y ∈ A0, dist x y < η then h.choose else x

theorem nr_id {A0 : Set E} {η : ℝ} {x : E} (h : x ∈ A0) : nr A0 η x = x := by simp [nr, h]
theorem nr_mem {A0 : Set E} {η : ℝ} {x : E} (h : x ∈ thickening η A0) : nr A0 η x ∈ A0 := by
  rw [mem_thickening_iff] at h
  unfold nr
  split_ifs with h1
  · exact h1
  · exact h.choose_spec.1
theorem nr_or {A0 : Set E} {η : ℝ} (x : E) : nr A0 η x ∈ A0 ∨ nr A0 η x = x := by
  unfold nr
  split_ifs with h1 h2
  · exact Or.inr rfl
  · exact Or.inl h2.choose_spec.1
  · exact Or.inr rfl
theorem nr_maps {A0 : Set E} {η : ℝ} {x : E} (h0 : A0 ⊆ A) (h : x ∈ A) : nr A0 η x ∈ A := by
  rcases nr_or (A0 := A0) (η := η) x with h1 | h1
  · exact h0 h1
  · rwa [h1]
theorem nr_dist {A0 : Set E} {η : ℝ} (hη : 0 < η) (x : E) : dist x (nr A0 η x) < η := by
  unfold nr
  split_ifs with h1 h2
  · simpa using hη
  · exact h2.choose_spec.2
  · simpa using hη

theorem mem_cth {C : Set E} {η : ℝ} {x y : E} (hy : y ∈ C) (h : dist x y ≤ η) : x ∈ cthickening η C :=
  mem_cthickening_of_dist_le x y η C hy h

variable [ProperSpace E]

theorem cth_small {C : Set E} (hC : IsCompact C) (hO : IsOpen O) (h : C ⊆ O) :
    ∃ η > 0, ∀ η' ≤ η, IsCompact (cthickening η' C) ∧ cthickening η' C ⊆ O := by
  obtain ⟨η, h1, h2⟩ := hC.exists_cthickening_subset_open hO h
  exact ⟨η, h1, fun η' h' => ⟨hC.cthickening, (cthickening_mono h' _).trans h2⟩⟩

theorem Cc.pb_near (hO : IsOpen O) (h : Cc O f) : ∃ η > 0, ∀ φ : E → E, (∀ x, dist x (φ x) ≤ η) →
    Cc O (pb φ f) ∧ Cc O (pr φ f) := by
  obtain ⟨C, hC, hCO, h3⟩ := h
  obtain ⟨η, h1, h2⟩ := cth_small hC hO hCO
  refine ⟨η, h1, fun φ hφ => ⟨⟨_, (h2 η le_rfl).1, (h2 η le_rfl).2, fun l hl => ?_⟩,
    ⟨_, (h2 η le_rfl).1, (h2 η le_rfl).2, fun l hl => ?_⟩⟩⟩
  · obtain ⟨x, hx, hx'⟩ := h3 _ hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, hy, mem_cth hx' (hφ y)⟩
  · obtain ⟨x, hx, hx' | hx'⟩ := pr_supp h3 hl
    · exact ⟨x, hx, mem_cth hx' (by simpa using h1.le)⟩
    · exact ⟨x, hx, mem_cth hx' (hφ x)⟩

theorem taut {A0 : Set E} (hO : IsOpen O) (hz : Zc k A O z) (h0 : A0 ⊆ A) (hB : Bc k A0 O z) :
    ∃ η > 0, Bc k (A ∩ thickening η A0) O z := by
  obtain ⟨hzc, ε, he, hz⟩ := hz
  obtain ⟨u, hu, ε1, he1, h1⟩ := hB
  obtain ⟨η1, h1', h2⟩ := hzc.pb_near hO
  obtain ⟨η2, h1'', h3⟩ := hu.pb_near hO
  obtain ⟨η, hη, hη1, hη2, hη3, hη4⟩ : ∃ η > 0, η ≤ η1 ∧ η ≤ η2 ∧ 3 * η ≤ ε ∧ 3 * η ≤ ε1 := by
    refine ⟨min (min η1 η2) (min (ε / 3) (ε1 / 3)), by positivity, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have := (min_le_right (min η1 η2) (min (ε / 3) (ε1 / 3))).trans (min_le_left _ _); linarith
    · have := (min_le_right (min η1 η2) (min (ε / 3) (ε1 / 3))).trans (min_le_right _ _); linarith
  have hd := fun x => (nr_dist (A0 := A0) hη x).le
  refine ⟨η, hη, pb (nr A0 η) u - pr (nr A0 η) z,
    ((h3 _ fun x => (hd x).trans hη2).1).sub (h2 _ fun x => (hd x).trans hη1).2, η, hη, fun l hl hs => ?_⟩
  rw [hom (B := A) (ε := ε) (δ := η) (η := η) hz inter_subset_left (fun x hx => nr_maps h0 hx.1)
    (fun x _ => hd x) (by linarith) hη.le hl hs, dd_sub, dd_pb]
  congr 1
  refine h1 _ (by simp [hl]) ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact nr_mem (hs.1 y hy).2
  · intro x hx x' hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hx'
    have h5 := hs.2 y hy y' hy'
    have h6 := dist_triangle4 (nr A0 η y) y y' (nr A0 η y')
    have h7 := nr_dist (A0 := A0) hη y
    have h8 := nr_dist (A0 := A0) hη y'
    rw [dist_comm] at h7
    linarith

theorem sm_map {φ : E → E} {δ η : ℝ} {l : List E} (hs : Sm A δ l) (h : ∀ x ∈ l, φ x ∈ B)
    (hd : ∀ x, dist x (φ x) < η) : Sm B (δ + 2 * η) (l.map φ) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h y hy
  · intro x hx x' hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hx'
    have h5 := hs.2 y hy y' hy'
    have h6 := dist_triangle4 (φ y) y y' (φ y')
    have h7 := hd y
    have h8 := hd y'
    rw [dist_comm] at h7
    linarith

theorem glue {A1 A2 : Set E} {u1 u2 v : List E → R} (hO : IsOpen O) (h1c : IsCompact A1) (h2c : IsCompact A2)
    (hz : Zc k (A1 ∪ A2) O z) (hu1 : Cc O u1) (hu2 : Cc O u2) (hv : Cc O v)
    (h1 : Eqv (k + 1) A1 z (dd u1)) (h2 : Eqv (k + 1) A2 z (dd u2))
    (h3 : Eqv k (A1 ∩ A2) (u1 - u2) (dd v)) : Bc k (A1 ∪ A2) O z := by
  classical
  obtain ⟨hzc, ε, he, hz⟩ := hz
  obtain ⟨ε1, he1, h1⟩ := h1
  obtain ⟨ε2, he2, h2⟩ := h2
  obtain ⟨ε3, he3, h3⟩ := h3
  obtain ⟨η1, b1, c1⟩ := hzc.pb_near hO
  obtain ⟨η2, b2, c2⟩ := hu1.pb_near hO
  obtain ⟨η3, b3, c3⟩ := (hu2.add hv.dd).pb_near hO
  obtain ⟨η, hη, hle⟩ : ∃ η > 0, ∀ a ∈ ({η1, η2, η3, ε / 3, ε1 / 3, ε2 / 3, ε3 / 3} : Finset ℝ), η ≤ a := by
    have hne : ({η1, η2, η3, ε / 3, ε1 / 3, ε2 / 3, ε3 / 3} : Finset ℝ).Nonempty := ⟨η1, by simp⟩
    refine ⟨Finset.min' _ hne, ?_, fun a ha => Finset.min'_le _ _ ha⟩
    have := Finset.min'_mem _ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h | h | h | h <;> rw [h] <;> positivity
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hle
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hle
  set A0 := A1 ∩ A2 with hA0
  set φ := nr A0 η with hφ
  have hd := nr_dist (A0 := A0) hη
  have hs1 : IsCompact (A1 \ thickening η A0) := h1c.diff isOpen_thickening
  have hs2 : IsCompact (A2 \ thickening η A0) := h2c.diff isOpen_thickening
  obtain ⟨δ1, hδ1, k1⟩ := hs1.exists_cthickening_subset_open h2c.isClosed.isOpen_compl
    (fun x hx hx2 => hx.2 (self_subset_thickening hη _ ⟨hx.1, hx2⟩))
  obtain ⟨δ2, hδ2, k2⟩ := hs2.exists_cthickening_subset_open h1c.isClosed.isOpen_compl
    (fun x hx hx2 => hx.2 (self_subset_thickening hη _ ⟨hx2, hx.1⟩))
  let w : List E → R := fun l => if ∀ x ∈ l, φ x ∈ A1 then pb φ u1 l else pb φ (u2 + dd v) l
  have hwc : Cc O w := by
    have a1 := (c2 φ fun x => (hd x).le.trans l2).1
    have a2 := (c3 φ fun x => (hd x).le.trans l3).1
    refine ((a1.bin a2 (fun a b => if a = 0 ∧ b = 0 then 0 else 1) (by simp))).of_le fun l hl => ?_
    by_contra hcon
    apply hl
    by_cases hh : pb φ u1 l = 0 ∧ pb φ (u2 + dd v) l = 0
    · simp only [w]; split_ifs
      · exact hh.1
      · exact hh.2
    · simp only [hh, if_false] at hcon
      have : (1 : R) = 0 := by simpa using hcon
      exact (mul_one (w l)).symm.trans (by rw [this, mul_zero])
  refine ⟨w - pr φ z, hwc.sub (c1 φ fun x => (hd x).le.trans l1).2, min η (min δ1 δ2), by positivity,
    fun l hl hs => ?_⟩
  have hs' : Sm (A1 ∪ A2) η l := hs.mono subset_rfl (min_le_left _ _)
  rw [hom (B := A1 ∪ A2) (ε := ε) (δ := η) (η := η) hz subset_rfl
    (fun x hx => nr_maps (inter_subset_left.trans subset_union_left) hx)
    (fun x _ => (hd x).le) (by linarith) hη.le hl hs', dd_sub]
  congr 1
  by_cases hc : ∀ x ∈ l, φ x ∈ A1
  · have : dd w l = dd (pb φ u1) l := dd_congr fun m hm _ => by
      simp only [w]; rw [if_pos fun x hx => hc x (hm.subset hx)]
    rw [this, dd_pb]
    exact h1 _ (by simp [hl]) ((sm_map hs' hc hd).mono subset_rfl (by linarith))
  · push Not at hc
    obtain ⟨x0, hx0, hx1⟩ := hc
    have hnA1 : x0 ∉ A1 := fun h => hx1 (nr_maps inter_subset_left h)
    have hx2 : x0 ∈ A2 := (hs.1 x0 hx0).resolve_left hnA1
    have hnt : x0 ∉ thickening η A0 := fun h => hx1 (nr_mem h).1
    have hall : ∀ y ∈ l, y ∈ A2 := by
      intro y hy
      by_contra hy2
      have hy1 : y ∈ A1 := (hs.1 y hy).resolve_right hy2
      refine k2 (mem_cth ⟨hx2, hnt⟩ (y := x0) (x := y) ?_) hy1
      exact ((hs.2 y hy x0 hx0).trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    have hall' : ∀ y ∈ l, φ y ∈ A2 := fun y hy => nr_maps inter_subset_right (hall y hy)
    have : dd w l = dd (pb φ (u2 + dd v)) l := dd_congr fun m hm hml => by
      simp only [w]
      split_ifs with hm1
      · have hsm : Sm A0 (η + 2 * η) (m.map φ) := sm_map (hs'.sub hm.subset)
          (fun x hx => ⟨hm1 x hx, hall' x (hm.subset hx)⟩) hd
        have := h3 _ (by simp; omega) (hsm.mono subset_rfl (by linarith))
        simp only [pb_apply, Pi.add_apply, Pi.sub_apply] at this ⊢
        rw [← this]; ring
      · rfl
    rw [this, dd_pb, dd_add, dd_dd, add_zero]
    exact h2 _ (by simp [hl]) ((sm_map hs' hall' hd).mono subset_rfl (by linarith))

/-- cut a cochain that vanishes near A0 -/
theorem trA {A0 : Set E} (hf : Cc O f) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (h : ∀ l : List E, l.length = n → Sm A ε l → (∃ x ∈ l, x ∈ thickening η A0) → f l = 0) :
    ∃ f', Cc (O \ A0) f' ∧ Eqv n A f' f ∧ ∀ l, f' l = 0 ∨ f' l = f l := by
  classical
  obtain ⟨C, hC, hO, hf⟩ := hf
  refine ⟨fun l => if ∃ x ∈ l, x ∈ thickening η A0 then 0 else f l,
    ⟨C \ thickening η A0, hC.diff isOpen_thickening, fun x hx => ⟨hO hx.1, fun h => hx.2
      (self_subset_thickening hη _ h)⟩, fun l hl => ?_⟩, ⟨ε, hε, fun l hn hs => ?_⟩, fun l => ?_⟩
  · dsimp only at hl
    split_ifs at hl with h1
    · exact absurd rfl hl
    · obtain ⟨x, hx, hxC⟩ := hf l hl
      exact ⟨x, hx, hxC, fun h => h1 ⟨x, hx, h⟩⟩
  · dsimp only
    split_ifs with h1
    · exact (h l hn hs h1).symm
    · rfl
  · dsimp only; split_ifs <;> simp

/-- exactness of the pair on the level of cochains -/
theorem relB {A0 : Set E} {ζ : List E → R} (hO : IsOpen O) (h0 : A0 ⊆ A) (hc : IsClosed A0)
    (hh : Cc O h) (hζ : Cc (O \ A0) ζ) (h1 : Eqv (k + 1) A ζ (dd h)) (h2 : Eqv k A0 h 0) :
    Bc k A (O \ A0) ζ := by
  have hO' : IsOpen (O \ A0) := hO.sdiff hc
  obtain ⟨η1, b1, c1⟩ := hh.pb_near hO
  obtain ⟨η2, b2, c2⟩ := hζ.pb_near hO'
  have hcl : Eqv (k + 2) A (dd ζ) 0 := by have := h1.dd; rwa [dd_dd'] at this
  obtain ⟨ε, he, hcl⟩ := hcl
  obtain ⟨ε1, he1, h1⟩ := h1
  obtain ⟨ε2, he2, h2⟩ := h2
  obtain ⟨η, hη, hle⟩ : ∃ η > 0, ∀ a ∈ ({η1, η2, ε / 4, ε1 / 4, ε2 / 4} : Finset ℝ), η ≤ a := by
    have hne : ({η1, η2, ε / 4, ε1 / 4, ε2 / 4} : Finset ℝ).Nonempty := ⟨η1, by simp⟩
    refine ⟨Finset.min' _ hne, ?_, fun a ha => Finset.min'_le _ _ ha⟩
    have := Finset.min'_mem _ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h | h <;> rw [h] <;> positivity
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hle
  obtain ⟨l1, l2, l3, l4, l5⟩ := hle
  set φ := nr A0 η with hφ
  have hd := nr_dist (A0 := A0) hη
  obtain ⟨f', hf', hf2, -⟩ := trA (n := k) (A := A) (A0 := A0) (O := O) (c1 φ fun x => (hd x).le.trans l1).1
    (half_pos hη) (half_pos hη) (by
      rintro l hl hs ⟨x, hx, hxt⟩
      have hall : ∀ y ∈ l, φ y ∈ A0 := by
        intro y hy
        apply nr_mem
        rw [mem_thickening_iff] at hxt ⊢
        obtain ⟨a, ha, hxa⟩ := hxt
        exact ⟨a, ha, by have := dist_triangle y x a; have := hs.2 y hy x hx; linarith⟩
      have := h2 (l.map φ) (by simp [hl]) ((sm_map hs hall hd).mono subset_rfl (by linarith))
      rw [pb_apply]; simpa using this)
  refine ⟨f' - pr φ ζ, hf'.sub (c2 φ fun x => (hd x).le.trans l2).2, ?_⟩
  rw [dd_sub']
  have e1 : Eqv (k + 1) A ζ (dd (pb φ h) - dd (pr φ ζ)) := by
    refine ⟨η, hη, fun l hl hs => ?_⟩
    rw [hom (B := A) (ε := ε) (δ := η) (η := η) hcl subset_rfl (fun x hx => nr_maps h0 hx)
      (fun x _ => (hd x).le) (by linarith) hη.le hl hs]
    simp only [Pi.sub_apply]
    congr 1
    rw [dd_pb]
    exact h1 _ (by simp [hl]) ((sm_map hs (fun x hx => nr_maps h0 (hs.1 x hx)) hd).mono subset_rfl (by linarith))
  exact e1.trans (hf2.symm.dd.sub Eqv.rfl')

/-- extension of a cocycle from a closed subset -/
theorem ext {A0 : Set E} (hO : IsOpen O) (h0 : A0 ⊆ A) (hf : Zc k A0 O f) :
    ∃ f', Cc O f' ∧ (∀ l : List E, (∀ x ∈ l, x ∈ A0) → f' l = f l) ∧
      ∃ ζ, Zc (k + 1) A (O \ A0) ζ ∧ Eqv (k + 2) A ζ (dd f') := by
  obtain ⟨hfc, ε, he, hf⟩ := hf
  obtain ⟨η1, b1, c1⟩ := hfc.pb_near hO
  obtain ⟨η, hη, l1, l2⟩ : ∃ η > 0, η ≤ η1 ∧ 4 * η ≤ ε :=
    ⟨min η1 (ε / 4), by positivity, min_le_left _ _, by have := min_le_right η1 (ε / 4); linarith⟩
  set φ := nr A0 η with hφ
  have hd := nr_dist (A0 := A0) hη
  have hc := (c1 φ fun x => (hd x).le.trans l1).1
  obtain ⟨ζ, z1, z2, -⟩ := trA (n := k + 2) (A := A) (A0 := A0) (O := O) hc.dd
    (half_pos hη) (half_pos hη) (by
      rintro l hl hs ⟨x, hx, hxt⟩
      have hall : ∀ y ∈ l, φ y ∈ A0 := by
        intro y hy
        apply nr_mem
        rw [mem_thickening_iff] at hxt ⊢
        obtain ⟨a, ha, hxa⟩ := hxt
        exact ⟨a, ha, by have := dist_triangle y x a; have := hs.2 y hy x hx; linarith⟩
      rw [dd_pb]
      exact hf (l.map φ) (by simp [hl]) ((sm_map hs hall hd).mono subset_rfl (by linarith)))
  refine ⟨pb φ f, hc, fun l hl => ?_, ζ, ⟨z1, ?_⟩, z2⟩
  · rw [pb_apply]
    congr 1
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun x hx => nr_id (hl x hx)
  · have := z2.dd; rwa [dd_dd'] at this

/-- a cocycle that is a coboundary on A0 can be moved off A0 -/
theorem moveoff {A0 : Set E} (hO : IsOpen O) (h0 : A0 ⊆ A) (hc : IsClosed A0) (hz : Zc k A O z)
    (hB : Bc k A0 O z) : ∃ z', Zc k A (O \ A0) z' ∧ Bc k A O (z - z') := by
  classical
  obtain ⟨η, hη, u, hu, ε, he, h1⟩ := taut hO hz h0 hB
  let u1 : List E → R := fun l => if ∀ x ∈ l, x ∈ thickening η A0 then u l else 0
  have hu1 : Cc O u1 := hu.of_le fun l hl => by
    simp only [u1] at hl; split_ifs at hl with h
    · exact hl
    · exact absurd rfl hl
  obtain ⟨z', a1, a2, -⟩ := trA (n := k + 1) (A := A) (A0 := A0) (O := O) (hz.1.sub hu1.dd)
    (half_pos hη) (lt_min (half_pos hη) he) (by
      rintro l hl hs ⟨x, hx, hxt⟩
      have hall : ∀ y ∈ l, y ∈ thickening η A0 := by
        intro y hy
        rw [mem_thickening_iff] at hxt ⊢
        obtain ⟨a, ha, hxa⟩ := hxt
        exact ⟨a, ha, by
          have := dist_triangle y x a; have := (hs.2 y hy x hx).trans_le (min_le_left _ _); linarith⟩
      have e1 : dd u1 l = dd u l := dd_congr fun m hm _ => by
        simp only [u1]; rw [if_pos fun x hx => hall x (hm.subset hx)]
      rw [Pi.sub_apply, e1, sub_eq_zero]
      exact h1 l hl ⟨fun x hx => ⟨hs.1 x hx, hall x hx⟩, (hs.mono subset_rfl (min_le_right _ _)).2⟩)
  have hz' : Eqv (k + 2) A (dd z') 0 := by
    refine a2.dd.trans ?_
    rw [dd_sub', dd_dd', sub_zero]; exact hz.2
  refine ⟨z', ⟨a1, hz'⟩, u1, hu1, ?_⟩
  refine ((Eqv.rfl' (f := z)).sub a2).trans (Eqv.of_eq ?_)
  funext l; simp

end Base
end SL

open Set Metric Topology Filter

namespace SL

theorem real_ind {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, t - δ ≤ s → s ≤ s' → s' ≤ t + δ → P s → P s')
    (ha : P a) : P b := by
  set S := {s | s ∈ Icc a b ∧ P s} with hS
  have hne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hbd : BddAbove S := ⟨b, fun s hs => hs.1.2⟩
  have h1 : sSup S ∈ Icc a b := ⟨le_csSup hbd ⟨⟨le_rfl, hab⟩, ha⟩, csSup_le hne fun s hs => hs.1.2⟩
  obtain ⟨δ, hδ, h2⟩ := h _ h1
  obtain ⟨s, hs, hs'⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hδ)
  have h3 : s ≤ sSup S := le_csSup hbd hs
  have h4 : min b (sSup S + δ) ∈ Icc a b := ⟨le_min hab (by linarith [h1.1]), min_le_left _ _⟩
  have h5 := h2 s hs.1 _ h4 hs'.le (le_min hs.1.2 (by linarith)) (min_le_right _ _) hs.2
  have h6 : min b (sSup S + δ) ≤ sSup S := le_csSup hbd ⟨h4, h5⟩
  have h7 : b ≤ sSup S + δ := by
    by_contra hc; push Not at hc
    rw [min_eq_right hc.le] at h6; linarith
  rwa [min_eq_left h7] at h5

section
variable {E R : Type*} [CommRing R] [MetricSpace E]
variable {n k : ℕ} {A B O O' : Set E} {f g h z z' u u' : List E → R}

theorem dd_rep (f : List E → R) (p : E) (m : ℕ) :
    dd f (List.replicate (m + 1) p) = if Even m then f (List.replicate m p) else 0 := by
  induction m generalizing f with
  | zero => simp [dd_cons, dd_nil]
  | succ m ih =>
    rw [List.replicate_succ, dd_cons, ih]
    by_cases hm : Even m
    · have : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, this, List.replicate_succ]
    · have : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, this]

theorem pt_van {c : E} (hA : A ⊆ {c}) (hk : 0 < k) (hz : Zc k A O z) : Bc k A O z := by
  classical
  have hl : ∀ l : List E, ∀ n, l.length = n → (∀ x ∈ l, x ∈ A) → l = List.replicate n c := fun l n hn h =>
    List.eq_replicate_iff.2 ⟨hn, fun x hx => hA (h x hx)⟩
  by_cases hcA : c ∈ A
  swap
  · refine ⟨0, Cc.zero, 1, one_pos, fun l hl' hs => ?_⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := l) (by omega)
    have := hs.1 x hx
    exact absurd (by rwa [hA this] at this) hcA
  obtain ⟨hc, ε, he, hz⟩ := hz
  have hs : ∀ n, ∀ δ > 0, Sm A δ (List.replicate n c) := fun n δ hd => ⟨fun x hx => by
    rwa [List.eq_of_mem_replicate hx], fun x hx y hy => by
      rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]; simpa using hd⟩
  have h1 := hz (List.replicate (k + 1 + 1) c) (by simp) (hs _ _ he)
  rw [dd_rep] at h1
  by_cases hE : Even k
  · refine ⟨fun l => if l = List.replicate k c then z (List.replicate (k + 1) c) else 0, ?_, 1, one_pos,
      fun l hl' hs => ?_⟩
    · obtain ⟨C, h1, h2, h3⟩ := hc
      by_cases hz0 : z (List.replicate (k + 1) c) = 0
      · simp only [hz0, ite_self]; exact Cc.zero
      · obtain ⟨x, hx, hxC⟩ := h3 _ hz0
        rw [List.eq_of_mem_replicate hx] at hxC
        refine ⟨C, h1, h2, fun l hl => ?_⟩
        dsimp only at hl
        split_ifs at hl with h
        · exact ⟨c, by rw [h]; exact List.mem_replicate.2 ⟨by omega, rfl⟩, hxC⟩
        · exact absurd rfl hl
    · rw [hl l _ hl' hs.1, dd_rep, if_pos hE, if_pos rfl]
  · have hE' : Even (k + 1) := by simpa [Nat.even_add_one] using hE
    rw [if_pos hE'] at h1
    refine ⟨0, Cc.zero, 1, one_pos, fun l hl' hs => ?_⟩
    rw [hl l _ hl' hs.1, h1, dd_zero']
    rfl

variable [ProperSpace E]

theorem glueB {j : ℕ} {A1 A2 : Set E} (hO : IsOpen O) (h1c : IsCompact A1) (h2c : IsCompact A2)
    (hz : Zc (j + 1) (A1 ∪ A2) O z) (h1 : Bc (j + 1) A1 O z) (h2 : Bc (j + 1) A2 O z)
    (h3 : ∀ w : List E → R, Zc j (A1 ∩ A2) O w → Bc j (A1 ∩ A2) O w) : Bc (j + 1) (A1 ∪ A2) O z := by
  obtain ⟨u1, hu1, h1⟩ := h1
  obtain ⟨u2, hu2, h2⟩ := h2
  obtain ⟨v, hv, h4⟩ := h3 (u1 - u2) ⟨hu1.sub hu2, by
    rw [dd_sub']
    refine ((h1.symm.mono inter_subset_left).sub (h2.symm.mono inter_subset_right)).trans (Eqv.of_eq ?_)
    simp⟩
  exact glue hO h1c h2c hz hu1 hu2 hv h1 h2 h4
end

section Dim
variable {d : ℕ} {R : Type*} [CommRing R]

/-- coordinate plane -/
def Pn (S : Finset (Fin d)) (c : Fin d → ℝ) : Set (Fin d → ℝ) := {x | ∀ i ∉ S, x i = c i}

theorem dimv (S : Finset (Fin d)) : ∀ (c : Fin d → ℝ) (A : Set (Fin d → ℝ)) (_ : IsCompact A) (_ : A ⊆ Pn S c)
    (k : ℕ) (_ : S.card < k) (O : Set (Fin d → ℝ)) (_ : IsOpen O) (z : List (Fin d → ℝ) → R),
    Zc k A O z → Bc k A O z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro c A hA hAS k hk O hO z hz
    exact pt_van (c := c) (fun x hx => funext fun i => hAS hx i (by simp)) (by simpa using hk) hz
  | insert i S hi ih =>
    intro c A hA hAS k hk O hO z hz
    rw [Finset.card_insert_of_notMem hi] at hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hsl : ∀ t, A ∩ {x | x i = t} ⊆ Pn S (Function.update c i t) := by
      rintro t x ⟨hx, ht⟩ m hm
      by_cases hmi : m = i
      · subst hmi; simpa using ht
      · rw [Function.update_of_ne hmi]; exact hAS hx m (by simp [hmi, hm])
    have hcl : ∀ s : Set ℝ, IsClosed s → IsCompact (A ∩ {x | x i ∈ s}) := fun s hs =>
      hA.inter_right (hs.preimage (continuous_apply i))
    have hslc : ∀ t, IsCompact (A ∩ {x | x i = t}) := fun t => hcl {t} isClosed_singleton
    have loc : ∀ t, ∃ δ > 0, Bc (j + 1) (A ∩ {x | x i ∈ Icc (t - δ) (t + δ)}) O z := by
      intro t
      have h1 := ih _ _ (hslc t) (hsl t) (j + 1) (by omega) O hO z (hz.mono inter_subset_left subset_rfl)
      obtain ⟨η, hη, h2⟩ := taut hO hz inter_subset_left h1
      have h3 : IsCompact ((fun x : Fin d → ℝ => x i) '' (A \ thickening η (A ∩ {x | x i = t}))) :=
        (hA.diff isOpen_thickening).image (continuous_apply i)
      have h4 : t ∈ ((fun x : Fin d → ℝ => x i) '' (A \ thickening η (A ∩ {x | x i = t})))ᶜ := by
        rintro ⟨x, ⟨hx, hx'⟩, hxt⟩
        exact hx' (self_subset_thickening hη _ ⟨hx, hxt⟩)
      obtain ⟨δ, hδ, h5⟩ := Metric.isOpen_iff.1 h3.isClosed.isOpen_compl t h4
      refine ⟨δ / 2, by positivity, h2.mono ?_ subset_rfl⟩
      rintro x ⟨hx, hx'⟩
      refine ⟨hx, by_contra fun hc => h5 (a := x i) ?_ ⟨x, ⟨hx, hc⟩, rfl⟩⟩
      rw [mem_ball, Real.dist_eq, abs_lt]; simp only [mem_setOf_eq, mem_Icc] at hx'; constructor <;> linarith
    obtain ⟨M, hM⟩ := hA.isBounded.exists_norm_le
    have hb : ∀ x ∈ A, |x i| ≤ M := fun x hx => (norm_le_pi_norm x i).trans (hM x hx)
    have key : Bc (j + 1) (A ∩ {x | x i ∈ Iic (max M 0)}) O z := by
      refine real_ind (P := fun s => Bc (j + 1) (A ∩ {x | x i ∈ Iic s}) O z) (a := - max M 0 - 1) (b := max M 0)
        (by have := le_max_right M 0; linarith) (fun t _ => ?_) ?_
      · obtain ⟨δ, hδ, h1⟩ := loc t
        refine ⟨δ, hδ, fun s _ s' _ a1 a2 a3 h2 => ?_⟩
        have e1 : A ∩ {x | x i ∈ Iic s'} = (A ∩ {x | x i ∈ Iic s}) ∪ (A ∩ {x | x i ∈ Icc s s'}) := by
          ext x; simp only [mem_inter_iff, mem_setOf_eq, mem_Iic, mem_union, mem_Icc]
          constructor
          · rintro ⟨h, h'⟩
            rcases le_total (x i) s with h3 | h3
            · exact Or.inl ⟨h, h3⟩
            · exact Or.inr ⟨h, h3, h'⟩
          · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
            · exact ⟨h, h'.trans a2⟩
            · exact ⟨h, h'.2⟩
        have e2 : (A ∩ {x | x i ∈ Iic s}) ∩ (A ∩ {x | x i ∈ Icc s s'}) ⊆ A ∩ {x | x i = s} := by
          rintro x ⟨⟨h, h'⟩, -, h''⟩
          exact ⟨h, le_antisymm h' h''.1⟩
        rw [e1]
        refine glueB hO (hcl _ isClosed_Iic) (hcl _ isClosed_Icc) (hz.mono ?_ subset_rfl) h2
          (h1.mono ?_ subset_rfl) fun w hw => ?_
        · exact union_subset inter_subset_left inter_subset_left
        · rintro x ⟨h, h'⟩
          exact ⟨h, a1.trans h'.1, h'.2.trans a3⟩
        · exact ih _ _ ((hcl _ isClosed_Iic).inter (hcl _ isClosed_Icc)) (e2.trans (hsl s)) j (by omega) O hO w hw
      · refine ⟨0, Cc.zero, 1, one_pos, fun l hl hs => ?_⟩
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := l) (by omega)
        obtain ⟨h1, h2⟩ := hs.1 x hx
        have h3 := abs_le.1 (hb x h1)
        have h4 := le_max_left M 0
        simp only [mem_setOf_eq, mem_Iic] at h2
        linarith
    refine key.mono (fun x hx => ⟨hx, ?_⟩) subset_rfl
    exact ((abs_le.1 (hb x hx)).2).trans (le_max_left _ _)

theorem T1 {A O : Set (Fin 3 → ℝ)} (hA : IsCompact A) (hO : IsOpen O) {k : ℕ} (hk : 4 ≤ k)
    {z : List (Fin 3 → ℝ) → R} (hz : Zc k A O z) : Bc k A O z :=
  dimv Finset.univ 0 A hA (fun x _ i hi => absurd (Finset.mem_univ i) hi) k (by simp; omega) O hO z hz

end Dim
end SL

open Set Metric Topology Filter

namespace SL
section Box
variable {d : ℕ} {R : Type*} [CommRing R] {k n : ℕ} {z : List (Fin d → ℝ) → R}

/-- supported on lists that touch C -/
def Tch {E R : Type*} [Zero R] (C : Set E) (f : List E → R) : Prop := ∀ l, f l ≠ 0 → ∃ x ∈ l, x ∈ C

theorem dd0 {E R : Type*} [CommRing R] (l : List E) : dd (0 : List E → R) l = 0 := dd_zero l

abbrev ud (i : Fin d) (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ := Function.update x i t

theorem ud_ud (i : Fin d) (t s : ℝ) (x : Fin d → ℝ) : ud i t (ud i s x) = ud i t x := by simp [ud]
theorem ud_self {i : Fin d} {t : ℝ} {x : Fin d → ℝ} (h : x i = t) : ud i t x = x := by subst h; simp [ud]
theorem dist_ud (i : Fin d) (t : ℝ) (x : Fin d → ℝ) : dist x (ud i t x) ≤ |x i - t| := by
  rw [dist_pi_le_iff (abs_nonneg _)]
  intro j
  by_cases h : j = i
  · subst h; simp [ud, Real.dist_eq]
  · simp [ud, h]
theorem dist_ud2 (i : Fin d) (t s : ℝ) (x y : Fin d → ℝ) (h : |t - s| ≤ dist x y) :
    dist (ud i t x) (ud i s y) ≤ dist x y := by
  rw [dist_pi_le_iff dist_nonneg]
  intro j
  by_cases hj : j = i
  · subst hj; simpa [ud, Real.dist_eq] using h
  · simpa [ud, hj] using dist_le_pi_dist x y j
theorem cont_ud (i : Fin d) : Continuous fun p : (Fin d → ℝ) × ℝ => ud i p.2 p.1 :=
  continuous_fst.update i continuous_snd

theorem push {i : Fin d} {s0 s1 : ℝ} (h01 : s0 ≤ s1) {A C : Set (Fin d → ℝ)}
    (hz : Eqv (k + 2) A (dd z) 0) (hzC : Tch C z)
    (hC : ∀ y ∈ C, ∀ r, y i ≤ r → r ≤ s1 → ud i r y ∈ C)
    (hA : ∀ x ∈ A, ∀ s ∈ Icc s0 s1, ud i (min (x i) s) x ∈ A)
    (h : ∃ u, Tch C u ∧ Eqv (k + 1) (A ∩ {x | x i ≤ s0}) z (dd u)) :
    ∃ u, Tch C u ∧ Eqv (k + 1) (A ∩ {x | x i ≤ s1}) z (dd u) := by
  classical
  obtain ⟨ε, he, hz⟩ := hz
  refine real_ind (P := fun s => ∃ u, Tch C u ∧ Eqv (k + 1) (A ∩ {x | x i ≤ s}) z (dd u)) h01
    (fun t ht => ⟨ε / 8, by positivity, ?_⟩) h
  rintro s hs s' hs' h1 h2 h3 ⟨u, hu, ε1, he1, h4⟩
  set φ : (Fin d → ℝ) → (Fin d → ℝ) := fun x => ud i (min (x i) s) x with hφ
  have hback : ∀ x, x i ≤ s1 → φ x ∈ C → x ∈ C := by
    intro x hx h
    have := hC _ h (x i) (by simp [φ, ud]) hx
    simpa [φ] using this
  have hsp : ∀ l, pb φ u l - pr φ z l ≠ 0 → (∀ x ∈ l, x i ≤ s1) → ∃ x ∈ l, x ∈ C := by
    intro l hl hl1
    by_cases h5 : pb φ u l = 0
    · have h6 : pr φ z l ≠ 0 := fun h => hl (by rw [h5, h, sub_zero])
      obtain ⟨x, hx, hx' | hx'⟩ := pr_supp hzC h6
      · exact ⟨x, hx, hx'⟩
      · exact ⟨x, hx, hback x (hl1 x hx) hx'⟩
    · obtain ⟨y, hy, hyC⟩ := hu _ h5
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨x, hx, hback x (hl1 x hx) hyC⟩
  refine ⟨fun l => if ∀ x ∈ l, x i ≤ s1 then pb φ u l - pr φ z l else 0, fun l hl => ?_,
    min (ε / 2) ε1, by positivity, fun l hl hsm => ?_⟩
  · dsimp only at hl
    split_ifs at hl with h5
    · exact hsp l hl h5
    · exact absurd rfl hl
  have e1 : dd (fun l => if ∀ x ∈ l, x i ≤ s1 then pb φ u l - pr φ z l else 0) l
      = dd (pb φ u - pr φ z) l := dd_congr fun m hm _ => by
    rw [if_pos fun x hx => (hsm.1 x (hm.subset hx)).2.trans hs'.2]; rfl
  rw [e1, hom (B := A) (ε := ε) (δ := min (ε / 2) ε1) (η := ε / 4) hz inter_subset_left
    (fun x hx => hA x hx.1 s hs) (fun x hx => ?_) (by have := min_le_left (ε / 2) ε1; linarith)
    (by positivity) hl hsm, dd_sub, dd_pb]
  · congr 1
    refine h4 _ (by simp [hl]) ⟨fun y hy => ?_, fun y hy y' hy' => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨hA x (hsm.1 x hx).1 s hs, by simp [φ, ud]⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hy'
      refine lt_of_le_of_lt (dist_ud2 i _ _ x x' ?_) ((hsm.2 x hx x' hx').trans_le (min_le_right _ _))
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      simpa [Real.dist_eq] using dist_le_pi_dist x x' i
  · refine (dist_ud i _ x).trans ?_
    have h5 : x i ≤ s' := hx.2
    rcases le_total (x i) s with h6 | h6
    · rw [min_eq_left h6]; simp; positivity
    · rw [min_eq_right h6, abs_of_nonneg (by linarith)]; linarith

theorem upC {C : Set (Fin d → ℝ)} (hC : IsCompact C) (i : Fin d) (s1 : ℝ) :
    ∃ C', IsCompact C' ∧ C ⊆ C' ∧ (∀ y ∈ C', ∀ r, y i ≤ r → r ≤ s1 → ud i r y ∈ C') ∧
      ∀ x ∈ C', ∃ y ∈ C, ∃ r, y i ≤ r ∧ (r ≤ s1 ∨ r = y i) ∧ x = ud i r y := by
  obtain ⟨M, hM⟩ := hC.isBounded.exists_norm_le
  set m := min (-M) s1 with hm
  have hm1 : ∀ y ∈ C, m ≤ y i := fun y hy =>
    (min_le_left _ _).trans (abs_le.1 ((norm_le_pi_norm y i).trans (hM y hy))).1
  refine ⟨(fun p : (Fin d → ℝ) × ℝ => ud i (max (p.1 i) p.2) p.1) '' (C ×ˢ Icc m s1),
    (hC.prod isCompact_Icc).image ?_, ?_, ?_, ?_⟩
  · exact (cont_ud i).comp (continuous_fst.prodMk (((continuous_apply i).comp continuous_fst).max continuous_snd))
  · intro y hy
    exact ⟨(y, m), ⟨hy, le_rfl, min_le_right _ _⟩, by simp only [max_eq_left (hm1 y hy)]; exact ud_self rfl⟩
  · rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ r' h1 h2
    simp only [ud, Function.update_self] at h1
    refine ⟨(y, r'), ⟨hy, hr.1.trans ((le_max_right _ _).trans h1), h2⟩, ?_⟩
    simp only [max_eq_right ((le_max_left _ _).trans h1), ud, Function.update_idem]
  · rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
    refine ⟨y, hy, _, le_max_left _ _, ?_, rfl⟩
    rcases le_total (y i) r with h | h
    · left; simpa [max_eq_right h] using hr.2
    · right; simp [max_eq_left h]

/-- open box -/
def Bx (a b : Fin d → ℝ) : Set (Fin d → ℝ) := {x | ∀ i, a i < x i ∧ x i < b i}

theorem Bx_open (a b : Fin d → ℝ) : IsOpen (Bx a b) := by
  have : Bx a b = ⋂ i, {x : Fin d → ℝ | a i < x i ∧ x i < b i} := by ext; simp [Bx]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).inter (isOpen_lt (continuous_apply i) continuous_const)

theorem Bx_mono {a b a' b' : Fin d → ℝ} (h1 : a' ≤ a) (h2 : b ≤ b') : Bx a b ⊆ Bx a' b' :=
  fun x hx i => ⟨(h1 i).trans_lt (hx i).1, (hx i).2.trans_le (h2 i)⟩

theorem Bx_ud {a b : Fin d → ℝ} {i : Fin d} {t : ℝ} {x : Fin d → ℝ} (hx : x ∈ Bx a b) (h1 : a i < t) (h2 : t < b i) :
    ud i t x ∈ Bx a b := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [ud, h1, h2]
  · simpa [ud, hj] using hx j

theorem cpt_gap {C : Set (Fin d → ℝ)} {a b : Fin d → ℝ} (hC : IsCompact C) (h : C ⊆ Bx a b) (i : Fin d) {c : ℝ}
    (h1 : a i < c) (h2 : c < b i) :
    ∃ s t, a i < s ∧ s < c ∧ c < t ∧ t < b i ∧ ∀ x ∈ C, s < x i ∧ x i < t := by
  have hc : IsCompact (insert c ((fun x : Fin d → ℝ => x i) '' C)) := (hC.image (continuous_apply i)).insert c
  obtain ⟨m, hm, hm'⟩ := hc.exists_isLeast ⟨c, mem_insert _ _⟩
  obtain ⟨M, hM, hM'⟩ := hc.exists_isGreatest ⟨c, mem_insert _ _⟩
  have e1 : ∀ y ∈ insert c ((fun x : Fin d → ℝ => x i) '' C), a i < y ∧ y < b i := by
    rintro y (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨h1, h2⟩
    · exact h hx i
  have a1 := (e1 m hm).1
  have a2 := (e1 M hM).2
  have a3 := hm' (mem_insert _ _)
  have a4 := hM' (mem_insert _ _)
  refine ⟨(a i + m) / 2, (M + b i) / 2, by linarith, by linarith, by linarith, by linarith, fun x hx => ?_⟩
  have a5 := hm' (mem_insert_of_mem c ⟨x, hx, rfl⟩)
  have a6 := hM' (mem_insert_of_mem c ⟨x, hx, rfl⟩)
  dsimp only at a5 a6
  constructor <;> linarith

/-- box in a coordinate plane -/
def PQ (q q' : Fin d → ℝ) (S : Finset (Fin d)) (c : Fin d → ℝ) : Set (Fin d → ℝ) := Icc q q' ∩ Pn S c

theorem PQ_cpt (q q' : Fin d → ℝ) (S : Finset (Fin d)) (c : Fin d → ℝ) : IsCompact (PQ q q' S c) := by
  refine isCompact_Icc.inter_right ?_
  have : Pn S c = ⋂ i, ⋂ (_ : i ∉ S), {x : Fin d → ℝ | x i = c i} := by ext; simp [Pn]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const

variable {q q' : Fin d → ℝ} {S : Finset (Fin d)} {c : Fin d → ℝ} {i : Fin d}

theorem PQ_ud {x : Fin d → ℝ} {t : ℝ} (hx : x ∈ PQ q q' (insert i S) c) (h1 : q i ≤ t) (h2 : t ≤ q' i) :
    ud i t x ∈ PQ q q' (insert i S) c := by
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, fun j hj => ?_⟩
  all_goals by_cases hj' : j = i
  · subst hj'; simpa [ud] using h1
  · simpa [ud, hj'] using hx.1.1 j
  · subst hj'; simpa [ud] using h2
  · simpa [ud, hj'] using hx.1.2 j
  · subst hj'; simp at hj
  · simpa [ud, hj'] using hx.2 j hj

theorem PQ_slice {t : ℝ} (hi : i ∉ S) : PQ q q' (insert i S) c ∩ {x | x i = t} ⊆ PQ q q' S (ud i t c) := by
  rintro x ⟨⟨hx, hx'⟩, ht⟩
  refine ⟨hx, fun j hj => ?_⟩
  by_cases hj' : j = i
  · subst hj'; simpa [ud] using ht
  · simpa [ud, hj'] using hx' j (by simp [hj', hj])

theorem PQ_to (hi : i ∉ S) {x : Fin d → ℝ} (hx : x ∈ PQ q q' (insert i S) c) (h1 : q i ≤ c i) (h2 : c i ≤ q' i) :
    ud i (c i) x ∈ PQ q q' S c := by
  have := PQ_slice (t := c i) hi ⟨PQ_ud hx h1 h2, by simp [ud]⟩
  rwa [ud_self rfl] at this

theorem PQ_le : PQ q q' S c ⊆ PQ q q' (insert i S) c := fun x hx =>
  ⟨hx.1, fun j hj => hx.2 j fun h => hj (Finset.mem_insert_of_mem h)⟩

variable {a b : Fin d → ℝ}

theorem box_fill (hq : q ≤ a) (hq' : b ≤ q') (hab : a i < b i)
    (hz : Zc k (PQ q q' (insert i S) c) (Bx a b) z) {t : ℝ} (ht : t < b i) :
    ∃ u, Cc (Bx a b) u ∧ Eqv (k + 1) (PQ q q' (insert i S) c ∩ {x | x i ≤ t}) z (dd u) := by
  obtain ⟨⟨C, hC, hCB, hCz⟩, hz⟩ := hz
  obtain ⟨C', h1, h2, h3, h4⟩ := upC hC i t
  obtain ⟨s, t', a1, a2, a3, a4, a5⟩ := cpt_gap hC hCB i (c := (a i + b i) / 2) (by linarith) (by linarith)
  have hC' : C' ⊆ Bx a b := by
    intro x hx
    obtain ⟨y, hy, r, hr, hr', rfl⟩ := h4 x hx
    have := hCB hy i
    refine Bx_ud (hCB hy) (this.1.trans_le hr) ?_
    rcases hr' with h | h
    · linarith
    · linarith
  have base : ∃ u : List (Fin d → ℝ) → R, Tch C' u ∧
      Eqv (k + 1) (PQ q q' (insert i S) c ∩ {x | x i ≤ min s t}) z (dd u) := by
    refine ⟨0, fun l hl => absurd rfl hl, 1, one_pos, fun l hl hs => ?_⟩
    rw [dd0]
    by_contra hcon
    obtain ⟨x, hx, hxC⟩ := hCz l hcon
    have h5 := (a5 x hxC).1
    have h6 : x i ≤ min s t := (hs.1 x hx).2
    linarith [min_le_left s t]
  rcases le_total s t with hst | hst
  · rw [min_eq_left hst] at base
    obtain ⟨u, hu, h5⟩ := push hst hz (fun l hl => by
      obtain ⟨x, hx, hx'⟩ := hCz l hl; exact ⟨x, hx, h2 hx'⟩) h3 (fun x hx r hr =>
        PQ_ud hx (le_min (hx.1.1 i) ((hq i).trans (a1.le.trans hr.1))) ((min_le_left _ _).trans (hx.1.2 i))) base
    exact ⟨u, ⟨C', h1, hC', hu⟩, h5⟩
  · rw [min_eq_right hst] at base
    obtain ⟨u, hu, h5⟩ := base
    exact ⟨u, ⟨C', h1, hC', hu⟩, h5⟩

theorem cyl {a b : Fin d → ℝ} {C : Set (Fin d → ℝ)} (hC : IsCompact C) (h : C ⊆ Bx a b) {l1 l2 s : ℝ}
    (h1 : a i < l1) (h2 : l2 < b i) {f : List (Fin d → ℝ) → R}
    (hf : ∀ l, f l ≠ 0 → ∃ x ∈ l, ud i s x ∈ C ∧ l1 ≤ x i ∧ x i ≤ l2) : Cc (Bx a b) f := by
  refine ⟨(fun p : (Fin d → ℝ) × ℝ => ud i p.2 p.1) '' (C ×ˢ Icc l1 l2), (hC.prod isCompact_Icc).image (cont_ud i),
    ?_, fun l hl => ?_⟩
  · rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
    exact Bx_ud (h hy) (h1.trans_le hr.1) (hr.2.trans_lt h2)
  · obtain ⟨x, hx, h3, h4, h5⟩ := hf l hl
    exact ⟨x, hx, ⟨(ud i s x, x i), ⟨h3, h4, h5⟩, by simp [ud]⟩⟩

theorem A2_zero {C A : Set (Fin d → ℝ)} {t : ℝ} (hz : Tch C z) (ht : ∀ x ∈ C, x i < t) {l : List (Fin d → ℝ)}
    (hl : ∀ x ∈ l, t ≤ x i) : z l = 0 := by
  by_contra h
  obtain ⟨x, hx, hxC⟩ := hz l h
  exact absurd (ht x hxC) (not_lt.2 (hl x hx))

theorem split_le (A : Set (Fin d → ℝ)) (t : ℝ) : A = (A ∩ {x | x i ≤ t}) ∪ (A ∩ {x | t ≤ x i}) := by
  rw [← inter_union_distrib_left]
  refine (inter_eq_left.2 fun x _ => ?_).symm
  exact le_total (x i) t

theorem clo_le (t : ℝ) : IsClosed {x : Fin d → ℝ | x i ≤ t} := isClosed_le (continuous_apply i) continuous_const
theorem clo_ge (t : ℝ) : IsClosed {x : Fin d → ℝ | t ≤ x i} := isClosed_le continuous_const (continuous_apply i)

theorem boxvan (hq : q ≤ a) (hq' : b ≤ q') (hab : ∀ i, a i < b i) (S : Finset (Fin d)) :
    ∀ (c : Fin d → ℝ) (k : ℕ) (_ : k < S.card) (z : List (Fin d → ℝ) → R),
    Zc k (PQ q q' S c) (Bx a b) z → Bc k (PQ q q' S c) (Bx a b) z := by
  classical
  induction S using Finset.induction_on with
  | empty => intro c k hk; simp at hk
  | insert i S hi ih =>
    intro c k hk z hz
    rw [Finset.card_insert_of_notMem hi] at hk
    obtain ⟨C, hC, hCB, hCz⟩ := id hz.1
    obtain ⟨s, t, a1, a2, a3, a4, a5⟩ := cpt_gap hC hCB i (c := (a i + b i) / 2) (by linarith [hab i]) (by linarith [hab i])
    obtain ⟨u, hu, h1⟩ := box_fill hq hq' (hab i) hz a4
    have h2 : Eqv (k + 1) (PQ q q' (insert i S) c ∩ {x | t ≤ x i}) z (dd (0 : List (Fin d → ℝ) → R)) :=
      ⟨1, one_pos, fun l hl hs => by
        rw [dd0]; exact A2_zero (A := univ) hCz (fun x hx => (a5 x hx).2) fun x hx => (hs.1 x hx).2⟩
    obtain _ | j := k
    · refine ⟨0, Cc.zero, ?_⟩
      obtain ⟨ε, he, h1⟩ := h1
      refine ⟨ε, he, fun l hl hs => ?_⟩
      rw [dd0]
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
      rcases le_total (x i) t with h | h
      · rw [h1 [x] rfl ⟨fun y hy => ?_, hs.2⟩]
        · simp [dd_cons, dd_nil, hu.nil]
        · rw [List.mem_singleton] at hy; subst hy; exact ⟨hs.1 _ (by simp), h⟩
      · exact A2_zero (A := univ) hCz (fun x hx => (a5 x hx).2) fun y hy => by
          rw [List.mem_singleton] at hy; subst hy; exact h
    · rw [split_le (i := i) (PQ q q' (insert i S) c) t] at hz ⊢
      refine glueB (Bx_open a b) ((PQ_cpt _ _ _ _).inter_right (clo_le t)) ((PQ_cpt _ _ _ _).inter_right (clo_ge t)) hz
        ⟨u, hu, h1⟩ ⟨0, Cc.zero, h2⟩ fun w hw => ?_
      have e : PQ q q' (insert i S) c ∩ {x | x i ≤ t} ∩ (PQ q q' (insert i S) c ∩ {x | t ≤ x i}) =
          PQ q q' S (ud i t c) := by
        ext x
        constructor
        · rintro ⟨⟨h, h'⟩, -, h''⟩
          exact PQ_slice hi ⟨h, le_antisymm h' h''⟩
        · rintro ⟨h, h'⟩
          have e1 : x i = t := by simpa [ud] using h' i hi
          have e2 : x ∈ PQ q q' (insert i S) c := ⟨h, fun j hj => by
            have := h' j fun h => hj (Finset.mem_insert_of_mem h)
            have hj' : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self _ _)
            simpa [ud, hj'] using this⟩
          exact ⟨⟨e2, e1.le⟩, e2, e1.ge⟩
      rw [e] at hw ⊢
      exact ih _ j (by omega) w hw

end Box
end SL

open Set Metric Topology Filter

namespace SL
section Gen
variable {d : ℕ} {R : Type*} [CommRing R] {k n : ℕ} {z : List (Fin d → ℝ) → R}
variable {q q' : Fin d → ℝ} {S : Finset (Fin d)} {c : Fin d → ℝ} {i : Fin d} {a b : Fin d → ℝ}

theorem Tch.dd {E R : Type*} [CommRing R] {C : Set E} {f : List E → R} (h : Tch C f) : Tch C (dd f) := by
  intro l hl
  by_contra hcon
  push Not at hcon
  refine hl (dd_eq_zero fun m hm _ => ?_)
  by_contra hf
  obtain ⟨x, hx, hx'⟩ := h m hf
  exact hcon x (hm.subset hx) hx'

theorem sm_ud {A B : Set (Fin d → ℝ)} {ε t : ℝ} {l : List (Fin d → ℝ)} (h : Sm A ε l)
    (hB : ∀ x ∈ l, ud i t x ∈ B) : Sm B ε (l.map (ud i t)) := by
  refine ⟨fun y hy => ?_, fun y hy y' hy' => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hB x hx
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hy'
    exact lt_of_le_of_lt (dist_ud2 i _ _ x x' (by simp)) (h.2 x hx x' hx')

open Classical in
/-- pull back a cochain from one slice to another -/
noncomputable def tp (i : Fin d) (t s : ℝ) (f : List (Fin d → ℝ) → R) (l : List (Fin d → ℝ)) : R :=
  if ∀ x ∈ l, x i = t then f (l.map (ud i s)) else 0

theorem tp_dd {t s : ℝ} {f : List (Fin d → ℝ) → R} {l : List (Fin d → ℝ)} (h : ∀ x ∈ l, x i = t) :
    dd (tp i t s f) l = dd f (l.map (ud i s)) := by
  rw [← dd_pb (ud i s) f l]
  exact dd_congr fun m hm _ => by rw [tp, if_pos fun x hx => h x (hm.subset hx)]; rfl

theorem tp_cc {t s : ℝ} {f : List (Fin d → ℝ) → R} (hf : Cc (Bx a b) f) (h1 : a i < t) (h2 : t < b i) :
    Cc (Bx a b) (tp i t s f) := by
  obtain ⟨C, hC, hCB, hCf⟩ := hf
  refine cyl (i := i) (s := s) hC hCB h1 h2 fun l hl => ?_
  unfold tp at hl
  split_ifs at hl with h
  · obtain ⟨y, hy, hyC⟩ := hCf _ hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x, hx, hyC, (h x hx).ge, (h x hx).le⟩
  · exact absurd rfl hl

theorem map_ud_ud {t s : ℝ} (l : List (Fin d → ℝ)) (h : ∀ x ∈ l, x i = t) :
    (l.map (ud i s)).map (ud i t) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => by simp only [Function.comp, ud_ud, id]; exact ud_self (h x hx)

theorem map_ud_ud' {t s : ℝ} (l : List (Fin d → ℝ)) :
    (l.map (ud i s)).map (ud i t) = l.map (ud i t) := by
  rw [List.map_map]
  exact List.map_congr_left fun x hx => by simp only [Function.comp, ud_ud]

open Classical in
noncomputable def Wc (i : Fin d) (t : ℝ) (f : List (Fin d → ℝ) → R) (l : List (Fin d → ℝ)) : R :=
  if ∃ x ∈ l.head?, t ≤ x i then f (l.map (ud i t)) else 0

theorem Wc_lt {t : ℝ} {f : List (Fin d → ℝ) → R} {l : List (Fin d → ℝ)} (h : ∀ x ∈ l, x i < t) :
    Wc i t f l = 0 := by
  rw [Wc, if_neg]
  rintro ⟨x, hx, hx'⟩
  exact absurd (h x (List.mem_of_mem_head? hx)) (not_lt.2 hx')

theorem Wc_ge {t : ℝ} {f : List (Fin d → ℝ) → R} {l : List (Fin d → ℝ)} (hl : 1 ≤ l.length) (h : ∀ x ∈ l, t ≤ x i) :
    Wc i t f l = f (l.map (ud i t)) := by
  obtain _ | ⟨x, l⟩ := l
  · simp at hl
  · rw [Wc, if_pos ⟨x, by simp, h x (by simp)⟩]

theorem dd_Wc_lt {t : ℝ} {f : List (Fin d → ℝ) → R} {l : List (Fin d → ℝ)} (h : ∀ x ∈ l, x i < t) :
    dd (Wc i t f) l = 0 := dd_eq_zero fun m hm _ => Wc_lt fun x hx => h x (hm.subset hx)

theorem dd_Wc_ge {t : ℝ} {f : List (Fin d → ℝ) → R} {l : List (Fin d → ℝ)} (hl : 2 ≤ l.length) (h : ∀ x ∈ l, t ≤ x i) :
    dd (Wc i t f) l = dd f (l.map (ud i t)) := by
  rw [← dd_pb]
  exact dd_congr fun m hm hm' => Wc_ge (by omega) fun x hx => h x (hm.subset hx)

theorem Wc_tch {t : ℝ} {f : List (Fin d → ℝ) → R} {C : Set (Fin d → ℝ)} (hf : Tch C f) :
    Tch {x | ud i t x ∈ C} (Wc i t f) := by
  intro l hl
  unfold Wc at hl
  split_ifs at hl with h
  · obtain ⟨y, hy, hyC⟩ := hf _ hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x, hx, hyC⟩
  · exact absurd rfl hl

theorem abs_coord {l : List (Fin d → ℝ)} {A : Set (Fin d → ℝ)} {ε : ℝ} (h : Sm A ε l) {x y : Fin d → ℝ}
    (hx : x ∈ l) (hy : y ∈ l) (i : Fin d) : |x i - y i| < ε := by
  have := dist_le_pi_dist x y i
  rw [Real.dist_eq] at this
  exact this.trans_lt (h.2 x hx y hy)

theorem boxgen (hq : q ≤ a) (hq' : b ≤ q') (S : Finset (Fin d)) :
    ∀ (c : Fin d → ℝ) (_ : c ∈ Bx a b), ∃ ω : List (Fin d → ℝ) → R, Zc S.card (PQ q q' S c) (Bx a b) ω ∧
    ∀ a' b' : Fin d → ℝ, a' ≤ a → b ≤ b' → q ≤ a' → b' ≤ q' →
      (∀ z, Zc S.card (PQ q q' S c) (Bx a' b') z → ∃ r : R, Bc S.card (PQ q q' S c) (Bx a' b') (z - r • ω)) ∧
      ∀ r : R, Bc S.card (PQ q q' S c) (Bx a' b') (r • ω) → r = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro c hc
    have hA : PQ q q' ∅ c = {c} := by
      ext x; constructor
      · rintro ⟨-, h⟩; exact funext fun i => h i (by simp)
      · rintro rfl; exact ⟨⟨fun i => (hq i).trans (hc i).1.le, fun i => (hc i).2.le.trans (hq' i)⟩, fun i _ => rfl⟩
    rw [hA]
    have h1 : ∀ l : List (Fin d → ℝ), l.length = 0 + 1 → ∀ ε, Sm {c} ε l → l = [c] := by
      intro l hl ε hs
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
      rw [hs.1 x (by simp)]
    refine ⟨fun l => if l = [c] then 1 else 0, ⟨⟨{c}, isCompact_singleton, by simpa using hc, fun l hl => ?_⟩,
      1, one_pos, fun l hl hs => ?_⟩, fun a' b' h1' h2' h3' h4' => ⟨fun z hz => ⟨z [c], 0, Cc.zero, 1, one_pos,
      fun l hl hs => ?_⟩, fun r hr => ?_⟩⟩
    · dsimp only at hl
      split_ifs at hl with h
      · exact ⟨c, by simp [h], rfl⟩
      · exact absurd rfl hl
    · have : l = List.replicate (1 + 1) c := List.eq_replicate_iff.2 ⟨hl, hs.1⟩
      rw [this, dd_rep]; simp
    · rw [h1 l hl _ hs, dd0]; simp
    · obtain ⟨u, hu, ε, he, h⟩ := hr
      have := h [c] rfl ⟨by simp, by simpa using he⟩
      simpa [dd_cons, dd_nil, hu.nil] using this
  | insert i S hi ih =>
    intro c hc
    obtain ⟨ω', ⟨⟨C', hC', hC'B, hω'⟩, ε', he', hcl⟩, hgen⟩ := ih c hc
    rw [Finset.card_insert_of_notMem hi]
    set n := S.card with hn
    have hab : a i < b i := (hc i).1.trans (hc i).2
    have hqc : q i ≤ c i := (hq i).trans (hc i).1.le
    have hcq : c i ≤ q' i := (hc i).2.le.trans (hq' i)
    set A := PQ q q' (insert i S) c with hA
    set W := Wc i (c i) ω' with hW
    obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ > 0, a i < c i - ρ ∧ c i + ρ < b i :=
      ⟨min (c i - a i) (b i - c i) / 2, by have := hc i; have := lt_min (sub_pos.2 this.1) (sub_pos.2 this.2); linarith,
        by have := min_le_left (c i - a i) (b i - c i); linarith [(hc i).1],
        by have := min_le_right (c i - a i) (b i - c i); linarith [(hc i).2]⟩
    have hclP : ∀ l : List (Fin d → ℝ), l.length = n + 2 → Sm A ε' l → dd ω' (l.map (ud i (c i))) = 0 :=
      fun l hl hs => hcl _ (by simp [hl]) (sm_ud hs fun x hx => PQ_to hi (hs.1 x hx) hqc hcq)
    set ω : List (Fin d → ℝ) → R := fun l => if ∀ x ∈ l, |x i - c i| ≤ ρ then dd W l else 0 with hω
    have hTW : Tch {x | ud i (c i) x ∈ C'} W := Wc_tch hω'
    have e1 : Eqv (n + 2) A ω (dd W) := by
      refine ⟨min ε' ρ, lt_min he' hρ, fun l hl hs => ?_⟩
      simp only [ω]
      split_ifs with h
      · rfl
      push Not at h
      obtain ⟨x0, hx0, hx1⟩ := h
      have key := fun y (hy : y ∈ l) => abs_lt.1 ((abs_coord hs hx0 hy i).trans_le (min_le_right _ _))
      rcases lt_abs.1 hx1 with h2 | h2
      · rw [dd_Wc_ge (by omega) fun y hy => by linarith [(key y hy).2]]
        exact (hclP l hl (hs.mono subset_rfl (min_le_left _ _))).symm
      · rw [dd_Wc_lt fun y hy => by linarith [(key y hy).1]]
    have hωc : Cc (Bx a b) ω := by
      refine cyl (i := i) (s := c i) hC' hC'B hρ1 hρ2 fun l hl => ?_
      simp only [ω] at hl
      split_ifs at hl with h
      · obtain ⟨x, hx, hx'⟩ := hTW.dd l hl
        have := abs_le.1 (h x hx)
        exact ⟨x, hx, hx', by linarith, by linarith⟩
      · exact absurd rfl hl
    refine ⟨ω, ⟨hωc, ?_⟩, fun a' b' ha hb hqa hqb => ?_⟩
    · have := e1.dd; rwa [dd_dd'] at this
    obtain ⟨g1, g2⟩ := hgen a' b' ha hb hqa hqb
    have hc' : c ∈ Bx a' b' := Bx_mono ha hb hc
    have hC'B' := hC'B.trans (Bx_mono ha hb)
    refine ⟨fun z hz => ?_, fun r hr => ?_⟩
    · obtain ⟨C, hC, hCB, hCz⟩ := id hz.1
      obtain ⟨s, t, a1, a2, a3, a4, a5⟩ := cpt_gap hC hCB i (hc' i).1 (hc' i).2
      obtain ⟨u, hu, h1⟩ := box_fill hqa hqb ((hc' i).1.trans (hc' i).2) hz a4
      have hqt : q i ≤ t := hqc.trans a3.le
      have htq : t ≤ q' i := a4.le.trans (hqb i)
      have hsl : ∀ x ∈ PQ q q' S c, ud i t x ∈ A ∩ {x | x i ≤ t} := fun x hx =>
        ⟨PQ_ud (PQ_le hx) hqt htq, by simp [ud]⟩
      obtain ⟨r, v, hv, h2⟩ := g1 (tp i (c i) t u) ⟨tp_cc hu (hc' i).1 (hc' i).2, by
        obtain ⟨ε1, he1, h3⟩ := h1
        refine ⟨ε1, he1, fun l hl hs => ?_⟩
        rw [tp_dd fun x hx => (hs.1 x hx).2 i hi, ← h3 _ (by simp [hl]) (sm_ud hs fun x hx => hsl x (hs.1 x hx))]
        exact A2_zero (A := univ) hCz (fun x hx => (a5 x hx).2) (t := t) (i := i) fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; simp [ud]⟩
      set W2 : List (Fin d → ℝ) → R := fun l => if ∀ x ∈ l, c i - ρ ≤ x i ∧ x i ≤ t then W l else 0 with hW2
      have hW2c : Cc (Bx a' b') W2 := by
        refine cyl (i := i) (s := c i) hC' hC'B' (l1 := c i - ρ) (l2 := t) (by linarith [ha i]) a4 fun l hl => ?_
        simp only [W2] at hl
        split_ifs at hl with h
        · obtain ⟨x, hx, hx'⟩ := hTW l hl
          exact ⟨x, hx, hx', h x hx⟩
        · exact absurd rfl hl
      have e2 : Eqv (n + 2) (A ∩ {x | x i ≤ t}) (dd W) (dd W2) := by
        refine ⟨ρ, hρ, fun l hl hs => ?_⟩
        by_cases h : ∀ x ∈ l, c i - ρ ≤ x i
        · exact dd_congr fun m hm _ => by
            simp only [W2]; rw [if_pos fun x hx => ⟨h x (hm.subset hx), (hs.1 x (hm.subset hx)).2⟩]
        · push Not at h
          obtain ⟨x0, hx0, hx1⟩ := h
          have h3 : ∀ y ∈ l, y i < c i := fun y hy => by
            have := abs_lt.1 (abs_coord hs hx0 hy i); linarith
          rw [dd_Wc_lt h3, dd_eq_zero]
          intro m hm _
          simp only [W2, W]
          rw [Wc_lt fun x hx => h3 x (hm.subset hx), ite_self]
      refine ⟨r, ?_⟩
      have hz' : Zc (n + 1) A (Bx a' b') (z - r • ω) := by
        refine hz.sub (Zc.smul r ⟨hωc.mono (Bx_mono ha hb), ?_⟩)
        have := e1.dd; rwa [dd_dd'] at this
      rw [split_le (i := i) A t] at hz' ⊢
      refine glue (u1 := u - r • W2) (u2 := 0) (v := tp i t (c i) v) (Bx_open _ _) ((PQ_cpt _ _ _ _).inter_right (clo_le t))
        ((PQ_cpt _ _ _ _).inter_right (clo_ge t)) hz' (hu.sub (hW2c.smul r)) Cc.zero
        (tp_cc hv ((hc' i).1.trans a3) a4) ?_ ?_ ?_
      · rw [dd_sub', dd_smul']
        exact h1.sub (((e1.mono inter_subset_left).trans e2).smul r)
      · rw [dd_zero']
        have : Eqv (n + 1 + 1) (A ∩ {x | t ≤ x i}) (z - r • ω) (0 - r • (0 : List (Fin d → ℝ) → R)) := by
          refine Eqv.sub ⟨1, one_pos, fun l hl hs => A2_zero (A := univ) hCz (fun x hx => (a5 x hx).2) (t := t) (i := i)
            fun x hx => (hs.1 x hx).2⟩ (Eqv.smul r ((e1.mono inter_subset_left).trans ⟨ε', he', fun l hl hs => ?_⟩))
          rw [dd_Wc_ge (by omega) fun x hx => a3.le.trans (hs.1 x hx).2]
          exact hclP l hl (hs.mono inter_subset_left le_rfl)
        simpa using this
      · obtain ⟨ε, he, h2⟩ := h2
        refine ⟨min ε ρ, lt_min he hρ, fun l hl hs => ?_⟩
        have hlt : ∀ x ∈ l, x i = t := fun x hx => le_antisymm (hs.1 x hx).1.2 (hs.1 x hx).2.2
        have h3 := h2 (l.map (ud i (c i))) (by simp [hl]) (sm_ud (hs.mono subset_rfl (min_le_left _ _)) fun x hx =>
          PQ_to hi (hs.1 x hx).1.1 hqc hcq)
        rw [tp_dd hlt, ← h3]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero]
        rw [tp, if_pos fun x hx => ?_, map_ud_ud l hlt]
        · congr 2
          simp only [W2, W]
          rw [if_pos fun x hx => ⟨by rw [hlt x hx]; linarith, (hlt x hx).le⟩, Wc_ge (by omega) fun x hx => by
            rw [hlt x hx]; exact a3.le]
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; simp [ud]
    · obtain ⟨y, ⟨D, hD, hDB, hDy⟩, h1⟩ := hr
      obtain ⟨t1, t2, a1, a2, a3, a4, a5⟩ := cpt_gap hD hDB i (hc' i).1 (hc' i).2
      set p : List (Fin d → ℝ) → R := y - r • W with hp
      have hp0 : Eqv (n + 2) A (dd p) 0 := by
        rw [dd_sub', dd_smul']
        have h2 : Eqv (n + 2) A (dd y - r • dd W) (r • dd W - r • dd W) := (h1.symm.trans (e1.smul r)).sub Eqv.rfl'
        rwa [sub_self] at h2
      obtain ⟨ε, he, hp0⟩ := hp0
      set K := ud i (c i) '' D ∪ C' with hK
      have hKc : IsCompact K := (hD.image ((cont_ud i).comp (continuous_id.prodMk continuous_const))).union hC'
      have hKB : K ⊆ Bx a' b' := union_subset (by
        rintro _ ⟨x, hx, rfl⟩; exact Bx_ud (hDB hx) (hc' i).1 (hc' i).2) hC'B'
      have hTp : Tch {x | ud i (c i) x ∈ K} p := by
        intro l hl
        by_cases h2 : y l = 0
        · have : W l ≠ 0 := fun h => hl (by simp [p, h2, h])
          obtain ⟨x, hx, hx'⟩ := hTW l this
          exact ⟨x, hx, Or.inr hx'⟩
        · obtain ⟨x, hx, hx'⟩ := hDy l h2
          exact ⟨x, hx, Or.inl ⟨x, hx', rfl⟩⟩
      have hKcc : ∀ f : List (Fin d → ℝ) → R, Tch {x | ud i (c i) x ∈ K} f → ∀ t, Cc (Bx a' b') (tp i (c i) t f) := by
        intro f hf t
        refine ⟨K, hKc, hKB, fun l hl => ?_⟩
        unfold tp at hl
        split_ifs at hl with h
        · obtain ⟨y, hy, hy'⟩ := hf _ hl
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          refine ⟨x, hx, ?_⟩
          simp only [mem_setOf_eq, ud_ud] at hy'
          rwa [ud_self (h x hx)] at hy'
        · exact absurd rfl hl
      have base : ∃ v, Cc (Bx a' b') v ∧ Eqv (n + 1) (PQ q q' S c) (tp i (c i) t1 p) (dd v) := by
        refine ⟨0, Cc.zero, 1, one_pos, fun l hl hs => ?_⟩
        rw [dd0, tp, if_pos fun x hx => (hs.1 x hx).2 i hi]
        have h2 : W (l.map (ud i t1)) = 0 := Wc_lt fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; simpa [ud] using a2
        have h3 : y (l.map (ud i t1)) = 0 := by
          by_contra h
          obtain ⟨x, hx, hx'⟩ := hDy _ h
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          have := (a5 _ hx').1
          simp [ud] at this
        simp [p, h2, h3]
      have key : ∃ v, Cc (Bx a' b') v ∧ Eqv (n + 1) (PQ q q' S c) (tp i (c i) t2 p) (dd v) := by
        refine real_ind (P := fun t => ∃ v, Cc (Bx a' b') v ∧ Eqv (n + 1) (PQ q q' S c) (tp i (c i) t p) (dd v))
          (a := t1) (b := t2) (by linarith) (fun t ht => ⟨ε / 8, by positivity, ?_⟩) base
        rintro s hs s' hs' h1 h2 h3 ⟨v, hv, ε1, he1, h4⟩
        refine ⟨v + tp i (c i) s (pr (ud i s') p), hv.add (hKcc _ ?_ _), min (ε / 2) ε1, by positivity, fun l hl hsm => ?_⟩
        · intro l hl
          obtain ⟨x, hx, hx' | hx'⟩ := pr_supp hTp hl
          · exact ⟨x, hx, hx'⟩
          · refine ⟨x, hx, ?_⟩
            simpa only [mem_setOf_eq, ud_ud] using hx'
        have hlc : ∀ x ∈ l, x i = c i := fun x hx => (hsm.1 x hx).2 i hi
        have hqs : ∀ s ∈ Icc t1 t2, ∀ x ∈ A, ud i s x ∈ A := fun s hs x hx =>
          PQ_ud hx ((hqa i).trans (a1.le.trans hs.1)) (hs.2.trans (a4.le.trans (hqb i)))
        rw [dd_add, ← h4 l hl (hsm.mono subset_rfl (min_le_right _ _)), tp_dd hlc, tp, if_pos hlc, tp, if_pos hlc]
        have h5 := hom (B := A) (A := A ∩ {x | x i = s}) (z := p) (φ := ud i s') (ε := ε) (δ := min (ε / 2) ε1) (η := ε / 4) (k := n)
          (l := l.map (ud i s)) hp0 inter_subset_left (fun x hx => hqs s' hs' x hx.1) (fun x hx => (dist_ud i s' x).trans (by
            have : x i = s := hx.2
            rw [this, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith))
          (by have := min_le_left (ε / 2) ε1; linarith) (by positivity) (by simp [hl])
          (sm_ud hsm fun x hx => ⟨hqs s hs x (PQ_le (hsm.1 x hx)), by simp [ud]⟩)
        rw [map_ud_ud'] at h5
        rw [h5]; ring
      have h6 : Bc n (PQ q q' S c) (Bx a' b') ((-r) • ω') := by
        obtain ⟨v, hv, ε1, he1, h2⟩ := key
        refine ⟨v, hv, ε1, he1, fun l hl hs => ?_⟩
        have hlc : ∀ x ∈ l, x i = c i := fun x hx => (hs.1 x hx).2 i hi
        rw [← h2 l hl hs, tp, if_pos hlc]
        have h3 : y (l.map (ud i t2)) = 0 := by
          by_contra h
          obtain ⟨x, hx, hx'⟩ := hDy _ h
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          have := (a5 _ hx').2
          simp [ud] at this
        have h4 : W (l.map (ud i t2)) = ω' l := by
          rw [hW, Wc_ge (by simp; omega) fun x hx => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; simpa [ud] using a3.le, map_ud_ud l hlc]
        simp [p, h3, h4]
      simpa using g2 _ h6

end Gen
end SL

open Set Metric Topology Filter

namespace SL
section Quot
variable {E R : Type*} [CommRing R] [MetricSpace E]
variable {n k : ℕ} {A B O O' : Set E} {f f' : List E → R} {g : E → E}

variable (R) in
def nul (A : Set E) (n : ℕ) : Submodule R (List E → R) where
  carrier := {f | Eqv n A f 0}
  add_mem' h1 h2 := by simpa using Eqv.add h1 h2
  zero_mem' := Eqv.rfl'
  smul_mem' c f h := by simpa using Eqv.smul c h

variable (R) in
/-- germs of cochains -/
abbrev Mo (A : Set E) (n : ℕ) := (List E → R) ⧸ nul R A n

def cl (A : Set E) (n : ℕ) (f : List E → R) : Mo R A n := (nul R A n).mkQ f

theorem cl_add (f f' : List E → R) : cl A n (f + f') = cl A n f + cl A n f' := map_add (nul R A n).mkQ _ _
theorem cl_sub (f f' : List E → R) : cl A n (f - f') = cl A n f - cl A n f' := map_sub (nul R A n).mkQ _ _
theorem cl_smul (c : R) (f : List E → R) : cl A n (c • f) = c • cl A n f := map_smul (nul R A n).mkQ _ _
theorem cl_0 : cl A n (0 : List E → R) = 0 := map_zero (nul R A n).mkQ

theorem cl_eq : cl A n f = cl A n f' ↔ Eqv n A f f' := by
  rw [cl, cl, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  constructor
  · intro h
    have h : Eqv n A (f - f') 0 := h
    simpa using h.add (Eqv.rfl' (f := f'))
  · intro h
    have := h.sub (Eqv.rfl' (f := f'))
    rw [sub_self] at this; exact this

theorem cl_zero : cl A n f = 0 ↔ Eqv n A f 0 := by rw [← cl_eq, cl_0]

theorem cl_surj (x : Mo R A n) : ∃ f, cl A n f = x := Submodule.mkQ_surjective _ x

def ddL : (List E → R) →ₗ[R] (List E → R) := ⟨⟨dd, dd_add'⟩, dd_smul'⟩

variable (R n A) in
def dL : Mo R A n →ₗ[R] Mo R A (n + 1) := Submodule.mapQ _ _ ddL fun f h => by
  have := Eqv.dd (show Eqv n A f 0 from h)
  rw [dd_zero'] at this; exact this

def dM (x : Mo R A n) : Mo R A (n + 1) := dL R n A x

theorem d_add  (x y : Mo R A n) : dM (x + y) = dM x + dM y := map_add (dL R n A) x y
theorem d_sub  (x y : Mo R A n) : dM (x - y) = dM x - dM y := map_sub (dL R n A) x y
theorem d_neg  (x : Mo R A n) : dM (-x) = -dM x := map_neg (dL R n A) x
theorem d_smul  (c : R) (x : Mo R A n) : dM (c • x) = c • dM x := map_smul (dL R n A) c x
theorem d_0  : dM (0 : Mo R A n) = 0 := map_zero (dL R n A)
theorem d_sum  {ι : Type*} (s : Finset ι) (x : ι → Mo R A n) : dM (∑ i ∈ s, x i) = ∑ i ∈ s, dM (x i) :=
  map_sum (dL R n A) x s

theorem dM_cl : dM (cl A n f) = cl A (n + 1) (dd f) := rfl

theorem d_d (x : Mo R A n) : dM (dM x) = 0 := by
  obtain ⟨f, rfl⟩ := cl_surj x
  rw [dM_cl, dM_cl, dd_dd', cl_0]

variable (R n) in
def rsL (h : B ⊆ A) : Mo R A n →ₗ[R] Mo R B n := Submodule.mapQ _ _ LinearMap.id fun f hf =>
  Eqv.mono (show Eqv n A f 0 from hf) h

def rsM (h : B ⊆ A) (x : Mo R A n) : Mo R B n := rsL R n h x

theorem rs_add (h : B ⊆ A) (x y : Mo R A n) : rsM h (x + y) = rsM h x + rsM h y := map_add (rsL R n h) x y
theorem rs_sub (h : B ⊆ A) (x y : Mo R A n) : rsM h (x - y) = rsM h x - rsM h y := map_sub (rsL R n h) x y
theorem rs_neg (h : B ⊆ A) (x : Mo R A n) : rsM h (-x) = -rsM h x := map_neg (rsL R n h) x
theorem rs_smul (h : B ⊆ A) (c : R) (x : Mo R A n) : rsM h (c • x) = c • rsM h x := map_smul (rsL R n h) c x
theorem rs_0 (h : B ⊆ A) : rsM h (0 : Mo R A n) = 0 := map_zero (rsL R n h)
theorem rs_sum (h : B ⊆ A) {ι : Type*} (s : Finset ι) (x : ι → Mo R A n) : rsM h (∑ i ∈ s, x i) = ∑ i ∈ s, rsM h (x i) :=
  map_sum (rsL R n h) x s

theorem rs_cl (h : B ⊆ A) : rsM h (cl A n f) = cl B n f := rfl
theorem rs_d (h : B ⊆ A) (x : Mo R A n) : rsM h (dM x) = dM (rsM h x) := by
  obtain ⟨f, rfl⟩ := cl_surj x; rfl
theorem rs_rs {B' : Set E} (h : B ⊆ A) (h' : B' ⊆ B) (x : Mo R A n) : rsM h' (rsM h x) = rsM (h'.trans h) x := by
  obtain ⟨f, rfl⟩ := cl_surj x; rfl

def pbL (g : E → E) : (List E → R) →ₗ[R] (List E → R) := ⟨⟨pb g, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- a continuous self map of a compact set -/
structure Ac (A : Set E) (g : E → E) : Prop where
  cpt : IsCompact A
  maps : MapsTo g A A
  cont : ContinuousOn g A

theorem Ac.unif (h : Ac A g) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ A, dist x y < δ → dist (g x) (g y) < ε :=
  Metric.uniformContinuousOn_iff.1 (h.cpt.uniformContinuousOn_of_continuous h.cont) ε he

theorem Ac.sm (h : Ac A g) {ε : ℝ} (he : 0 < ε) : ∃ δ > 0, ∀ l, Sm A δ l → Sm A ε (l.map g) := by
  obtain ⟨δ, hd, h1⟩ := h.unif he
  refine ⟨δ, hd, fun l hl => ⟨fun y hy => ?_, fun y hy y' hy' => ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h.maps (hl.1 x hx)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hy'
    exact h1 _ (hl.1 x hx) _ (hl.1 x' hx') (hl.2 x hx x' hx')

theorem Ac.iter (h : Ac A g) (i : ℕ) : Ac A g^[i] := by
  induction i with
  | zero => exact ⟨h.cpt, fun x hx => hx, continuousOn_id⟩
  | succ i ih =>
    rw [Function.iterate_succ']
    exact ⟨h.cpt, h.maps.comp ih.maps, h.cont.comp ih.cont ih.maps⟩

theorem Ac.eqv (h : Ac A g) (hf : Eqv n A f f') : Eqv n A (pb g f) (pb g f') := by
  obtain ⟨ε, he, hf⟩ := hf
  obtain ⟨δ, hd, h1⟩ := h.sm he
  exact ⟨δ, hd, fun l hl hs => hf _ (by simp [hl]) (h1 l hs)⟩

variable (R n) in
def TL (h : Ac A g) : Module.End R (Mo R A n) := Submodule.mapQ _ _ (pbL g) fun f hf => h.eqv hf

def TM (h : Ac A g) (x : Mo R A n) : Mo R A n := TL R n h x

theorem T_add (h : Ac A g) (x y : Mo R A n) : TM h (x + y) = TM h x + TM h y := map_add (TL R n h) x y
theorem T_sub (h : Ac A g) (x y : Mo R A n) : TM h (x - y) = TM h x - TM h y := map_sub (TL R n h) x y
theorem T_neg (h : Ac A g) (x : Mo R A n) : TM h (-x) = -TM h x := map_neg (TL R n h) x
theorem T_smul (h : Ac A g) (c : R) (x : Mo R A n) : TM h (c • x) = c • TM h x := map_smul (TL R n h) c x
theorem T_0 (h : Ac A g) : TM h (0 : Mo R A n) = 0 := map_zero (TL R n h)
theorem T_sum (h : Ac A g) {ι : Type*} (s : Finset ι) (x : ι → Mo R A n) : TM h (∑ i ∈ s, x i) = ∑ i ∈ s, TM h (x i) :=
  map_sum (TL R n h) x s

def Tp (h : Ac A g) (i : ℕ) (x : Mo R A n) : Mo R A n := ((TL R n h) ^ i) x
theorem Tp_succ (h : Ac A g) (i : ℕ) (x : Mo R A n) : Tp h (i + 1) x = Tp h i (TM h x) := by
  rw [Tp, pow_succ]; rfl
theorem Tp_zero (h : Ac A g) (x : Mo R A n) : Tp h 0 x = x := rfl

theorem T_cl (h : Ac A g) : TM h (cl A n f) = cl A n (pb g f) := rfl
theorem T_d (h : Ac A g) (x : Mo R A n) : TM h (dM x) = dM (TM h x) := by
  obtain ⟨f, rfl⟩ := cl_surj x
  rw [dM_cl, T_cl, T_cl, dM_cl, dd_pb']
theorem Tpow_cl (h : Ac A g) (i : ℕ) : Tp h i (cl A n f) = cl A n (pb g^[i] f) := by
  induction i generalizing f with
  | zero => rw [Tp_zero]; congr 1; funext l; simp [pb]
  | succ i ih =>
    rw [Tp_succ, T_cl, ih]
    congr 1; funext l
    simp only [pb, List.map_map]; rw [← Function.iterate_succ']

theorem rs_T (h : Ac A g) (h' : Ac B g) (hB : B ⊆ A) (x : Mo R A n) : rsM hB (TM h x) = TM h' (rsM hB x) := by
  obtain ⟨f, rfl⟩ := cl_surj x; rfl

theorem T_fix (h : Ac A g) (hf : ∀ x ∈ A, g x = x) (x : Mo R A n) : TM h x = x := by
  obtain ⟨f, rfl⟩ := cl_surj x
  rw [T_cl, cl_eq]
  refine ⟨1, one_pos, fun l hl hs => ?_⟩
  rw [pb_apply]; congr 1
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => hf x (hs.1 x hx)

/-- order p on A -/
def Op (p : ℕ) (A : Set E) (g : E → E) : Prop := ∀ x ∈ A, g^[p] x = x

theorem T_pow {p : ℕ} (h : Ac A g) (hp : Op p A g) : (TL R n h) ^ p = 1 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := cl_surj x
  change Tp h p (cl A n f) = cl A n f
  rw [Tpow_cl, cl_eq]
  refine ⟨1, one_pos, fun l hl hs => ?_⟩
  rw [pb_apply]; congr 1
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => hp x (hs.1 x hx)

variable (R n) in
def NL (p : ℕ) (h : Ac A g) : Module.End R (Mo R A n) := ∑ i ∈ Finset.range p, (TL R n h) ^ i
variable (R n) in
def DL (h : Ac A g) : Module.End R (Mo R A n) := 1 - TL R n h
def NM (p : ℕ) (h : Ac A g) (x : Mo R A n) : Mo R A n := NL R n p h x
def DM (h : Ac A g) (x : Mo R A n) : Mo R A n := DL R n h x

theorem N_add (p : ℕ) (h : Ac A g) (x y : Mo R A n) : NM p h (x + y) = NM p h x + NM p h y := map_add (NL R n p h) x y
theorem N_sub (p : ℕ) (h : Ac A g) (x y : Mo R A n) : NM p h (x - y) = NM p h x - NM p h y := map_sub (NL R n p h) x y
theorem N_neg (p : ℕ) (h : Ac A g) (x : Mo R A n) : NM p h (-x) = -NM p h x := map_neg (NL R n p h) x
theorem N_smul (p : ℕ) (h : Ac A g) (c : R) (x : Mo R A n) : NM p h (c • x) = c • NM p h x := map_smul (NL R n p h) c x
theorem N_0 (p : ℕ) (h : Ac A g) : NM p h (0 : Mo R A n) = 0 := map_zero (NL R n p h)
theorem N_sum (p : ℕ) (h : Ac A g) {ι : Type*} (s : Finset ι) (x : ι → Mo R A n) : NM p h (∑ i ∈ s, x i) = ∑ i ∈ s, NM p h (x i) :=
  map_sum (NL R n p h) x s

theorem D_add (h : Ac A g) (x y : Mo R A n) : DM h (x + y) = DM h x + DM h y := map_add (DL R n h) x y
theorem D_sub (h : Ac A g) (x y : Mo R A n) : DM h (x - y) = DM h x - DM h y := map_sub (DL R n h) x y
theorem D_neg (h : Ac A g) (x : Mo R A n) : DM h (-x) = -DM h x := map_neg (DL R n h) x
theorem D_smul (h : Ac A g) (c : R) (x : Mo R A n) : DM h (c • x) = c • DM h x := map_smul (DL R n h) c x
theorem D_0 (h : Ac A g) : DM h (0 : Mo R A n) = 0 := map_zero (DL R n h)
theorem D_sum (h : Ac A g) {ι : Type*} (s : Finset ι) (x : ι → Mo R A n) : DM h (∑ i ∈ s, x i) = ∑ i ∈ s, DM h (x i) :=
  map_sum (DL R n h) x s


theorem D_ap (h : Ac A g) (x : Mo R A n) : DM h x = x - TM h x := rfl
theorem N_ap (p : ℕ) (h : Ac A g) (x : Mo R A n) : NM p h x = ∑ i ∈ Finset.range p, Tp h i x := by
  simp [NM, NL, Tp, LinearMap.sum_apply]
theorem DN {p : ℕ} (h : Ac A g) (hp : Op p A g) (x : Mo R A n) : DM h (NM p h x) = 0 := by
  have : DL R n h * NL R n p h = 0 := by
    rw [DL, NL, mul_neg_geom_sum, T_pow h hp, sub_self]
  exact LinearMap.congr_fun this x
theorem ND {p : ℕ} (h : Ac A g) (hp : Op p A g) (x : Mo R A n) : NM p h (DM h x) = 0 := by
  have : NL R n p h * DL R n h = 0 := by
    rw [DL, NL, geom_sum_mul_neg, T_pow h hp, sub_self]
  exact LinearMap.congr_fun this x
theorem D_d (h : Ac A g) (x : Mo R A n) : DM h (dM x) = dM (DM h x) := by
  rw [D_ap, D_ap, T_d, d_sub]
theorem Tp_d (h : Ac A g) (i : ℕ) (x : Mo R A n) : Tp h i (dM x) = dM (Tp h i x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [Tp_succ, T_d, ih, Tp_succ]
theorem N_d (p : ℕ) (h : Ac A g) (x : Mo R A n) : NM p h (dM x) = dM (NM p h x) := by
  rw [N_ap, N_ap, d_sum]; exact Finset.sum_congr rfl fun i _ => Tp_d h i x
theorem rs_D (h : Ac A g) (h' : Ac B g) (hB : B ⊆ A) (x : Mo R A n) : rsM hB (DM h x) = DM h' (rsM hB x) := by
  rw [D_ap, D_ap, rs_sub, rs_T h h']
theorem rs_N (p : ℕ) (h : Ac A g) (h' : Ac B g) (hB : B ⊆ A) (x : Mo R A n) :
    rsM hB (NM p h x) = NM p h' (rsM hB x) := by
  rw [N_ap, N_ap, rs_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨f, rfl⟩ := cl_surj x
  rw [Tpow_cl, rs_cl, rs_cl, Tpow_cl]
theorem N_fix (p : ℕ) (h : Ac A g) {x : Mo R A n} (hx : TM h x = x) : NM p h x = (p : R) • x := by
  rw [N_ap]
  have : ∀ i, Tp h i x = x := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Tp_succ, hx, ih]
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

/-- germs with compact support in O -/
def Wo (R : Type*) [CommRing R] (A O : Set E) (n : ℕ) : Submodule R (Mo R A n) where
  carrier := {x | ∃ f, Cc O f ∧ cl A n f = x}
  add_mem' := by rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩; exact ⟨f + f', hf.add hf', cl_add _ _⟩
  zero_mem' := ⟨0, Cc.zero, cl_0⟩
  smul_mem' := by rintro c _ ⟨f, hf, rfl⟩; exact ⟨c • f, hf.smul c, cl_smul _ _⟩

theorem Wo_cl (h : Cc O f) : cl A n f ∈ Wo R A O n := ⟨f, h, rfl⟩
theorem Wo_mono (h : O ⊆ O') {x : Mo R A n} (hx : x ∈ Wo R A O n) : x ∈ Wo R A O' n := by
  obtain ⟨f, hf, rfl⟩ := hx; exact ⟨f, hf.mono h, rfl⟩
theorem Wo_d {x : Mo R A n} (hx : x ∈ Wo R A O n) : dM x ∈ Wo R A O (n + 1) := by
  obtain ⟨f, hf, rfl⟩ := hx; exact ⟨dd f, hf.dd, rfl⟩
theorem Wo_rs (h : B ⊆ A) {x : Mo R A n} (hx : x ∈ Wo R A O n) : rsM h x ∈ Wo R B O n := by
  obtain ⟨f, hf, rfl⟩ := hx; exact ⟨f, hf, rfl⟩
theorem Wo_zero {x : Mo R A 0} (hx : x ∈ Wo R A O 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := hx
  rw [cl_zero]
  exact ⟨1, one_pos, fun l hl _ => by rw [List.length_eq_zero_iff.1 hl]; exact hf.nil⟩

theorem Zc_iff : Zc k A O f ↔ Cc O f ∧ dM (cl A (k + 1) f) = 0 := by
  rw [dM_cl, cl_zero]; rfl
theorem Bc_iff : Bc k A O f ↔ ∃ y ∈ Wo R A O k, dM y = cl A (k + 1) f := by
  constructor
  · rintro ⟨u, hu, h⟩; exact ⟨_, Wo_cl hu, by rw [dM_cl, cl_eq]; exact h.symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩; rw [dM_cl, cl_eq] at h; exact ⟨u, hu, h.symm⟩

/-- restrict a cochain to lists in A -/
theorem Wo_mk (hO : ∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ l, (∀ x ∈ l, x ∈ A) → f l ≠ 0 → ∃ x ∈ l, x ∈ C) :
    cl A n f ∈ Wo R A O n := by
  classical
  obtain ⟨C, h1, h2, h3⟩ := hO
  refine ⟨fun l => if ∀ x ∈ l, x ∈ A then f l else 0, ⟨C, h1, h2, fun l hl => ?_⟩, ?_⟩
  · dsimp only at hl
    split_ifs at hl with h
    · exact h3 l h hl
    · exact absurd rfl hl
  · rw [cl_eq]; exact ⟨1, one_pos, fun l hl hs => if_pos hs.1⟩

theorem Ac.pre (h : Ac A g) {C : Set E} (hC : IsCompact C) : IsCompact (A ∩ g ⁻¹' C) := by
  exact h.cpt.of_isClosed_subset (h.cont.preimage_isClosed_of_isClosed h.cpt.isClosed hC.isClosed) inter_subset_left

theorem Wo_T (h : Ac A g) (hO : ∀ x ∈ A, g x ∈ O → x ∈ O') {x : Mo R A n} (hx : x ∈ Wo R A O n) :
    TM h x ∈ Wo R A O' n := by
  obtain ⟨f, ⟨C, h1, h2, h3⟩, rfl⟩ := hx
  rw [T_cl]
  refine Wo_mk ⟨_, h.pre h1, fun x hx => hO x hx.1 (h2 hx.2), fun l hl hf => ?_⟩
  obtain ⟨y, hy, hyC⟩ := h3 _ hf
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact ⟨x, hx, hl x hx, hyC⟩

theorem Wo_Tp (h : Ac A g) (i : ℕ) (hO : ∀ x ∈ A, g^[i] x ∈ O → x ∈ O') {x : Mo R A n} (hx : x ∈ Wo R A O n) :
    Tp h i x ∈ Wo R A O' n := by
  have := Wo_T (h.iter i) hO hx
  obtain ⟨f, hf, rfl⟩ := hx
  rwa [Tpow_cl]

theorem Wo_N (p : ℕ) (h : Ac A g) (hO : ∀ x ∈ A, ∀ i < p, g^[i] x ∈ O → x ∈ O') {x : Mo R A n}
    (hx : x ∈ Wo R A O n) : NM p h x ∈ Wo R A O' n := by
  rw [N_ap]
  exact Submodule.sum_mem _ fun i hi => Wo_Tp h i (fun x hx => hO x hx i (Finset.mem_range.1 hi)) hx

theorem Wo_D (h : Ac A g) (h1 : O ⊆ O') (h2 : ∀ x ∈ A, g x ∈ O → x ∈ O') {x : Mo R A n} (hx : x ∈ Wo R A O n) :
    DM h x ∈ Wo R A O' n := Submodule.sub_mem _ (Wo_mono h1 hx) (Wo_T h h2 hx)

end Quot
end SL

open Set Metric Topology Filter

namespace SL
section Fr
variable {E R : Type*} [CommRing R] [MetricSpace E]
variable {n k p : ℕ} {A B O O' : Set E} {f f' : List E → R} {g : E → E}

theorem Op.md (hp : Op p A g) (i : ℕ) {x : E} (hx : x ∈ A) : g^[i % p] x = g^[i] x :=
  (Function.IsPeriodicPt.iterate_mod_apply (hp x hx) i)

theorem iter_mem (h : Ac A g) (hO : ∀ x ∈ A, g x ∈ O ↔ x ∈ O) (i : ℕ) {x : E} (hx : x ∈ A) :
    g^[i] x ∈ O ↔ x ∈ O := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', hO _ ((h.iter i).maps hx), ih]

theorem Op.orb (h : Ac A g) (hp : Op p A g) (hp0 : 0 < p) {C : Set E} (hC : IsCompact C) :
    ∃ C', IsCompact C' ∧ A ∩ C ⊆ C' ∧ C' ⊆ A ∧ (∀ x ∈ A, g x ∈ C' ↔ x ∈ C') ∧
      ∀ x, x ∈ C' ↔ x ∈ A ∧ ∃ i, g^[i] x ∈ C := by
  have key : ∀ x, x ∈ (⋃ i ∈ Finset.range p, A ∩ g^[i] ⁻¹' C) ↔ x ∈ A ∧ ∃ i, g^[i] x ∈ C := by
    intro x
    simp only [mem_iUnion, Finset.mem_range, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨i, _, h1, h2⟩; exact ⟨h1, i, h2⟩
    · rintro ⟨h1, i, h2⟩; exact ⟨i % p, Nat.mod_lt _ hp0, h1, by rwa [hp.md i h1]⟩
  refine ⟨⋃ i ∈ Finset.range p, A ∩ g^[i] ⁻¹' C, ?_, ?_, ?_, ?_, key⟩
  · exact (Finset.range p).isCompact_biUnion fun i _ => (h.iter i).pre hC
  · intro x hx; exact (key x).2 ⟨hx.1, 0, hx.2⟩
  · intro x hx; exact ((key x).1 hx).1
  · intro x hx
    rw [key, key]
    constructor
    · rintro ⟨_, i, h2⟩; exact ⟨hx, i + 1, h2⟩
    · rintro ⟨_, i, h2⟩
      refine ⟨h.maps hx, i + (p - 1), ?_⟩
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', ← Function.iterate_succ_apply' g]
      rw [show (i + (p - 1)).succ = i + p by omega, Function.iterate_add_apply, hp x hx]; exact h2

theorem supWi (h : Ac A g) (hp : Op p A g) (hp0 : 0 < p) {W1 W2 : Set E} (h1 : IsOpen W1) (h2 : IsOpen W2)
    (hW : ∀ x ∈ A, g x ∈ W1 ↔ x ∈ W1) {x : Mo R A n} (hx : x ∈ Wo R A (W1 ∪ W2) n) (hT : TM h x = x) :
    ∃ x1 ∈ Wo R A W1 n, ∃ x2 ∈ Wo R A W2 n, TM h x1 = x1 ∧ TM h x2 = x2 ∧ x = x1 + x2 := by
  classical
  obtain ⟨f, ⟨C, hC, hCW, hf⟩, rfl⟩ := hx
  obtain ⟨C1, C2, c1, c2, c3, c4, rfl⟩ := hC.binary_compact_cover h1 h2 hCW
  obtain ⟨D, d1, d2, d3, d4, d5⟩ := hp.orb h hp0 c1
  let f1 : List E → R := fun l => if ∃ x ∈ l, x ∈ D then f l else 0
  have e1 : cl A n f1 ∈ Wo R A W1 n := by
    refine Wo_cl ⟨D, d1, fun x hx => ?_, fun l hl => ?_⟩
    · obtain ⟨hxA, i, hi⟩ := (d5 x).1 hx
      exact (iter_mem h hW i hxA).1 (c3 hi)
    · by_contra hc; exact hl (if_neg hc)
  have e2 : TM h (cl A n f1) = cl A n f1 := by
    rw [T_cl, cl_eq] at hT ⊢
    obtain ⟨ε, he, hT⟩ := hT
    refine ⟨ε, he, fun l hl hs => ?_⟩
    have : (∃ x ∈ l.map g, x ∈ D) ↔ ∃ x ∈ l, x ∈ D := by
      constructor
      · rintro ⟨y, hy, hyD⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact ⟨x, hx, (d4 x (hs.1 x hx)).1 hyD⟩
      · rintro ⟨x, hx, hxD⟩
        exact ⟨g x, List.mem_map_of_mem hx, (d4 x (hs.1 x hx)).2 hxD⟩
    have h3 := hT l hl hs
    rw [pb_apply] at h3 ⊢
    simp only [f1]
    simp only [this, h3]
  refine ⟨_, e1, cl A n f - cl A n f1, ?_, e2, by rw [T_sub, hT, e2], by abel⟩
  rw [← cl_sub]
  refine Wo_mk ⟨C2, c2, c4, fun l hl hf' => ?_⟩
  by_cases h3 : ∃ x ∈ l, x ∈ D
  · exact absurd (by simp [f1, h3]) hf'
  · have h4 : f l ≠ 0 := by simpa [f1, h3] using hf'
    obtain ⟨x, hx, hx' | hx'⟩ := hf l h4
    · exact absurd ⟨x, hx, d2 ⟨hl x hx, hx'⟩⟩ h3
    · exact ⟨x, hx, hx'⟩

theorem supW (hA : IsCompact A) {W1 W2 : Set E} (h1 : IsOpen W1) (h2 : IsOpen W2)
    {x : Mo R A n} (hx : x ∈ Wo R A (W1 ∪ W2) n) : ∃ x1 ∈ Wo R A W1 n, ∃ x2 ∈ Wo R A W2 n, x = x1 + x2 := by
  have h : Ac A (id : E → E) := ⟨hA, fun x hx => hx, continuousOn_id⟩
  obtain ⟨x1, a1, x2, a2, -, -, a3⟩ := supWi (p := 1) h (fun x _ => rfl) one_pos h1 h2 (fun x _ => Iff.rfl) hx
    (T_fix h (fun x _ => rfl) x)
  exact ⟨x1, a1, x2, a2, a3⟩

theorem infW [ProperSpace E] {W1 W2 : Set E} (h2 : IsOpen W2)
    {x : Mo R A n} (hx : x ∈ Wo R A W1 n) (hx' : x ∈ Wo R A W2 n) : x ∈ Wo R A (W1 ∩ W2) n := by
  classical
  obtain ⟨f1, ⟨C1, a1, a2, a3⟩, rfl⟩ := hx
  obtain ⟨f2, ⟨C2, b1, b2, b3⟩, h3⟩ := hx'
  rw [cl_eq] at h3
  obtain ⟨ε, he, h3⟩ := h3
  obtain ⟨η, hη, h4⟩ := cth_small b1 h2 b2
  refine ⟨fun l => if l.length = n ∧ Sm A (min ε η) l then f1 l else 0, ⟨C1 ∩ cthickening η C2,
    a1.inter_right isClosed_cthickening, inter_subset_inter a2 (h4 η le_rfl).2, fun l hl => ?_⟩, ?_⟩
  · dsimp only at hl
    split_ifs at hl with h5
    · obtain ⟨x, hx, hx'⟩ := a3 l hl
      rw [← h3 l h5.1 (h5.2.mono subset_rfl (min_le_left _ _))] at hl
      obtain ⟨y, hy, hy'⟩ := b3 l hl
      exact ⟨x, hx, hx', mem_cth hy' ((h5.2.2 x hx y hy).le.trans (min_le_right _ _))⟩
    · exact absurd rfl hl
  · rw [cl_eq]; exact ⟨min ε η, lt_min he hη, fun l hl hs => if_pos ⟨hl, hs⟩⟩

theorem Ac.unifp (h : Ac A g) (hp : Op p A g) (hp0 : 0 < p) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ i, ∀ x ∈ A, ∀ y ∈ A, dist x y < δ → dist (g^[i] x) (g^[i] y) < ε := by
  have key : ∀ m, ∃ δ > 0, ∀ i < m, ∀ x ∈ A, ∀ y ∈ A, dist x y < δ → dist (g^[i] x) (g^[i] y) < ε := by
    intro m
    induction m with
    | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨δ, hd, h1⟩ := ih
      obtain ⟨δ', hd', h2⟩ := (h.iter m).unif he
      refine ⟨min δ δ', lt_min hd hd', fun i hi x hx y hy hxy => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
      · exact h1 i h3 x hx y hy (hxy.trans_le (min_le_left _ _))
      · exact h2 x hx y hy (hxy.trans_le (min_le_right _ _))
  obtain ⟨δ, hd, h1⟩ := key p
  refine ⟨δ, hd, fun i x hx y hy hxy => ?_⟩
  rw [← hp.md i hx, ← hp.md i hy]
  exact h1 _ (Nat.mod_lt _ hp0) x hx y hy hxy

theorem map_iter (l : List E) (i : ℕ) : (l.map g).map g^[i] = l.map g^[i + 1] := by
  rw [List.map_map]; rfl

theorem phase [hpp : Fact p.Prime] (h : Ac A g) (hp : Op p A g) {F : Set E} (hF : ∀ x ∈ A, x ∈ F ↔ g x = x) :
    ∃ Θ : List E → ZMod p, ∀ l : List E, (∀ x ∈ l, x ∈ A) → (∃ x ∈ l, x ∉ F) → Θ (l.map g) = Θ l - 1 := by
  classical
  have hp0 : 0 < p := hpp.1.pos
  have hFg : ∀ x ∈ A, g x ∈ F ↔ x ∈ F := by
    intro x hx
    rw [hF x hx, hF _ (h.maps hx)]
    constructor
    · intro h1
      have h2 : ∀ i, g^[i] (g x) = g x := fun i => Function.iterate_fixed h1 i
      have h3 := h2 (p - 1)
      rw [← Function.iterate_succ_apply, show (p - 1).succ = p by omega, hp x hx] at h3
      exact h3.symm
    · intro h1; rw [h1, h1]
  -- a representative of each orbit
  let orb : E → Set E := fun x => {y | ∃ i, g^[i] x = y}
  have orb_eq : ∀ x ∈ A, orb (g x) = orb x := by
    intro x hx; ext y; constructor
    · rintro ⟨i, hi⟩; exact ⟨i + 1, hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨i + (p - 1), ?_⟩
      rw [← Function.iterate_succ_apply, show (i + (p - 1)).succ = i + p by omega, Function.iterate_add_apply, hp x hx]
      exact hi
  let m : E → E := fun x => if h : (orb x).Nonempty then h.some else x
  have hm : ∀ x, m x ∈ orb x := fun x => by
    have : (orb x).Nonempty := ⟨x, 0, rfl⟩
    simp only [m, this, dif_pos]; exact this.some_mem
  have hmg : ∀ x ∈ A, m (g x) = m x := by
    intro x hx
    have h1 : (orb x).Nonempty := ⟨x, 0, rfl⟩
    have h2 : (orb (g x)).Nonempty := ⟨g x, 0, rfl⟩
    simp only [m, h1, h2, dif_pos]
    congr 1; exact orb_eq x hx
  have hback : ∀ x ∈ A, ∃ i, g^[i] (m x) = x := by
    intro x hx
    obtain ⟨i, hi⟩ := hm x
    refine ⟨(p - i % p), ?_⟩
    rw [← hi, ← hp.md i hx, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt _ hp0).le, hp x hx]
  choose! t ht using hback
  have hmA : ∀ x ∈ A, m x ∈ A := fun x hx => by
    obtain ⟨i, hi⟩ := hm x; rw [← hi]; exact (h.iter i).maps hx
  have free : ∀ x ∈ A, g x ≠ x → ∀ i j, g^[i] (m x) = g^[j] (m x) → (i : ZMod p) = j := by
    intro x hx hgx i j hij
    have h1 : ¬ Function.IsFixedPt g (m x) := by
      intro h1
      have h2 : g^[t x] (m x) = m x := Function.iterate_fixed h1 _
      rw [ht x hx] at h2
      rw [← h2] at h1; exact hgx h1
    have h3 : Function.minimalPeriod g (m x) = p := Function.minimalPeriod_eq_prime (hp _ (hmA x hx)) h1
    rw [ZMod.natCast_eq_natCast_iff']
    rw [← hp.md i (hmA x hx), ← hp.md j (hmA x hx)] at hij
    refine Function.iterate_injOn_Iio_minimalPeriod (f := g) (x := m x) ?_ ?_ hij <;>
    · rw [h3]; exact Nat.mod_lt _ hp0
  let θ : E → ZMod p := fun x => -(t x : ZMod p)
  have hθ : ∀ x ∈ A, x ∉ F → θ (g x) = θ x - 1 := by
    intro x hx hxF
    have h1 : g^[t (g x)] (m x) = g^[t x + 1] (m x) := by
      have := ht (g x) (h.maps hx)
      rw [hmg x hx] at this
      rw [this, Function.iterate_succ_apply', ht x hx]
    have h2 := free x hx (fun h => hxF ((hF x hx).2 h)) _ _ h1
    simp only [θ, h2]; push_cast; ring
  refine ⟨fun l => ((l.find? (fun x => decide (x ∉ F))).map θ).getD 0, fun l => ?_⟩
  induction l with
  | nil => rintro - ⟨x, hx, -⟩; simp at hx
  | cons a l ih =>
    intro hl hex
    have haA := hl a (by simp)
    by_cases ha : a ∈ F
    · have ha' : g a ∈ F := (hFg a haA).2 ha
      have h1 := ih (fun x hx => hl x (by simp [hx])) (by
        obtain ⟨x, hx, hxF⟩ := hex
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd ha hxF
        · exact ⟨x, hx, hxF⟩)
      simpa [List.find?_cons, ha, ha'] using h1
    · have ha' : g a ∉ F := fun h => ha ((hFg a haA).1 h)
      simpa [List.find?_cons, ha, ha'] using hθ a haA ha

theorem range_one {p : ℕ} [NeZero p] (a : ZMod p) (F : ℕ → R) :
    ∑ i ∈ Finset.range p, (if a - i = 0 then F i else 0) = F a.val := by
  rw [Finset.sum_eq_single a.val]
  · simp
  · intro i hi hne
    rw [if_neg]
    intro h1
    apply hne
    rw [sub_eq_zero] at h1
    rw [h1, ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)]
  · intro h1; exact absurd (Finset.mem_range.2 (ZMod.val_lt a)) h1

theorem free_core [hpp : Fact p.Prime] (h : Ac A g) (hp : Op p A g) {F : Set E} (hF : ∀ x ∈ A, x ∈ F ↔ g x = x)
    (hO : ∀ x ∈ A, g x ∈ O ↔ x ∈ O) {x : Mo R A n} (hx : x ∈ Wo R A (O \ F) n) :
    (NM p h x = 0 → ∃ c ∈ Wo R A (O \ F) n, x = DM h c) ∧
    (DM h x = 0 → ∃ c ∈ Wo R A (O \ F) n, x = NM p h c) := by
  classical
  have hp0 : 0 < p := hpp.1.pos
  haveI : NeZero p := ⟨hp0.ne'⟩
  obtain ⟨f, ⟨C, hC, hCO, hf⟩, rfl⟩ := hx
  obtain ⟨Θ, hΘ⟩ := phase h hp hF
  obtain ⟨D, d1, d2, d3, d4, d5⟩ := hp.orb h hp0 hC
  have hfix : ∀ x ∈ A, x ∈ F → ∀ i, g^[i] x = x := fun x hx hxF i => Function.iterate_fixed ((hF x hx).1 hxF) i
  have hDO : D ⊆ O \ F := by
    intro x hx
    obtain ⟨hxA, i, hi⟩ := (d5 x).1 hx
    refine ⟨(iter_mem h hO i hxA).1 (hCO hi).1, fun hxF => ?_⟩
    rw [hfix x hxA hxF i] at hi
    exact (hCO hi).2 hxF
  have hFi : ∀ l : List E, (∀ x ∈ l, x ∈ A) → (∃ x ∈ l, x ∉ F) → ∀ i,
      (∀ x ∈ l.map g^[i], x ∈ A) ∧ ∃ x ∈ l.map g^[i], x ∉ F := by
    rintro l hl ⟨x, hx, hxF⟩ i
    refine ⟨fun y hy => ?_, g^[i] x, List.mem_map_of_mem hx, fun hc => hxF ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact (h.iter i).maps (hl x hx)
    · have hxA := hl x hx
      have h1 := hfix _ ((h.iter i).maps hxA) hc (p - i % p)
      rw [← hp.md i hxA, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt _ hp0).le, hp x hxA] at h1
      rw [hp.md i hxA] at h1
      rw [h1]; exact hc
  have hΘi : ∀ l : List E, (∀ x ∈ l, x ∈ A) → (∃ x ∈ l, x ∉ F) → ∀ i : ℕ, Θ (l.map g^[i]) = Θ l - i := by
    intro l hl hex i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := hFi l hl hex i
      have h2 := hΘ _ h1.1 h1.2
      rw [List.map_map, ← Function.iterate_succ'] at h2
      rw [h2, ih]; push_cast; ring
  have hf0 : ∀ l : List E, (∀ x ∈ l, x ∈ A) → (¬ ∃ x ∈ l, x ∉ F) → ∀ i, f (l.map g^[i]) = 0 := by
    intro l hl hex i
    push Not at hex
    by_contra hc
    obtain ⟨y, hy, hyC⟩ := hf _ hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [hfix x (hl x hx) (hex x hx) i] at hyC
    exact (hCO hyC).2 (hex x hx)
  have hcc : ∀ c : List E → R, (∀ l, c l ≠ 0 → (∀ x ∈ l, x ∈ A) ∧ ∃ i, f (l.map g^[i]) ≠ 0) → Cc (O \ F) c := by
    intro c hc
    refine ⟨D, d1, hDO, fun l hl => ?_⟩
    obtain ⟨h1, i, h2⟩ := hc l hl
    obtain ⟨y, hy, hyC⟩ := hf _ h2
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x, hx, (d5 x).2 ⟨h1 x hx, i, hyC⟩⟩
  have smi : ∀ ε > 0, ∃ δ > 0, ∀ l, Sm A δ l → ∀ i, Sm A ε (l.map g^[i]) := by
    intro ε he
    obtain ⟨δ, hd, h1⟩ := h.unifp hp hp0 he
    refine ⟨δ, hd, fun l hl i => ⟨fun y hy => ?_, fun y hy y' hy' => ?_⟩⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact (h.iter i).maps (hl.1 x hx)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hy'
      exact h1 i _ (hl.1 x hx) _ (hl.1 x' hx') (hl.2 x hx x' hx')
  have hii : ∀ (l : List E) (i j : ℕ), (l.map g^[i]).map g^[j] = l.map g^[j + i] := by
    intro l i j; rw [List.map_map, ← Function.iterate_add]
  constructor
  · intro hN
    have hN' : Eqv n A (fun l => ∑ i ∈ Finset.range p, f (l.map g^[i])) 0 := by
      rw [← cl_zero, ← hN, N_ap]
      have : ∀ s : Finset ℕ, cl A n (fun l => ∑ i ∈ s, f (l.map g^[i])) = ∑ i ∈ s, Tp h i (cl A n f) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact cl_0
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ← ih, Tpow_cl, ← cl_add]
          congr 1; funext l; simp [Finset.sum_insert ha, pb]
      exact this _
    obtain ⟨ε, he, hN'⟩ := hN'
    obtain ⟨δ, hd, h1⟩ := smi ε he
    let c : List E → R := fun l => if (∀ x ∈ l, x ∈ A) ∧ ∃ x ∈ l, x ∉ F then
      ∑ j ∈ Finset.range (Θ l).val, f (l.map g^[j]) else 0
    refine ⟨cl A n c, Wo_cl (hcc c fun l hl => ?_), ?_⟩
    · simp only [c] at hl
      split_ifs at hl with h2
      · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
        exact ⟨h2.1, j, hj⟩
      · exact absurd rfl hl
    · rw [D_ap, T_cl, ← cl_sub, cl_eq]
      refine ⟨δ, hd, fun l hl hs => ?_⟩
      rw [Pi.sub_apply, pb_apply]
      by_cases h2 : ∃ x ∈ l, x ∉ F
      · have h3 := hFi l hs.1 h2 1
        have h4 : c l = ∑ j ∈ Finset.range (Θ l).val, f (l.map g^[j]) := if_pos ⟨hs.1, h2⟩
        have h5 : c (l.map g) = ∑ j ∈ Finset.range (Θ (l.map g)).val, f ((l.map g).map g^[j]) := if_pos h3
        have h6 := hN' l hl (h1 l hs 0 |> fun h => by simpa using h)
        rw [h4, h5, hΘ l hs.1 h2]
        simp only [map_iter]
        by_cases h7 : Θ l = 0
        · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
          rw [h7, zero_sub, ZMod.val_neg_one, ZMod.val_zero, Finset.sum_range_zero]
          simp only [Finset.sum_range_succ' _ q, Pi.zero_apply] at h6
          have h8 : f (l.map g^[0]) = f l := by simp
          rw [h8] at h6
          linear_combination h6
        · obtain ⟨m, hm⟩ : ∃ m, (Θ l).val = m + 1 :=
            ⟨(Θ l).val - 1, by have := (ZMod.val_ne_zero (Θ l)).2 h7; omega⟩
          have h8 : (Θ l - 1).val = m := by
            have h9 : Θ l = ((m + 1 : ℕ) : ZMod p) := by rw [← hm, ZMod.natCast_val, ZMod.cast_id]
            rw [h9]; push_cast; rw [add_sub_cancel_right]
            exact ZMod.val_natCast_of_lt (by have := ZMod.val_lt (Θ l); omega)
          rw [h8, hm, Finset.sum_range_succ']
          simp
      · have h3 : c l = 0 := if_neg fun h => h2 h.2
        have h4 : c (l.map g) = 0 := if_neg fun h => h2 (by
          obtain ⟨-, y, hy, hyF⟩ := h
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          exact ⟨x, hx, fun hxF => hyF (by rw [(hF x (hs.1 x hx)).1 hxF]; exact hxF)⟩)
        rw [h3, h4, sub_zero]
        simpa using hf0 l hs.1 h2 0
  · intro hD
    rw [D_ap, sub_eq_zero, eq_comm, T_cl, cl_eq] at hD
    obtain ⟨ε, he, hD⟩ := hD
    obtain ⟨δ, hd, h1⟩ := smi ε he
    let c : List E → R := fun l => if ((∀ x ∈ l, x ∈ A) ∧ ∃ x ∈ l, x ∉ F) ∧ Θ l = 0 then f l else 0
    have hc : Cc (O \ F) c := hcc c fun l hl => by
      simp only [c] at hl
      split_ifs at hl with h2
      · exact ⟨h2.1.1, 0, by simpa using hl⟩
      · exact absurd rfl hl
    refine ⟨cl A n c, Wo_cl hc, ?_⟩
    have : ∀ s : Finset ℕ, cl A n (fun l => ∑ i ∈ s, c (l.map g^[i])) = ∑ i ∈ s, Tp h i (cl A n c) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact cl_0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ← ih, Tpow_cl, ← cl_add]
        congr 1; funext l; simp [Finset.sum_insert ha, pb]
    rw [N_ap, ← this, cl_eq]
    refine ⟨δ, hd, fun l hl hs => ?_⟩
    by_cases h2 : ∃ x ∈ l, x ∉ F
    · have h3 : ∀ i, f (l.map g^[i]) = f l := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          rw [← ih, ← hD (l.map g^[i]) (by simp [hl]) (h1 l hs i), pb_apply, List.map_map, ← Function.iterate_succ']
      have h4 : ∀ i, c (l.map g^[i]) = if Θ l - i = 0 then f l else 0 := by
        intro i
        simp only [c]
        rw [hΘi l hs.1 h2 i, h3 i]
        exact if_congr (and_iff_right (hFi l hs.1 h2 i)) rfl rfl
      simp only [h4]
      exact (range_one (Θ l) fun _ => f l).symm
    · have h3 : ∀ i, c (l.map g^[i]) = 0 := fun i => by
        simp only [c]; split_ifs
        · exact hf0 l hs.1 h2 i
        · rfl
      simp only [h3, Finset.sum_const_zero]
      simpa using hf0 l hs.1 h2 0

theorem relBM [ProperSpace E] {F : Set E} (hO : IsOpen O) (hFA : F ⊆ A) (hc : IsClosed F) {x : Mo R A (n + 1)} {y : Mo R A n}
    (hx : x ∈ Wo R A (O \ F) (n + 1)) (hy : y ∈ Wo R A O n) (hd : dM y = x) (hr : rsM hFA y = 0) :
    ∃ y' ∈ Wo R A (O \ F) n, dM y' = x := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨u, hu, rfl⟩ := hy
  rw [dM_cl, cl_eq] at hd
  rw [rs_cl, cl_zero] at hr
  exact Bc_iff.1 (relB hO hFA hc hu hf hd.symm hr)

theorem exti0 [ProperSpace E] (h : Ac A g) (hp : Op p A g) (hp0 : 0 < p) {F : Set E} (hFA : F ⊆ A)
    (hF : ∀ x ∈ F, g x = x) (hO : IsOpen O) {x : Mo R F n} (hx : x ∈ Wo R F O n) :
    ∃ y ∈ Wo R A O n, TM h y = y ∧ rsM hFA y = x ∧ (dM x = 0 → dM y ∈ Wo R A (O \ F) (n + 1)) := by
  classical
  obtain ⟨f, ⟨C, hC, hCO, hf⟩, rfl⟩ := hx
  rw [dM_cl, cl_zero]
  obtain ⟨ε, he, hd⟩ : ∃ ε > 0, Eqv (n + 1) F (dd f) 0 → ∀ l, l.length = n + 1 → Sm F ε l → dd f l = (0 : List E → R) l := by
    by_cases hc : Eqv (n + 1) F (dd f) 0
    · obtain ⟨ε, he, hd⟩ := hc; exact ⟨ε, he, fun _ => hd⟩
    · exact ⟨1, one_pos, fun h => absurd h hc⟩
  obtain ⟨η1, hη1, h1⟩ := cth_small hC hO hCO
  set δ := min η1 (ε / 4) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨η, hη, h2⟩ := h.unifp hp hp0 hδ0
  let P : E → E → Prop := fun x y => y ∈ F ∧ ∃ i, dist (g^[i] x) y < η
  have hPd : ∀ x ∈ A, ∀ y, P x y → dist x y < δ := by
    rintro x hx y ⟨hy, i, hi⟩
    rw [← hp.md i hx] at hi
    have h3 := h2 (p - i % p) _ ((h.iter _).maps hx) y (hFA hy) hi
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt _ hp0).le, hp x hx,
      Function.iterate_fixed (hF y hy)] at h3
  have hPg : ∀ x ∈ A, P (g x) = P x := by
    intro x hx; funext y; apply propext; constructor
    · rintro ⟨hy, i, hi⟩; exact ⟨hy, i + 1, hi⟩
    · rintro ⟨hy, i, hi⟩
      refine ⟨hy, i + (p - 1), ?_⟩
      rw [← Function.iterate_succ_apply, show (i + (p - 1)).succ = i + p by omega, Function.iterate_add_apply, hp x hx]
      exact hi
  have hgF : ∀ x ∈ A, g x ∈ F → x ∈ F := by
    intro x hx h3
    have h4 := Function.iterate_fixed (hF _ h3) (p - 1)
    rw [← Function.iterate_succ_apply, show (p - 1).succ = p by omega, hp x hx] at h4
    rw [h4]; exact h3
  let φ : E → E := fun x => if x ∈ F then x else if h : ∃ y, P x y then h.choose else x
  have hφF : ∀ x ∈ F, φ x = x := fun x hx => if_pos hx
  have hφ : ∀ x ∈ A, (∃ y, P x y) → φ x ∈ F ∧ dist x (φ x) < δ := by
    intro x hx h3
    by_cases hxF : x ∈ F
    · rw [hφF x hxF]; exact ⟨hxF, by simpa using hδ0⟩
    · have h4 : φ x = h3.choose := by simp only [φ, hxF, if_false, h3, dif_pos]
      rw [h4]; exact ⟨h3.choose_spec.1, hPd x hx _ h3.choose_spec⟩
  have hφg : ∀ x ∈ A, (∃ y, P x y) → φ (g x) = φ x := by
    intro x hx h4
    by_cases hxF : x ∈ F
    · rw [hF x hxF]
    · have h3 : g x ∉ F := fun h => hxF (hgF x hx h)
      have h5 : ∃ y, P (g x) y := by rwa [hPg x hx]
      simp only [φ, hxF, h3, if_false, h4, h5, dif_pos]
      congr 1; exact hPg x hx
  let f' : List E → R := fun l => if ∀ x ∈ l, x ∈ A ∧ ∃ y, P x y then f (l.map φ) else 0
  have hnear : ∀ x ∈ thickening η F, ∃ y, P x y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx
    exact ⟨y, hy, 0, hxy⟩
  have hf' : Cc O f' := by
    refine ⟨_, (h1 η1 le_rfl).1, (h1 η1 le_rfl).2, fun l hl => ?_⟩
    simp only [f'] at hl
    split_ifs at hl with h3
    · obtain ⟨y, hy, hyC⟩ := hf _ hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨x, hx, mem_cth hyC ((hφ x (h3 x hx).1 (h3 x hx).2).2.le.trans (min_le_left _ _))⟩
    · exact absurd rfl hl
  refine ⟨cl A n f', Wo_cl hf', ?_, ?_, ?_⟩
  · rw [T_cl, cl_eq]
    refine ⟨1, one_pos, fun l hl hs => ?_⟩
    have h3 : (∀ x ∈ l.map g, x ∈ A ∧ ∃ y, P x y) ↔ ∀ x ∈ l, x ∈ A ∧ ∃ y, P x y := by
      constructor
      · intro h3 x hx
        have := h3 (g x) (List.mem_map_of_mem hx)
        rw [hPg x (hs.1 x hx)] at this
        exact ⟨hs.1 x hx, this.2⟩
      · intro h3 y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        rw [hPg x (hs.1 x hx)]
        exact ⟨h.maps (hs.1 x hx), (h3 x hx).2⟩
    rw [pb_apply]
    by_cases h4 : ∀ x ∈ l, x ∈ A ∧ ∃ y, P x y
    · have h5 : f' (l.map g) = f ((l.map g).map φ) := if_pos (h3.2 h4)
      have h6 : f' l = f (l.map φ) := if_pos h4
      rw [h5, h6, List.map_map]
      congr 1
      exact List.map_congr_left fun x hx => hφg x (hs.1 x hx) (h4 x hx).2
    · have h5 : f' (l.map g) = 0 := if_neg fun h => h4 (h3.1 h)
      have h6 : f' l = 0 := if_neg h4
      rw [h5, h6]
  · rw [rs_cl, cl_eq]
    refine ⟨1, one_pos, fun l hl hs => ?_⟩
    have h3 : f' l = f (l.map φ) := if_pos fun x hx =>
      ⟨hFA (hs.1 x hx), hnear x (self_subset_thickening hη _ (hs.1 x hx))⟩
    rw [h3]; congr 1
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun x hx => hφF x (hs.1 x hx)
  · intro hcl
    replace hd := hd hcl
    obtain ⟨ζ, z1, z2, -⟩ := trA (n := n + 1) (A := A) (A0 := F) (O := O) hf'.dd
      (half_pos hη) (lt_min (half_pos hη) (half_pos he)) (by
        rintro l hl hs ⟨x, hx, hxt⟩
        have hall : ∀ y ∈ l, y ∈ A ∧ ∃ z, P y z := by
          intro y hy
          refine ⟨hs.1 y hy, hnear y ?_⟩
          rw [mem_thickening_iff] at hxt ⊢
          obtain ⟨a, ha, hxa⟩ := hxt
          exact ⟨a, ha, by
            have := dist_triangle y x a; have := (hs.2 y hy x hx).trans_le (min_le_left _ _); linarith⟩
        have e1 : dd f' l = dd (pb φ f) l := dd_congr fun m hm _ => if_pos fun x hx => hall x (hm.subset hx)
        rw [e1, dd_pb]
        refine hd _ (by simp [hl]) ⟨fun y hy => ?_, fun y hy y' hy' => ?_⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          exact (hφ x (hall x hx).1 (hall x hx).2).1
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hy'
          have a1 := (hφ x (hall x hx).1 (hall x hx).2).2
          have a2 := (hφ x' (hall x' hx').1 (hall x' hx').2).2
          have a3 := (hs.2 x hx x' hx').trans_le (min_le_right _ _)
          have a4 := dist_triangle4 (φ x) x x' (φ x')
          rw [dist_comm] at a1
          have a5 := min_le_right η1 (ε / 4)
          rw [← hδ] at a5
          linarith)
    rw [dM_cl, ← cl_eq.2 z2]
    exact Wo_cl z1

theorem exti [ProperSpace E] (h : Ac A g) (hp : Op p A g) (hp0 : 0 < p) {F : Set E} (hFA : F ⊆ A)
    (hF : ∀ x ∈ F, g x = x) (hO : IsOpen O) {x : Mo R F n} (hx : x ∈ Wo R F O n) (hd : dM x = 0) :
    ∃ y ∈ Wo R A O n, TM h y = y ∧ rsM hFA y = x ∧ dM y ∈ Wo R A (O \ F) (n + 1) := by
  obtain ⟨y, h1, h2, h3, h4⟩ := exti0 h hp hp0 hFA hF hO hx
  exact ⟨y, h1, h2, h3, h4 hd⟩

end Fr
end SL

open Set Metric Topology Filter

namespace SL
section H1
variable {E R : Type*} [CommRing R] [MetricSpace E] [ProperSpace E]
variable {n k p : ℕ} {A B O O' : Set E} {f f' : List E → R} {g : E → E}

theorem Eqv.tr (hO : IsOpen O) (hOA : O ⊆ A) (hf : Cc O f) (h : Eqv n A f 0) (B : Set E) : Eqv n B f 0 := by
  obtain ⟨C, c1, c2, c3⟩ := hf
  obtain ⟨ε, he, h⟩ := h
  obtain ⟨η, hη, h4⟩ := cth_small c1 hO c2
  refine ⟨min ε η, lt_min he hη, fun l hl hs => ?_⟩
  by_contra hc
  obtain ⟨x, hx, hxC⟩ := c3 l hc
  refine hc (h l hl ⟨fun y hy => hOA ((h4 η le_rfl).2 (mem_cth hxC ?_)), fun y hy y' hy' => ?_⟩)
  · exact (hs.2 y hy x hx).le.trans (min_le_right _ _)
  · exact (hs.2 y hy y' hy').trans_le (min_le_left _ _)

theorem Zc.tr (hO : IsOpen O) (hOA : O ⊆ A) (h : Zc k A O f) (B : Set E) : Zc k B O f :=
  ⟨h.1, Eqv.tr hO hOA h.1.dd h.2 B⟩

theorem Bc.tr (hO : IsOpen O) (hOA : O ⊆ A) (hf : Cc O f) (h : Bc k A O f) (B : Set E) : Bc k B O f := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨u, hu, ?_⟩
  have h1 : Eqv (k + 1) A (f - dd u) 0 := by
    have := h.sub (Eqv.rfl' (f := dd u)); rwa [sub_self] at this
  have h2 := (Eqv.tr hO hOA (hf.sub hu.dd) h1 B).add (Eqv.rfl' (f := dd u))
  simpa using h2

/-- decomposition over a compact support -/
theorem DLd (hA : IsCompact A) (H : Submodule R (Mo R A n))
    (hv : ∀ W, IsOpen W → W ⊆ O → ∀ x ∈ Wo R A W (n + 1), dM x = 0 → ∃ y ∈ Wo R A W n, dM y = x)
    (hl : ∀ y ∈ A ∩ O, ∃ V, IsOpen V ∧ y ∈ V ∧ ∀ x ∈ Wo R A (V ∩ O) n, dM x = 0 → x ∈ H)
    (hO : IsOpen O) {x : Mo R A n} (hx : x ∈ Wo R A O n) (hd : dM x = 0) : x ∈ H := by
  have h0 := hx
  obtain ⟨f, ⟨C, c1, c2, c3⟩, rfl⟩ := hx
  have key : ∃ W, IsOpen W ∧ A ∩ C ⊆ W ∧ W ⊆ O ∧ ∀ W', IsOpen W' → W' ⊆ W → ∀ x ∈ Wo R A W' n, dM x = 0 → x ∈ H := by
    refine (hA.inter_right c1.isClosed).induction_on (p := fun s => ∃ W, IsOpen W ∧ s ⊆ W ∧ W ⊆ O ∧
      ∀ W', IsOpen W' → W' ⊆ W → ∀ x ∈ Wo R A W' n, dM x = 0 → x ∈ H) ?_ ?_ ?_ ?_
    · refine ⟨∅, isOpen_empty, subset_rfl, empty_subset _, fun W' _ hW' x hx _ => ?_⟩
      obtain ⟨f, ⟨C, _, c2, c3⟩, rfl⟩ := hx
      have : f = 0 := by
        funext l; by_contra hc
        obtain ⟨x, _, hx⟩ := c3 l hc
        exact hW' (c2 hx)
      rw [this, cl_0]; exact H.zero_mem
    · rintro s t hst ⟨W, a1, a2, a3⟩; exact ⟨W, a1, hst.trans a2, a3⟩
    · rintro s t ⟨W1, a1, a2, a3, a4⟩ ⟨W2, b1, b2, b3, b4⟩
      refine ⟨W1 ∪ W2, a1.union b1, union_subset_union a2 b2, union_subset a3 b3, fun W' w1 w2 x hx hd => ?_⟩
      have e : W' = W' ∩ W1 ∪ W' ∩ W2 := by rw [← inter_union_distrib_left, inter_eq_left.2 w2]
      rw [e] at hx
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := supW hA (w1.inter a1) (w1.inter b1) hx
      rw [d_add] at hd
      have h1 : dM x1 ∈ Wo R A (W' ∩ W2) (n + 1) := by
        rw [eq_neg_of_add_eq_zero_left hd]; exact Submodule.neg_mem _ (Wo_d hx2)
      obtain ⟨y, hy, hy'⟩ := hv _ ((w1.inter a1).inter (w1.inter b1)) (inter_subset_left.trans (inter_subset_right.trans a3)) _
        (infW (w1.inter b1) (Wo_d hx1) h1) (d_d _)
      have h2 := a4 _ (w1.inter a1) inter_subset_right (x1 - y) (Submodule.sub_mem _ hx1 (Wo_mono inter_subset_left hy))
        (by rw [d_sub, hy', sub_self])
      have h3 := b4 _ (w1.inter b1) inter_subset_right (x2 + y) (Submodule.add_mem _ hx2 (Wo_mono inter_subset_right hy))
        (by rw [d_add, hy']; exact (add_comm _ _).trans hd)
      have := H.add_mem h2 h3
      rwa [show x1 - y + (x2 + y) = x1 + x2 by abel] at this
    · intro y hy
      obtain ⟨V, v1, v2, v3⟩ := hl y ⟨hy.1, c2 hy.2⟩
      refine ⟨V ∩ O, mem_nhdsWithin_of_mem_nhds ((v1.inter hO).mem_nhds ⟨v2, c2 hy.2⟩), V ∩ O, v1.inter hO, subset_rfl,
        inter_subset_right, fun W' w1 w2 x hx hd => v3 x (Wo_mono w2 hx) hd⟩
  obtain ⟨W, a1, a2, a3, a4⟩ := key
  refine a4 W a1 subset_rfl _ ?_ hd
  refine Wo_mk ⟨A ∩ C, hA.inter_right c1.isClosed, a2, fun l hl hf => ?_⟩
  obtain ⟨x, hx, hxC⟩ := c3 l hf
  exact ⟨x, hx, hl x hx, hxC⟩

theorem Wo_univ (hA : IsCompact A) (x : Mo R A (n + 1)) : x ∈ Wo R A univ (n + 1) := by
  classical
  obtain ⟨f, rfl⟩ := cl_surj x
  have : cl A (n + 1) f = cl A (n + 1) (fun l => if l = [] then 0 else f l) := by
    rw [cl_eq]; exact ⟨1, one_pos, fun l hl _ => (if_neg (by rintro rfl; simp at hl)).symm⟩
  rw [this]
  refine Wo_mk ⟨A, hA, subset_univ _, fun l hl hf => ?_⟩
  cases l with
  | nil => simp at hf
  | cons x l => exact ⟨x, by simp, hl x (by simp)⟩

theorem rs_off {F : Set E} (hFA : F ⊆ A) {x : Mo R A n} (hx : x ∈ Wo R A O n) (hO : Disjoint O F) : rsM hFA x = 0 := by
  obtain ⟨f, ⟨C, c1, c2, c3⟩, rfl⟩ := hx
  rw [rs_cl, cl_zero]
  refine ⟨1, one_pos, fun l hl hs => ?_⟩
  by_contra hc
  obtain ⟨x, hx, hxC⟩ := c3 l hc
  exact disjoint_left.1 hO (c2 hxC) (hs.1 x hx)

end H1

section H2
variable {R : Type*} [CommRing R]
abbrev E3 := Fin 3 → ℝ
variable {n k p : ℕ} {A B O O' : Set E3} {f f' : List E3 → R} {g : E3 → E3}

theorem T1M (hA : IsCompact A) (hO : IsOpen O) (hk : 4 ≤ k) {x : Mo R A (k + 1)} (hx : x ∈ Wo R A O (k + 1))
    (hd : dM x = 0) : ∃ y ∈ Wo R A O k, dM y = x := by
  obtain ⟨f, hf, rfl⟩ := hx
  exact Bc_iff.1 (T1 hA hO hk (Zc_iff.2 ⟨hf, hd⟩))

theorem PQ_univ (q q' c : E3) : PQ q q' Finset.univ c = Icc q q' := by
  ext x; simp [PQ, Pn]

theorem Bx_sub (a b : E3) : Bx a b ⊆ Icc a b := fun x hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩

/-- compact supports in an open box -/
theorem vanA {a b : E3} (hab : ∀ i, a i < b i) (hBA : Bx a b ⊆ A) (hk : k < 3) {x : Mo R A (k + 1)}
    (hx : x ∈ Wo R A (Bx a b) (k + 1)) (hd : dM x = 0) : ∃ y ∈ Wo R A (Bx a b) k, dM y = x := by
  obtain ⟨f, hf, rfl⟩ := hx
  have h1 := (Zc_iff.2 ⟨hf, hd⟩).tr (Bx_open _ _) hBA (PQ a b Finset.univ a)
  have h2 := boxvan le_rfl le_rfl hab Finset.univ a k (by simpa using hk) f h1
  exact Bc_iff.1 (h2.tr (Bx_open _ _) (by rw [PQ_univ]; exact Bx_sub a b) hf A)

theorem bdd_box (hA : IsCompact A) : ∃ q q' : E3, (∀ i, q i < q' i) ∧ A ⊆ Bx q q' := by
  obtain ⟨r, hr⟩ := hA.isBounded.subset_ball (0 : E3)
  refine ⟨fun _ => -(|r| + 1), fun _ => |r| + 1, fun i => ?_, fun x hx i => ?_⟩
  · have := abs_nonneg r; dsimp only; linarith
  · have h1 := hr hx
    rw [mem_ball_zero_iff] at h1
    have h2 := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at h2
    have h3 := abs_le.1 (h2.trans (h1.le.trans (le_abs_self r)))
    constructor <;> dsimp only <;> linarith [h3.1, h3.2]

theorem box_at (hO : IsOpen O) {y : E3} (hy : y ∈ O) : ∃ a b : E3, (∀ i, a i < b i) ∧ y ∈ Bx a b ∧ Icc a b ⊆ O := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hO y hy
  refine ⟨fun i => y i - r / 2, fun i => y i + r / 2, fun i => by dsimp only; linarith, fun i => ⟨by dsimp only; linarith, by dsimp only; linarith⟩,
    fun x hx => h ?_⟩
  rw [mem_ball, dist_pi_lt_iff hr]
  intro i
  have h1 := hx.1 i; have h2 := hx.2 i
  dsimp only at h1 h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem Bx_le {a b q q' : E3} (hab : ∀ i, a i < b i) (h : Bx a b ⊆ Icc q q') : q ≤ a ∧ b ≤ q' := by
  have h1 : closure (Bx a b) ⊆ Icc q q' := (closure_mono h).trans isClosed_Icc.closure_eq.le
  have h2 : Bx a b = Set.pi univ fun i => Ioo (a i) (b i) := by ext x; simp [Bx]
  rw [h2, closure_pi_set] at h1
  have h3 : (Set.pi univ fun i => closure (Ioo (a i) (b i))) = Icc a b := by
    rw [← Set.pi_univ_Icc]; congr 1; funext i; exact closure_Ioo (hab i).ne
  rw [h3] at h1
  have h4 : a ≤ b := fun i => (hab i).le
  exact ⟨(h1 (left_mem_Icc.2 h4)).1, (h1 (right_mem_Icc.2 h4)).2⟩

variable (R) in
/-- top classes -/
theorem H3 (hA : IsCompact A) {a b : E3} (hab : ∀ i, a i < b i) (hB : Bx a b ⊆ A) :
    ∃ ω ∈ Wo R A (Bx a b) 4, dM ω = 0 ∧
      (∀ O, IsOpen O → O ⊆ A → ∀ r : R, (∃ y ∈ Wo R A O 3, dM y = r • ω) → r = 0) ∧
      ∀ O, IsOpen O → O ⊆ A → IsPreconnected O → Bx a b ⊆ O → ∀ x ∈ Wo R A O 4, dM x = 0 →
        ∃ r : R, ∃ y ∈ Wo R A O 3, dM y = x - r • ω := by
  obtain ⟨q, q', hqq, hq⟩ := bdd_box hA
  have hQ : ∀ {a b : E3}, (∀ i, a i < b i) → Bx a b ⊆ A → q ≤ a ∧ b ≤ q' := fun hab hB =>
    Bx_le hab (hB.trans (hq.trans (Bx_sub q q')))
  have hgen : ∀ a b : E3, (∀ i, a i < b i) → Bx a b ⊆ A → ∃ ω ∈ Wo R A (Bx a b) 4, dM ω = 0 ∧
      (∀ O, IsOpen O → O ⊆ A → ∀ r : R, (∃ y ∈ Wo R A O 3, dM y = r • ω) → r = 0) ∧
      ∀ a' b' : E3, (∀ i, a' i < b' i) → Bx a b ⊆ Bx a' b' → Bx a' b' ⊆ A → ∀ x ∈ Wo R A (Bx a' b') 4, dM x = 0 →
        ∃ r : R, ∃ y ∈ Wo R A (Bx a' b') 3, dM y = x - r • ω := by
    intro a b hab hB
    obtain ⟨q1, q2⟩ := hQ hab hB
    obtain ⟨ω, w1, w2⟩ := boxgen (R := R) q1 q2 Finset.univ (fun i => (a i + b i) / 2)
      (fun i => ⟨by dsimp only; linarith [hab i], by dsimp only; linarith [hab i]⟩)
    have hBP : ∀ c : E3, Bx a b ⊆ PQ q q' Finset.univ c := fun c => by rw [PQ_univ]; exact hB.trans (hq.trans (Bx_sub q q'))
    rw [show (Finset.univ : Finset (Fin 3)).card = 3 from rfl] at w1 w2
    refine ⟨cl A 4 ω, Wo_cl w1.1, (Zc_iff.1 (w1.tr (Bx_open _ _) (hBP _) A)).2, fun O hO hOA r hr => ?_, fun a' b' hab' h1 h2 x hx hd => ?_⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, hy⟩ := hr
      have h3 : Bc 3 A (O ∪ Bx a b) (r • ω) := ⟨u, hu.mono subset_union_left, by rw [dM_cl, ← cl_smul, cl_eq] at hy; exact hy.symm⟩
      have h4 := (h3.tr (hO.union (Bx_open a b)) (union_subset hOA hB) ((w1.1.mono subset_union_right).smul r)
        (PQ q q' Finset.univ fun i => (a i + b i) / 2)).mono subset_rfl (O' := Bx q q') (union_subset (hOA.trans hq) (hB.trans hq))
      exact (w2 q q' q1 q2 le_rfl le_rfl).2 r h4
    · obtain ⟨f, hf, rfl⟩ := hx
      obtain ⟨q3, q4⟩ := hQ hab' h2
      have ha := Bx_le hab (h1.trans (Bx_sub a' b'))
      have h3 := (Zc_iff.2 ⟨hf, hd⟩).tr (Bx_open _ _) h2 (PQ q q' Finset.univ fun i => (a i + b i) / 2)
      obtain ⟨r, hr⟩ := (w2 a' b' ha.1 ha.2 q3 q4).1 f h3
      refine ⟨r, ?_⟩
      have h4 := hr.tr (Bx_open _ _) (by rw [PQ_univ]; exact h2.trans (hq.trans (Bx_sub q q')))
        (hf.sub ((w1.1.mono h1).smul r)) A
      obtain ⟨y, hy, hy'⟩ := Bc_iff.1 h4
      exact ⟨y, hy, by rw [hy', cl_sub, cl_smul]⟩
  obtain ⟨ω, w1, w2, w3, w4⟩ := hgen a b hab hB
  refine ⟨ω, w1, w2, w3, fun O hO hOA hOc hBO x hx hd => ?_⟩
  let H : Submodule R (Mo R A 4) := Submodule.span R {ω} ⊔ (Wo R A O 3).map (dL R 3 A)
  have hH : ∀ x, x ∈ H ↔ ∃ r : R, ∃ y ∈ Wo R A O 3, dM y = x - r • ω := by
    intro x
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hu
      obtain ⟨y, hy, rfl⟩ := hv
      exact ⟨r, y, hy, by rw [add_sub_cancel_left]; rfl⟩
    · rintro ⟨r, y, hy, h⟩
      exact ⟨r • ω, Submodule.mem_span_singleton.2 ⟨r, rfl⟩, dM y, ⟨y, hy, rfl⟩, by rw [h]; abel⟩
  let V : Set E3 := {y | ∃ a' b' : E3, y ∈ Bx a' b' ∧ Bx a' b' ⊆ O ∧ ∀ x ∈ Wo R A (Bx a' b') 4, dM x = 0 → x ∈ H}
  have hbx : ∀ {a b y : E3}, y ∈ Bx a b → ∀ i, a i < b i := fun h i => (h i).1.trans (h i).2
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun y ⟨a', b', h1, h2, h3⟩ =>
    mem_of_superset ((Bx_open a' b').mem_nhds h1) fun z hz => ⟨a', b', hz, h2, h3⟩
  have hstep : ∀ a1 b1 a2 b2 : E3, (∀ i, a1 i < b1 i) → Bx a1 b1 ⊆ Bx a2 b2 → Bx a2 b2 ⊆ O →
      (∀ x ∈ Wo R A (Bx a1 b1) 4, dM x = 0 → x ∈ H) → ∀ x ∈ Wo R A (Bx a2 b2) 4, dM x = 0 → x ∈ H := by
    intro a1 b1 a2 b2 h1 h2 h3 h4 x hx hd
    obtain ⟨ω', v1, v2, -, v3⟩ := hgen a1 b1 h1 (h2.trans (h3.trans hOA))
    have h5 : ∀ i, a2 i < b2 i := hbx (h2 (show (fun i => (a1 i + b1 i) / 2) ∈ Bx a1 b1 from
      fun i => ⟨by dsimp only; linarith [h1 i], by dsimp only; linarith [h1 i]⟩))
    obtain ⟨r, y, hy, hy'⟩ := v3 a2 b2 h5 h2 (h3.trans hOA) x hx hd
    have h6 : dM y ∈ H := Submodule.mem_sup_right ⟨y, Wo_mono h3 hy, rfl⟩
    have := H.add_mem h6 (H.smul_mem r (h4 ω' v1 v2))
    rwa [hy', sub_add_cancel] at this
  have hOV : O ⊆ V := by
    refine hOc.subset_of_closure_inter_subset hV ?_ ?_
    · have hc : (fun i => (a i + b i) / 2) ∈ Bx a b := fun i => ⟨by dsimp only; linarith [hab i], by dsimp only; linarith [hab i]⟩
      refine ⟨_, hBO hc, a, b, hc, hBO, fun x hx hd => ?_⟩
      obtain ⟨r, y, hy, hy'⟩ := w4 a b hab subset_rfl hB x hx hd
      exact (hH x).2 ⟨r, y, Wo_mono hBO hy, hy'⟩
    · rintro y ⟨hy, hyO⟩
      obtain ⟨a2, b2, h1, h2, h3⟩ := box_at hO hyO
      obtain ⟨z, hz, a1, b1, h4, h5, h6⟩ := mem_closure_iff.1 hy _ (Bx_open a2 b2) h2
      obtain ⟨a3, b3, h7, h8, h9⟩ := box_at ((Bx_open a1 b1).inter (Bx_open a2 b2)) ⟨h4, hz⟩
      have h10 := (Bx_sub a3 b3).trans h9
      exact ⟨a2, b2, h2, (Bx_sub _ _).trans h3, hstep a3 b3 a2 b2 h7 (h10.trans inter_subset_right) ((Bx_sub _ _).trans h3)
        fun x hx hd => h6 x (Wo_mono (h10.trans inter_subset_left) hx) hd⟩
  refine (hH x).1 (DLd hA H (fun W hW _ x hx hd => T1M hA hW le_rfl hx hd) (fun y hy => ?_) hO hx hd)
  obtain ⟨a', b', h1, h2, h3⟩ := hOV hy.2
  exact ⟨_, Bx_open a' b', h1, fun x hx hd => h3 x (Wo_mono inter_subset_left hx) hd⟩
end H2
end SL

open Set Metric Topology Filter

namespace SL
section I1
variable {R : Type*} [CommRing R]
variable {n k p : ℕ} {A B O O' : Set E3} {f f' : List E3 → R} {g : E3 → E3}

theorem cbox_aux {q q' : E3} (hq : q ≤ q') (S : Finset (Fin 3)) (z : List E3 → R) (hz : z [] = 0)
    (hd : Eqv (k + 2) (PQ q q' S q) (dd z) 0) (h0 : k = 0 → z [q] = 0) :
    ∃ u : List E3 → R, u [] = 0 ∧ Eqv (k + 1) (PQ q q' S q) z (dd u) := by
  classical
  have ht : ∀ u : List E3 → R, u [] = 0 ↔ Tch univ u := by
    intro u
    constructor
    · intro h l hl
      cases l with
      | nil => exact absurd h hl
      | cons x l => exact ⟨x, by simp, mem_univ _⟩
    · intro h; by_contra hc; obtain ⟨x, hx, _⟩ := h [] hc; simp at hx
  induction S using Finset.induction_on with
  | empty =>
    have hA : PQ q q' ∅ q ⊆ {q} := fun x hx => funext fun i => hx.2 i (by simp)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨0, rfl, 1, one_pos, fun l hl hs => ?_⟩
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
      rw [hA (hs.1 x (by simp)), h0 rfl, dd_zero']; rfl
    · have hcp : IsCompact (PQ q q' ∅ q) := PQ_cpt _ _ _ _
      have h1 := Wo_univ hcp (cl (PQ q q' ∅ q) (k + 1) z)
      obtain ⟨z', hz', e⟩ := h1
      have h2 : Zc k (PQ q q' ∅ q) univ z' := Zc_iff.2 ⟨hz', by rw [e, dM_cl, cl_zero]; exact hd⟩
      obtain ⟨u, hu, h3⟩ := pt_van hA hk h2
      exact ⟨u, hu.nil, (cl_eq.1 e).symm.trans h3⟩
  | insert i S hi ih =>
    have e1 : PQ q q' (insert i S) q ∩ {x | x i ≤ q i} = PQ q q' S q := by
      ext x
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; exact le_antisymm h3 (h1.1 j)
        · exact h2 j (by simp [hji, hj])
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun j hj => h2 j fun h => hj (Finset.mem_insert_of_mem h)⟩, (h2 i hi).le⟩
    have e2 : PQ q q' (insert i S) q ∩ {x | x i ≤ q' i} = PQ q q' (insert i S) q :=
      inter_eq_left.2 fun x hx => hx.1.2 i
    obtain ⟨u, hu, h1⟩ := ih (hd.mono (e1 ▸ inter_subset_left))
    obtain ⟨u', hu', h2⟩ := push (i := i) (hq i) (A := PQ q q' (insert i S) q) (C := univ) hd ((ht z).1 hz)
      (fun _ _ _ _ _ => mem_univ _) (by
        rintro x ⟨⟨h1, h1'⟩, h2⟩ s hs
        refine ⟨⟨fun j => ?_, fun j => ?_⟩, fun j hj => ?_⟩
        · by_cases hji : j = i
          · subst hji; rw [ud, Function.update_self]; exact le_min (h1 j) hs.1
          · rw [ud, Function.update_of_ne hji]; exact h1 j
        · by_cases hji : j = i
          · subst hji; rw [ud, Function.update_self]; exact (min_le_left _ _).trans (h1' j)
          · rw [ud, Function.update_of_ne hji]; exact h1' j
        · have hji : j ≠ i := by rintro rfl; exact hj (Finset.mem_insert_self _ _)
          rw [ud, Function.update_of_ne hji]; exact h2 j hj)
      ⟨u, (ht u).1 hu, by rw [e1]; exact h1⟩
    rw [e2] at h2
    exact ⟨u', (ht u').2 hu', h2⟩

theorem cbox {q q' : E3} (hq : q ≤ q') {x : Mo R (Icc q q') (k + 2)} (hd : dM x = 0) : ∃ y, dM y = x := by
  obtain ⟨z, hz, rfl⟩ := Wo_univ isCompact_Icc x
  have hd' : Eqv (k + 1 + 2) (PQ q q' Finset.univ q) (dd z) 0 := by
    rw [PQ_univ]; exact cl_zero.1 hd
  obtain ⟨u, _, h⟩ := cbox_aux hq Finset.univ z hz.nil hd' (fun h => by omega)
  rw [PQ_univ] at h
  exact ⟨cl _ _ u, by rw [dM_cl, cl_eq]; exact h.symm⟩

def cst (r : R) : List E3 → R := fun l => if l = [] then 0 else r

theorem cbox0 {q q' : E3} (hq : q ≤ q') {x : Mo R (Icc q q') 1} (hd : dM x = 0) : ∃ r : R, x = cl _ 1 (cst r) := by
  obtain ⟨z, hz, rfl⟩ := Wo_univ isCompact_Icc x
  have hz' : dM (cl (Icc q q') 1 (z - cst (z [q]))) = 0 := by
    rw [cl_sub, d_sub, hd, zero_sub, neg_eq_zero, dM_cl, cl_zero]
    refine ⟨1, one_pos, fun l hl _ => ?_⟩
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
    simp [dd, cst]
  refine ⟨z [q], ?_⟩
  have hd' : Eqv (0 + 2) (PQ q q' Finset.univ q) (dd (z - cst (z [q]))) 0 := by
    rw [PQ_univ]; exact cl_zero.1 hz'
  obtain ⟨u, hu, h⟩ := cbox_aux hq Finset.univ (z - cst (z [q])) (by simp [cst, hz.nil]) hd'
    (fun h => by simp [cst])
  rw [PQ_univ] at h
  rw [cl_eq]
  obtain ⟨ε, he, h⟩ := h
  refine ⟨ε, he, fun l hl hs => ?_⟩
  have h1 := h l hl hs
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
  simp only [dd, hu, sub_zero, Pi.sub_apply] at h1
  exact sub_eq_zero.1 h1
end I1

section I2
variable {R : Type*} [CommRing R]
variable {n k p : ℕ} {A B O O' : Set E3} {f f' : List E3 → R} {g : E3 → E3}

theorem sat (h : Ac A g) (hp : Op p A g) (hp0 : 0 < p) {U : Set E3} (hU : IsOpen U) (hUi : ∀ x ∈ A, g x ∈ U ↔ x ∈ U)
    {V : Set E3} (hV : IsOpen V) (hVU : V ⊆ U) : ∃ W, IsOpen W ∧ W ⊆ U ∧ ∀ x ∈ A, x ∈ W ↔ ∃ i, g^[i] x ∈ V := by
  have h1 : ∀ i, ∃ W, IsOpen W ∧ g^[i] ⁻¹' V ∩ A = W ∩ A := fun i => (_root_.continuousOn_iff'.1 (h.iter i).cont) V hV
  choose W hW hW' using h1
  refine ⟨(⋃ i, W i) ∩ U, (isOpen_iUnion hW).inter hU, inter_subset_right, fun x hx => ?_⟩
  have h2 : ∀ i, x ∈ W i ↔ g^[i] x ∈ V := fun i => by
    have := Set.ext_iff.1 (hW' i) x
    simpa [hx] using this.symm
  simp only [mem_inter_iff, mem_iUnion, h2]
  exact ⟨fun h => h.1, fun ⟨i, hi⟩ => ⟨⟨i, hi⟩, (iter_mem h hUi i hx).1 (hVU hi)⟩⟩

/-- exactness for invariant cochains -/
def Gd (R : Type*) [CommRing R] (h : Ac A g) (W : Set E3) : Prop :=
  ∀ k, 4 ≤ k → ∀ x ∈ Wo R A W (k + 1), TM h x = x → dM x = 0 → ∃ y ∈ Wo R A W k, TM h y = y ∧ dM y = x

theorem gd_one (h : Ac A g) (hp : Op p A g) (hp0 : 0 < p) {V W : Set E3} (hV : IsOpen V)
    (hW : ∀ x ∈ A, x ∈ W ↔ ∃ i, g^[i] x ∈ V) (hWo : IsOpen W)
    (hf : ∀ x ∈ A, x ∈ V → ∀ i, 0 < i → i < p → g^[i] x ∉ V) : Gd R h W := by
  classical
  intro k hk x hx hT hd
  obtain ⟨f, ⟨C, c1, c2, c3⟩, rfl⟩ := hx
  obtain ⟨D, d1, d2, d3, d4, d5⟩ := hp.orb h hp0 c1
  have hWi : ∀ x ∈ A, g x ∈ W ↔ x ∈ W := by
    intro x hx
    rw [hW x hx, hW _ (h.maps hx)]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i + 1, hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨i + (p - 1), ?_⟩
      rw [← Function.iterate_succ_apply, show (i + (p - 1)).succ = i + p by omega, Function.iterate_add_apply, hp x hx]
      exact hi
  have hDW : D ⊆ W := fun x hx => by
    obtain ⟨h1, i, h2⟩ := (d5 x).1 hx
    exact (iter_mem h hWi i h1).1 (c2 h2)
  -- pieces
  have hD1 : IsCompact (D ∩ V) := by
    have : D ∩ V = D ∩ ⋂ i ∈ Finset.Ico 1 p, (A ∩ g^[i] ⁻¹' Vᶜ) := by
      ext x
      simp only [mem_inter_iff, mem_iInter, Finset.mem_Ico, mem_compl_iff, mem_preimage]
      refine and_congr_right fun hx => ?_
      constructor
      · intro hxV i hi
        exact ⟨d3 hx, hf x (d3 hx) hxV i (by omega) hi.2⟩
      · intro h1
        obtain ⟨i, hi⟩ := (hW x (d3 hx)).1 (hDW hx)
        rw [← hp.md i (d3 hx)] at hi
        rcases Nat.eq_zero_or_pos (i % p) with h2 | h2
        · rw [h2] at hi; exact hi
        · exact absurd hi (h1 (i % p) ⟨h2, Nat.mod_lt _ hp0⟩).2
    rw [this]
    refine d1.inter_right (isClosed_biInter fun i _ => ?_)
    exact (h.iter i).cont.preimage_isClosed_of_isClosed h.cpt.isClosed hV.isClosed_compl
  obtain ⟨η, hη, h4⟩ := cth_small hD1 (d1.diff hV).isClosed.isOpen_compl fun x hx hx' => hx'.2 hx.2
  have hnear : ∀ x ∈ D ∩ V, ∀ y ∈ D, dist y x ≤ η → y ∈ V := fun x hx y hy hxy => by
    by_contra hc
    exact (h4 η le_rfl).2 (mem_cth hx hxy) ⟨hy, hc⟩
  have hfD : ∀ l, (∀ x ∈ l, x ∈ A) → f l ≠ 0 → ∃ x ∈ l, x ∈ D := fun l hl hfl => by
    obtain ⟨x, hx, hxC⟩ := c3 l hfl
    exact ⟨x, hx, d2 ⟨hl x hx, hxC⟩⟩
  have hDi : ∀ i, ∀ x ∈ A, g^[i] x ∈ D ↔ x ∈ D := fun i x hx => iter_mem h d4 i hx
  let f1 : List E3 → R := fun l => if ∃ x ∈ l, x ∈ D ∩ V then f l else 0
  have e1 : cl A (k + 1) f1 ∈ Wo R A V (k + 1) := by
    refine Wo_cl ⟨D ∩ V, hD1, inter_subset_right, fun l hl => ?_⟩
    by_contra hc; exact hl (if_neg hc)
  have e2 : dM (cl A (k + 1) f1) = 0 := by
    rw [dM_cl, cl_zero] at hd ⊢
    obtain ⟨ε, he, hd⟩ := hd
    refine ⟨min ε η, lt_min he hη, fun l hl hs => ?_⟩
    by_cases h5 : ∃ x ∈ l, x ∈ D ∩ V
    · rw [← hd l hl (hs.mono subset_rfl (min_le_left _ _))]
      refine dd_congr fun m hm _ => ?_
      by_cases h6 : ∃ x ∈ m, x ∈ D ∩ V
      · exact if_pos h6
      · refine (if_neg h6).trans ?_
        by_contra h7
        obtain ⟨y, hy, hyD⟩ := hfD m (fun x hx => hs.1 x (hm.subset hx)) (Ne.symm h7)
        obtain ⟨x, hx, hxD⟩ := h5
        exact h6 ⟨y, hy, hyD, hnear x hxD y hyD ((hs.2 y (hm.subset hy) x hx).le.trans (min_le_right _ _))⟩
    · refine (dd_congr (g := 0) fun m hm _ => ?_).trans (by rw [dd_zero'])
      exact if_neg fun ⟨x, hx, hx'⟩ => h5 ⟨x, hm.subset hx, hx'⟩
  have e3 : NM p h (cl A (k + 1) f1) = cl A (k + 1) f := by
    have hTi : ∀ i, Tp h i (cl A (k + 1) f) = cl A (k + 1) f := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Tp_succ, hT, ih]
    have h5 : ∀ i, ∃ ε > 0, ∀ l : List E3, l.length = k + 1 → Sm A ε l → f (l.map g^[i]) = f l := fun i => by
      have := hTi i; rw [Tpow_cl, cl_eq] at this; exact this
    choose ε he h5 using h5
    obtain ⟨ε0, he0, h6⟩ : ∃ ε0 > 0, ∀ i < p, ε0 ≤ ε i := by
      have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.2 hp0⟩
      exact ⟨(Finset.range p).inf' hne ε, (Finset.lt_inf'_iff hne).2 fun i _ => he i, fun i hi => Finset.inf'_le _ (Finset.mem_range.2 hi)⟩
    obtain ⟨δ, hδ, h7⟩ := h.unifp hp hp0 hη
    rw [N_ap]
    simp only [Tpow_cl]
    rw [show (∑ i ∈ Finset.range p, cl A (k + 1) (pb g^[i] f1)) = cl A (k + 1) (∑ i ∈ Finset.range p, pb g^[i] f1) from
      (map_sum (nul R A (k + 1)).mkQ _ _).symm, cl_eq]
    refine ⟨min ε0 δ, lt_min he0 hδ, fun l hl hs => ?_⟩
    rw [Finset.sum_apply]
    have hs1 : ∀ i < p, f (l.map g^[i]) = f l := fun i hi =>
      h5 i l hl (hs.mono subset_rfl ((min_le_left _ _).trans (h6 i hi)))
    by_cases h8 : ∃ x ∈ l, x ∈ D
    · obtain ⟨x, hx, hxD⟩ := h8
      have hxA := d3 hxD
      obtain ⟨i0, hi0⟩ := (hW x hxA).1 (hDW hxD)
      rw [← hp.md i0 hxA] at hi0
      set j := i0 % p with hj
      have hjp : j < p := Nat.mod_lt _ hp0
      have hfree : ∀ a b, a < b → b < p → g^[a] x ∈ V → g^[b] x ∈ V → False := by
        intro a b hab hb h1 h2
        refine hf _ ((h.iter a).maps hxA) h1 (b - a) (by omega) (by omega) ?_
        rw [← Function.iterate_add_apply, show b - a + a = b by omega]; exact h2
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hjp), pb_apply]
      · rw [← hs1 j hjp]
        exact if_pos ⟨_, List.mem_map_of_mem hx, (hDi j x hxA).2 hxD, hi0⟩
      · intro i hi hij
        rw [Finset.mem_range] at hi
        refine if_neg ?_
        rintro ⟨y', hy', hyD, hyV⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
        have h9 : g^[i] x ∈ V := hnear _ ⟨hyD, hyV⟩ _ ((hDi i x hxA).2 hxD)
          (h7 i x hxA y (hs.1 y hy) ((hs.2 x hx y hy).trans_le (min_le_right _ _))).le
        rcases lt_or_gt_of_ne hij with h10 | h10
        · exact hfree i j h10 hjp h9 hi0
        · exact hfree j i h10 hi hi0 h9
    · have h9 : f l = 0 := by
        by_contra hc; exact h8 (hfD l hs.1 hc)
      rw [h9]
      refine Finset.sum_eq_zero fun i _ => if_neg ?_
      rintro ⟨y', hy', hyD, hyV⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
      exact h8 ⟨y, hy, (hDi i y (hs.1 y hy)).1 hyD⟩
  obtain ⟨w, hw, hw'⟩ := T1M h.cpt hV hk e1 e2
  refine ⟨NM p h w, Wo_N p h (fun x hx i _ hi => (hW x hx).2 ⟨i, hi⟩) hw, ?_, by rw [← N_d, hw', e3]⟩
  have := DN h hp w
  rw [D_ap, sub_eq_zero] at this; exact this.symm

theorem invT [hpp : Fact p.Prime] (h : Ac A g) (hp : Op p A g) {U : Set E3} (hU : IsOpen U)
    (hUi : ∀ x ∈ A, g x ∈ U ↔ x ∈ U) (hUF : ∀ x ∈ A, x ∈ U → g x ≠ x) : Gd R h U := by
  have hp0 : 0 < p := hpp.1.pos
  intro k hk x hx hT hd
  have hx0 := hx
  obtain ⟨f, ⟨C, c1, c2, c3⟩, rfl⟩ := hx
  have key : ∃ W, IsOpen W ∧ A ∩ C ⊆ W ∧ W ⊆ U ∧ (∀ x ∈ A, g x ∈ W ↔ x ∈ W) ∧
      ∀ W', IsOpen W' → (∀ x ∈ A, g x ∈ W' ↔ x ∈ W') → Gd R h (W ∩ W') := by
    refine (h.cpt.inter_right c1.isClosed).induction_on (p := fun s => ∃ W, IsOpen W ∧ s ⊆ W ∧ W ⊆ U ∧
      (∀ x ∈ A, g x ∈ W ↔ x ∈ W) ∧ ∀ W', IsOpen W' → (∀ x ∈ A, g x ∈ W' ↔ x ∈ W') → Gd R h (W ∩ W')) ?_ ?_ ?_ ?_
    · refine ⟨∅, isOpen_empty, subset_rfl, empty_subset _, fun x _ => Iff.rfl, fun W' _ _ k _ x hx _ _ => ⟨0, Submodule.zero_mem _, T_0 h, ?_⟩⟩
      obtain ⟨f, ⟨C, _, c2, c3⟩, rfl⟩ := hx
      have : f = 0 := by
        funext l; by_contra hc
        obtain ⟨x, _, hx⟩ := c3 l hc
        exact (c2 hx).1
      rw [this, cl_0, d_0]
    · rintro s t hst ⟨W, a1, a2, a3⟩; exact ⟨W, a1, hst.trans a2, a3⟩
    · rintro s t ⟨W1, a1, a2, a3, a4, a5⟩ ⟨W2, b1, b2, b3, b4, b5⟩
      refine ⟨W1 ∪ W2, a1.union b1, union_subset_union a2 b2, union_subset a3 b3,
        fun x hx => or_congr (a4 x hx) (b4 x hx), fun W' w1 w2 k hk x hx hT hd => ?_⟩
      have e0 : (W1 ∪ W2) ∩ W' = W1 ∩ W' ∪ W2 ∩ W' := union_inter_distrib_right _ _ _
      rw [e0] at hx ⊢
      obtain ⟨x1, hx1, x2, hx2, t1, t2, rfl⟩ := supWi h hp hp0 (a1.inter w1) (b1.inter w1)
        (fun x hx => and_congr (a4 x hx) (w2 x hx)) hx hT
      rw [d_add] at hd
      have h1 : dM x1 ∈ Wo R A (W2 ∩ W') (k + 1 + 1) := by
        rw [eq_neg_of_add_eq_zero_left hd]; exact Submodule.neg_mem _ (Wo_d hx2)
      have h2 : dM x1 ∈ Wo R A (W1 ∩ (W2 ∩ W')) (k + 1 + 1) :=
        Wo_mono (show W1 ∩ W' ∩ (W2 ∩ W') ⊆ W1 ∩ (W2 ∩ W') from fun x hx => ⟨hx.1.1, hx.2⟩) (infW (b1.inter w1) (Wo_d hx1) h1)
      obtain ⟨y, hy, ty, hy'⟩ := a5 (W2 ∩ W') (b1.inter w1) (fun x hx => and_congr (b4 x hx) (w2 x hx)) (k + 1) (by omega) _ h2
        (by rw [T_d, t1]) (d_d _)
      obtain ⟨y1, hy1, ty1, hy1'⟩ := a5 W' w1 w2 k hk (x1 - y)
        (Submodule.sub_mem _ hx1 (Wo_mono (inter_subset_inter_right _ inter_subset_right) hy)) (by rw [T_sub, t1, ty]) (by rw [d_sub, hy', sub_self])
      obtain ⟨y2, hy2, ty2, hy2'⟩ := b5 W' w1 w2 k hk (x2 + y)
        (Submodule.add_mem _ hx2 (Wo_mono inter_subset_right hy)) (by rw [T_add, t2, ty])
        (by rw [d_add, hy']; exact (add_comm _ _).trans hd)
      exact ⟨y1 + y2, Submodule.add_mem _ (Wo_mono subset_union_left hy1) (Wo_mono subset_union_right hy2),
        by rw [T_add, ty1, ty2], by rw [d_add, hy1', hy2']; abel⟩
    · intro y hy
      -- a free neighbourhood
      have hyU := c2 hy.2
      have hne : ∀ i, 0 < i → i < p → g^[i] y ≠ y := by
        intro i hi hip hc
        have h1 : Function.IsPeriodicPt g i y := hc
        have h2 : Function.IsPeriodicPt g p y := hp y hy.1
        have h3 := h1.gcd h2
        rw [Nat.gcd_comm, Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd hpp.1).2 fun hdv => absurd (Nat.le_of_dvd hi hdv) (by omega))] at h3
        exact hUF y hy.1 hyU h3
      have h1 : ∀ i, 0 < i → i < p → ∃ V, IsOpen V ∧ y ∈ V ∧ ∀ x ∈ A, x ∈ V → g^[i] x ∉ V := by
        intro i hi hip
        obtain ⟨V1, V2, v1, v2, v3, v4, v5⟩ := t2_separation (hne i hi hip)
        have h2 : g^[i] ⁻¹' V1 ∈ 𝓝[A] y := ((h.iter i).cont y hy.1) (v1.mem_nhds v3)
        obtain ⟨V3, w1, w2, w3⟩ := mem_nhdsWithin.1 h2
        exact ⟨V3 ∩ V2, w1.inter v2, ⟨w2, v4⟩, fun x hx hx' hx'' => disjoint_left.1 v5 (w3 ⟨hx'.1, hx⟩) hx''.2⟩
      choose! V v1 v2 v3 using h1
      let V0 := (⋂ i ∈ Finset.Ico 1 p, V i) ∩ U
      have hV0 : IsOpen V0 := (isOpen_biInter_finset fun i hi => by
        rw [Finset.mem_Ico] at hi; exact v1 i hi.1 hi.2).inter hU
      have hyV0 : y ∈ V0 := ⟨mem_iInter₂.2 fun i hi => by
        rw [Finset.mem_Ico] at hi; exact v2 i hi.1 hi.2, hyU⟩
      have hV0f : ∀ x ∈ A, x ∈ V0 → ∀ i, 0 < i → i < p → g^[i] x ∉ V0 := fun x hx hxV i hi hip hc =>
        v3 i hi hip x hx (mem_iInter₂.1 hxV.1 i (Finset.mem_Ico.2 ⟨hi, hip⟩)) (mem_iInter₂.1 hc.1 i (Finset.mem_Ico.2 ⟨hi, hip⟩))
      obtain ⟨W, a1, a2, a3⟩ := sat h hp hp0 hU hUi hV0 inter_subset_right
      have hyW : y ∈ W := (a3 y hy.1).2 ⟨0, hyV0⟩
      have hWi : ∀ x ∈ A, g x ∈ W ↔ x ∈ W := by
        intro x hx
        rw [a3 x hx, a3 _ (h.maps hx)]
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i + 1, hi⟩
        · rintro ⟨i, hi⟩
          refine ⟨i + (p - 1), ?_⟩
          rw [← Function.iterate_succ_apply, show (i + (p - 1)).succ = i + p by omega, Function.iterate_add_apply, hp x hx]
          exact hi
      refine ⟨W, mem_nhdsWithin_of_mem_nhds (a1.mem_nhds hyW), W, a1, subset_rfl, a2, hWi, fun W' w1 w2 => ?_⟩
      refine gd_one h hp hp0 (hV0.inter w1) (fun x hx => ?_) (a1.inter w1) fun x hx hxV i hi hip hc =>
        hV0f x hx hxV.1 i hi hip hc.1
      rw [mem_inter_iff, a3 x hx]
      constructor
      · rintro ⟨⟨i, hi⟩, h3⟩; exact ⟨i, hi, (iter_mem h w2 i hx).2 h3⟩
      · rintro ⟨i, hi, h3⟩; exact ⟨⟨i, hi⟩, (iter_mem h w2 i hx).1 h3⟩
  obtain ⟨W, a1, a2, a3, a4, a5⟩ := key
  have h1 : cl A (k + 1) f ∈ Wo R A (W ∩ univ) (k + 1) := by
    refine Wo_mk ⟨A ∩ C, h.cpt.inter_right c1.isClosed, by rw [inter_univ]; exact a2, fun l hl hf => ?_⟩
    obtain ⟨x, hx, hxC⟩ := c3 l hf
    exact ⟨x, hx, hl x hx, hxC⟩
  obtain ⟨y, hy, ty, hy'⟩ := a5 univ isOpen_univ (fun _ _ => Iff.rfl) k hk _ h1 hT hd
  exact ⟨y, Wo_mono (inter_subset_left.trans a3) hy, ty, hy'⟩
end I2
end SL

open Set Metric Topology Filter

namespace SL
section J1
variable {R : Type*} [CommRing R]
variable {n k p : ℕ} {A B O O' F : Set E3} {f f' : List E3 → R} {g : E3 → E3}

def Rh (b : Bool) (p : ℕ) (h : Ac A g) (x : Mo R A n) : Mo R A n := if b then NM p h x else DM h x

theorem Rh_sub (b : Bool) (h : Ac A g) (x y : Mo R A n) : Rh b p h (x - y) = Rh b p h x - Rh b p h y := by
  cases b
  · exact D_sub h x y
  · exact N_sub p h x y
theorem Rh_d (b : Bool) (h : Ac A g) (x : Mo R A n) : Rh b p h (dM x) = dM (Rh b p h x) := by
  cases b
  · exact D_d h x
  · exact N_d p h x
theorem Rh_rs (b : Bool) (h : Ac A g) (h' : Ac B g) (hB : B ⊆ A) (x : Mo R A n) :
    rsM hB (Rh b p h x) = Rh b p h' (rsM hB x) := by
  cases b
  · exact rs_D h h' hB x
  · exact rs_N p h h' hB x
theorem Rh_c (b : Bool) (h : Ac A g) (hp : Op p A g) (x : Mo R A n) : Rh b p h (Rh (!b) p h x) = 0 := by
  cases b
  · exact DN h hp x
  · exact ND h hp x
theorem Rh_core [hpp : Fact p.Prime] (b : Bool) (h : Ac A g) (hp : Op p A g) (hF : ∀ x ∈ A, x ∈ F ↔ g x = x)
    (hO : ∀ x ∈ A, g x ∈ O ↔ x ∈ O) {x : Mo R A n} (hx : x ∈ Wo R A (O \ F) n) (h0 : Rh b p h x = 0) :
    ∃ c ∈ Wo R A (O \ F) n, x = Rh (!b) p h c := by
  have h1 := free_core h hp hF hO hx
  cases b
  · exact h1.2 h0
  · exact h1.1 h0

theorem T_eq_of_D (h : Ac A g) {x : Mo R A n} : DM h x = 0 ↔ TM h x = x := by
  rw [D_ap, sub_eq_zero, eq_comm]

/-- shrinking invariant compact sets interleaved with boxes -/
structure Tw (p : ℕ) (g : E3 → E3) (A : ℕ → Set E3) : Prop where
  ac : ∀ j, Ac (A j) g
  op : Op p (A 0) g
  bx : ∀ j, ∃ q q', q ≤ q' ∧ A (j + 1) ⊆ Icc q q' ∧ Icc q q' ⊆ A j

variable {A : ℕ → Set E3}
theorem Tw.anti (T : Tw p g A) : Antitone A := antitone_nat_of_succ_le fun j => by
  obtain ⟨q, q', _, h1, h2⟩ := T.bx j; exact h1.trans h2
theorem Tw.op' (T : Tw p g A) (j : ℕ) : Op p (A j) g := fun x hx => T.op x (T.anti (Nat.zero_le j) hx)

theorem Tw.box (T : Tw p g A) (j : ℕ) {x : Mo R (A j) (k + 2)} (hd : dM x = 0) :
    ∃ y : Mo R (A (j + 1)) (k + 1), dM y = rsM (T.anti (Nat.le_succ j)) x := by
  obtain ⟨q, q', hq, h1, h2⟩ := T.bx j
  obtain ⟨y, hy⟩ := cbox hq (x := rsM h2 x) (by rw [← rs_d, hd, rs_0])
  exact ⟨rsM h1 y, by rw [← rs_d, hy, rs_rs]⟩

theorem Tw.box0 (T : Tw p g A) (j : ℕ) {x : Mo R (A j) 1} (hd : dM x = 0) :
    ∃ r : R, rsM (T.anti (Nat.le_succ j)) x = cl _ 1 (cst r) := by
  obtain ⟨q, q', hq, h1, h2⟩ := T.bx j
  obtain ⟨r, hr⟩ := cbox0 hq (x := rsM h2 x) (by rw [← rs_d, hd, rs_0])
  exact ⟨r, by rw [← rs_rs h2 h1, hr]; rfl⟩

theorem Rh_cst {A : Set E3} (hp0 : (p : R) = 0) (b : Bool) (h : Ac A g) (r : R) : Rh b p h (cl A 1 (cst r)) = 0 := by
  have h1 : TM h (cl A 1 (cst r)) = cl A 1 (cst r) := by
    rw [T_cl]; congr 1; funext l; simp [pb_apply, cst]
  cases b
  · exact (T_eq_of_D h).2 h1
  · change NM p h _ = 0
    rw [N_fix p h h1, hp0, zero_smul]

theorem Tw.desc [hpp : Fact p.Prime] (T : Tw p g A) (hFc : IsClosed F) (hF : ∀ x ∈ A 0, x ∈ F ↔ g x = x) (j m : ℕ) :
    ∀ k, 3 ≤ k + m → ∃ j', ∃ hj : j ≤ j', ∀ (b : Bool), ∀ c ∈ Wo R (A j) (univ \ F) (k + 2), dM (Rh b p (T.ac j) c) = 0 →
      ∃ u : Mo R (A j') (k + 1), rsM (T.anti hj) (Rh b p (T.ac j) c) = dM (Rh b p (T.ac j') u) := by
  have hF' : ∀ x ∈ A j, x ∈ F ↔ g x = x := fun x hx => hF x (T.anti (Nat.zero_le j) hx)
  have hU : IsOpen (univ \ F : Set E3) := isOpen_univ.sdiff hFc
  have hFi : ∀ x ∈ A j, g x ∈ F ↔ x ∈ F := by
    intro x hx
    rw [hF' x hx, hF' _ ((T.ac j).maps hx)]
    constructor
    · intro h1
      have h2 : ∀ i, g^[i] (g x) = g x := fun i => Function.iterate_fixed h1 i
      have h3 := h2 (p - 1)
      have h4 := hpp.1.pos
      rw [← Function.iterate_succ_apply, show (p - 1).succ = p by omega, T.op' j x hx] at h3
      exact h3.symm
    · intro h1; rw [h1, h1]
  have hG : Gd R (T.ac j) (univ \ F) := invT (T.ac j) (T.op' j) hU
    (fun x hx => and_congr (by simp) (not_congr (hFi x hx))) fun x hx hx' h => hx'.2 ((hF' x hx).2 h)
  have hinv : ∀ {n} (x : Mo R (A j) n), TM (T.ac j) (NM p (T.ac j) x) = NM p (T.ac j) x := fun x =>
    (T_eq_of_D _).1 (DN _ (T.op' j) x)
  have hWN : ∀ b, ∀ {n} {x : Mo R (A j) n}, x ∈ Wo R (A j) (univ \ F) n → Rh b p (T.ac j) x ∈ Wo R (A j) (univ \ F) n := by
    intro b n x hx
    cases b
    · exact Wo_D (O' := univ \ F) _ subset_rfl (fun x hx h => ⟨mem_univ _, fun h' => h.2 ((hFi x hx).2 h')⟩) hx
    · refine Wo_N (O' := univ \ F) p _ (fun x hx i _ h => ⟨mem_univ _, fun h' => h.2 ((iter_mem (T.ac j) hFi i hx).2 h')⟩) hx
  induction m with
  | zero =>
    intro k hk
    refine ⟨j, le_rfl, fun b c hc hd => ?_⟩
    have key : ∀ {n}, 5 ≤ n + 1 → ∀ z ∈ Wo R (A j) (univ \ F) (n + 1), DM (T.ac j) z = 0 → dM z = 0 →
        ∃ v ∈ Wo R (A j) (univ \ F) n, z = dM (NM p (T.ac j) v) := by
      intro n hn z hz h1 h2
      obtain ⟨v, hv, tv, hv'⟩ := hG n (by omega) z hz ((T_eq_of_D _).1 h1) h2
      obtain ⟨w, hw, hw'⟩ := Rh_core false (T.ac j) (T.op' j) hF' (O := univ) (by simp) hv ((T_eq_of_D _).2 tv)
      exact ⟨w, hw, by rw [← hv', hw']; rfl⟩
    cases b
    · obtain ⟨v, hv, hv'⟩ := key (n := k + 2) (by omega) (dM c) (Wo_d hc) (by rw [D_d]; exact hd) (d_d c)
      obtain ⟨y, hy, hy'⟩ := T1M (k := k + 1) (T.ac j).cpt hU (by omega) (x := c - NM p (T.ac j) v)
        (Submodule.sub_mem _ hc (hWN true hv)) (by rw [d_sub, hv', sub_self])
      refine ⟨y, ?_⟩
      have h1 : Rh false p (T.ac j) (c - NM p (T.ac j) v) = Rh false p (T.ac j) c := by
        rw [Rh_sub]; exact (congrArg _ (DN _ (T.op' j) v)).trans (sub_zero _)
      rw [← h1, ← hy', Rh_d]
      obtain ⟨u, hu⟩ := cl_surj (dM (Rh false p (T.ac j) y)); rw [← hu, rs_cl]
    · obtain ⟨v, hv, hv'⟩ := key (n := k + 1) (by omega) _ (hWN true hc) (DN _ (T.op' j) c) hd
      refine ⟨v, ?_⟩
      rw [hv']
      obtain ⟨u, hu⟩ := cl_surj (dM (NM p (T.ac j) v)); rw [← hu, rs_cl]; exact hu
  | succ m ih =>
    intro k hk
    obtain ⟨j1, hj, h1⟩ := ih (k + 1) (by omega)
    refine ⟨j1 + 1, hj.trans (Nat.le_succ _), fun b c hc hd => ?_⟩
    obtain ⟨c', hc', e⟩ := Rh_core b (T.ac j) (T.op' j) hF' (O := univ) (by simp) (Wo_d hc) (by rw [Rh_d]; exact hd)
    obtain ⟨u, hu⟩ := h1 (!b) c' hc' (by rw [← e, d_d])
    obtain ⟨w, hw⟩ := T.box j1 (x := rsM (T.anti hj) c - Rh (!b) p (T.ac j1) u) (by rw [d_sub, ← rs_d, e, hu, sub_self])
    refine ⟨w, ?_⟩
    rw [← Rh_d, hw, ← Rh_rs b (T.ac j1), Rh_sub, Rh_c b _ (T.op' j1), sub_zero, ← Rh_rs b (T.ac j), rs_rs]

theorem Tw.desc0 [hpp : Fact p.Prime] (T : Tw p g A) (hR : (p : R) = 0) (hFc : IsClosed F) (hF : ∀ x ∈ A 0, x ∈ F ↔ g x = x) :
    ∃ j', ∀ (b : Bool), ∀ c ∈ Wo R (A 0) (univ \ F) 1, dM (Rh b p (T.ac 0) c) = 0 →
      rsM (T.anti (Nat.zero_le j')) (Rh b p (T.ac 0) c) = 0 := by
  obtain ⟨j1, hj, h1⟩ := T.desc (R := R) hFc hF 0 3 0 (by omega)
  refine ⟨j1 + 1, fun b c hc hd => ?_⟩
  obtain ⟨c', hc', e⟩ := Rh_core b (T.ac 0) (T.op' 0) hF (O := univ) (by simp) (Wo_d hc) (by rw [Rh_d]; exact hd)
  obtain ⟨u, hu⟩ := h1 (!b) c' hc' (by rw [← e, d_d])
  obtain ⟨r, hr⟩ := T.box0 j1 (x := rsM (T.anti hj) c - Rh (!b) p (T.ac j1) u) (by rw [d_sub, ← rs_d, e, hu, sub_self])
  have h2 := Rh_cst hR b (T.ac (j1 + 1)) r
  rw [← hr, ← Rh_rs b (T.ac j1), Rh_sub, Rh_c b _ (T.op' j1), sub_zero, ← Rh_rs b (T.ac 0), rs_rs] at h2
  exact h2

/-- a fixed point -/
theorem Tw.fixed [hpp : Fact p.Prime] (T : Tw p g A) (hne : ∀ j, (A j).Nonempty) : ∃ x ∈ A 0, g x = x := by
  by_contra hc
  push Not at hc
  have hF : ∀ x ∈ A 0, x ∈ (∅ : Set E3) ↔ g x = x := fun x hx => by simp [hc x hx]
  obtain ⟨j, hj⟩ := T.desc0 (R := ZMod p) (by simp) isClosed_empty hF
  have h1 : cl (A 0) 1 (cst (1 : ZMod p)) ∈ Wo (ZMod p) (A 0) (univ \ ∅) 1 := by
    rw [diff_empty]; exact Wo_univ (T.ac 0).cpt _
  obtain ⟨c, hc1, e⟩ := Rh_core false (T.ac 0) (T.op' 0) hF (O := univ) (by simp) h1 (Rh_cst (by simp) false _ _)
  have h2 := hj true c hc1 (by
    rw [show Rh true p (T.ac 0) c = _ from e.symm, dM_cl, cl_zero]
    refine ⟨1, one_pos, fun l hl _ => ?_⟩
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
    simp [dd, cst])
  rw [show Rh true p (T.ac 0) c = _ from e.symm, rs_cl, cl_zero] at h2
  obtain ⟨ε, he, h2⟩ := h2
  obtain ⟨x, hx⟩ := hne j
  have h3 := h2 [x] rfl ⟨by simpa using hx, by simpa using he⟩
  simp [cst] at h3

theorem Tw.fixcls [hpp : Fact p.Prime] (T : Tw p g A) (hR : (p : R) = 0) (hFA : F ⊆ A 0) (hFc : IsClosed F)
    (hF : ∀ x ∈ A 0, x ∈ F ↔ g x = x) (k : ℕ) :
    ∃ j', ∀ f : Mo R F (k + 1), dM f = 0 → ∃ y : Mo R (A j') (k + 1), dM y = 0 ∧
      rsM (inter_subset_left : F ∩ A j' ⊆ F) f = rsM (inter_subset_right : F ∩ A j' ⊆ A j') y := by
  obtain ⟨j, hj, h1⟩ := T.desc (R := R) hFc hF 0 3 k (by omega)
  refine ⟨j, fun f hf => ?_⟩
  have hFk : IsCompact F := (T.ac 0).cpt.of_isClosed_subset hFc hFA
  obtain ⟨y, hy, ty, ry, dy⟩ := exti (T.ac 0) T.op hpp.1.pos hFA (fun x hx => (hF x (hFA hx)).1 hx) isOpen_univ
    (Wo_univ hFk f) hf
  obtain ⟨c, hc, e⟩ := Rh_core false (T.ac 0) (T.op' 0) hF (O := univ) (by simp) dy
    ((T_eq_of_D _).2 (by rw [T_d, ty]))
  obtain ⟨u, hu⟩ := h1 true c hc (by rw [show Rh true p (T.ac 0) c = _ from e.symm, d_d])
  rw [show Rh true p (T.ac 0) c = _ from e.symm] at hu
  refine ⟨rsM (T.anti hj) y - NM p (T.ac j) u, by rw [d_sub, ← rs_d, hu]; exact sub_self _, ?_⟩
  have h2 : Ac (F ∩ A j) g := by
    refine ⟨(T.ac j).cpt.inter_left hFc, fun x hx => ?_, (T.ac j).cont.mono inter_subset_right⟩
    rw [(hF x (hFA hx.1)).1 hx.1]; exact hx
  have h3 : rsM (inter_subset_right : F ∩ A j ⊆ A j) (NM p (T.ac j) u) = 0 := by
    rw [rs_N p (T.ac j) h2, N_fix p h2 (T_fix h2 (fun x hx => (hF x (hFA hx.1)).1 hx.1) _), hR, zero_smul]
  rw [rs_sub, h3, sub_zero, rs_rs, ← ry, rs_rs]
end J1
end SL

open Set Metric Topology Filter

namespace SL
section K1
variable {E R : Type*} [CommRing R] [MetricSpace E] [ProperSpace E]
variable {n k p : ℕ} {A B O O' F : Set E} {f f' : List E → R} {g : E → E}

theorem fixc (h : Ac A g) : IsClosed {x | x ∈ A ∧ g x = x} := by
  have : {x | x ∈ A ∧ g x = x} = A ∩ (fun x => (g x, x)) ⁻¹' (diagonal E) := by ext x; simp
  rw [this]
  exact (h.cont.prodMk continuousOn_id).preimage_isClosed_of_isClosed h.cpt.isClosed isClosed_diagonal

/-- equivariant retraction near the fixed set -/
theorem eqnr (h : Ac A g) (hp : Op p A g) (hp0 : 0 < p) (hFA : F ⊆ A) (hF : ∀ x ∈ F, g x = x) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ φ : E → E, ∃ η > 0, (∀ x ∈ A, φ x ∈ A) ∧ (∀ x ∉ A, φ x = x) ∧ (∀ x, dist x (φ x) < δ) ∧
      (∀ x ∈ A, φ (g x) = g (φ x)) ∧ ∀ x ∈ A, x ∈ thickening η F → φ x ∈ F := by
  classical
  obtain ⟨η, hη, h2⟩ := h.unifp hp hp0 hδ0
  let P : E → E → Prop := fun x y => y ∈ F ∧ ∃ i, dist (g^[i] x) y < η
  have hPd : ∀ x ∈ A, ∀ y, P x y → dist x y < δ := by
    rintro x hx y ⟨hy, i, hi⟩
    rw [← hp.md i hx] at hi
    have h3 := h2 (p - i % p) _ ((h.iter _).maps hx) y (hFA hy) hi
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt _ hp0).le, hp x hx,
      Function.iterate_fixed (hF y hy)] at h3
  have hPg : ∀ x ∈ A, P (g x) = P x := by
    intro x hx; funext y; apply propext; constructor
    · rintro ⟨hy, i, hi⟩; exact ⟨hy, i + 1, hi⟩
    · rintro ⟨hy, i, hi⟩
      refine ⟨hy, i + (p - 1), ?_⟩
      rw [← Function.iterate_succ_apply, show (i + (p - 1)).succ = i + p by omega, Function.iterate_add_apply, hp x hx]
      exact hi
  let φ : E → E := fun x => if x ∈ A then (if h : ∃ y, P x y then h.choose else x) else x
  have hφ : ∀ x ∈ A, (∃ y, P x y) → φ x ∈ F ∧ dist x (φ x) < δ := by
    intro x hx h3
    have h4 : φ x = h3.choose := by simp only [φ, hx, if_true, h3, dif_pos]
    rw [h4]; exact ⟨h3.choose_spec.1, hPd x hx _ h3.choose_spec⟩
  have hφ' : ∀ x ∈ A, ¬ (∃ y, P x y) → φ x = x := by
    intro x hx h3
    simp only [φ, hx, if_true, h3, dif_neg, not_false_iff]
  refine ⟨φ, η, hη, fun x hx => ?_, fun x hx => if_neg hx, fun x => ?_, fun x hx => ?_, fun x hx hxt => ?_⟩
  · by_cases h3 : ∃ y, P x y
    · exact hFA (hφ x hx h3).1
    · rwa [hφ' x hx h3]
  · by_cases hx : x ∈ A
    · by_cases h3 : ∃ y, P x y
      · exact (hφ x hx h3).2
      · rw [hφ' x hx h3]; simpa using hδ0
    · rw [show φ x = x from if_neg hx]; simpa using hδ0
  · by_cases h3 : ∃ y, P x y
    · rw [hF _ (hφ x hx h3).1]
      have h5 : ∃ y, P (g x) y := by rwa [hPg x hx]
      have h6 := h.maps hx
      simp only [φ, hx, h6, if_true, h3, h5, dif_pos]
      congr 1; exact hPg x hx
    · rw [hφ' x hx h3, hφ' _ (h.maps hx) (by rwa [hPg x hx])]
  · obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hxt
    exact (hφ x hx ⟨y, hy, 0, hxy⟩).1

/-- equivariant exactness of the pair -/
theorem relBi (h : Ac A g) (hp : Op p A g) (hp0 : 0 < p) (hFA : F ⊆ A) (hF : ∀ x ∈ F, g x = x) (hO : IsOpen O) (hFc : IsClosed F)
    {x : Mo R A (n + 1)} {y : Mo R A n} (hx : x ∈ Wo R A (O \ F) (n + 1)) (hy : y ∈ Wo R A O n) (hd : dM y = x)
    (hr : rsM hFA y = 0) (hT : TM h y = y) : ∃ y' ∈ Wo R A (O \ F) n, dM y' = x ∧ TM h y' = y' := by
  classical
  have hTx : TM h x = x := by rw [← hd, T_d, hT]
  obtain ⟨ζ, hζ, rfl⟩ := hx
  obtain ⟨u, hu, rfl⟩ := hy
  rw [dM_cl, cl_eq] at hd
  rw [rs_cl, cl_zero] at hr
  rw [T_cl, cl_eq] at hT hTx
  have hO' : IsOpen (O \ F) := hO.sdiff hFc
  obtain ⟨η1, b1, c1⟩ := hu.pb_near hO
  obtain ⟨η2, b2, c2⟩ := hζ.pb_near hO'
  have hcl : Eqv (n + 2) A (dd ζ) 0 := by have := hd.symm.dd; rwa [dd_dd'] at this
  obtain ⟨ε, he, hcl⟩ := hcl
  obtain ⟨ε1, he1, h1⟩ := hd
  obtain ⟨ε2, he2, h2⟩ := hr
  obtain ⟨ε3, he3, h3⟩ := hT
  obtain ⟨ε4, he4, h4⟩ := hTx
  obtain ⟨η, hη, hle⟩ : ∃ η > 0, ∀ a ∈ ({η1, η2, ε / 4, ε1 / 4, ε2 / 4, ε3 / 4, ε4 / 4} : Finset ℝ), η ≤ a := by
    have hne : ({η1, η2, ε / 4, ε1 / 4, ε2 / 4, ε3 / 4, ε4 / 4} : Finset ℝ).Nonempty := ⟨η1, by simp⟩
    refine ⟨Finset.min' _ hne, ?_, fun a ha => Finset.min'_le _ _ ha⟩
    have := Finset.min'_mem _ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h | h | h | h <;> rw [h] <;> positivity
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hle
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hle
  obtain ⟨φ, r, hr0, p1, p2, hd, p4, p5⟩ := eqnr h hp hp0 hFA hF hη
  obtain ⟨f', hf', hf2, -⟩ := trA (n := n) (A := A) (A0 := F) (O := O) (c1 φ fun x => (hd x).le.trans l1).1
    (half_pos hr0) (lt_min (half_pos hr0) hη) (by
      rintro l hl hs ⟨x, hx, hxt⟩
      have hall : ∀ y ∈ l, φ y ∈ F := by
        intro y hy
        refine p5 y (hs.1 y hy) ?_
        rw [mem_thickening_iff] at hxt ⊢
        obtain ⟨a, ha, hxa⟩ := hxt
        exact ⟨a, ha, by have := dist_triangle y x a; have := (hs.2 y hy x hx).trans_le (min_le_left _ _); linarith⟩
      have := h2 (l.map φ) (by simp [hl]) ((sm_map (hs.mono subset_rfl (min_le_right _ _)) hall hd).mono subset_rfl (by linarith))
      rw [pb_apply]; simpa using this)
  refine ⟨cl A n (f' - pr φ ζ), Wo_cl (hf'.sub (c2 φ fun x => (hd x).le.trans l2).2), ?_, ?_⟩
  · rw [dM_cl, cl_eq, dd_sub']
    have e1 : Eqv (n + 1) A ζ (dd (pb φ u) - dd (pr φ ζ)) := by
      refine ⟨η, hη, fun l hl hs => ?_⟩
      rw [hom (B := A) (ε := ε) (δ := η) (η := η) hcl subset_rfl p1
        (fun x _ => (hd x).le) (by linarith) hη.le hl hs]
      simp only [Pi.sub_apply]
      congr 1
      rw [dd_pb]
      exact (h1 _ (by simp [hl]) ((sm_map hs (fun x hx => p1 x (hs.1 x hx)) hd).mono subset_rfl (by linarith))).symm
    exact (e1.trans (hf2.symm.dd.sub Eqv.rfl')).symm
  · rw [cl_sub, T_sub]
    congr 1
    · rw [cl_eq.2 hf2, T_cl, cl_eq]
      refine ⟨η, hη, fun l hl hs => ?_⟩
      have e1 : (l.map g).map φ = (l.map φ).map g := by
        rw [List.map_map, List.map_map]; exact List.map_congr_left fun x hx => p4 x (hs.1 x hx)
      rw [pb_apply, pb_apply, pb_apply, e1]
      exact h3 _ (by simp [hl]) ((sm_map hs (fun x hx => p1 x (hs.1 x hx)) hd).mono subset_rfl (by linarith))
    · rw [T_cl, cl_eq]
      refine ⟨η, hη, fun l hl hs => ?_⟩
      let g' : E → E := fun x => if x ∈ A then g x else x
      have hg' : ∀ m : List E, (∀ x ∈ m, x ∈ A) → m.map g' = m.map g := fun m hm => List.map_congr_left fun x hx => if_pos (hm x hx)
      have hcm : ∀ x, φ (g' x) = g' (φ x) := by
        intro x
        by_cases hx : x ∈ A
        · simp only [g', hx, p1 x hx, if_true]; exact p4 x hx
        · simp only [g', hx, p2 x hx, if_false]
      rw [pb_apply, ← hg' l hs.1, ← pr_pb φ g' hcm, ← sub_eq_zero, ← pr_sub]
      refine pr_eq_zero φ fun m hm h5 h6 => ?_
      have hmA : ∀ y ∈ m, y ∈ A := by
        intro y hy
        obtain ⟨x, hx, rfl | rfl⟩ := h5 y hy
        · exact hs.1 _ hx
        · exact p1 x (hs.1 _ hx)
      rw [Pi.sub_apply, pb_apply, hg' m hmA, sub_eq_zero]
      refine h4 m (by omega) ⟨hmA, fun y hy y' hy' => ?_⟩
      have key : ∀ y ∈ m, ∃ x ∈ l, dist y x ≤ η := by
        intro y hy
        obtain ⟨x, hx, rfl | rfl⟩ := h5 y hy
        · exact ⟨y, hx, by simpa using hη.le⟩
        · exact ⟨x, hx, by rw [dist_comm]; exact (hd x).le⟩
      obtain ⟨x, hx, h7⟩ := key y hy
      obtain ⟨x', hx', h8⟩ := key y' hy'
      have h9 := hs.2 x hx x' hx'
      have h10 := dist_triangle4 y x x' y'
      rw [dist_comm x' y'] at h10
      linarith

/-- invariance of a cochain supported where g is the identity -/
theorem T_loc (h : Ac A g) (hinj : InjOn g A) (hO : IsOpen O) (hg : ∀ x ∈ A, x ∈ O → g x = x) {x : Mo R A n} (hx : x ∈ Wo R A O n) :
    TM h x = x := by
  obtain ⟨f, ⟨C, c1, c2, c3⟩, rfl⟩ := hx
  obtain ⟨η, hη, h4⟩ := cth_small c1 hO c2
  rw [T_cl, cl_eq]
  refine ⟨η, hη, fun l hl hs => ?_⟩
  rw [pb_apply]
  by_cases h5 : ∃ x ∈ l, x ∈ C
  · obtain ⟨x, hx, hxC⟩ := h5
    congr 1
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun y hy => hg y (hs.1 y hy) ((h4 η le_rfl).2 (mem_cth hxC (hs.2 y hy x hx).le))
  · have h6 : f l = 0 := by by_contra hc; exact h5 (c3 l hc)
    rw [h6]
    by_contra hc
    obtain ⟨y, hy, hyC⟩ := c3 _ hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have h7 := hinj (h.maps (hs.1 x hx)) (hs.1 x hx) (hg (g x) (h.maps (hs.1 x hx)) (c2 hyC))
    exact h5 ⟨x, hx, h7 ▸ hyC⟩

theorem Op.inj (hp : Op p A g) (hp0 : 0 < p) : InjOn g A := by
  intro x hx y hy hxy
  rw [← hp x hx, ← hp y hy, show p = p - 1 + 1 by omega, Function.iterate_succ_apply, Function.iterate_succ_apply, hxy]

theorem fix_inv (h : Ac A g) (hp : Op p A g) (hp0 : 0 < p) (hF : ∀ x ∈ A, x ∈ F ↔ g x = x) : ∀ x ∈ A, g x ∈ F ↔ x ∈ F := by
  intro x hx
  rw [hF x hx, hF _ (h.maps hx)]
  exact ⟨fun h1 => hp.inj hp0 (h.maps hx) hx h1, fun h1 => by rw [h1, h1]⟩

end K1

section K2
variable {n k p : ℕ} {A B O O' F : Set E3} {g : E3 → E3}

theorem WoU {R : Type*} [CommRing R] (h : Ac A g) (hFi : ∀ x ∈ A, g x ∈ F ↔ x ∈ F) (hO : ∀ x ∈ A, g x ∈ O ↔ x ∈ O) (b : Bool) {x : Mo R A n}
    (hx : x ∈ Wo R A (O \ F) n) : Rh b p h x ∈ Wo R A (O \ F) n := by
  cases b
  · exact Wo_D (O' := O \ F) _ subset_rfl (fun x hx h => ⟨(hO x hx).1 h.1, fun h' => h.2 ((hFi x hx).2 h')⟩) hx
  · exact Wo_N (O' := O \ F) p _ (fun x hx i _ h' => ⟨(iter_mem h hO i hx).1 h'.1, fun h'' => h'.2 ((iter_mem h hFi i hx).2 h'')⟩) hx

theorem WoI {R : Type*} [CommRing R] (h : Ac A g) (hO : ∀ x ∈ A, g x ∈ O ↔ x ∈ O) (b : Bool) {x : Mo R A n}
    (hx : x ∈ Wo R A O n) : Rh b p h x ∈ Wo R A O n := by
  cases b
  · exact Wo_D (O' := O) _ subset_rfl (fun x hx h => (hO x hx).1 h) hx
  · exact Wo_N (O' := O) p _ (fun x hx i _ h' => (iter_mem h hO i hx).1 h') hx

theorem N_on_fix {R : Type*} [CommRing R] (hR : (p : R) = 0) (h : Ac A g) (hF : ∀ x ∈ F, g x = x) (hFA : F ⊆ A) (hFc : IsClosed F)
    (x : Mo R A n) : rsM hFA (NM p h x) = 0 := by
  have h2 : Ac F g := ⟨h.cpt.of_isClosed_subset hFc hFA, fun x hx => by rw [hF x hx]; exact hx, h.cont.mono hFA⟩
  rw [rs_N p h h2, N_fix p h2 (T_fix h2 hF _), hR, zero_smul]

/-- exactness for invariant cochains in the free part -/
theorem gdF {R : Type*} [CommRing R] [hpp : Fact p.Prime] (h : Ac A g) (hp : Op p A g) (hFc : IsClosed F) (hF : ∀ x ∈ A, x ∈ F ↔ g x = x)
    (hO : IsOpen O) (hOi : ∀ x ∈ A, g x ∈ O ↔ x ∈ O) (hk : 4 ≤ k) {z : Mo R A (k + 1)} (hz : z ∈ Wo R A (O \ F) (k + 1)) (hD : DM h z = 0)
    (hd : dM z = 0) : ∃ v ∈ Wo R A (O \ F) k, z = dM (NM p h v) := by
  have hFi := fix_inv h hp hpp.1.pos hF
  obtain ⟨v, hv, tv, hv'⟩ := invT h hp (hO.sdiff hFc) (fun x hx => and_congr (hOi x hx) (not_congr (hFi x hx)))
    (fun x hx hx' h => hx'.2 ((hF x hx).2 h)) k hk z hz ((T_eq_of_D _).1 hD) hd
  obtain ⟨w, hw, hw'⟩ := Rh_core false h hp hF hOi hv ((T_eq_of_D _).2 tv)
  exact ⟨w, hw, by rw [← hv', hw']; rfl⟩

theorem newman [hpp : Fact p.Prime] (h : Ac A g) (hp : Op p A g) (hO : IsOpen O) (hOA : O ⊆ A)
    (hOi : ∀ x ∈ A, g x ∈ O ↔ x ∈ O) (hOc : IsPreconnected O) {V : Set E3} (hV : IsOpen V) (hVn : V.Nonempty) (hVO : V ⊆ O)
    (hVF : ∀ x ∈ V, g x = x) : ∀ x ∈ O, g x = x := by
  by_contra hc
  push Not at hc
  obtain ⟨a, haO, ha⟩ := hc
  have hp0 := hpp.1.pos
  set F := {x | x ∈ A ∧ g x = x} with hFd
  have hFc : IsClosed F := fixc h
  have hFA : F ⊆ A := fun x hx => hx.1
  have hF : ∀ x ∈ A, x ∈ F ↔ g x = x := fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  have hFi := fix_inv h hp hp0 hF
  have hR : ((p : ℕ) : ZMod p) = 0 := by simp
  obtain ⟨b, hb⟩ := hVn
  obtain ⟨b1, b2, hb12, -, hbV⟩ := box_at hV hb
  obtain ⟨a1, a2, ha12, -, haU⟩ := box_at (hO.sdiff hFc) (show a ∈ O \ F from ⟨haO, fun h => ha h.2⟩)
  have hbV' := (Bx_sub _ _).trans hbV
  have haU' := (Bx_sub _ _).trans haU
  obtain ⟨ωb, u1, u2, u3, u4⟩ := H3 (ZMod p) h.cpt hb12 (hbV'.trans (hVO.trans hOA))
  obtain ⟨ωa, w1, w2, w3, w4⟩ := H3 (ZMod p) h.cpt ha12 (haU'.trans (diff_subset.trans hOA))
  have haO' := Wo_mono (haU'.trans diff_subset) w1
  obtain ⟨s, y, hy, hy'⟩ := u4 O hO hOA hOc (hbV'.trans hVO) ωa haO' w2
  have tb : TM h ωb = ωb := T_loc h (hp.inj hp0) (Bx_open _ _) (fun x _ hx => hVF x (hbV' hx)) u1
  have e1 : dM (NM p h y) = NM p h ωa := by
    rw [← N_d, hy', N_sub, N_smul, N_fix p h tb, hR, zero_smul, smul_zero, sub_zero]
  obtain ⟨η, hη, hη', tη⟩ := relBi h hp hp0 hFA (fun x hx => hx.2) hO hFc
    (WoU h hFi hOi true (Wo_mono haU' w1)) (WoI h hOi true hy) e1 (N_on_fix hR h (fun x hx => hx.2) hFA hFc y)
    ((T_eq_of_D _).1 (DN h hp y))
  obtain ⟨η0, h1, h2⟩ := Rh_core false h hp hF hOi hη ((T_eq_of_D _).2 tη)
  obtain ⟨v, h3, h4⟩ := Rh_core true h hp hF hOi (x := ωa - dM η0) (Submodule.sub_mem _ (Wo_mono haU' w1) (Wo_d h1)) (by
    rw [Rh_sub, Rh_d, show Rh true p h η0 = η from h2.symm, hη']; exact sub_self _)
  have h5 : Rh false p h (dM v) = 0 := by
    rw [Rh_d, show Rh false p h v = _ from h4.symm, d_sub, d_d, w2, sub_zero]
  obtain ⟨t, h6, h7⟩ := gdF h hp hFc hF hO hOi le_rfl (Wo_d h3) h5 (d_d v)
  obtain ⟨μ, y2, h8, h9⟩ := w4 O hO hOA hOc (haU'.trans diff_subset) (v - NM p h t)
    (Submodule.sub_mem _ (Wo_mono diff_subset h3) (WoI h hOi true (Wo_mono diff_subset h6))) (by rw [d_sub, h7, sub_self])
  have h10 : ωa - dM η0 = μ • dM (DM h y) + dM (DM h y2) := by
    rw [h4, ← D_d, ← D_d, hy', h9, D_sub, D_sub, D_smul, D_smul, (T_eq_of_D (x := ωb) h).2 tb, D_sub h v, DN h hp]
    simp only [smul_zero, sub_zero, add_sub_cancel]; rfl
  have h11 := w3 O hO hOA 1 ⟨η0 + μ • DM h y + DM h y2, Submodule.add_mem _ (Submodule.add_mem _ (Wo_mono diff_subset h1)
    (Submodule.smul_mem _ _ (WoI (p := p) h hOi false hy))) (WoI (p := p) h hOi false h8), by
      rw [one_smul, d_add, d_add, d_smul, add_assoc, ← h10]; abel⟩
  exact one_ne_zero h11
end K2
end SL

open Set Metric Topology Filter

namespace SL
section L1
variable {n k p : ℕ} {A B O O' F C : Set E3} {g : E3 → E3}

/-- a map of finite order on an open set -/
structure Oc (p : ℕ) (O : Set E3) (g : E3 → E3) : Prop where
  o : IsOpen O
  maps : MapsTo g O O
  cont : ContinuousOn g O
  op : Op p O g

theorem Oc.iter (h : Oc p O g) (i : ℕ) : MapsTo g^[i] O O ∧ ContinuousOn g^[i] O := by
  induction i with
  | zero => exact ⟨fun x hx => hx, continuousOn_id⟩
  | succ i ih =>
    rw [Function.iterate_succ']
    exact ⟨h.maps.comp ih.1, h.cont.comp ih.2 ih.1⟩

theorem Oc.back (h : Oc p O g) (hp0 : 0 < p) (i : ℕ) : ∃ j, ∀ x ∈ O, g^[j] (g^[i] x) = x ∧ g^[i] (g^[j] x) = x := by
  refine ⟨p - i % p, fun x hx => ?_⟩
  have h1 := Nat.mod_lt i hp0
  have h2 := (h.iter (p - i % p)).1 hx
  rw [← h.op.md i hx, ← h.op.md i h2, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  rw [show p - i % p + i % p = p by omega, show i % p + (p - i % p) = p by omega]
  exact ⟨h.op x hx, h.op x hx⟩

theorem Oc.pre (h : Oc p O g) (i : ℕ) (hC : IsOpen C) : IsOpen {x | x ∈ O ∧ g^[i] x ∈ C} := by
  have := (h.iter i).2.isOpen_inter_preimage h.o hC
  exact this

theorem Oc.img (h : Oc p O g) (hp0 : 0 < p) (i : ℕ) (hC : C ⊆ O) :
    ∃ j, g^[i] '' C = {x | x ∈ O ∧ g^[j] x ∈ C} ∧ g^[j] '' C = {x | x ∈ O ∧ g^[i] x ∈ C} := by
  obtain ⟨j, hj⟩ := h.back hp0 i
  refine ⟨j, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨(h.iter i).1 (hC hy), by rw [(hj y (hC hy)).1]; exact hy⟩
    · rintro ⟨hx, hx'⟩; exact ⟨_, hx', (hj x hx).2⟩
  · ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨(h.iter j).1 (hC hy), by rw [(hj y (hC hy)).2]; exact hy⟩
    · rintro ⟨hx, hx'⟩; exact ⟨_, hx', (hj x hx).1⟩

theorem Oc.mono (h : Oc p O g) (hO : IsOpen O') (h1 : O' ⊆ O) (h2 : MapsTo g O' O') : Oc p O' g :=
  ⟨hO, h2, h.cont.mono h1, fun x hx => h.op x (h1 hx)⟩

theorem exh {E : Type*} [MetricSpace E] [ProperSpace E] [LocallyConnectedSpace E] {O K : Set E} (hO : IsOpen O) (hOc : IsPreconnected O) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ O', IsOpen O' ∧ IsPreconnected O' ∧ K ⊆ O' ∧ IsCompact (closure O') ∧ closure O' ⊆ O := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨∅, isOpen_empty, isPreconnected_empty, subset_rfl, by simp, by simp⟩
  have hb : ∀ x ∈ O, ∃ V, IsOpen V ∧ IsPreconnected V ∧ x ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ O := by
    intro x hx
    obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hO x hx
    obtain ⟨V, v1, v2, v3, v4⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› x (ball x (r / 2)) (ball_mem_nhds x (half_pos hr))
    have h2 : closure V ⊆ closedBall x (r / 2) := (closure_mono v1).trans closure_ball_subset_closedBall
    exact ⟨V, v2, v4.isPreconnected, v3, (isCompact_closedBall x _).of_isClosed_subset isClosed_closure h2,
      h2.trans ((closedBall_subset_ball (by linarith)).trans h1)⟩
  let U : Set E := {x | ∃ O', IsOpen O' ∧ IsPreconnected O' ∧ a ∈ O' ∧ x ∈ O' ∧ IsCompact (closure O') ∧ closure O' ⊆ O}
  have hun : ∀ {S T : Set E}, IsCompact (closure S) ∧ closure S ⊆ O → IsCompact (closure T) ∧ closure T ⊆ O →
      IsCompact (closure (S ∪ T)) ∧ closure (S ∪ T) ⊆ O := by
    intro S T h1 h2; rw [closure_union]; exact ⟨h1.1.union h2.1, union_subset h1.2 h2.2⟩
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun x ⟨O', h1, h2, h3, h4, h5⟩ => mem_of_superset (h1.mem_nhds h4)
    fun y hy => ⟨O', h1, h2, h3, hy, h5⟩
  have hOU : O ⊆ U := by
    refine hOc.subset_of_closure_inter_subset hU ?_ ?_
    · obtain ⟨V, v1, v2, v3, v4⟩ := hb a (hKO ha)
      exact ⟨a, hKO ha, V, v1, v2, v3, v3, v4⟩
    · rintro x ⟨hx, hxO⟩
      obtain ⟨V, v1, v2, v3, v4⟩ := hb x hxO
      obtain ⟨y, hy, O', h1, h2, h3, h4, h5⟩ := mem_closure_iff.1 hx V v1 v3
      exact ⟨O' ∪ V, h1.union v1, h2.union y h4 hy v2, Or.inl h3, Or.inr v3, hun h5 v4⟩
  have key : ∃ O', IsOpen O' ∧ IsPreconnected O' ∧ a ∈ O' ∧ K ⊆ O' ∧ IsCompact (closure O') ∧ closure O' ⊆ O := by
    refine hK.induction_on (p := fun s => ∃ O', IsOpen O' ∧ IsPreconnected O' ∧ a ∈ O' ∧ s ⊆ O' ∧ IsCompact (closure O') ∧ closure O' ⊆ O) ?_ ?_ ?_ ?_
    · obtain ⟨V, v1, v2, v3, v4⟩ := hb a (hKO ha)
      exact ⟨V, v1, v2, v3, empty_subset _, v4⟩
    · rintro s t hst ⟨W, a1, a2, a3, a4, a5⟩; exact ⟨W, a1, a2, a3, hst.trans a4, a5⟩
    · rintro s t ⟨W, a1, a2, a3, a4, a5⟩ ⟨V, b1, b2, b3, b4, b5⟩
      exact ⟨W ∪ V, a1.union b1, a2.union a a3 b3 b2, Or.inl a3, union_subset_union a4 b4, hun a5 b5⟩
    · intro x hx
      obtain ⟨O', h1, h2, h3, h4, h5⟩ := hOU (hKO hx)
      exact ⟨O', mem_nhdsWithin_of_mem_nhds (h1.mem_nhds h4), O', h1, h2, h3, subset_rfl, h5⟩
  obtain ⟨O', h1, h2, h3, h4, h5⟩ := key
  exact ⟨O', h1, h2, h4, h5⟩

theorem Oc.back1 (h : Oc p O g) (hp0 : 0 < p) (i : ℕ) {x : E3} (hx : x ∈ O) : g^[i + (p - 1)] (g x) = g^[i] x := by
  rw [← Function.iterate_succ_apply, show (i + (p - 1)).succ = i + p by omega, Function.iterate_add_apply, h.op x hx]

theorem Oc.sat_inv (h : Oc p O g) (hp0 : 0 < p) (S : Set E3) {x : E3} (hx : x ∈ O) : (∃ i, g^[i] (g x) ∈ S) ↔ ∃ i, g^[i] x ∈ S :=
  ⟨fun ⟨i, hi⟩ => ⟨i + 1, hi⟩, fun ⟨i, hi⟩ => ⟨i + (p - 1), by rwa [h.back1 hp0 i hx]⟩⟩

/-- an invariant relatively compact connected neighbourhood -/
theorem Oc.exh (h : Oc p O g) (hp0 : 0 < p) (hOc : IsPreconnected O) {K : Set E3} (hK : IsCompact K) (hKO : K ⊆ O) {b : E3} (hb : b ∈ O) (hgb : g b = b) :
    ∃ O' A, IsOpen O' ∧ IsPreconnected O' ∧ K ⊆ O' ∧ b ∈ O' ∧ O' ⊆ A ∧ A ⊆ O ∧ Ac A g ∧ (∀ x ∈ A, g x ∈ O' ↔ x ∈ O') := by
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := SL.exh (O := O) (K := insert b K) h.o hOc (hK.insert b) (insert_subset hb hKO)
  have hVO := subset_closure.trans v5
  have hbi : ∀ i, g^[i] b = b := fun i => Function.iterate_fixed hgb i
  have e1 : {x | x ∈ O ∧ ∃ i, g^[i] x ∈ V} = ⋃ i, {x | x ∈ O ∧ g^[i] x ∈ V} := by ext x; simp
  have e2 : {x | x ∈ O ∧ ∃ i, g^[i] x ∈ closure V} = ⋃ i ∈ Finset.range p, {x | x ∈ O ∧ g^[i] x ∈ closure V} := by
    ext x
    simp only [mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨hx, i, hi⟩; exact ⟨i % p, Nat.mod_lt _ hp0, hx, by rwa [h.op.md i hx]⟩
    · rintro ⟨i, _, hx, hi⟩; exact ⟨hx, i, hi⟩
  refine ⟨{x | x ∈ O ∧ ∃ i, g^[i] x ∈ V}, {x | x ∈ O ∧ ∃ i, g^[i] x ∈ closure V}, ?_, ?_, fun x hx => ⟨hKO hx, 0, v3 (Or.inr hx)⟩,
    ⟨hb, 0, v3 (Or.inl rfl)⟩, fun x ⟨hx, i, hi⟩ => ⟨hx, i, subset_closure hi⟩, fun x hx => hx.1, ⟨?_, ?_, h.cont.mono fun x hx => hx.1⟩, ?_⟩
  · rw [e1]; exact isOpen_iUnion fun i => h.pre i v1
  · rw [e1]
    refine isPreconnected_iUnion ⟨b, mem_iInter.2 fun i => ⟨hb, by rw [hbi]; exact v3 (Or.inl rfl)⟩⟩ fun i => ?_
    obtain ⟨j, -, hj⟩ := h.img hp0 i hVO
    rw [← hj]; exact v2.image _ ((h.iter j).2.mono hVO)
  · rw [e2]
    refine (Finset.range p).isCompact_biUnion fun i _ => ?_
    obtain ⟨j, -, hj⟩ := h.img hp0 i v5
    rw [← hj]; exact v4.image_of_continuousOn ((h.iter j).2.mono v5)
  · rintro x ⟨hx, h1⟩; exact ⟨h.maps hx, (h.sat_inv hp0 _ hx).2 h1⟩
  · rintro x ⟨hx, _⟩
    exact ⟨fun h1 => ⟨hx, (h.sat_inv hp0 _ hx).1 h1.2⟩, fun h1 => ⟨h.maps hx, (h.sat_inv hp0 _ hx).2 h1.2⟩⟩

theorem newmanO [hpp : Fact p.Prime] (h : Oc p O g) (hOc : IsPreconnected O) {V : Set E3} (hV : IsOpen V) (hVn : V.Nonempty) (hVO : V ⊆ O)
    (hVF : ∀ x ∈ V, g x = x) : ∀ x ∈ O, g x = x := by
  intro x hx
  obtain ⟨b, hb⟩ := hVn
  obtain ⟨O', A, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.exh hpp.1.pos hOc (isCompact_singleton (x := x)) (by simpa using hx) (hVO hb) (hVF b hb)
  exact newman a7 (fun x hx => h.op x (a6 hx)) a1 a5 a8 a2 (a1.inter hV) ⟨b, a4, hb⟩ inter_subset_left (fun x hx => hVF x hx.2) x (a3 rfl)

/-- cut and paste -/
theorem cutp (hO : IsOpen O) (hOc : IsPreconnected O) (hF : ∀ x ∈ O, x ∈ F ↔ g x = x) (hgc : ContinuousOn g O) {k : E3 → E3} [Fact p.Prime] (hC : IsOpen C) (hCO : C ⊆ O \ F)
    (hC' : IsOpen ((O \ F) \ C)) (hne : ((O \ F) \ C).Nonempty) (hk : ContinuousOn k O) (hkF : ∀ x ∈ O, x ∈ F → k x = x) (hkC : MapsTo k C C) (hkp : Op p C k) : ∀ x ∈ C, k x = x := by
  classical
  let k' : E3 → E3 := fun x => if x ∈ C then k x else x
  have k1 : ∀ x ∈ C, k' x = k x := fun x hx => if_pos hx
  have k2 : ∀ x ∉ C, k' x = x := fun x hx => if_neg hx
  have hit : ∀ i, ∀ x ∈ C, k'^[i] x = k^[i] x ∧ k^[i] x ∈ C := by
    intro i x hx
    induction i with
    | zero => exact ⟨rfl, hx⟩
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, k1 _ ih.2]; exact ⟨rfl, hkC ih.2⟩
  have h : Oc p O k' := by
    refine ⟨hO, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · by_cases h1 : x ∈ C
      · rw [k1 x h1]; exact (hCO (hkC h1)).1
      · rwa [k2 x h1]
    · by_cases h1 : x ∈ C
      · refine ((hk x hx).congr_of_eventuallyEq ?_ (k1 x h1))
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hC.mem_nhds h1)] with y hy using k1 y hy
      · by_cases h2 : x ∈ F
        · have h3 : Tendsto k (𝓝[O] x) (𝓝 x) := by have := hk x hx; rwa [ContinuousWithinAt, hkF x hx h2] at this
          have h4 : Tendsto id (𝓝[O] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
          rw [ContinuousWithinAt, k2 x h1]
          exact Tendsto.if' h3 h4
        · refine (continuousWithinAt_id.congr_of_eventuallyEq ?_ (k2 x h1))
          filter_upwards [mem_nhdsWithin_of_mem_nhds (hC'.mem_nhds ⟨⟨hx, h2⟩, h1⟩)] with y hy using k2 y hy.2
    · by_cases h1 : x ∈ C
      · rw [(hit p x h1).1]; exact hkp x h1
      · exact Function.iterate_fixed (k2 x h1) p
  intro x hx
  rw [← k1 x hx]
  exact newmanO h hOc hC' hne (fun x hx => hx.1.1) (fun x hx => k2 x hx.2) x (hCO hx).1

theorem fixcO (h : Oc p O g) (hF : ∀ x ∈ O, x ∈ F ↔ g x = x) : IsOpen (O \ F) := by
  have : O \ F = O ∩ (fun x => (g x, x)) ⁻¹' (diagonal E3)ᶜ := by
    ext x; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ((hF x h1).2 h3)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ((hF x h1).1 h3)⟩
  rw [this]
  exact (h.cont.prodMk continuousOn_id).isOpen_inter_preimage h.o isClosed_diagonal.isOpen_compl

/-- the complement of the fixed set is connected or has two sides -/
theorem sides [hpp : Fact p.Prime] (h : Oc p O g) (hOc : IsPreconnected O) (hF : ∀ x ∈ O, x ∈ F ↔ g x = x) :
    IsPreconnected (O \ F) ∨ p = 2 ∧ ∃ C, IsOpen C ∧ C.Nonempty ∧ IsPreconnected C ∧ (∀ x ∈ C, g x ∉ C) ∧
      O \ F = C ∪ {x | x ∈ O ∧ g x ∈ C} := by
  have hp0 := hpp.1.pos
  have hU := fixcO h hF
  have hFi : ∀ x ∈ O, ∀ i, g^[i] x ∈ F → x ∈ F := by
    intro x hx i hi
    obtain ⟨j, hj⟩ := h.back hp0 i
    have h1 : ∀ m, g^[m] (g^[i] x) = g^[i] x := fun m => Function.iterate_fixed ((hF _ ((h.iter i).1 hx)).1 hi) m
    have h2 := (hj x hx).1
    rw [h1 j] at h2; rwa [h2] at hi
  have hUi : ∀ i, MapsTo g^[i] (O \ F) (O \ F) := fun i x hx => ⟨(h.iter i).1 hx.1, fun h' => hx.2 (hFi x hx.1 i h')⟩
  by_cases hc : IsPreconnected (O \ F)
  · exact Or.inl hc
  right
  have hne : (O \ F).Nonempty := by
    by_contra hn; rw [not_nonempty_iff_eq_empty] at hn; rw [hn] at hc; exact hc isPreconnected_empty
  obtain ⟨a, ha⟩ := hne
  let C := connectedComponentIn (O \ F) a
  have hCo : ∀ b, IsOpen (connectedComponentIn (O \ F) b) := fun b => hU.connectedComponentIn
  have hCU : C ⊆ O \ F := connectedComponentIn_subset _ _
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have haC : a ∈ C := mem_connectedComponentIn ha
  -- images of components
  have him : ∀ i, ∀ x ∈ O \ F, ∀ y ∈ connectedComponentIn (O \ F) x, g^[i] y ∈ connectedComponentIn (O \ F) (g^[i] x) := by
    intro i x hx y hy
    refine (isPreconnected_connectedComponentIn.image g^[i] ((h.iter i).2.mono ((connectedComponentIn_subset _ _).trans diff_subset))).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hx)) ?_ (mem_image_of_mem _ hy)
    exact (image_mono (connectedComponentIn_subset _ _)).trans (hUi i).image_subset
  have hcl : ∀ S : Set E3, (∀ x ∈ O \ F, x ∉ S → ∀ y ∈ connectedComponentIn (O \ F) x, y ∉ S) → IsOpen ((O \ F) \ S) := by
    intro S hS
    refine isOpen_iff_mem_nhds.2 fun x hx => mem_of_superset ((hCo x).mem_nhds (mem_connectedComponentIn hx.1)) fun y hy => ?_
    exact ⟨connectedComponentIn_subset _ _ hy, hS x hx.1 hx.2 y hy⟩
  have hD : ∀ i, ∀ x ∈ O \ F, g^[i] x ∈ C → ∀ y ∈ connectedComponentIn (O \ F) x, g^[i] y ∈ C := by
    intro i x hx h1 y hy
    have h2 := him i x hx y hy
    rwa [← connectedComponentIn_eq h1] at h2
  have hsymm : ∀ x ∈ O \ F, ∀ y ∈ connectedComponentIn (O \ F) x, x ∈ connectedComponentIn (O \ F) y := by
    intro x hx y hy
    rw [← connectedComponentIn_eq hy]; exact mem_connectedComponentIn hx
  -- the orbit of C is everything
  let D : Set E3 := {x | x ∈ O \ F ∧ ∃ i, g^[i] x ∈ C}
  have hDo : IsOpen D := by
    have : D = ⋃ i, (O \ F) ∩ {x | x ∈ O ∧ g^[i] x ∈ C} := by
      ext x; simp only [D, mem_iUnion]; constructor
      · rintro ⟨hx, i, hi⟩; exact ⟨i, hx, hx.1, hi⟩
      · rintro ⟨i, hx, _, hi⟩; exact ⟨hx, i, hi⟩
    rw [this]; exact isOpen_iUnion fun i => hU.inter (h.pre i (hCo a))
  have hDall : ∀ x ∈ O \ F, ∃ i, g^[i] x ∈ C := by
    by_contra hn
    push Not at hn
    obtain ⟨x, hx, hx'⟩ := hn
    have h1 := cutp (p := p) (k := g) h.o hOc hF h.cont hDo (fun x hx => hx.1)
      (hcl D fun x hx hxD y hy hyD => hxD ⟨hx, hyD.2.imp fun i hi => hD i y hyD.1 hi x (hsymm x hx y hy)⟩)
      ⟨x, hx, fun h => (hx' h.2.choose) h.2.choose_spec⟩ h.cont (fun x hx h' => (hF x hx).1 h')
      (fun x hx => ⟨hUi 1 hx.1, (h.sat_inv hp0 _ hx.1.1).2 hx.2⟩) (fun x hx => h.op x hx.1.1) a ⟨ha, 0, haC⟩
    exact ha.2 ((hF a ha.1).2 h1)
  -- translates are disjoint
  have hdis : ∀ i, 0 < i → i < p → ∀ x ∈ C, g^[i] x ∉ C := by
    intro i hi hip x hx hix
    refine hc ?_
    have hCi : ∀ y ∈ C, g^[i] y ∈ C := fun y hy => hD i x (hCU hx) hix y (by
      have : C = connectedComponentIn (O \ F) x := connectedComponentIn_eq hx
      rw [← this]; exact hy)
    have hCm : ∀ m, ∀ y ∈ C, g^[i * m] y ∈ C := by
      intro m; induction m with
      | zero => intro y hy; exact hy
      | succ m ih => intro y hy; rw [Nat.mul_succ, Function.iterate_add_apply]; exact ih _ (hCi y hy)
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((Nat.coprime_of_lt_prime hi.ne' hip hpp.1).symm) hpp.1.one_lt
    have hC1 : ∀ y ∈ C, g y ∈ C := by
      intro y hy
      have := hCm m y hy
      rw [← h.op.md _ (hCU hy).1, hm] at this; exact this
    have hall : O \ F = C := by
      refine subset_antisymm (fun y hy => ?_) hCU
      obtain ⟨j, hj⟩ := hDall y hy
      have h3 : ∀ m, ∀ y ∈ C, g^[m] y ∈ C := by
        intro m; induction m with
        | zero => intro y hy; exact hy
        | succ m ih => intro y hy; rw [Function.iterate_succ_apply]; exact ih _ (hC1 y hy)
      obtain ⟨l, hl⟩ := h.back hp0 j
      have := h3 l _ hj
      rwa [(hl y hy.1).1] at this
    rw [hall]; exact hCp
  have hp2 : p = 2 := by
    by_contra hp2
    have hp3 : 2 < p := lt_of_le_of_ne hpp.1.two_le (Ne.symm hp2)
    classical
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let k : E3 → E3 := fun x => if x ∈ C then g x else g^[p - 1] x
    have k1 : ∀ x ∈ C, k x = g x := fun x hx => if_pos hx
    have k2 : ∀ x ∉ C, k x = g^[p - 1] x := fun x hx => if_neg hx
    have e1 : ∀ x ∈ O, g^[p - 1] (g x) = x := fun x hx => by
      rw [← Function.iterate_succ_apply, show (p - 1).succ = p by omega, h.op x hx]
    have e2 : ∀ x ∈ O, g (g^[p - 1] x) = x := fun x hx => by
      rw [← Function.iterate_succ_apply' g, show (p - 1).succ = p by omega, h.op x hx]
    let C1 : Set E3 := {x | x ∈ O ∧ g^[p - 1] x ∈ C}
    have hC1U : C1 ⊆ O \ F := fun x hx => ⟨hx.1, fun h1 => by
      have h2 := Function.iterate_fixed ((hF x hx.1).1 h1) (p - 1)
      have h3 := hx.2
      rw [h2] at h3; exact (hCU h3).2 h1⟩
    have hd1 : ∀ x ∈ C, x ∉ C1 := fun x hx h1 => hdis (p - 1) (by omega) (by omega) x hx h1.2
    have hgC : ∀ x ∈ C, g x ∈ C1 := fun x hx => ⟨h.maps (hCU hx).1, by rw [e1 x (hCU hx).1]; exact hx⟩
    have hkc : ContinuousOn k O := by
      intro x hx
      by_cases h1 : x ∈ C
      · refine (h.cont x hx).congr_of_eventuallyEq ?_ (k1 x h1)
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((hCo a).mem_nhds h1)] with y hy using k1 y hy
      · by_cases h2 : x ∈ F
        · have h5 := (hF x hx).1 h2
          have h6 := Function.iterate_fixed h5 (p - 1)
          have h3 : Tendsto g (𝓝[O] x) (𝓝 x) := by have := h.cont x hx; rwa [ContinuousWithinAt, h5] at this
          have h4 : Tendsto g^[p - 1] (𝓝[O] x) (𝓝 x) := by have := (h.iter (p - 1)).2 x hx; rwa [ContinuousWithinAt, h6] at this
          rw [ContinuousWithinAt, k2 x h1, h6]
          exact Tendsto.if' h3 h4
        · refine ((h.iter (p - 1)).2 x hx).congr_of_eventuallyEq ?_ (k2 x h1)
          have h7 := hcl C fun x hx hxC y hy hyC => hxC (hD 0 y (hCU hyC) hyC x (hsymm x hx y hy))
          filter_upwards [mem_nhdsWithin_of_mem_nhds (h7.mem_nhds ⟨⟨hx, h2⟩, h1⟩)] with y hy using k2 y hy.2
    have h1 := cutp (p := 2) (k := k) (C := C ∪ C1) h.o hOc hF h.cont ((hCo a).union (h.pre (p - 1) (hCo a)))
      (union_subset hCU hC1U) (hcl _ fun x hx hxC y hy hyC => hxC (by
        rcases hyC with hyC | hyC
        · exact Or.inl (hD 0 y (hCU hyC) hyC x (hsymm x hx y hy))
        · exact Or.inr ⟨hx.1, hD (p - 1) y (hC1U hyC) hyC.2 x (hsymm x hx y hy)⟩))
      ⟨g^[2] a, hUi 2 ha, fun h' => by
        rcases h' with h' | ⟨_, h'⟩
        · exact hdis 2 two_pos hp3 a haC h'
        · rw [Function.iterate_succ_apply', Function.iterate_one, e1 _ (h.maps ha.1)] at h'
          exact hdis 1 one_pos hpp.1.one_lt a haC h'⟩ hkc
      (fun x hx h1 => by
        have h5 := (hF x hx).1 h1
        by_cases h2 : x ∈ C
        · rw [k1 x h2, h5]
        · rw [k2 x h2, Function.iterate_fixed h5])
      (by
        rintro x (hx | hx)
        · rw [k1 x hx]; exact Or.inr (hgC x hx)
        · rw [k2 x (fun h1 => hd1 x h1 hx)]; exact Or.inl hx.2)
      (by
        rintro x (hx | hx)
        · rw [Function.iterate_succ_apply', Function.iterate_one, k1 x hx, k2 _ (fun h1 => hd1 _ h1 (hgC x hx)), e1 x (hCU hx).1]
        · rw [Function.iterate_succ_apply', Function.iterate_one, k2 x (fun h1 => hd1 x h1 hx), k1 _ hx.2, e2 x hx.1])
      a (Or.inl haC)
    rw [k1 a haC] at h1
    exact ha.2 ((hF a ha.1).2 h1)
  subst hp2
  refine ⟨rfl, C, hCo a, ⟨a, haC⟩, hCp, fun x hx => hdis 1 one_pos one_lt_two x hx, ?_⟩
  ext x; constructor
  · intro hx
    obtain ⟨i, hi⟩ := hDall x hx
    rw [← h.op.md i hx.1] at hi
    rcases Nat.mod_two_eq_zero_or_one i with h1 | h1 <;> rw [h1] at hi
    · exact Or.inl hi
    · exact Or.inr ⟨hx.1, hi⟩
  · rintro (hx | ⟨hx, hx'⟩)
    · exact hCU hx
    · exact ⟨hx, fun h1 => (hCU hx').2 (by rwa [(hF x hx).1 h1])⟩
end L1
end SL

open Set Metric Topology Filter

namespace SL
section M1
variable {n k p : ℕ} {A B O O' F C : Set E3} {g : E3 → E3}

/-- a compact set with a map of order p and its fixed set -/
structure St (p : ℕ) (A F : Set E3) (g : E3 → E3) : Prop where
  ac : Ac A g
  op : Op p A g
  fx : ∀ x, x ∈ F ↔ x ∈ A ∧ g x = x

theorem St.FA (S : St p A F g) : F ⊆ A := fun x hx => ((S.fx x).1 hx).1
theorem St.gF (S : St p A F g) : ∀ x ∈ F, g x = x := fun x hx => ((S.fx x).1 hx).2
theorem St.hF (S : St p A F g) : ∀ x ∈ A, x ∈ F ↔ g x = x := fun x hx => by rw [S.fx]; simp [hx]
theorem St.Fc (S : St p A F g) : IsClosed F := by
  have : F = {x | x ∈ A ∧ g x = x} := by ext x; exact S.fx x
  rw [this]; exact fixc S.ac
theorem St.Fk (S : St p A F g) : IsCompact F := S.ac.cpt.of_isClosed_subset S.Fc S.FA
theorem St.Fi [hpp : Fact p.Prime] (S : St p A F g) : ∀ x ∈ A, g x ∈ F ↔ x ∈ F := fix_inv S.ac S.op hpp.1.pos S.hF

/-- invariant connected open sets -/
structure Iv (A : Set E3) (g : E3 → E3) (O : Set E3) : Prop where
  o : IsOpen O
  sub : O ⊆ A
  inv : ∀ x ∈ A, g x ∈ O ↔ x ∈ O
  con : IsPreconnected O

theorem Wo_empty {R : Type*} [CommRing R] {x : Mo R A n} (hx : x ∈ Wo R A O n) (hO : O = ∅) : x = 0 := by
  obtain ⟨f, ⟨C, _, c2, c3⟩, rfl⟩ := hx
  have : f = 0 := by
    funext l; by_contra hc
    obtain ⟨x, _, hx⟩ := c3 l hc
    have := c2 hx; rw [hO] at this; exact this
  rw [this, cl_0]

theorem Wo_disj {R : Type*} [CommRing R] {W1 W2 : Set E3} (h2 : IsOpen W2) (hd : Disjoint W1 W2) {x : Mo R A n}
    (h : x ∈ Wo R A W1 n) (h' : x ∈ Wo R A W2 n) : x = 0 := Wo_empty (infW h2 h h') hd.inter_eq

/-- the action on top classes is trivial mod p -/
theorem D0 [hpp : Fact p.Prime] (S : St p A F g) (hO : Iv A g O) {ω : Mo (ZMod p) A 4} (hω : ω ∈ Wo (ZMod p) A O 4) (hd : dM ω = 0) :
    ∃ y ∈ Wo (ZMod p) A O 3, dM y = DM S.ac ω := by
  rcases O.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · exact ⟨0, Submodule.zero_mem _, by rw [Wo_empty hω he, D_0, d_0]⟩
  obtain ⟨a1, a2, h12, -, h3⟩ := box_at hO.o ha
  have h4 := (Bx_sub _ _).trans h3
  obtain ⟨w, w1, w2, w3, w4⟩ := H3 (ZMod p) S.ac.cpt h12 (h4.trans hO.sub)
  have w1' := Wo_mono h4 w1
  have hTO : ∀ {n} {x : Mo (ZMod p) A n}, x ∈ Wo (ZMod p) A O n → TM S.ac x ∈ Wo (ZMod p) A O n := fun hx =>
    Wo_T S.ac (fun x hx => (hO.inv x hx).1) hx
  obtain ⟨χ, y, hy, hy'⟩ := w4 O hO.o hO.sub hO.con h4 _ (hTO w1') (by rw [← T_d, w2, T_0])
  have h5 : ∀ i, ∃ y ∈ Wo (ZMod p) A O 3, dM y = Tp S.ac i w - χ ^ i • w := by
    intro i
    induction i with
    | zero => exact ⟨0, Submodule.zero_mem _, by rw [Tp_zero, pow_zero, one_smul, sub_self, d_0]⟩
    | succ i ih =>
      obtain ⟨z, hz, hz'⟩ := ih
      refine ⟨Tp S.ac i y + χ • z, Submodule.add_mem _ (Wo_Tp S.ac i (fun x hx => (iter_mem S.ac hO.inv i hx).1) hy) (Submodule.smul_mem _ _ hz), ?_⟩
      rw [d_add, d_smul, ← Tp_d, hy', hz', Tp_succ]
      have : Tp S.ac i (TM S.ac w - χ • w) = Tp S.ac i (TM S.ac w) - χ • Tp S.ac i w := by
        rw [Tp, map_sub, map_smul]; rfl
      rw [this, smul_sub, smul_smul, pow_succ']; abel
  obtain ⟨z, hz, hz'⟩ := h5 p
  have h6 : Tp S.ac p w = w := by
    have := T_pow (R := ZMod p) (n := 4) S.ac S.op
    rw [Tp, this]; rfl
  have h7 := w3 O hO.o hO.sub (1 - χ ^ p) ⟨z, hz, by rw [hz', h6, sub_smul, one_smul]⟩
  rw [ZMod.pow_card, sub_eq_zero] at h7
  rw [← h7, one_smul] at hy'
  obtain ⟨r, t, ht, ht'⟩ := w4 O hO.o hO.sub hO.con h4 ω hω hd
  refine ⟨DM S.ac t - r • y, Submodule.sub_mem _ (WoI (p := p) S.ac hO.inv false ht) (Submodule.smul_mem _ _ hy), ?_⟩
  rw [d_sub, ← D_d, ht', d_smul, hy', D_sub, D_smul, D_ap S.ac w, smul_sub, smul_sub]; abel

theorem NC [hpp : Fact p.Prime] (S : St p A F g) (hO : Iv A g O) {ω : Mo (ZMod p) A 4} (hω : ω ∈ Wo (ZMod p) A (O \ F) 4) (hd : dM ω = 0)
    {η : Mo (ZMod p) A 3} (hη : η ∈ Wo (ZMod p) A (O \ F) 3) (tη : TM S.ac η = η) (hη' : dM η = NM p S.ac ω) :
    ∃ y ∈ Wo (ZMod p) A O 3, dM y = ω := by
  obtain ⟨η0, h1, h2⟩ := Rh_core false S.ac S.op S.hF hO.inv hη ((T_eq_of_D _).2 tη)
  obtain ⟨v, h3, h4⟩ := Rh_core true S.ac S.op S.hF hO.inv (x := ω - dM η0) (Submodule.sub_mem _ hω (Wo_d h1)) (by
    rw [Rh_sub, Rh_d, show Rh true p S.ac η0 = η from h2.symm, hη']; exact sub_self _)
  have h5 : Rh false p S.ac (dM v) = 0 := by
    rw [Rh_d, show Rh false p S.ac v = _ from h4.symm, d_sub, d_d, hd, sub_zero]
  obtain ⟨t, h6, h7⟩ := gdF S.ac S.op S.Fc S.hF hO.o hO.inv le_rfl (Wo_d h3) h5 (d_d v)
  obtain ⟨y, h8, h9⟩ := D0 S hO (ω := v - NM p S.ac t)
    (Submodule.sub_mem _ (Wo_mono diff_subset h3) (WoI S.ac hO.inv true (Wo_mono diff_subset h6))) (by rw [d_sub, h7, sub_self])
  refine ⟨η0 + y, Submodule.add_mem _ (Wo_mono diff_subset h1) h8, ?_⟩
  rw [D_sub, DN S.ac S.op, sub_zero] at h9
  rw [d_add, h9, show DM S.ac v = _ from h4.symm]; abel

/-- the dual class of a point is nonzero -/
theorem bnz [hpp : Fact p.Prime] (S : St p A F g) (hO : Iv A g O) {ω : Mo (ZMod p) A 4} (hω : ω ∈ Wo (ZMod p) A (O \ F) 4) (hd : dM ω = 0)
    (hne : ¬ ∃ y ∈ Wo (ZMod p) A O 3, dM y = ω) {u : Mo (ZMod p) A 3} (hu : u ∈ Wo (ZMod p) A O 3) (tu : TM S.ac u = u)
    (hu' : dM u = NM p S.ac ω) : ¬ ∃ q ∈ Wo (ZMod p) F O 2, dM q = rsM S.FA u := by
  rintro ⟨q, hq, hq'⟩
  obtain ⟨q', q1, q2, q3, -⟩ := exti0 S.ac S.op hpp.1.pos S.FA S.gF hO.o hq
  obtain ⟨η, h1, h2, h3⟩ := relBi S.ac S.op hpp.1.pos S.FA S.gF hO.o S.Fc (x := NM p S.ac ω) (y := u - dM q')
    (WoU S.ac S.Fi hO.inv true hω) (Submodule.sub_mem _ hu (Wo_d q1)) (by rw [d_sub, d_d, hu', sub_zero])
    (by rw [rs_sub, rs_d, q3, hq', sub_self]) (by rw [T_sub, T_d, q2, tu])
  exact hne (NC S hO hω hd h1 h3 h2)

/-- vanishing when the complement is connected -/
theorem nrv [hpp : Fact p.Prime] (S : St p A F g) (hO : Iv A g O) (hc : IsPreconnected (O \ F)) (hne : (O \ F).Nonempty) {a b : E3}
    (h1 : O ⊆ Bx a b) (h2 : Bx a b ⊆ A) {f : Mo (ZMod p) F 3} (hf : f ∈ Wo (ZMod p) F O 3) (hd : dM f = 0) :
    ∃ q ∈ Wo (ZMod p) F (Bx a b) 2, dM q = f := by
  obtain ⟨y, y1, y2, y3, y4⟩ := exti0 S.ac S.op hpp.1.pos S.FA S.gF hO.o hf
  obtain ⟨c, hcU⟩ := hne
  have hU := hO.o.sdiff S.Fc
  obtain ⟨a1, a2, h12, -, h3⟩ := box_at hU hcU
  have h4 := (Bx_sub _ _).trans h3
  obtain ⟨w, w1, w2, w3, w4⟩ := H3 (ZMod p) S.ac.cpt h12 (h4.trans (diff_subset.trans hO.sub))
  obtain ⟨r, v, hv, hv'⟩ := w4 (O \ F) hU (diff_subset.trans hO.sub) hc h4 _ (y4 hd) (d_d _)
  have hvO := Wo_mono diff_subset hv
  have h5 := w3 O hO.o hO.sub r ⟨y - v, Submodule.sub_mem _ y1 hvO, by rw [d_sub, hv']; abel⟩
  rw [h5, zero_smul, sub_zero] at hv'
  have hab : ∀ i, a i < b i := fun i => ((h1 hcU.1) i).1.trans ((h1 hcU.1) i).2
  obtain ⟨q, q1, q2⟩ := vanA hab h2 (k := 2) (by omega) (Submodule.sub_mem _ (Wo_mono h1 y1) (Wo_mono h1 hvO)) (by rw [d_sub, hv', sub_self])
  exact ⟨rsM S.FA q, Wo_rs _ q1, by rw [← rs_d, q2, rs_sub, y3, rs_off S.FA hv disjoint_sdiff_left, sub_zero]⟩
end M1

section M2
variable {n k : ℕ} {A B O O' F C : Set E3} {g : E3 → E3}

/-- two sides of a mirror -/
structure Sd (A F : Set E3) (g : E3 → E3) (O C : Set E3) : Prop where
  iv : Iv A g O
  op : IsOpen C
  ne : C.Nonempty
  con : IsPreconnected C
  dis : ∀ x ∈ C, g x ∉ C
  all : ∀ x, x ∈ O \ F ↔ x ∈ C ∨ x ∈ O ∧ g x ∈ C

theorem Sd.sub (D : Sd A F g O C) : C ⊆ O \ F := fun x hx => (D.all x).2 (Or.inl hx)

theorem split2 (S : St 2 A F g) (D : Sd A F g O C) {x : Mo (ZMod 2) A n} (hx : x ∈ Wo (ZMod 2) A (O \ F) n) :
    ∃ z ∈ Wo (ZMod 2) A C n, ∃ z' ∈ Wo (ZMod 2) A C n, x = z + TM S.ac z' := by
  have hgC : IsOpen {x | x ∈ O ∧ g x ∈ C} := (S.ac.cont.mono D.iv.sub).isOpen_inter_preimage D.iv.o D.op
  have e : O \ F = C ∪ {x | x ∈ O ∧ g x ∈ C} := by ext x; exact D.all x
  rw [e] at hx
  obtain ⟨z, hz, t, ht, rfl⟩ := supW S.ac.cpt D.op hgC hx
  refine ⟨z, hz, TM S.ac t, Wo_T S.ac (fun x hx hx' => ?_) ht, ?_⟩
  · have := hx'.2; rwa [show g (g x) = x from S.op x hx] at this
  · congr 1
    have := T_pow (R := ZMod 2) (n := n) S.ac S.op
    exact (LinearMap.congr_fun this t).symm

theorem side0 (S : St 2 A F g) (D : Sd A F g O C) {x y : Mo (ZMod 2) A n} (hx : x ∈ Wo (ZMod 2) A C n) (hy : y ∈ Wo (ZMod 2) A C n)
    (h : x + TM S.ac y = 0) : x = 0 ∧ y = 0 := by
  have hgC : IsOpen {x | x ∈ A ∧ g x ∈ C} ∨ True := Or.inr trivial
  have hTT : ∀ z : Mo (ZMod 2) A n, TM S.ac (TM S.ac z) = z := fun z =>
    LinearMap.congr_fun (T_pow (R := ZMod 2) (n := n) S.ac S.op) z
  have h1 : TM S.ac y ∈ Wo (ZMod 2) A {x | x ∈ O ∧ g x ∈ C} n :=
    Wo_T (O' := {x | x ∈ O ∧ g x ∈ C}) S.ac (fun x hx hx' => ⟨(D.iv.inv x hx).1 (D.sub hx').1, hx'⟩) hy
  have h2 : x = 0 := by
    refine Wo_disj D.op (W1 := {x | x ∈ O ∧ g x ∈ C}) (disjoint_left.2 fun a ha ha' => D.dis a ha' ha.2) ?_ hx
    rw [eq_neg_of_add_eq_zero_left h]; exact Submodule.neg_mem _ h1
  refine ⟨h2, ?_⟩
  rw [h2, zero_add] at h
  rw [← hTT y, h, T_0]

theorem N2 (h : Ac A g) (x : Mo (ZMod 2) A n) : NM 2 h x = x + TM h x := by
  rw [N_ap, Finset.sum_range_succ, Finset.sum_range_one]; rfl

theorem ND2 (h : Ac A g) (x : Mo (ZMod 2) A n) : NM 2 h x = DM h x := by
  rw [N2, D_ap, sub_eq_add_neg]; congr 1
  rw [eq_neg_iff_add_eq_zero, ← two_smul (ZMod 2)]
  rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem split2N (S : St 2 A F g) (D : Sd A F g O C) {x : Mo (ZMod 2) A n} (hx : x ∈ Wo (ZMod 2) A (O \ F) n) (hT : TM S.ac x = x) :
    ∃ z ∈ Wo (ZMod 2) A C n, x = NM 2 S.ac z ∧ (dM x = 0 → dM z = 0) := by
  have hTT : ∀ z : Mo (ZMod 2) A n, TM S.ac (TM S.ac z) = z := fun z =>
    LinearMap.congr_fun (T_pow (R := ZMod 2) (n := n) S.ac S.op) z
  obtain ⟨z, hz, z', hz', rfl⟩ := split2 S D hx
  have h1 : (z - z') + TM S.ac (z' - z) = 0 := by
    rw [T_add, hTT] at hT
    rw [T_sub]
    have : z + TM S.ac z' - (TM S.ac z + z') = 0 := by rw [hT, sub_self]
    rw [← this]; abel
  have h2 := (side0 S D (Submodule.sub_mem _ hz hz') (Submodule.sub_mem _ hz' hz) h1).1
  rw [sub_eq_zero] at h2; subst h2
  refine ⟨z, hz, (N2 _ _).symm, fun hd => ?_⟩
  rw [d_add, ← T_d] at hd
  exact (side0 S D (Wo_d hz) (Wo_d hz) hd).1

/-- invariant primitive of the doubled class -/
theorem b0 (S : St 2 A F g) (D : Sd A F g O C) {ω : Mo (ZMod 2) A 4} (hω : ω ∈ Wo (ZMod 2) A C 4) (hd : dM ω = 0) :
    ∃ u ∈ Wo (ZMod 2) A O 3, TM S.ac u = u ∧ dM u = NM 2 S.ac ω := by
  have hω' := Wo_mono D.sub hω
  obtain ⟨u', hu, hu'⟩ := D0 S D.iv (Wo_mono diff_subset hω') hd
  rw [← ND2] at hu'
  have hNU := WoU (p := 2) S.ac S.Fi D.iv.inv true hω'
  have he : dM (rsM S.FA u') = 0 := by rw [← rs_d, hu']; exact rs_off S.FA hNU disjoint_sdiff_left
  obtain ⟨f, f1, f2, f3, f4⟩ := exti0 S.ac S.op two_pos S.FA S.gF D.iv.o (Wo_rs S.FA hu)
  obtain ⟨z, hz, hz', hz''⟩ := split2N S D (f4 he) (by rw [T_d, f2])
  obtain ⟨η, h1, h2⟩ := relBM D.iv.o S.FA S.Fc (x := dM f - NM 2 S.ac ω) (y := f - u') (Submodule.sub_mem _ (f4 he) hNU)
    (Submodule.sub_mem _ f1 hu) (by rw [d_sub, hu']) (by rw [rs_sub, f3, sub_self])
  obtain ⟨a, ha, a', ha', e⟩ := split2 S D h1
  have h3 : dM a - (z - ω) = 0 := by
    refine (side0 S D (y := dM a' - (z - ω)) (Submodule.sub_mem _ (Wo_d ha) (Submodule.sub_mem _ hz hω))
      (Submodule.sub_mem _ (Wo_d ha') (Submodule.sub_mem _ hz hω)) ?_).1
    rw [e, d_add, hz', ← T_d, N2, N2] at h2
    rw [T_sub, T_sub]
    have : dM a + TM S.ac (dM a') - (z + TM S.ac z - (ω + TM S.ac ω)) = 0 := by rw [h2, sub_self]
    rw [← this]; abel
  refine ⟨f - NM 2 S.ac a, Submodule.sub_mem _ f1 (WoI S.ac D.iv.inv true (Wo_mono (D.sub.trans diff_subset) ha)), ?_, ?_⟩
  · rw [T_sub, f2, (T_eq_of_D S.ac).1 (DN S.ac S.op a)]
  · rw [d_sub, ← N_d, sub_eq_zero.1 h3, hz', N_sub]; abel

/-- mirror points do not accumulate at other points -/
theorem nomix (S : St 2 A F g) (hO : Iv A g O) (hc : IsPreconnected (O \ F)) {a b : E3} (h1 : O ⊆ Bx a b)
    (h2 : Bx a b ⊆ O') (hO' : Iv A g O') {Oy : Set E3} (hy : Oy ⊆ O) (D : Sd A F g Oy C) : False := by
  obtain ⟨c, hcC⟩ := D.ne
  have hcO : C ⊆ O \ F := fun x hx => ⟨hy (D.sub hx).1, (D.sub hx).2⟩
  obtain ⟨a1, a2, h12, -, h3⟩ := box_at D.op hcC
  have h4 := (Bx_sub _ _).trans h3
  obtain ⟨w, w1, w2, w3, w4⟩ := H3 (ZMod 2) S.ac.cpt h12 (h4.trans (hcO.trans (diff_subset.trans hO.sub)))
  obtain ⟨u, u1, u2, u3⟩ := b0 S D (Wo_mono h4 w1) w2
  have hOO' := h1.trans h2
  have he : dM (rsM S.FA u) = 0 := by
    rw [← rs_d, u3]; exact rs_off S.FA (WoU (p := 2) S.ac S.Fi D.iv.inv true (Wo_mono (h4.trans D.sub) w1)) disjoint_sdiff_left
  obtain ⟨q, q1, q2⟩ := nrv S hO hc ⟨c, hcO hcC⟩ h1 (h2.trans hO'.sub) (Wo_mono hy (Wo_rs S.FA u1)) he
  refine bnz S hO' (ω := w) (Wo_mono (show Bx a1 a2 ⊆ O' \ F from h4.trans fun x hx => ⟨hOO' (hcO hx).1, (hcO hx).2⟩) w1) w2 ?_ (Wo_mono (hy.trans hOO') u1) u2 u3 ⟨q, Wo_mono h2 q1, q2⟩
  rintro ⟨y, y1, y2⟩
  exact one_ne_zero (w3 O' hO'.o hO'.sub 1 ⟨y, y1, by rw [y2, one_smul]⟩)
end M2
end SL

open Set Metric Topology Filter

namespace SL
section N1
variable {R : Type*} [CommRing R] {n k p : ℕ} {A B O O' F C J W : Set E3} {g : E3 → E3}

theorem Bx_conn (a b : E3) : IsPreconnected (Bx a b) := by
  have : Bx a b = Set.pi univ fun i => Ioo (a i) (b i) := by ext x; simp [Bx]
  rw [this]; exact isPreconnected_univ_pi fun i => isPreconnected_Ioo

theorem Ac_id (hF : IsCompact F) : Ac F id := ⟨hF, fun x hx => hx, continuousOn_id⟩

/-- vanishing of the cohomology with compact supports in degree k -/
def Van (R : Type*) [CommRing R] (k : ℕ) (F O : Set E3) : Prop :=
  ∀ W, IsOpen W → W ⊆ O → ∀ x ∈ Wo R F W (k + 1), dM x = 0 → ∃ y ∈ Wo R F W k, dM y = x

def dWo (R : Type*) [CommRing R] (F W : Set E3) (k : ℕ) : Submodule R (Mo R F (k + 1)) := (Wo R F W k).map (dL R k F)

theorem mem_dWo {x : Mo R F (k + 1)} : x ∈ dWo R F W k ↔ ∃ y ∈ Wo R F W k, dM y = x := Submodule.mem_map

theorem van3 [hpp : Fact p.Prime] (S : St p A F g) (hO : IsOpen O) (hOA : O ⊆ A)
    (hn : ∀ y ∈ O, ∀ V, IsOpen V → y ∈ V → ∃ z ∈ V, z ∉ F) : Van R 3 F O := by
  intro W hW hWO x hx hd
  obtain ⟨y, y1, y2, y3, y4⟩ := exti0 (Ac_id S.ac.cpt) (p := 1) (fun x _ => rfl) one_pos S.FA (fun _ _ => rfl) hW hx
  have hWF : IsOpen (W \ F) := hW.sdiff S.Fc
  obtain ⟨v, v1, v2⟩ := T1M S.ac.cpt hWF le_rfl (y4 hd) (d_d y)
  have hz : y - v ∈ Submodule.comap (rsL R 4 S.FA) (dWo R F W 3) := by
    refine DLd S.ac.cpt _ (O := W) (fun W' hW' _ x hx hd => T1M S.ac.cpt hW' le_rfl hx hd) ?_ hW
      (Submodule.sub_mem _ y1 (Wo_mono sdiff_subset v1)) (by rw [d_sub, v2, sub_self])
    rintro a ⟨haA, haW⟩
    obtain ⟨a1, a2, h12, h3, h4⟩ := box_at hW haW
    have h5 := (Bx_sub _ _).trans h4
    refine ⟨Bx a1 a2, Bx_open _ _, h3, fun z hz hdz => ?_⟩
    obtain ⟨c, hc, hcF⟩ := hn a (hWO haW) _ (Bx_open _ _) h3
    obtain ⟨b1, b2, h12', h3', h4'⟩ := box_at ((Bx_open a1 a2).sdiff S.Fc) ⟨hc, hcF⟩
    have h5' := (Bx_sub _ _).trans h4'
    have hA := h5.trans (hWO.trans hOA)
    obtain ⟨w, w1, w2, w3, w4⟩ := H3 R S.ac.cpt h12' ((h5'.trans sdiff_subset).trans hA)
    obtain ⟨r, q, q1, q2⟩ := w4 _ (Bx_open a1 a2) hA (Bx_conn _ _) (h5'.trans sdiff_subset) z (Wo_mono inter_subset_left hz) hdz
    refine mem_dWo.2 ⟨rsM S.FA q, Wo_mono h5 (Wo_rs S.FA q1), ?_⟩
    rw [← rs_d, q2, rs_sub, rs_smul, rs_off S.FA w1 (disjoint_left.2 fun x hx => (h5' hx).2), smul_zero, sub_zero]; rfl
  obtain ⟨q, q1, q2⟩ := mem_dWo.1 hz
  refine ⟨q, q1, ?_⟩
  rw [q2]
  change rsM S.FA (y - v) = x
  rw [rs_sub, y3, rs_off S.FA v1 disjoint_sdiff_left, sub_zero]

/-- a set without reflections: the second cohomology vanishes too -/
theorem van2 [hpp : Fact p.Prime] (S : St p A F g) (h3 : Van (ZMod p) 3 F O)
    (hv : ∀ y ∈ F ∩ O, ∀ V, IsOpen V → y ∈ V → ∃ O1 a b, Iv A g O1 ∧ y ∈ O1 ∧ IsPreconnected (O1 \ F) ∧ (O1 \ F).Nonempty ∧
      O1 ⊆ Bx a b ∧ Bx a b ⊆ A ∧ Bx a b ⊆ V) : Van (ZMod p) 2 F O := by
  intro W hW hWO x hx hd
  refine mem_dWo.1 (DLd S.Fk (dWo (ZMod p) F W 2) (O := W) (fun W' hW' h => h3 W' hW' (h.trans hWO)) ?_ hW hx hd)
  rintro y ⟨hyF, hyW⟩
  obtain ⟨O1, a, b, h1, h2, h3, h4, h5, h6, h7⟩ := hv y ⟨hyF, hWO hyW⟩ W hW hyW
  refine ⟨O1, h1.o, h2, fun x hx hd => mem_dWo.2 ?_⟩
  obtain ⟨q, q1, q2⟩ := nrv S h1 h3 h4 h5 h6 (Wo_mono inter_subset_left hx) hd
  exact ⟨q, Wo_mono h7 q1, q2⟩

theorem Wo_all (hJ : IsCompact J) (hJO : J ⊆ O) (x : Mo R J (n + 1)) : x ∈ Wo R J O (n + 1) := by
  classical
  obtain ⟨f, rfl⟩ := cl_surj x
  have : cl J (n + 1) f = cl J (n + 1) (fun l => if l = [] then 0 else f l) := by
    rw [cl_eq]; exact ⟨1, one_pos, fun l hl _ => (if_neg (by rintro rfl; simp at hl)).symm⟩
  rw [this]
  refine Wo_mk ⟨J, hJ, hJO, fun l hl hf => ?_⟩
  cases l with
  | nil => simp at hf
  | cons x l => exact ⟨x, by simp, hl x (by simp)⟩

/-- extension of a cocycle from a compact subset -/
theorem extJ (hF : IsCompact F) (hO : IsOpen O) (hv : Van R 2 F O) (hJ : IsCompact J) (hJF : J ⊆ F) (hJO : J ⊆ O)
    {θ : Mo R J 2} (hd : dM θ = 0) : ∃ y : Mo R F 2, dM y = 0 ∧ rsM hJF y = θ := by
  have h0 : θ ∈ Wo R J O 2 := Wo_all hJ hJO θ
  obtain ⟨y, y1, y2, y3, y4⟩ := exti (Ac_id hF) (p := 1) (fun x _ => rfl) one_pos hJF (fun _ _ => rfl) hO h0 hd
  obtain ⟨v, v1, v2⟩ := hv _ (hO.sdiff hJ.isClosed) sdiff_subset _ y4 (d_d y)
  exact ⟨y - v, by rw [d_sub, v2, sub_self], by rw [rs_sub, y3, rs_off hJF v1 disjoint_sdiff_left, sub_zero]⟩

/-- the chain above a class of degree one -/
theorem cup1 [hpp : Fact p.Prime] (S : St p A F g) (hO : IsOpen O) (hOi : ∀ x ∈ A, g x ∈ O ↔ x ∈ O) {f : Mo R F 2}
    (hf : f ∈ Wo R F O 2) (hd : dM f = 0) :
    ∃ f' ∈ Wo R A O 2, rsM S.FA f' = f ∧ ∃ c1 ∈ Wo R A (O \ F) 3, dM f' = NM p S.ac c1 ∧
      ∃ c ∈ Wo R A (O \ F) 4, dM c = 0 ∧ dM c1 = DM S.ac c := by
  obtain ⟨f', f1, f2, f3, f4⟩ := exti S.ac S.op hpp.1.pos S.FA S.gF hO hf hd
  obtain ⟨c1, h1, h2⟩ := (free_core S.ac S.op S.hF hOi f4).2 ((T_eq_of_D S.ac).2 (by rw [T_d, f2]))
  obtain ⟨c2, h3, h4⟩ := (free_core S.ac S.op S.hF hOi (Wo_d h1)).1 (by rw [N_d, ← h2, d_d])
  obtain ⟨v, v1, v2⟩ := gdF S.ac S.op S.Fc S.hF hO hOi le_rfl (Wo_d h3) (by rw [D_d, ← h4, d_d]) (d_d c2)
  refine ⟨f', f1, f3, c1, h1, h2, c2 - NM p S.ac v, Submodule.sub_mem _ h3 (WoU (p := p) S.ac S.Fi hOi true v1), ?_, ?_⟩
  · rw [d_sub, v2, sub_self]
  · rw [D_sub, DN S.ac S.op, sub_zero, h4]

/-- descent along the chain -/
theorem cdn1 (S : St p A F g) {O1 : Set E3} (hO : ∀ x ∈ A, g x ∈ O ↔ x ∈ O) (hO1 : ∀ x ∈ A, g x ∈ O1 ↔ x ∈ O1) {a b a' b' : E3}
    (h1 : O ⊆ Bx a b) (h2 : Bx a b ⊆ O1) (h3 : O1 ⊆ Bx a' b') (h4 : Bx a' b' ⊆ A) (hab : ∀ i, a i < b i) (hab' : ∀ i, a' i < b' i)
    {f' : Mo R A 2} (hf : f' ∈ Wo R A O 2) {c1 : Mo R A 3} (hc1 : c1 ∈ Wo R A O 3) (e1 : dM f' = NM p S.ac c1)
    {c y2 : Mo R A _} (e2 : dM c1 = DM S.ac c) (hy : y2 ∈ Wo R A O 3) (e3 : dM y2 = c) :
    ∃ y ∈ Wo R A (Bx a b) 2, ∃ q ∈ Wo R A (Bx a' b') 1, f' = NM p S.ac y + dM q := by
  have hy' : DM S.ac y2 ∈ Wo R A O 3 := WoI (p := p) S.ac hO false hy
  obtain ⟨y, y1, y3⟩ := vanA hab (h2.trans (h3.trans h4)) (k := 2) (by norm_num) (Wo_mono h1 (Submodule.sub_mem _ hc1 hy'))
    (by rw [d_sub, e2, ← D_d, e3, sub_self])
  have hN : NM p S.ac y ∈ Wo R A O1 2 := WoI (p := p) S.ac hO1 true (Wo_mono h2 y1)
  obtain ⟨q, q1, q2⟩ := vanA hab' h4 (k := 1) (by norm_num) (Wo_mono h3 (Submodule.sub_mem _ (Wo_mono (h1.trans h2) hf) hN))
    (by rw [d_sub, e1, ← N_d, y3, N_sub, ND S.ac S.op, sub_zero, sub_self])
  exact ⟨y, y1, q, q1, by rw [q2]; abel⟩
end N1
end SL

open Set Metric Topology Filter

namespace SL
section O1
variable {n k p : ℕ} {A O O' F C J W V Ω : Set E3} {g : E3 → E3} {x0 y : E3}

/-- the fixed set of a map -/
def Fx (Ω : Set E3) (g : E3 → E3) : Set E3 := {x | x ∈ Ω ∧ g x = x}

/-- invariant connected neighbourhoods of a point -/
structure Nb (Ω : Set E3) (g : E3 → E3) (x0 : E3) (O : Set E3) : Prop where
  o : IsOpen O
  con : IsPreconnected O
  mem : x0 ∈ O
  cpt : IsCompact (closure O)
  sub : closure O ⊆ Ω
  inv : ∀ x ∈ Ω, g x ∈ O ↔ x ∈ O

theorem Nb.subO (N : Nb Ω g x0 O) : O ⊆ Ω := subset_closure.trans N.sub

theorem Nb.ex (h : Oc p Ω g) (hp0 : 0 < p) (hx : x0 ∈ Fx Ω g) (hV : IsOpen V) (hxV : x0 ∈ V) :
    ∃ O, Nb Ω g x0 O ∧ closure O ⊆ V := by
  obtain ⟨a, b, hab, h1, h2⟩ := box_at (hV.inter h.o) ⟨hxV, hx.1⟩
  have hfx : ∀ i, g^[i] x0 = x0 := fun i => Function.iterate_fixed hx.2 i
  let U : Set E3 := ⋂ i ∈ Finset.range p, {x | x ∈ Ω ∧ g^[i] x ∈ Bx a b}
  have hU : IsOpen U := isOpen_biInter_finset fun i _ => h.pre i (Bx_open a b)
  have hUm : ∀ x, x ∈ U ↔ x ∈ Ω ∧ ∀ i, g^[i] x ∈ Bx a b := by
    intro x
    simp only [U, mem_iInter, Finset.mem_range]
    constructor
    · intro hx'
      have hxΩ := (hx' 0 hp0).1
      exact ⟨hxΩ, fun i => by rw [← h.op.md i hxΩ]; exact (hx' _ (Nat.mod_lt _ hp0)).2⟩
    · exact fun hx' i _ => ⟨hx'.1, hx'.2 i⟩
  have hgU : MapsTo g U U := fun x hx' => (hUm _).2 ⟨h.maps ((hUm x).1 hx').1, fun i => by
    rw [← Function.iterate_succ_apply]; exact ((hUm x).1 hx').2 _⟩
  have hxU : x0 ∈ U := (hUm _).2 ⟨hx.1, fun i => by rw [hfx]; exact h1⟩
  have hOU : connectedComponentIn U x0 ⊆ U := connectedComponentIn_subset _ _
  have hUB : U ⊆ Bx a b := fun x hx' => ((hUm x).1 hx').2 0
  have hUO : U ⊆ Ω := fun x hx' => ((hUm x).1 hx').1
  have hgO : MapsTo g (connectedComponentIn U x0) (connectedComponentIn U x0) := by
    have : g '' connectedComponentIn U x0 ⊆ connectedComponentIn U x0 := by
      refine (isPreconnected_connectedComponentIn.image g (h.cont.mono (hOU.trans hUO))).subset_connectedComponentIn
        ⟨x0, mem_connectedComponentIn hxU, hx.2⟩ ?_
      rintro _ ⟨x, hx', rfl⟩; exact hgU (hOU hx')
    exact fun x hx' => this ⟨x, hx', rfl⟩
  have hgi : ∀ i, MapsTo g^[i] (connectedComponentIn U x0) (connectedComponentIn U x0) := fun i => hgO.iterate i
  have hcl : closure (connectedComponentIn U x0) ⊆ Icc a b :=
    closure_minimal ((hOU.trans hUB).trans (Bx_sub a b)) isClosed_Icc
  refine ⟨connectedComponentIn U x0, ⟨hU.connectedComponentIn, isPreconnected_connectedComponentIn, mem_connectedComponentIn hxU,
    isCompact_Icc.of_isClosed_subset isClosed_closure hcl, fun x hx' => (h2 (hcl hx')).2, fun x hx' => ⟨fun h' => ?_, fun h' => hgO h'⟩⟩,
    fun x hx' => (h2 (hcl hx')).1⟩
  have := hgi (p - 1) h'
  have h5 := h.back1 hp0 0 hx'
  rw [zero_add] at h5
  rwa [h5] at this

theorem Nb.ac (h : Oc p Ω g) (N : Nb Ω g x0 O) : Ac (closure O) g :=
  ⟨N.cpt, MapsTo.closure_of_continuousOn (fun x hx => (N.inv x (N.subO hx)).2 hx) (h.cont.mono N.sub), h.cont.mono N.sub⟩

theorem Nb.st (h : Oc p Ω g) (N : Nb Ω g x0 O) : St p (closure O) (Fx Ω g ∩ closure O) g :=
  ⟨N.ac h, fun x hx => h.op x (N.sub hx), fun x => ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨N.sub hx.1, hx.2⟩, hx.1⟩⟩⟩

theorem Nb.iv (N : Nb Ω g x0 O) (N' : Nb Ω g y O') (h : O' ⊆ closure O) : Iv (closure O) g O' :=
  ⟨N'.o, h, fun x hx => N'.inv x (N.sub hx), N'.con⟩

/-- towers of invariant neighbourhoods -/
theorem tower (h : Oc p Ω g) (hp0 : 0 < p) (hx : x0 ∈ Fx Ω g) (hV : IsOpen V) (hxV : x0 ∈ V) :
    ∃ O : ℕ → Set E3, (∀ j, Nb Ω g x0 (O j)) ∧ Tw p g (fun j => closure (O j)) ∧ closure (O 0) ⊆ V := by
  have step : ∀ o : {O // Nb Ω g x0 O}, ∃ o' : {O // Nb Ω g x0 O}, ∃ q q' : E3, q ≤ q' ∧ closure o'.1 ⊆ Icc q q' ∧ Icc q q' ⊆ closure o.1 := by
    rintro ⟨O, N⟩
    obtain ⟨a, b, hab, h1, h2⟩ := box_at N.o N.mem
    obtain ⟨O', N', h3⟩ := Nb.ex h hp0 hx (Bx_open a b) h1
    exact ⟨⟨O', N'⟩, a, b, fun i => (hab i).le, h3.trans (Bx_sub a b), h2.trans subset_closure⟩
  choose nx hnx using step
  obtain ⟨O0, N0, h0⟩ := Nb.ex h hp0 hx hV hxV
  let s : ℕ → {O // Nb Ω g x0 O} := fun j => Nat.rec ⟨O0, N0⟩ (fun _ => nx) j
  exact ⟨fun j => (s j).1, fun j => (s j).2, ⟨fun j => (s j).2.ac h, fun x hx => h.op x (N0.sub hx), fun j => hnx (s j)⟩, h0⟩

theorem lcu {E T : Type*} [MetricSpace E] {K : Set E} (hK : IsCompact K) (u : E → T)
    (h : ∀ x ∈ K, ∃ ε > 0, ∀ y ∈ K, dist y x < ε → u y = u x) : ∃ ε > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < ε → u x = u y := by
  choose! e he h using h
  obtain ⟨δ, hd, h2⟩ := lebesgue_number_lemma_of_metric hK (c := fun x : K => ball x.1 (e x)) (fun x => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (he x hx)⟩)
  refine ⟨δ, hd, fun x hx y hy hxy => ?_⟩
  obtain ⟨z, hz⟩ := h2 x hx
  rw [h z z.2 x hx (hz (mem_ball_self hd)), h z z.2 y hy (hz (by rwa [mem_ball, dist_comm]))]

/-- a function of points as a cochain -/
def pt {E R : Type*} [Zero R] (u : E → R) : List E → R
  | [x] => u x
  | _ => 0

theorem dd_pt {E R : Type*} [CommRing R] (u : E → R) (x y : E) : dd (pt u) [x, y] = u y - u x := by
  simp [dd_cons, dd_nil, pt]

theorem pt_Eqv {E R : Type*} [CommRing R] [MetricSpace E] {K : Set E} (u : E → R) (f : List E → R) :
    Eqv 2 K f (dd (pt u)) ↔ ∃ ε > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < ε → f [x, y] = u y - u x := by
  constructor
  · rintro ⟨ε, he, h⟩
    refine ⟨ε, he, fun x hx y hy hxy => ?_⟩
    rw [← dd_pt]
    refine h _ rfl ⟨by simp [hx, hy], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl) b (rfl | rfl)
    · rw [dist_self]; exact lt_of_le_of_lt dist_nonneg hxy
    · exact hxy
    · rwa [dist_comm]
    · rw [dist_self]; exact lt_of_le_of_lt dist_nonneg hxy
  · rintro ⟨ε, he, h⟩
    refine ⟨ε, he, fun l hl hs => ?_⟩
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
    rw [dd_pt]
    exact h x (hs.1 x (by simp)) y (hs.1 y (by simp)) (hs.2 x (by simp) y (by simp))

theorem cl1 {E R : Type*} [CommRing R] [MetricSpace E] {K : Set E} {f f' : List E → R} (h : cl K 1 f = cl K 1 f') {x : E} (hx : x ∈ K) :
    f [x] = f' [x] := by
  obtain ⟨ε, he, h⟩ := cl_eq.1 h
  refine h _ rfl ⟨by simp [hx], ?_⟩
  simp [he]

theorem pt_surj {E R : Type*} [CommRing R] [MetricSpace E] {K : Set E} (x : Mo R K 1) : ∃ u : E → R, cl K 1 (pt u) = x := by
  obtain ⟨f, rfl⟩ := cl_surj x
  refine ⟨fun x => f [x], cl_eq.2 ⟨1, one_pos, fun l hl _ => ?_⟩⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl; rfl

/-- fixed sets are locally connected -/
theorem lcF [hpp : Fact p.Prime] (h : Oc p Ω g) (hx : x0 ∈ Fx Ω g) (hV : IsOpen V) (hxV : x0 ∈ V) :
    ∃ V' C, IsOpen V' ∧ x0 ∈ V' ∧ IsPreconnected C ∧ Fx Ω g ∩ V' ⊆ C ∧ C ⊆ Fx Ω g ∩ V := by
  classical
  obtain ⟨O, N, T, h0⟩ := tower h hpp.1.pos hx hV hxV
  have S := (N 0).st h
  obtain ⟨j, hj⟩ := T.fixcls (R := ZMod p) (F := Fx Ω g ∩ closure (O 0)) (by simp) S.FA S.Fc S.hF 0
  have hx0 : x0 ∈ Fx Ω g ∩ closure (O 0) := ⟨hx, subset_closure (N 0).mem⟩
  refine ⟨O (j + 1), connectedComponentIn (Fx Ω g ∩ closure (O 0)) x0, (N _).o, (N _).mem, isPreconnected_connectedComponentIn, ?_,
    (connectedComponentIn_subset _ _).trans (inter_subset_inter_right _ h0)⟩
  rintro a ⟨ha, haO⟩
  have hsub : ∀ {x}, x ∈ O (j + 1) → x ∈ closure (O (j + 1)) := fun hx => subset_closure hx
  have ha0 : a ∈ Fx Ω g ∩ closure (O 0) := ⟨ha, T.anti (Nat.zero_le _) (hsub haO)⟩
  by_contra hc
  rw [connectedComponentIn_eq_image hx0] at hc
  have hK := S.Fk
  haveI : CompactSpace ↥(Fx Ω g ∩ closure (O 0)) := isCompact_iff_compactSpace.1 hK
  have h1 : (⟨a, ha0⟩ : ↥(Fx Ω g ∩ closure (O 0))) ∉ connectedComponent ⟨x0, hx0⟩ := fun h' => hc ⟨_, h', rfl⟩
  rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at h1
  push Not at h1
  obtain ⟨⟨Z, hZ, hxZ⟩, haZ⟩ := h1
  let u : E3 → ZMod p := fun x => if ∃ h : x ∈ Fx Ω g ∩ closure (O 0), (⟨x, h⟩ : ↥(Fx Ω g ∩ closure (O 0))) ∈ Z then 1 else 0
  have hu : dM (cl (Fx Ω g ∩ closure (O 0)) 1 (pt u)) = 0 := by
    rw [dM_cl, cl_zero]
    refine Eqv.symm ((pt_Eqv u 0).2 ?_)
    suffices hs : ∀ x ∈ Fx Ω g ∩ closure (O 0), ∃ ε > 0, ∀ y ∈ Fx Ω g ∩ closure (O 0), dist y x < ε → u y = u x by
      obtain ⟨ε, he, h2⟩ := lcu hK u hs
      exact ⟨ε, he, fun x hx y hy hxy => by rw [h2 x hx y hy hxy, sub_self]; rfl⟩
    · intro x hx
      by_cases hZx : (⟨x, hx⟩ : ↥(Fx Ω g ∩ closure (O 0))) ∈ Z
      · obtain ⟨ε, he, h3⟩ := Metric.isOpen_iff.1 hZ.isOpen _ hZx
        exact ⟨ε, he, fun y hy hxy => by
          have : (⟨y, hy⟩ : ↥(Fx Ω g ∩ closure (O 0))) ∈ Z := h3 hxy
          simp only [u]; rw [if_pos ⟨hy, this⟩, if_pos ⟨hx, hZx⟩]⟩
      · obtain ⟨ε, he, h3⟩ := Metric.isOpen_iff.1 hZ.compl.isOpen _ hZx
        exact ⟨ε, he, fun y hy hxy => by
          have : (⟨y, hy⟩ : ↥(Fx Ω g ∩ closure (O 0))) ∉ Z := h3 hxy
          simp only [u]; rw [if_neg (fun h => this h.2), if_neg (fun h => hZx h.2)]⟩
  obtain ⟨y, y1, y2⟩ := hj _ hu
  obtain ⟨r, hr⟩ := T.box0 j y1
  have key : ∀ x ∈ Fx Ω g, x ∈ O (j + 1) → u x = r := by
    intro x hx1 hx2
    have hB : Fx Ω g ∩ closure (O (j + 1)) ⊆ (Fx Ω g ∩ closure (O 0)) ∩ closure (O j) := fun z hz =>
      ⟨⟨hz.1, T.anti (Nat.zero_le _) hz.2⟩, T.anti (Nat.le_succ j) hz.2⟩
    have e1 := congrArg (rsM hB) y2
    have e2 := congrArg (rsM (inter_subset_right : Fx Ω g ∩ closure (O (j + 1)) ⊆ closure (O (j + 1)))) hr
    rw [rs_rs, rs_cl] at e1 e2
    rw [rs_rs] at e1
    exact cl1 (e1.trans e2) (x := x) ⟨hx1, hsub hx2⟩
  have k1 := key x0 hx (N _).mem
  have k2 := key a ha haO
  simp only [u] at k1 k2
  rw [if_pos ⟨hx0, hxZ⟩] at k1
  rw [if_neg (fun h => haZ h.2)] at k2
  exact one_ne_zero (k1.trans k2.symm)

/-- closed one cochains on the fixed set are coboundaries near the point -/
theorem cofix [hpp : Fact p.Prime] (h : Oc p Ω g) (hx : x0 ∈ Fx Ω g) (hV : IsOpen V) (hxV : x0 ∈ V) :
    ∃ O V', Nb Ω g x0 O ∧ closure O ⊆ V ∧ IsOpen V' ∧ x0 ∈ V' ∧ V' ⊆ O ∧ ∀ θ : Mo (ZMod p) (Fx Ω g ∩ closure O) 2, dM θ = 0 →
      ∀ J (hJ : J ⊆ Fx Ω g ∩ closure O), J ⊆ V' → ∃ u : Mo (ZMod p) J 1, dM u = rsM hJ θ := by
  obtain ⟨O, N, T, h0⟩ := tower h hpp.1.pos hx hV hxV
  have S := (N 0).st h
  obtain ⟨j, hj⟩ := T.fixcls (R := ZMod p) (F := Fx Ω g ∩ closure (O 0)) (by simp) S.FA S.Fc S.hF 1
  refine ⟨O 0, O (j + 1) ∩ O 0, N 0, h0, (N _).o.inter (N 0).o, ⟨(N _).mem, (N 0).mem⟩, inter_subset_right, fun θ hθ J hJ hJV => ?_⟩
  obtain ⟨y, y1, y2⟩ := hj θ hθ
  obtain ⟨u, hu⟩ := T.box j y1
  have hJ1 : J ⊆ closure (O (j + 1)) := fun x hx => subset_closure (hJV hx).1
  have hB : J ⊆ (Fx Ω g ∩ closure (O 0)) ∩ closure (O j) := fun z hz => ⟨hJ hz, T.anti (Nat.le_succ j) (hJ1 hz)⟩
  have e1 := congrArg (rsM hB) y2
  rw [rs_rs, rs_rs] at e1
  refine ⟨rsM hJ1 u, ?_⟩
  rw [← rs_d, hu, rs_rs, e1]
end O1
end SL

open Set Metric Topology Filter

namespace SL
section P1
variable {R : Type*} [CommRing R] {n k p : ℕ} {A O O' O1 F C J W V Ω : Set E3} {g : E3 → E3} {x0 y : E3}

/-- a nontrivial map of order p of a connected open set -/
structure Oq (p : ℕ) (Ω : Set E3) (g : E3 → E3) : Prop where
  oc : Oc p Ω g
  con : IsPreconnected Ω
  ne : ∃ x ∈ Ω, g x ≠ x

theorem Oq.nd [hpp : Fact p.Prime] (h : Oq p Ω g) (hy : y ∈ Ω) (hV : IsOpen V) (hyV : y ∈ V) : ∃ z ∈ V, z ∉ Fx Ω g := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, hne⟩ := h.ne
  exact hne (newmanO h.oc h.con (hV.inter h.oc.o) ⟨y, hyV, hy⟩ inter_subset_right (fun x hx => (hc x hx.1).2) x hx)

/-- fixed points without reflection -/
def NMr (Ω : Set E3) (g : E3 → E3) (y : E3) : Prop :=
  y ∈ Fx Ω g ∧ ∀ V, IsOpen V → y ∈ V → ∃ O, Nb Ω g y O ∧ closure O ⊆ V ∧ IsPreconnected (O \ Fx Ω g)

theorem Nb.oc (h : Oc p Ω g) (N : Nb Ω g x0 O) : Oc p O g := h.mono N.o N.subO fun x hx => (N.inv x (N.subO hx)).2 hx

theorem Nb.sd [hpp : Fact p.Prime] (h : Oc p Ω g) (N : Nb Ω g x0 O) (N1 : Nb Ω g y O1) (h1 : O1 ⊆ closure O)
    (hc : ¬ IsPreconnected (O1 \ Fx Ω g)) : p = 2 ∧ ∃ C, Sd (closure O) (Fx Ω g ∩ closure O) g O1 C := by
  rcases sides (N1.oc h) N1.con (F := Fx Ω g) (fun x hx => ⟨fun h' => h'.2, fun h' => ⟨N1.subO hx, h'⟩⟩) with h2 | ⟨h2, C, c1, c2, c3, c4, c5⟩
  · exact absurd h2 hc
  · refine ⟨h2, C, N.iv N1 h1, c1, c2, c3, c4, fun x => ?_⟩
    have : x ∈ O1 \ (Fx Ω g ∩ closure O) ↔ x ∈ O1 \ Fx Ω g :=
      ⟨fun hx => ⟨hx.1, fun h' => hx.2 ⟨h', h1 hx.1⟩⟩, fun hx => ⟨hx.1, fun h' => hx.2 h'.1⟩⟩
    rw [this, c5]; rfl

theorem nmr_open [hpp : Fact p.Prime] (h : Oq p Ω g) (hx : NMr Ω g x0) : ∃ O, Nb Ω g x0 O ∧ ∀ y ∈ Fx Ω g ∩ O, NMr Ω g y := by
  obtain ⟨O2, N2, -⟩ := Nb.ex h.oc hpp.1.pos hx.1 isOpen_univ (mem_univ _)
  obtain ⟨a, b, hab, h1, h2⟩ := box_at N2.o N2.mem
  obtain ⟨O, N, h3, h4⟩ := hx.2 _ (Bx_open a b) h1
  have hB := (Bx_sub a b).trans h2
  have hO2 : O ⊆ closure O2 := (subset_closure.trans h3).trans (hB.trans subset_closure)
  refine ⟨O, N, fun y hy => ⟨hy.1, fun V hV hyV => ?_⟩⟩
  obtain ⟨O1, N1, h5⟩ := Nb.ex h.oc hpp.1.pos hy.1 (hV.inter N.o) ⟨hyV, hy.2⟩
  refine ⟨O1, N1, h5.trans inter_subset_left, ?_⟩
  by_contra hc
  have h6 : O1 ⊆ O := (subset_closure.trans h5).trans inter_subset_right
  obtain ⟨rfl, C, D⟩ := N2.sd h.oc N1 (h6.trans hO2) hc
  refine nomix (N2.st h.oc) (N2.iv N hO2) ?_ (subset_closure.trans h3) hB (N2.iv N2 subset_closure) h6 D
  have : O \ (Fx Ω g ∩ closure O2) = O \ Fx Ω g := by
    ext x; exact ⟨fun hx => ⟨hx.1, fun h' => hx.2 ⟨h', hO2 hx.1⟩⟩, fun hx => ⟨hx.1, fun h' => hx.2 h'.1⟩⟩
  rwa [this]

/-- reflection points: small neighbourhoods have two sides -/
theorem mir [hpp : Fact p.Prime] (h : Oq p Ω g) (hx : x0 ∈ Fx Ω g) (hm : ¬ NMr Ω g x0) :
    p = 2 ∧ ∃ O, Nb Ω g x0 O ∧ ∀ y ∈ Fx Ω g ∩ O, ∀ O1, Nb Ω g y O1 → O1 ⊆ O → ¬ IsPreconnected (O1 \ Fx Ω g) := by
  have h1 : ∃ V, IsOpen V ∧ x0 ∈ V ∧ ∀ O, Nb Ω g x0 O → closure O ⊆ V → ¬ IsPreconnected (O \ Fx Ω g) := by
    by_contra hc; push Not at hc; exact hm ⟨hx, hc⟩
  obtain ⟨V, hV, hxV, h1⟩ := h1
  obtain ⟨O, N, h2⟩ := Nb.ex h.oc hpp.1.pos hx hV hxV
  obtain ⟨h3, C, D⟩ := N.sd h.oc N subset_closure (h1 O N h2)
  refine ⟨h3, O, N, fun y hy O1 N1 h4 hc => ?_⟩
  have hD : ∀ x, x ∈ O1 \ Fx Ω g → x ∈ C ∨ g x ∈ C := fun x hx =>
    ((D.all x).1 ⟨h4 hx.1, fun h' => hx.2 h'.1⟩).imp id And.right
  obtain ⟨z, hz, hzF⟩ := h.nd hy.1.1 N1.o N1.mem
  have hgz : g z ∈ O1 \ Fx Ω g := by
    refine ⟨(N1.inv z (N1.subO hz)).2 hz, fun h' => hzF ⟨N1.subO hz, ?_⟩⟩
    exact (N1.ac h.oc |>.maps |> fun _ => ((N1.st h.oc).op.inj hpp.1.pos) (subset_closure ((N1.inv z (N1.subO hz)).2 hz)) (subset_closure hz) h'.2)
  have hsub := hc.subset_or_subset D.op ((h.oc.pre 1 D.op)) (disjoint_left.2 fun x hx hx' => D.dis x hx hx'.2)
    (fun x hx => (hD x hx).imp id fun h' => ⟨N1.subO hx.1, h'⟩)
  rcases hsub with hs | hs
  · exact D.dis z (hs ⟨hz, hzF⟩) (hs hgz)
  · have := (hs hgz).2
    have h5 := (hs ⟨hz, hzF⟩).2
    simp only [Function.iterate_one] at this h5
    exact D.dis _ h5 this

theorem nmr_van [hpp : Fact p.Prime] (h : Oq p Ω g) (hx : NMr Ω g x0) (N : Nb Ω g x0 O) :
    ∃ O', IsOpen O' ∧ x0 ∈ O' ∧ O' ⊆ O ∧ Van (ZMod p) 2 (Fx Ω g ∩ closure O) O' := by
  obtain ⟨O1, N1, h1⟩ := nmr_open h hx
  have hn : ∀ y ∈ O, ∀ V, IsOpen V → y ∈ V → ∃ z ∈ V, z ∉ Fx Ω g ∩ closure O := fun y hy V hV hyV => by
    obtain ⟨z, hz, h'⟩ := h.nd (N.subO hy) hV hyV; exact ⟨z, hz, fun h2 => h' h2.1⟩
  have h3 := van3 (R := ZMod p) (N.st h.oc) N.o subset_closure hn
  refine ⟨O1 ∩ O, N1.o.inter N.o, ⟨N1.mem, N.mem⟩, inter_subset_right, van2 (N.st h.oc) (fun W hW h' => h3 W hW (h'.trans inter_subset_right)) ?_⟩
  rintro y ⟨hyF, hyO⟩ V hV hyV
  obtain ⟨a, b, hab, h4, h5⟩ := box_at (hV.inter N.o) ⟨hyV, hyO.2⟩
  have h5' := (Bx_sub a b).trans h5
  obtain ⟨O3, N3, h6, h7⟩ := (h1 y ⟨hyF.1, hyO.1⟩).2 _ (Bx_open a b) h4
  have h8 : O3 ⊆ closure O := ((subset_closure.trans h6).trans h5').trans (inter_subset_right.trans subset_closure)
  have : O3 \ (Fx Ω g ∩ closure O) = O3 \ Fx Ω g := by
    ext x; exact ⟨fun hx => ⟨hx.1, fun h' => hx.2 ⟨h', h8 hx.1⟩⟩, fun hx => ⟨hx.1, fun h' => hx.2 h'.1⟩⟩
  rw [← this] at h7
  obtain ⟨z, hz, h'⟩ := hn y hyO.2 O3 N3.o N3.mem
  exact ⟨O3, a, b, N.iv N3 h8, N3.mem, h7, ⟨z, hz, h'⟩, subset_closure.trans h6, h5'.trans (inter_subset_right.trans subset_closure),
    h5'.trans inter_subset_left⟩

/-- small compact subsets of a fixed set without reflections have no first cohomology -/
theorem nmr_H1 [hpp : Fact p.Prime] (h : Oq p Ω g) (hx : NMr Ω g x0) : ∃ V, IsOpen V ∧ x0 ∈ V ∧ V ⊆ Ω ∧
    ∀ J, IsCompact J → J ⊆ Fx Ω g ∩ V → ∀ θ : Mo (ZMod p) J 2, dM θ = 0 → ∃ u, dM u = θ := by
  obtain ⟨O, V', N, h1, h2, h3, h4, h5⟩ := cofix h.oc hx.1 isOpen_univ (mem_univ _)
  obtain ⟨O', o1, o2, o3, o4⟩ := nmr_van h hx N
  refine ⟨V' ∩ O', h2.inter o1, ⟨h3, o2⟩, fun x hx => N.subO (h4 hx.1), fun J hJ hJV θ hθ => ?_⟩
  have hJF : J ⊆ Fx Ω g ∩ closure O := fun x hx => ⟨(hJV hx).1, subset_closure (h4 (hJV hx).2.1)⟩
  obtain ⟨y, y1, y2⟩ := extJ (N.st h.oc).Fk o1 o4 hJ hJF (fun x hx => (hJV hx).2.2) hθ
  obtain ⟨u, hu⟩ := h5 y y1 J hJF fun x hx => (hJV hx).2.1
  exact ⟨u, hu.trans y2⟩

theorem nb3 (h : Oc p Ω g) (hp0 : 0 < p) (hx : x0 ∈ Fx Ω g) (hV : IsOpen V) (hxV : x0 ∈ V) :
    ∃ O2 O1 O0, ∃ a b a' b' : E3, Nb Ω g x0 O2 ∧ Nb Ω g x0 O1 ∧ Nb Ω g x0 O0 ∧ closure O2 ⊆ V ∧ O0 ⊆ Bx a b ∧ Bx a b ⊆ O1 ∧
      O1 ⊆ Bx a' b' ∧ Bx a' b' ⊆ O2 ∧ (∀ i, a i < b i) ∧ ∀ i, a' i < b' i := by
  obtain ⟨O2, N2, h2⟩ := Nb.ex h hp0 hx hV hxV
  obtain ⟨a', b', hab', h3, h4⟩ := box_at N2.o N2.mem
  obtain ⟨O1, N1, h1⟩ := Nb.ex h hp0 hx (Bx_open a' b') h3
  obtain ⟨a, b, hab, h5, h6⟩ := box_at N1.o N1.mem
  obtain ⟨O0, N0, h0⟩ := Nb.ex h hp0 hx (Bx_open a b) h5
  exact ⟨O2, O1, O0, a, b, a', b', N2, N1, N0, h2, subset_closure.trans h0, (Bx_sub a b).trans h6, subset_closure.trans h1,
    (Bx_sub a' b').trans h4, hab, hab'⟩

/-- the first cohomology with compact supports of a fixed set has rank at most one -/
theorem rank1 [hpp : Fact p.Prime] (h : Oc p Ω g) (hx : x0 ∈ Fx Ω g) (hV : IsOpen V) (hxV : x0 ∈ V) :
    ∃ O2 O0, Nb Ω g x0 O2 ∧ Nb Ω g x0 O0 ∧ closure O2 ⊆ V ∧ O0 ⊆ O2 ∧
      ∀ f1 ∈ Wo (ZMod p) (Fx Ω g ∩ closure O2) O0 2, ∀ f2 ∈ Wo (ZMod p) (Fx Ω g ∩ closure O2) O0 2, dM f1 = 0 → dM f2 = 0 →
        ∃ b1 b2 : ZMod p, ¬ (b1 = 0 ∧ b2 = 0) ∧ ∃ q ∈ Wo (ZMod p) (Fx Ω g ∩ closure O2) O2 1, dM q = b1 • f1 + b2 • f2 := by
  obtain ⟨O2, O1, O0, a, b, a', b', N2, N1, N0, h0, h1, h2, h3, h4, hab, hab'⟩ := nb3 h hpp.1.pos hx hV hxV
  have S := N2.st h
  have h5 : Bx a b ⊆ closure O2 := (h2.trans (h3.trans h4)).trans subset_closure
  have I0 := N2.iv N0 (h1.trans h5)
  have I1 := N2.iv N1 ((h3.trans h4).trans subset_closure)
  refine ⟨O2, O0, N2, N0, h0, h1.trans (h2.trans (h3.trans h4)), fun f1 hf1 f2 hf2 hd1 hd2 => ?_⟩
  obtain ⟨f1', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := cup1 S N0.o I0.inv hf1 hd1
  obtain ⟨f2', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := cup1 S N0.o I0.inv hf2 hd2
  obtain ⟨e, e', he, he1, he2⟩ := box_at N0.o N0.mem
  have he3 := (Bx_sub e e').trans he2
  obtain ⟨w, w1, w2, w3, w4⟩ := H3 (ZMod p) S.ac.cpt he (he3.trans I0.sub)
  obtain ⟨r1, q1, q2, q3⟩ := w4 O0 N0.o I0.sub N0.con he3 a6 (Wo_mono sdiff_subset a7) a8
  obtain ⟨r2, t1, t2, t3⟩ := w4 O0 N0.o I0.sub N0.con he3 b6 (Wo_mono sdiff_subset b7) b8
  obtain ⟨c1, c2, hc, hr⟩ : ∃ c1 c2 : ZMod p, ¬ (c1 = 0 ∧ c2 = 0) ∧ c1 * r1 + c2 * r2 = 0 := by
    by_cases hr : r1 = 0
    · exact ⟨1, 0, fun h' => one_ne_zero h'.1, by rw [hr]; ring⟩
    · exact ⟨r2, -r1, fun h' => hr (neg_eq_zero.1 h'.2), by ring⟩
  have hs : ∀ {m} {O : Set E3} {x y : Mo (ZMod p) (closure O2) m}, x ∈ Wo (ZMod p) (closure O2) O m → y ∈ Wo (ZMod p) (closure O2) O m →
      c1 • x + c2 • y ∈ Wo (ZMod p) (closure O2) O m := fun hx hy =>
    Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)
  obtain ⟨y, y1, q, z1, z2⟩ := cdn1 S I0.inv I1.inv h1 h2 h3 (h4.trans subset_closure) hab hab' (hs a1 b1)
    (hs (Wo_mono sdiff_subset a4) (Wo_mono sdiff_subset b4)) (by rw [d_add, d_smul, d_smul, a5, b5, N_add, N_smul, N_smul])
    (c := c1 • a6 + c2 • b6) (y2 := c1 • q1 + c2 • t1) (by rw [d_add, d_smul, d_smul, a9, b9, D_add, D_smul, D_smul]) (hs q2 t2) (by
      rw [d_add, d_smul, d_smul, q3, t3]
      have : c1 • (a6 - r1 • w) + c2 • (b6 - r2 • w) = c1 • a6 + c2 • b6 - (c1 * r1 + c2 * r2) • w := by module
      rw [this, hr, zero_smul, sub_zero])
  refine ⟨c1, c2, hc, rsM S.FA q, Wo_rs S.FA (Wo_mono h4 z1), ?_⟩
  have := congrArg (rsM S.FA) z2
  rw [rs_add, rs_smul, rs_smul, a2, b2, rs_add, N_on_fix (by simp) S.ac S.gF S.FA S.Fc, zero_add, rs_d] at this
  exact this.symm
end P1
end SL

open Set Metric Topology Filter
namespace SL

section path
variable {X : Type*} [MetricSpace X]

def Lk (U : Set X) (ε : ℝ) (a b : X) : Prop :=
  ∃ V : Set X, (IsOpen V ∧ IsPreconnected V ∧ ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ ε) ∧ V ⊆ U ∧ a ∈ V ∧ b ∈ V

theorem lk_ev [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) {ε : ℝ} (he : 0 < ε) {x : X}
    (hx : x ∈ U) : ∃ V : Set X, (IsOpen V ∧ IsPreconnected V ∧ ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ ε) ∧
      V ⊆ U ∧ x ∈ V := by
  obtain ⟨V, hV, h1, h2, h3⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    (inferInstance : LocallyConnectedSpace X) x (U ∩ ball x (ε / 2))
    (inter_mem (hU.mem_nhds hx) (ball_mem_nhds _ (by positivity)))
  refine ⟨V, ⟨h1, h3.isPreconnected, fun a ha b hb => ?_⟩, fun a ha => (hV ha).1, h2⟩
  have h4 := (hV ha).2
  have h5 := (hV hb).2
  rw [mem_ball] at h4 h5
  linarith [dist_triangle_right a b x]

theorem lk_all [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) (hc : IsPreconnected U) {ε : ℝ}
    (he : 0 < ε) {a b : X} (ha : a ∈ U) (hb : b ∈ U) : Relation.ReflTransGen (Lk U ε) a b := by
  refine hc.induction₂ (Relation.ReflTransGen (Lk U ε)) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h => ?_) ha hb
  · obtain ⟨V, h1, h2, h3⟩ := lk_ev hU he hx
    exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (h1.1.mem_nhds h3) fun y hy =>
      Relation.ReflTransGen.single ⟨V, h1, h2, h3, hy⟩)
  · haveI : Std.Symm (Lk U ε) := ⟨fun x y ⟨V, h1, h2, h3, h4⟩ => ⟨V, h1, h2, h4, h3⟩⟩
    exact Relation.ReflTransGen.symmetric.1 _ _ h

theorem lk_chain [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) {ε : ℝ}
    (he : 0 < ε) {a b : X} (ha : a ∈ U) (h : Relation.ReflTransGen (Lk U ε) a b) :
    ∃ m : ℕ, ∃ g : ℕ → X, (a = b → m = 0) ∧ g 0 = a ∧ (∀ i, m ≤ i → g i = b) ∧ ∀ i, Lk U ε (g i) (g (i + 1)) := by
  by_cases hab : a = b
  · subst hab
    obtain ⟨V, h1, h2, h3⟩ := lk_ev hU he ha
    exact ⟨0, fun _ => a, fun _ => rfl, rfl, fun _ _ => rfl, fun _ => ⟨V, h1, h2, h3, h3⟩⟩
  suffices H : ∃ m : ℕ, ∃ g : ℕ → X, g 0 = a ∧ (∀ i, m ≤ i → g i = b) ∧ ∀ i, Lk U ε (g i) (g (i + 1)) by
    obtain ⟨m, g, h1⟩ := H
    exact ⟨m, g, fun h => absurd h hab, h1⟩
  clear hab
  induction h with
  | refl =>
    obtain ⟨V, h1, h2, h3⟩ := lk_ev hU he ha
    exact ⟨0, fun _ => a, rfl, fun _ _ => rfl, fun _ => ⟨V, h1, h2, h3, h3⟩⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, g, h1, h2, h3⟩ := ih
    refine ⟨m + 1, fun i => if i ≤ m then g i else c, by simp [h1], fun i hi => if_neg (by omega), fun i => ?_⟩
    rcases lt_trichotomy i m with h | h | h
    · simp only [if_pos h.le, if_pos (Nat.succ_le_of_lt h)]; exact h3 i
    · subst h
      simp only [le_refl, if_true, if_neg (Nat.not_succ_le_self i), h2 i le_rfl]; exact hbc
    · simp only [if_neg (not_le.2 h), if_neg (show ¬ i + 1 ≤ m by omega)]
      obtain ⟨V, h4, h5, h6, h7⟩ := hbc
      exact ⟨V, h4, h5, h7, h7⟩

structure Lv (x y : X) (ε : ℝ) where
  N : ℕ
  f : ℕ → X
  V : ℕ → Set X
  hN : 0 < N
  h0 : f 0 = x
  h1 : ∀ k, N ≤ k → f k = y
  hV : ∀ k, IsOpen (V k) ∧ IsPreconnected (V k) ∧ ∀ x ∈ V k, ∀ y ∈ V k, dist x y ≤ ε
  hf : ∀ k, f k ∈ V k ∧ f (k + 1) ∈ V k

theorem Lv.step [LocallyConnectedSpace X] {x y : X} {ε ε' : ℝ} (he : 0 < ε') (s : Lv x y ε) :
    ∃ s' : Lv x y ε', ∃ M : ℕ, 0 < M ∧ s'.N = s.N * M ∧ ∀ q, s'.f q ∈ s.V (q / M) := by
  have H := fun k => lk_chain (s.hV k).1 he (s.hf k).1 (lk_all (s.hV k).1 (s.hV k).2.1 he (s.hf k).1 (s.hf k).2)
  choose m g h0 h1 h2 h3 using H
  choose W hW hWV hW1 hW2 using h3
  set M := 1 + (Finset.range s.N).sup m with hM
  have hm : ∀ k, m k ≤ M := by
    intro k
    by_cases hk : k < s.N
    · exact (Finset.le_sup (f := m) (Finset.mem_range.2 hk)).trans (by omega)
    · rw [h0 k (by rw [s.h1 k (by omega), s.h1 (k + 1) (by omega)])]; omega
  have hM0 : 0 < M := by omega
  refine ⟨⟨s.N * M, fun q => g (q / M) (q % M), fun q => W (q / M) (q % M), Nat.mul_pos s.hN hM0, ?_, ?_,
    fun k => hW _ _, fun k => ⟨hW1 _ _, ?_⟩⟩, M, hM0, rfl, fun q => hWV _ _ (hW1 _ _)⟩
  · simp [h1, s.h0]
  · intro k hk
    have h4 : s.N ≤ k / M := (Nat.le_div_iff_mul_le hM0).2 hk
    have h5 := h0 (k / M) (by rw [s.h1 _ h4, s.h1 _ (h4.trans (Nat.le_succ _))])
    show g (k / M) (k % M) = y
    rw [h2 _ _ (by omega), s.h1 _ (h4.trans (Nat.le_succ _))]
  · show g ((k + 1) / M) ((k + 1) % M) ∈ _
    have hr := Nat.mod_lt k hM0
    have e := Nat.div_add_mod k M
    generalize hq : k / M = q at *
    generalize hr' : k % M = r at *
    by_cases h : r + 1 < M
    · have e1 : (k + 1) / M = q := by
        rw [← e, add_assoc, Nat.mul_add_div hM0, Nat.div_eq_of_lt h, add_zero]
      have e2 : (k + 1) % M = r + 1 := by
        rw [← e, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
      rw [e1, e2]; exact hW2 _ _
    · have e0 : k + 1 = M * (q + 1) := by rw [← e, mul_add, mul_one]; omega
      have e1 : (k + 1) / M = q + 1 := by rw [e0, Nat.mul_div_cancel_left _ hM0]
      have e2 : (k + 1) % M = 0 := by rw [e0, Nat.mul_mod_right]
      rw [e1, e2, h1, ← h2 q (r + 1) ((hm q).trans (by omega))]; exact hW2 _ _

theorem pathT [LocallyConnectedSpace X] [CompleteSpace X] [PreconnectedSpace X] (x y : X) : Joined x y := by
  have hp : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  obtain ⟨m0, g0, -, h01, h02, h03⟩ := lk_chain isOpen_univ (hp 0) (mem_univ x)
    (lk_all isOpen_univ isPreconnected_univ (hp 0) (mem_univ x) (mem_univ y))
  choose W0 hW0 _ hW1 hW2 using h03
  let s0 : Lv x y ((1 / 2) ^ 0) := ⟨m0 + 1, g0, W0, Nat.succ_pos _, h01, fun k hk => h02 k (by omega), hW0,
    fun k => ⟨hW1 k, hW2 k⟩⟩
  let s : ∀ n : ℕ, Lv x y ((1 / 2) ^ n) := fun n => Nat.rec s0 (fun n t => (t.step (hp (n + 1))).choose) n
  have hs : ∀ n, ∃ M : ℕ, 0 < M ∧ (s (n + 1)).N = (s n).N * M ∧ ∀ q, (s (n + 1)).f q ∈ (s n).V (q / M) :=
    fun n => ((s n).step (hp (n + 1))).choose_spec
  let F : ℕ → ℝ → X := fun n t => (s n).f ⌊t * (s n).N⌋₊
  have hF : ∀ t n, dist (F n t) (F (n + 1) t) ≤ 1 * (1 / 2) ^ n := by
    intro t n
    obtain ⟨M, hM, h1, h2⟩ := hs n
    have h3 := h2 ⌊t * (s (n + 1)).N⌋₊
    have h4 : ⌊t * (s (n + 1)).N⌋₊ / M = ⌊t * (s n).N⌋₊ := by
      rw [← Nat.floor_div_natCast, h1]
      congr 1
      push_cast
      field_simp
    rw [h4] at h3
    rw [one_mul]
    exact ((s n).hV _).2.2 _ ((s n).hf _).1 _ h3
  have hl : ∀ t, ∃ a, Tendsto (fun n => F n t) atTop (𝓝 a) := fun t =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (hF t))
  choose G hG using hl
  have hd : ∀ t n, dist (F n t) (G t) ≤ 2 * (1 / 2) ^ n := by
    intro t n
    have := dist_le_of_le_geometric_of_tendsto (1 / 2) 1 (by norm_num) (hF t) (hG t) n
    calc _ ≤ _ := this
      _ = _ := by ring
  have hst : ∀ n k, dist ((s n).f k) ((s n).f (k + 1)) ≤ (1 / 2) ^ n := fun n k =>
    ((s n).hV k).2.2 _ ((s n).hf k).1 _ ((s n).hf k).2
  have hcl : ∀ n (t t' : ℝ), 0 ≤ t → t ≤ t' → t' - t < 1 / (s n).N → dist (F n t) (F n t') ≤ (1 / 2) ^ n := by
    intro n t t' h0 h1 h2
    have hN : (0 : ℝ) < (s n).N := by exact_mod_cast (s n).hN
    have h3 : t' * (s n).N < t * (s n).N + 1 := by
      rw [lt_div_iff₀ hN] at h2; linarith
    have h4 : ⌊t * (s n).N⌋₊ ≤ ⌊t' * (s n).N⌋₊ := Nat.floor_mono (by gcongr)
    have h5 : ⌊t' * (s n).N⌋₊ ≤ ⌊t * (s n).N⌋₊ + 1 := by
      rw [← Nat.floor_add_one (by positivity)]; exact Nat.floor_mono h3.le
    show dist ((s n).f _) ((s n).f _) ≤ _
    rcases Nat.lt_or_ge ⌊t * (s n).N⌋₊ ⌊t' * (s n).N⌋₊ with h | h
    · rw [le_antisymm h5 h]; exact hst _ _
    · rw [le_antisymm h h4, dist_self]; positivity
  have hc : ContinuousOn G (Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε he
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 5 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    have hN : (0 : ℝ) < (s n).N := by exact_mod_cast (s n).hN
    refine ⟨1 / (s n).N, by positivity, fun t' ht' h => ?_⟩
    have h6 : dist (F n t') (F n t) ≤ (1 / 2) ^ n := by
      rw [Real.dist_eq, abs_lt] at h
      rcases le_total t t' with h7 | h7
      · rw [dist_comm]; exact hcl n t t' ht.1 h7 (by linarith)
      · exact hcl n t' t ht'.1 h7 (by linarith)
    have h7 := dist_triangle4 (G t') (F n t') (F n t) (G t)
    have h8 := hd t' n
    rw [dist_comm] at h8
    linarith [hd t n]
  have e0 : G 0 = x := tendsto_nhds_unique (hG 0) (by simp [F, (s _).h0])
  have e1 : G 1 = y := tendsto_nhds_unique (hG 1) (by simp [F, (s _).h1])
  exact ⟨⟨⟨fun t => G t, hc.comp_continuous continuous_subtype_val fun t => t.2⟩, by simpa using e0, by simpa using e1⟩⟩

/-- an arc with ends `p`, `q` -/
def Arc (A : Set X) (p q : X) : Prop :=
  ∃ γ : ℝ → X, ∃ a b, a < b ∧ ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧ γ a = p ∧ γ b = q ∧ γ '' Icc a b = A

theorem adm {γ : ℝ → X} (hγ : ContinuousOn γ (Icc 0 1)) (hne : γ 0 ≠ γ 1) : ∃ T : Set ℝ, IsClosed T ∧ T ⊆ Icc 0 1 ∧
    (0 : ℝ) ∈ T ∧ (1 : ℝ) ∈ T ∧ ∀ s ∈ T, ∀ t ∈ T, s < t → (Ioo s t ∩ T = ∅ ↔ γ s = γ t) := by
  let S : Set (Set ℝ) := {T | IsClosed T ∧ T ⊆ Icc 0 1 ∧ (0 : ℝ) ∈ T ∧ (1 : ℝ) ∈ T ∧
    ∀ s ∈ T, ∀ t ∈ T, s < t → Ioo s t ∩ T = ∅ → γ s = γ t}
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hγ
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨T, hT⟩ := zorn_superset S (fun c hc hch => by
    rcases c.eq_empty_or_nonempty with rfl | ⟨T0, hT0⟩
    · refine ⟨Icc 0 1, ⟨isClosed_Icc, Subset.rfl, by simp, by simp, fun s hs t ht hst h => ?_⟩, by simp⟩
      exact absurd h (Set.Nonempty.ne_empty ⟨(s + t) / 2, ⟨by linarith, by linarith⟩, by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩)
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun T h => (hc h).1, (sInter_subset_of_mem hT0).trans (hc hT0).2.1,
      fun T h => (hc h).2.2.1, fun T h => (hc h).2.2.2.1, fun s hs t ht hst h => ?_⟩, fun T h => sInter_subset_of_mem h⟩
    by_contra hd
    have hs1 := (hc hT0).2.1 (hs _ hT0)
    have ht1 := (hc hT0).2.1 (ht _ hT0)
    obtain ⟨δ, hδ, hd1⟩ := hu (dist (γ s) (γ t) / 2) (half_pos (dist_pos.2 hd))
    set η := min (δ / 2) ((t - s) / 3) with hη
    have hη0 : 0 < η := lt_min (by positivity) (by linarith)
    have hη1 : η ≤ δ / 2 := min_le_left _ _
    have hη2 : η ≤ (t - s) / 3 := min_le_right _ _
    obtain ⟨⟨T1, h1⟩, h2⟩ : ∃ T1 : c, Icc (s + η) (t - η) ∩ T1.1 = ∅ := by
      haveI : Nonempty c := ⟨⟨T0, hT0⟩⟩
      refine isCompact_Icc.elim_directed_family_closed (fun T1 : c => T1.1) (fun T1 => (hc T1.2).1) ?_ ?_
      · rw [← subset_empty_iff, ← h, ← sInter_eq_iInter]
        exact fun x hx => ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
      · intro a b
        rcases hch.total a.2 b.2 with h3 | h3
        · exact ⟨a, Subset.rfl, h3⟩
        · exact ⟨b, h3, Subset.rfl⟩
    have c1 : IsCompact (T1 ∩ Icc s (s + η)) := isCompact_Icc.inter_left (hc h1).1
    have c2 : IsCompact (T1 ∩ Icc (t - η) t) := isCompact_Icc.inter_left (hc h1).1
    have m1 := c1.sSup_mem ⟨s, hs _ h1, le_rfl, by linarith⟩
    have m2 := c2.sInf_mem ⟨t, ht _ h1, by linarith, le_rfl⟩
    have g := (hc h1).2.2.2.2 _ m1.1 _ m2.1 (by linarith [m1.2.2, m2.2.1]) (by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hx, hx1⟩
      rcases le_or_gt x (s + η) with h3 | h3
      · exact absurd (le_csSup c1.bddAbove ⟨hx1, by linarith [hx.1, m1.2.1], h3⟩) (not_le.2 hx.1)
      rcases le_or_gt (t - η) x with h4 | h4
      · exact absurd (csInf_le c2.bddBelow ⟨hx1, h4, by linarith [hx.2, m2.2.2]⟩) (not_le.2 hx.2)
      · exact (h2 ▸ (⟨⟨h3.le, h4.le⟩, hx1⟩ : x ∈ Icc (s + η) (t - η) ∩ T1) : x ∈ (∅ : Set ℝ)))
    have d1 := hd1 s hs1 _ ((hc h1).2.1 m1.1) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [m1.2.1, m1.2.2])
    have d2 := hd1 t ht1 _ ((hc h1).2.1 m2.1) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [m2.2.1, m2.2.2])
    rw [← g] at d2
    linarith [dist_triangle_right (γ s) (γ t) (γ (sSup (T1 ∩ Icc s (s + η))))])
  obtain ⟨⟨hT1, hT2, hT3, hT4, hT5⟩, hmin⟩ := hT
  refine ⟨T, hT1, hT2, hT3, hT4, fun s hs t ht hst => ⟨hT5 s hs t ht hst, fun h => ?_⟩⟩
  have h6 : T \ Ioo s t ∈ S := by
    refine ⟨hT1.sdiff isOpen_Ioo, diff_subset.trans hT2, ⟨hT3, fun h => ?_⟩, ⟨hT4, fun h => ?_⟩, ?_⟩
    · linarith [h.1, (hT2 hs).1]
    · linarith [h.2, (hT2 ht).2]
    · rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ huv h7
      by_cases h8 : Ioo u v ∩ T = ∅
      · exact hT5 u hu v hv huv h8
      obtain ⟨w, hw1, hw2⟩ := nonempty_iff_ne_empty.2 h8
      have h9 : w ∈ Ioo s t := by
        by_contra h9
        exact (h7 ▸ (⟨hw1, hw2, h9⟩ : w ∈ Ioo u v ∩ (T \ Ioo s t)) : w ∈ (∅ : Set ℝ))
      have h10 : s ∉ Ioo u v := fun h' => (h7 ▸ (⟨h', hs, fun h => lt_irrefl _ h.1⟩ : s ∈ Ioo u v ∩ (T \ Ioo s t)) : s ∈ (∅ : Set ℝ))
      have h11 : t ∉ Ioo u v := fun h' => (h7 ▸ (⟨h', ht, fun h => lt_irrefl _ h.2⟩ : t ∈ Ioo u v ∩ (T \ Ioo s t)) : t ∈ (∅ : Set ℝ))
      simp only [mem_Ioo, not_and, not_lt] at hu' hv' h9 h10 h11 hw1
      have e1 : u = s := by
        rcases lt_trichotomy u s with h | h | h
        · linarith [h10 h, h9.1]
        · exact h
        · linarith [hu' h, h9.2]
      have e2 : v = t := by
        rcases lt_trichotomy v t with h | h | h
        · linarith [hv' (by linarith), h]
        · exact h
        · linarith [h11 (by linarith)]
      rw [e1, e2, h]
  have h7 := hmin h6 diff_subset
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨hx, hx'⟩
  exact (h7 hx').2 hx

theorem arcT [TopologicalSpace.SeparableSpace X] {x y : X} (h : Joined x y) (hne : x ≠ y) : ∃ A, Arc A x y := by
  obtain ⟨P⟩ := h
  have hP : Continuous P.extend := P.continuous_extend
  set γ : ℝ → X := fun t => P.extend t with hγ
  have g0 : γ 0 = x := P.extend_zero
  have g1 : γ 1 = y := P.extend_one
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := adm (hP.continuousOn (s := Icc 0 1)) (show γ 0 ≠ γ 1 by rw [g0, g1]; exact hne)
  haveI : Nonempty X := ⟨x⟩
  let r := TopologicalSpace.denseSeq X
  let Q : ℝ → Set X := fun t => γ '' (T ∩ Icc 0 t)
  let c : ℝ → ℝ := fun t => ∑' n : ℕ, (1 / 2) ^ n * (1 - min 1 (infDist (r n) (Q t)))
  have hb : ∀ t n, 0 ≤ 1 - min 1 (infDist (r n) (Q t)) ∧ 1 - min 1 (infDist (r n) (Q t)) ≤ 1 := fun t n =>
    ⟨by linarith [min_le_left 1 (infDist (r n) (Q t))], by linarith [le_min zero_le_one (infDist_nonneg (x := r n) (s := Q t))]⟩
  have hsum : ∀ t, Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 - min 1 (infDist (r n) (Q t))) := fun t =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hb t n).1)
      (fun n => mul_le_of_le_one_right (by positivity) (hb t n).2) summable_geometric_two
  have hQn : ∀ t, 0 ≤ t → (Q t).Nonempty := fun t ht => ⟨γ 0, 0, ⟨h3, le_rfl, ht⟩, rfl⟩
  have hmono : ∀ s t, 0 ≤ s → s ≤ t → ∀ n, 1 - min 1 (infDist (r n) (Q s)) ≤ 1 - min 1 (infDist (r n) (Q t)) := by
    intro s t h0 hst n
    have := infDist_le_infDist_of_subset (x := r n) (image_mono (inter_subset_inter_right T (Icc_subset_Icc_right hst))) (hQn s h0)
    linarith [min_le_min_left 1 this]
  have hcm : ∀ s t, 0 ≤ s → s ≤ t → c s ≤ c t := fun s t h0 hst =>
    (hsum s).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hmono s t h0 hst n) (by positivity)) (hsum t)
  have hcp : ∀ a b, IsCompact (T ∩ Icc a b) := fun a b => isCompact_Icc.inter_left h1
  have lA : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ T, 0 ≤ s ∧ s ≤ t ∧ (∀ u ∈ T, u ≤ t → u ≤ s) := by
    intro t ht
    have m := (hcp 0 t).sSup_mem ⟨0, h3, le_rfl, ht.1⟩
    exact ⟨_, m.1, m.2.1, m.2.2, fun u hu hut => le_csSup (hcp 0 t).bddAbove ⟨hu, (h2 hu).1, hut⟩⟩
  have lQ : ∀ s t, s ≤ t → (∀ u ∈ T, u ≤ t → u ≤ s) → Q t = Q s := by
    intro s t hst h
    refine congrArg (γ '' ·) (Set.ext fun u => ⟨fun hu => ⟨hu.1, hu.2.1, h u hu.1 hu.2.2⟩, fun hu => ⟨hu.1, hu.2.1, hu.2.2.trans hst⟩⟩)
  have lB : ∀ s t η, 0 ≤ s → s ≤ t → t ≤ 1 → (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |u - v| ≤ t - s → dist (γ u) (γ v) ≤ η) →
      c t ≤ c s + 2 * η := by
    intro s t η h0 hst ht1 hη
    have hη0 : 0 ≤ η := dist_nonneg.trans (hη s ⟨h0, hst.trans ht1⟩ s ⟨h0, hst.trans ht1⟩ (by simp [hst]))
    have key : ∀ n, infDist (r n) (Q s) - η ≤ infDist (r n) (Q t) := by
      intro n
      rw [le_infDist (hQn t (h0.trans hst))]
      rintro _ ⟨u, ⟨hu, hu0, hut⟩, rfl⟩
      rcases le_or_gt u s with hus | hus
      · linarith [infDist_le_dist_of_mem (x := r n) (show γ u ∈ Q s from ⟨u, ⟨hu, hu0, hus⟩, rfl⟩)]
      obtain ⟨s0, a1, a2, a3, a4⟩ := lA s ⟨h0, hst.trans ht1⟩
      have m := (hcp s t).sInf_mem ⟨u, hu, hus.le, hut⟩
      set s1 := sInf (T ∩ Icc s t)
      have a5 : s1 ≤ u := csInf_le (hcp s t).bddBelow ⟨hu, hus.le, hut⟩
      have a6 : γ s0 = γ s1 := by
        rcases (a3.trans m.2.1).eq_or_lt with h | h
        · rw [h]
        refine (h5 s0 a1 s1 m.1 h).1 (eq_empty_iff_forall_notMem.2 ?_)
        rintro x ⟨hx, hx1⟩
        rcases le_or_gt x s with h' | h'
        · exact absurd (a4 x hx1 h') (not_le.2 hx.1)
        · exact absurd (csInf_le (hcp s t).bddBelow ⟨hx1, h'.le, by linarith [hx.2, m.2.2]⟩) (not_le.2 hx.2)
      have a7 := hη s1 (h2 m.1) u (h2 hu) (by rw [abs_le]; constructor <;> linarith [m.2.1])
      have a8 := infDist_le_dist_of_mem (x := r n) (show γ s0 ∈ Q s from ⟨s0, ⟨a1, a2, a3⟩, rfl⟩)
      rw [a6] at a8
      linarith [dist_triangle_right (r n) (γ s1) (γ u)]
    have hg : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * η := summable_geometric_two.mul_right η
    calc c t ≤ ∑' n : ℕ, ((1 / 2 : ℝ) ^ n * (1 - min 1 (infDist (r n) (Q s))) + (1 / 2) ^ n * η) := by
          refine (hsum t).tsum_le_tsum (fun n => ?_) ((hsum s).add hg)
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := key n
          rcases min_cases 1 (infDist (r n) (Q t)) with h | h <;> rcases min_cases 1 (infDist (r n) (Q s)) with h' | h' <;> linarith
      _ = c s + 2 * η := by rw [(hsum s).tsum_add hg, tsum_mul_right, tsum_geometric_two]
  have hcc : ContinuousOn c (Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε he
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous (hP.continuousOn (s := Icc (0 : ℝ) 1))
    rw [Metric.uniformContinuousOn_iff] at hu
    obtain ⟨δ, hδ, hd⟩ := hu (ε / 4) (by positivity)
    have H : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → t - s < δ → |c s - c t| < ε := by
      intro s hs t ht hst h
      have := lB s t (ε / 4) hs.1 hst ht.2 fun u hu v hv huv => (hd u hu v hv (by rw [Real.dist_eq]; linarith)).le
      rw [abs_lt]; constructor <;> linarith [hcm s t hs.1 hst]
    refine ⟨δ, hδ, fun s hs h => ?_⟩
    rw [Real.dist_eq, abs_lt] at h
    rw [Real.dist_eq]
    rcases le_total s t with h' | h'
    · exact H s hs t ht h' (by linarith)
    · rw [abs_sub_comm]; exact H t ht s hs h' (by linarith)
  have lC : ∀ s ∈ T, ∀ t ∈ T, s < t → γ s ≠ γ t → c s < c t := by
    intro s hs t ht hst hne
    have hQc : IsCompact (Q s) := (hcp 0 s).image hP
    have hn : γ t ∉ Q s := by
      rintro ⟨u, ⟨hu, hu0, hus⟩, he⟩
      have h6 := (h5 u hu t ht (by linarith)).2 he
      rcases hus.eq_or_lt with h | h
      · exact hne (h ▸ he)
      · exact (h6 ▸ (⟨⟨h, hst⟩, hs⟩ : s ∈ Ioo u t ∩ T) : s ∈ (∅ : Set ℝ))
    have hd := (hQc.isClosed.notMem_iff_infDist_pos (hQn s (h2 hs).1)).1 hn
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt (γ t) (show 0 < min 1 (infDist (γ t) (Q s) / 2) by positivity)
    refine (hsum s).tsum_lt_tsum (i := n) (fun n => mul_le_mul_of_nonneg_left (hmono s t (h2 hs).1 hst.le n) (by positivity)) ?_ (hsum t)
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have b1 := infDist_le_dist_of_mem (x := r n) (show γ t ∈ Q t from ⟨t, ⟨ht, (h2 ht).1, le_rfl⟩, rfl⟩)
    have b2 := infDist_le_infDist_add_dist (s := Q s) (x := γ t) (y := r n)
    rw [dist_comm] at b1
    have b3 := lt_min_iff.1 hn
    have b4 : min 1 (infDist (γ t) (Q s) / 2) ≤ min 1 (infDist (r n) (Q s)) := min_le_min_left 1 (by linarith [b3.2])
    have b5 : min 1 (infDist (r n) (Q t)) ≤ infDist (r n) (Q t) := min_le_right _ _
    change dist (γ t) (r n) < _ at hn
    linarith
  have lD : ∀ s ∈ T, ∀ t ∈ T, c s = c t → γ s = γ t := by
    intro s hs t ht h
    by_contra hne
    rcases lt_trichotomy s t with h' | h' | h'
    · exact absurd h (lC s hs t ht h' hne).ne
    · exact hne (h' ▸ rfl)
    · exact absurd h (lC t ht s hs h' (Ne.symm hne)).ne'
  have lE : ∀ s ∈ T, ∀ t ∈ T, γ s = γ t → c s = c t := by
    have H : ∀ s ∈ T, ∀ t ∈ T, s < t → γ s = γ t → c s = c t := by
      intro s hs t ht hst h
      have h6 := (h5 s hs t ht hst).2 h
      have : Q t = Q s := by
        refine Subset.antisymm ?_ (image_mono (inter_subset_inter_right T (Icc_subset_Icc_right hst.le)))
        rintro _ ⟨u, ⟨hu, hu0, hut⟩, rfl⟩
        rcases le_or_gt u s with h7 | h7
        · exact ⟨u, ⟨hu, hu0, h7⟩, rfl⟩
        rcases hut.eq_or_lt with h8 | h8
        · exact ⟨s, ⟨hs, (h2 hs).1, le_rfl⟩, by rw [h8, h]⟩
        · exact absurd (h6 ▸ (⟨⟨h7, h8⟩, hu⟩ : u ∈ Ioo s t ∩ T) : u ∈ (∅ : Set ℝ)) (notMem_empty _)
      show (∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 - min 1 (infDist (r n) (Q s)))) = ∑' n : ℕ, (1 / 2) ^ n * (1 - min 1 (infDist (r n) (Q t)))
      rw [this]
    intro s hs t ht h
    rcases lt_trichotomy s t with h' | h' | h'
    · exact H s hs t ht h' h
    · rw [h']
    · exact (H t ht s hs h' h.symm).symm
  have lF : ∀ y ∈ Icc (c 0) (c 1), ∃ t ∈ T, c t = y := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hcc hy
    obtain ⟨s, a1, a2, a3, a4⟩ := lA t ht
    refine ⟨s, a1, ?_⟩
    show (∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 - min 1 (infDist (r n) (Q s)))) = ∑' n : ℕ, (1 / 2) ^ n * (1 - min 1 (infDist (r n) (Q t)))
    rw [lQ s t a3 a4]
  choose! f hfT hfc using lF
  have c01 : c 0 < c 1 := lC 0 h3 1 h4 one_pos (by rw [g0, g1]; exact hne)
  refine ⟨_, fun y => γ (f y), c 0, c 1, c01, ?_, ?_, ?_, ?_, rfl⟩
  · rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨c '' (T ∩ γ ⁻¹' C), ?_, ?_⟩
    · have : IsCompact (T ∩ γ ⁻¹' C) := (isCompact_Icc.of_isClosed_subset h1 h2).inter_right (hC.preimage hP)
      exact (this.image_of_continuousOn (hcc.mono (inter_subset_left.trans h2))).isClosed
    · ext y
      constructor
      · rintro ⟨h6, h7⟩
        exact ⟨⟨f y, ⟨hfT y h7, h6⟩, hfc y h7⟩, h7⟩
      · rintro ⟨⟨t, ⟨h6, h7⟩, rfl⟩, h8⟩
        refine ⟨?_, h8⟩
        show γ (f (c t)) ∈ C
        rw [lD _ (hfT _ h8) t h6 (hfc _ h8)]; exact h7
  · intro y hy y' hy' h
    rw [← hfc y hy, ← hfc y' hy', lE _ (hfT y hy) _ (hfT y' hy') h]
  · show γ (f (c 0)) = x
    have h8 : c 0 ∈ Icc (c 0) (c 1) := ⟨le_rfl, c01.le⟩
    rw [lD _ (hfT _ h8) 0 h3 (hfc _ h8), g0]
  · show γ (f (c 1)) = y
    have h8 : c 1 ∈ Icc (c 0) (c 1) := ⟨c01.le, le_rfl⟩
    rw [lD _ (hfT _ h8) 1 h4 (hfc _ h8), g1]

end path
end SL

open Set Metric Topology Filter
namespace SL

variable {X : Type*} [MetricSpace X] {Y : Type*} [MetricSpace Y] {A B : Set X} {p q x : X}

theorem Arc.img (h : Arc A p q) {f : X → Y} (hf : ContinuousOn f A) (hi : InjOn f A) : Arc (f '' A) (f p) (f q) := by
  obtain ⟨γ, a, b, hab, h1, h2, rfl, rfl, rfl⟩ := h
  exact ⟨f ∘ γ, a, b, hab, hf.comp h1 (mapsTo_image _ _), hi.comp h2 (mapsTo_image _ _), rfl, rfl, image_comp _ _ _⟩

theorem Arc.symm (h : Arc A p q) : Arc A q p := by
  obtain ⟨γ, a, b, hab, h1, h2, h3, h4, h5⟩ := h
  have hm : MapsTo (fun t => a + b - t) (Icc a b) (Icc a b) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t => γ (a + b - t), a, b, hab, h1.comp (by fun_prop) hm, fun s hs t ht h => ?_, by simp [h4], by simp [h3], ?_⟩
  · have := h2 (hm hs) (hm ht) h
    simp only at this; linarith
  · rw [← h5]
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, hm ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, hm ht, by simp⟩

theorem Arc.l (h : Arc A p q) : p ∈ A := by
  obtain ⟨γ, a, b, hab, h1, h2, rfl, rfl, rfl⟩ := h
  exact ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩

theorem Arc.r (h : Arc A p q) : q ∈ A := h.symm.l

theorem Arc.ne (h : Arc A p q) : p ≠ q := by
  obtain ⟨γ, a, b, hab, h1, h2, rfl, rfl, rfl⟩ := h
  exact fun h => hab.ne (h2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ h)

theorem Arc.cpt (h : Arc A p q) : IsCompact A := by
  obtain ⟨γ, a, b, hab, h1, h2, rfl, rfl, rfl⟩ := h
  exact isCompact_Icc.image_of_continuousOn h1

theorem Arc.con (h : Arc A p q) : IsPreconnected A := by
  obtain ⟨γ, a, b, hab, h1, h2, rfl, rfl, rfl⟩ := h
  exact isPreconnected_Icc.image _ h1

theorem pathP {T : Type*} [TopologicalSpace T] [PolishSpace T] [LocallyConnectedSpace T] [PreconnectedSpace T] (x y : T) : Joined x y := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable T
  exact pathT x y

theorem Arc.int (h : Arc A p q) : IsPreconnected (A \ {p, q}) ∧ (A \ {p, q}).Nonempty ∧ A ⊆ closure (A \ {p, q}) := by
  obtain ⟨γ, a, b, hab, h1, h2, rfl, rfl, rfl⟩ := h
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have e : γ '' Icc a b \ {γ a, γ b} = γ '' Ioo a b := by
    ext y
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h' => h (by simp [h']), lt_of_le_of_ne ht.2 fun h' => h (by simp [h'])⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have ht' := Ioo_subset_Icc_self ht
      refine ⟨⟨t, ht', rfl⟩, ?_⟩
      rintro (h | h)
      · exact ht.1.ne' (h2 ht' ha h)
      · exact ht.2.ne (h2 ht' hb h)
  rw [e]
  refine ⟨isPreconnected_Ioo.image _ (h1.mono Ioo_subset_Icc_self), (nonempty_Ioo.2 hab).image _, ?_⟩
  have := ContinuousOn.image_closure (f := γ) (s := Ioo a b) (by rw [closure_Ioo hab.ne]; exact h1)
  rw [closure_Ioo hab.ne] at this
  exact this

/-- subarc on a parameter interval -/
theorem sub_arc {γ : ℝ → X} {a b s t : ℝ} (h1 : ContinuousOn γ (Icc a b)) (h2 : InjOn γ (Icc a b)) (hs : a ≤ s) (hst : s < t)
    (ht : t ≤ b) : Arc (γ '' Icc s t) (γ s) (γ t) :=
  ⟨γ, s, t, hst, h1.mono (Icc_subset_Icc hs ht), h2.mono (Icc_subset_Icc hs ht), rfl, rfl, rfl⟩

theorem Arc.split (h : Arc A p q) (hx : x ∈ A) (h1 : x ≠ p) (h2 : x ≠ q) : ∃ A1 A2, Arc A1 p x ∧ Arc A2 x q ∧
    A1 ∪ A2 = A ∧ A1 ∩ A2 = {x} := by
  obtain ⟨γ, a, b, hab, h3, h4, rfl, rfl, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := hx
  have h5 : a < t := lt_of_le_of_ne ht.1 fun h => h1 (by rw [h])
  have h6 : t < b := lt_of_le_of_ne ht.2 fun h => h2 (by rw [h])
  refine ⟨_, _, sub_arc h3 h4 le_rfl h5 ht.2, sub_arc h3 h4 ht.1 h6 le_rfl, ?_, ?_⟩
  · rw [← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]
  · rw [← h4.image_inter (Icc_subset_Icc_right ht.2) (Icc_subset_Icc_left ht.1), Icc_inter_Icc_eq_singleton ht.1 ht.2, image_singleton]

/-- short initial piece -/
theorem Arc.near (h : Arc A p q) {ε : ℝ} (he : 0 < ε) : ∃ x, x ≠ p ∧ x ≠ q ∧ ∃ A1 A2, Arc A1 p x ∧ Arc A2 x q ∧
    A1 ∪ A2 = A ∧ A1 ∩ A2 = {x} ∧ A1 ⊆ ball p ε := by
  obtain ⟨γ, a, b, hab, h3, h4, rfl, rfl, rfl⟩ := h
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨δ, hδ, h5⟩ := Metric.continuousOn_iff.1 h3 a ha ε he
  set t := a + min (δ / 2) ((b - a) / 2) with ht
  have h6 : 0 < min (δ / 2) ((b - a) / 2) := lt_min (by positivity) (by linarith)
  have h7 := min_le_left (δ / 2) ((b - a) / 2)
  have h8 := min_le_right (δ / 2) ((b - a) / 2)
  have ht' : t ∈ Icc a b := ⟨by linarith, by linarith⟩
  refine ⟨γ t, fun h => ?_, fun h => ?_, _, _, sub_arc h3 h4 le_rfl (show a < t by linarith) ht'.2, sub_arc h3 h4 ht'.1 (show t < b by linarith) le_rfl, ?_, ?_, ?_⟩
  · linarith [h4 ht' ha h]
  · linarith [h4 ht' hb h]
  · rw [← image_union, Icc_union_Icc_eq_Icc ht'.1 ht'.2]
  · rw [← h4.image_inter (Icc_subset_Icc_right ht'.2) (Icc_subset_Icc_left ht'.1), Icc_inter_Icc_eq_singleton ht'.1 ht'.2, image_singleton]
  · rintro _ ⟨s, hs, rfl⟩
    exact h5 s ⟨hs.1, hs.2.trans ht'.2⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])

/-- affine reparametrisation to `[c, d]` -/
theorem Arc.param (h : Arc A p q) (c : ℝ) : ∃ γ : ℝ → X, ∃ d, c < d ∧ ContinuousOn γ (Icc c d) ∧ InjOn γ (Icc c d) ∧
    γ c = p ∧ γ d = q ∧ γ '' Icc c d = A := by
  obtain ⟨γ, a, b, hab, h1, h2, h3, h4, h5⟩ := h
  have hm : MapsTo (fun t => t - c + a) (Icc c (c + b - a)) (Icc a b) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun t => γ (t - c + a), c + b - a, by linarith, h1.comp (by fun_prop) hm, fun s hs t ht h => ?_, by simp [h3], ?_, ?_⟩
  · have := h2 (hm hs) (hm ht) h
    simp only at this; linarith
  · rw [← h4]; congr 1; ring
  · rw [← h5]
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, hm ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t - a + c, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp⟩

theorem Arc.trans (h1 : Arc A p x) (h2 : Arc B x q) (h : A ∩ B = {x}) : Arc (A ∪ B) p q := by
  obtain ⟨γ, a, b, hab, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨β, d, hbd, b1, b2, b3, b4, b5⟩ := h2.param b
  have e1 : EqOn (fun t => if t ≤ b then γ t else β t) γ (Icc a b) := fun t ht => if_pos ht.2
  have e2 : EqOn (fun t => if t ≤ b then γ t else β t) β (Icc b d) := fun t ht => by
    rcases ht.1.eq_or_lt with h' | h'
    · simp only [← h', le_refl, if_true, a4, b3]
    · exact if_neg (not_le.2 h')
  have hu : Icc a d = Icc a b ∪ Icc b d := (Icc_union_Icc_eq_Icc hab.le hbd.le).symm
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc b d, γ s = β t → s = t := by
    intro s hs t ht hst
    have h6 : γ s ∈ A ∩ B := ⟨a5 ▸ ⟨s, hs, rfl⟩, b5 ▸ ⟨t, ht, hst.symm⟩⟩
    rw [h] at h6
    rw [a2 hs ⟨hab.le, le_rfl⟩ (h6.trans a4.symm), b2 ht ⟨le_rfl, hbd.le⟩ ((hst.symm.trans h6).trans b3.symm)]
  refine ⟨fun t => if t ≤ b then γ t else β t, a, d, hab.trans hbd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact (a1.congr e1).union_of_isClosed (b1.congr e2) isClosed_Icc isClosed_Icc
  · rw [hu]
    rintro s (hs | hs) t (ht | ht) hst
    · exact a2 hs ht (by rwa [e1 hs, e1 ht] at hst)
    · exact key s hs t ht (by rwa [e1 hs, e2 ht] at hst)
    · exact (key t ht s hs (by rw [e2 hs, e1 ht] at hst; exact hst.symm)).symm
    · exact b2 hs ht (by rwa [e2 hs, e2 ht] at hst)
  · rw [e1 ⟨le_rfl, hab.le⟩, a3]
  · rw [e2 ⟨hbd.le, le_rfl⟩, b4]
  · rw [hu, image_union, e1.image_eq, e2.image_eq, a5, b5]

theorem polU [PolishSpace X] {V F : Set X} (hV : IsOpen V) (hF : IsClosed F) : PolishSpace ↥(V ∪ F) := by
  let O : ℕ → Set X := fun n => V ∪ thickening (1 / ((n : ℝ) + 1)) F
  have hO : ∀ n, IsOpen (O n) := fun n => hV.union isOpen_thickening
  haveI : ∀ n, PolishSpace (O n) := fun n => (hO n).polishSpace
  have hs : ∀ n, V ∪ F ⊆ O n := fun n => union_subset_union_right _ (self_subset_thickening (by positivity) _)
  let j : ↥(V ∪ F) → ∀ n, O n := fun x n => ⟨x.1, hs n x.2⟩
  have hj : Continuous j := continuous_pi fun n => continuous_subtype_val.subtype_mk _
  refine IsClosedEmbedding.polishSpace (f := j) ⟨?_, ?_⟩
  · refine IsEmbedding.of_comp hj ((continuous_subtype_val (p := (· ∈ O 0))).comp (continuous_apply 0)) ?_
    exact IsEmbedding.subtypeVal
  · have : range j = ⋂ n, {f | (f n).1 = (f 0).1} := by
      ext f
      simp only [mem_range, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨x, rfl⟩ n; rfl
      · intro h
        refine ⟨⟨(f 0).1, ?_⟩, funext fun n => Subtype.ext (h n).symm⟩
        by_contra h1
        rw [mem_union, not_or] at h1
        refine h1.2 (hF.closure_eq ▸ Metric.mem_closure_iff.2 fun ε he => ?_)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
        have h2 := (f n).2
        rw [h n] at h2
        obtain ⟨z, hz, h3⟩ := mem_thickening_iff.1 (h2.resolve_left h1.1)
        exact ⟨z, hz, h3.trans hn⟩
    rw [this]
    exact isClosed_iInter fun n => isClosed_eq (continuous_subtype_val.comp (continuous_apply n)) (continuous_subtype_val.comp (continuous_apply 0))

theorem pre_con {S D : Set X} (h : IsPreconnected D) (hD : D ⊆ S) : IsPreconnected (Subtype.val ⁻¹' D : Set S) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_eq_self_of_subset_right hD]
  exact h

/-- local connectedness of `V` at a boundary point -/
def Lp (V : Set X) (p : X) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ a ∈ V, ∀ b ∈ V, dist a p < δ → dist b p < δ →
  ∃ C, IsPreconnected C ∧ C ⊆ V ∧ C ⊆ ball p ε ∧ a ∈ C ∧ b ∈ C

theorem Lp.nb {V : Set X} (h : Lp V p) (hp : p ∈ closure V) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∃ D, IsPreconnected D ∧ D ⊆ (V ∩ ball p ε) ∪ {p} ∧ p ∈ D ∧ V ∩ ball p δ ⊆ D := by
  obtain ⟨δ, hδ, h1⟩ := h ε he
  obtain ⟨a, ha, ha'⟩ := Metric.mem_closure_iff.1 hp δ hδ
  rw [dist_comm] at ha'
  let D0 : Set X := ⋃₀ {C | IsPreconnected C ∧ C ⊆ V ∧ C ⊆ ball p ε ∧ a ∈ C}
  have h2 : IsPreconnected D0 := isPreconnected_sUnion a _ (fun C hC => hC.2.2.2) fun C hC => hC.1
  have h3 : V ∩ ball p δ ⊆ D0 := fun b hb => by
    obtain ⟨C, c1, c2, c3, c4, c5⟩ := h1 a ha b hb.1 ha' hb.2
    exact ⟨C, ⟨c1, c2, c3, c4⟩, c5⟩
  have h4 : p ∈ closure D0 := Metric.mem_closure_iff.2 fun e he' => by
    obtain ⟨b, hb, hb'⟩ := Metric.mem_closure_iff.1 hp (min e δ) (lt_min he' hδ)
    exact ⟨b, h3 ⟨hb, by rw [mem_ball, dist_comm]; exact hb'.trans_le (min_le_right _ _)⟩, hb'.trans_le (min_le_left _ _)⟩
  refine ⟨δ, hδ, D0 ∪ {p}, h2.subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.2 h4)), ?_, Or.inr rfl,
    h3.trans subset_union_left⟩
  refine union_subset_union_left _ (sUnion_subset fun C hC => subset_inter hC.2.1 hC.2.2.1)

theorem arcV [LocallyConnectedSpace X] [PolishSpace X] {V : Set X} (hV : IsOpen V) (hc : IsPreconnected V)
    (hp : p ∈ closure V) (hq : q ∈ closure V) (hpq : p ≠ q) (lp : Lp V p) (lq : Lp V q) :
    ∃ E, Arc E p q ∧ E ⊆ V ∪ {p, q} := by
  haveI : PolishSpace ↥(V ∪ {p, q}) := polU hV (Set.Finite.isClosed (by simp))
  haveI : PreconnectedSpace ↥(V ∪ {p, q}) := by
    rw [← isPreconnected_iff_preconnectedSpace]
    exact hc.subset_closure subset_union_left (union_subset subset_closure (by rintro x (rfl | rfl) <;> assumption))
  have hd := dist_pos.2 hpq
  have H : ∀ r ∈ ({p, q} : Set X), Lp V r → r ∈ closure V → ∀ U ∈ 𝓝 r, ∃ W ∈ 𝓝 r, ∃ D, IsPreconnected D ∧ D ⊆ V ∪ {p, q} ∧ D ⊆ U ∧ W ∩ (V ∪ {p, q}) ⊆ D := by
    intro r hr lr hr' U hU
    obtain ⟨ε, he, h1⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨δ, hδ, D, h2, h3, h4, h5⟩ := lr.nb hr' he
    refine ⟨ball r (min δ (dist p q)), ball_mem_nhds _ (lt_min hδ hd), D, h2, h3.trans (union_subset_union inter_subset_left (singleton_subset_iff.2 hr)),
      h3.trans (union_subset (inter_subset_right.trans h1) (singleton_subset_iff.2 (h1 (mem_ball_self he)))), ?_⟩
    rintro x ⟨hx, hx' | hx'⟩
    · exact h5 ⟨hx', ball_subset_ball (min_le_left _ _) hx⟩
    · have h6 := (mem_ball.1 hx).trans_le (min_le_right _ _)
      have : x = r := by
        rcases hr with rfl | hr <;> rcases hx' with rfl | hx'
        · rfl
        · rw [mem_singleton_iff] at hx'; subst hx'; rw [dist_comm] at h6; exact absurd h6 (lt_irrefl _)
        · rw [mem_singleton_iff] at hr; subst hr; exact absurd h6 (lt_irrefl _)
        · rw [mem_singleton_iff] at hr hx'; rw [hr, hx']
      rw [this]; exact h4
  haveI : LocallyConnectedSpace ↥(V ∪ {p, q}) := by
    rw [locallyConnectedSpace_iff_connected_subsets]
    rintro ⟨x, hx⟩ U hU
    obtain ⟨U', hU', h1⟩ := mem_nhds_subtype _ _ _ |>.1 hU
    have : ∃ W ∈ 𝓝 x, ∃ D, IsPreconnected D ∧ D ⊆ V ∪ {p, q} ∧ D ⊆ U' ∧ W ∩ (V ∪ {p, q}) ⊆ D := by
      rcases hx with hx | rfl | rfl
      · obtain ⟨W, w1, w2, w3, w4⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
          (inferInstance : LocallyConnectedSpace X) x (V ∩ U') (inter_mem (hV.mem_nhds hx) hU')
        exact ⟨W, w2.mem_nhds w3, W, w4.isPreconnected, fun y hy => Or.inl (w1 hy).1, fun y hy => (w1 hy).2, inter_subset_left⟩
      · exact H x (by simp) lp hp U' hU'
      · exact H x (by simp) lq hq U' hU'
    obtain ⟨W, w1, D, d1, d2, d3, d4⟩ := this
    refine ⟨Subtype.val ⁻¹' D, ?_, pre_con d1 d2, (preimage_mono d3).trans h1⟩
    exact mem_nhds_subtype _ _ _ |>.2 ⟨W, w1, fun y hy => d4 ⟨hy, y.2⟩⟩
  have hj : Joined (⟨p, by simp⟩ : ↥(V ∪ {p, q})) ⟨q, by simp⟩ := by
    exact pathP _ _
  obtain ⟨E, hE⟩ := arcT hj (fun h => hpq (congrArg Subtype.val h))
  refine ⟨_, hE.img continuous_subtype_val.continuousOn Subtype.val_injective.injOn, ?_⟩
  rintro _ ⟨y, _, rfl⟩; exact y.2

theorem lp_int [LocallyConnectedSpace X] {V : Set X} (hV : IsOpen V) (hp : p ∈ V) : Lp V p := by
  intro ε he
  obtain ⟨W, w1, w2, w3, w4⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    (inferInstance : LocallyConnectedSpace X) p (V ∩ ball p ε) (inter_mem (hV.mem_nhds hp) (ball_mem_nhds _ he))
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 w2 p w3
  exact ⟨δ, hδ, fun a _ b _ ha hb => ⟨W, w4.isPreconnected, fun y hy => (w1 hy).1, fun y hy => (w1 hy).2, h1 ha, h1 hb⟩⟩

end SL

open Set Metric Topology Filter
namespace SL

abbrev Z2 := ZMod 2

section plane
variable {X : Type*} [MetricSpace X] {A B E J K K1 K2 L : Set X} {p q x y z a b c w : X} {t s : X → X → Z2} {u v : X → Z2} {ε δ : ℝ}

/-- u trivialises t on K at a small scale -/
def Wit (K : Set X) (t : X → X → Z2) (u : X → Z2) : Prop := ∃ ε > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < ε → t x y = u x + u y
def Cob (K : Set X) (t : X → X → Z2) : Prop := ∃ u, Wit K t u
def Coc (K : Set X) (t : X → X → Z2) : Prop := ∃ ε > 0, ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, dist x y < ε → dist y z < ε → dist x z < ε →
  t x y + t y z + t x z = 0

theorem Wit.mono (h : Wit K t u) (h' : K1 ⊆ K) : Wit K1 t u := by
  obtain ⟨ε, he, h⟩ := h
  exact ⟨ε, he, fun x hx y hy => h x (h' hx) y (h' hy)⟩
theorem Cob.mono (h : Cob K t) (h' : K1 ⊆ K) : Cob K1 t := h.imp fun _ h => h.mono h'
theorem Coc.mono (h : Coc K t) (h' : K1 ⊆ K) : Coc K1 t := by
  obtain ⟨ε, he, h⟩ := h
  exact ⟨ε, he, fun x hx y hy z hz => h x (h' hx) y (h' hy) z (h' hz)⟩
theorem Wit.add (h : Wit K t u) (h' : Wit K s v) : Wit K (t + s) (u + v) := by
  obtain ⟨ε, he, h⟩ := h
  obtain ⟨δ, hd, h'⟩ := h'
  refine ⟨min ε δ, lt_min he hd, fun x hx y hy hxy => ?_⟩
  have h1 := h x hx y hy (hxy.trans_le (min_le_left _ _))
  have h2 := h' x hx y hy (hxy.trans_le (min_le_right _ _))
  simp only [Pi.add_apply, h1, h2]; ring
theorem Cob.add (h : Cob K t) (h' : Cob K s) : Cob K (t + s) := by
  obtain ⟨u, h⟩ := h
  obtain ⟨v, h'⟩ := h'
  exact ⟨_, h.add h'⟩
theorem Coc.add (h : Coc K t) (h' : Coc K s) : Coc K (t + s) := by
  obtain ⟨ε, he, h⟩ := h
  obtain ⟨δ, hd, h'⟩ := h'
  refine ⟨min ε δ, lt_min he hd, fun x hx y hy z hz h1 h2 h3 => ?_⟩
  have h4 := h x hx y hy z hz (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _)) (h3.trans_le (min_le_left _ _))
  have h5 := h' x hx y hy z hz (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _)) (h3.trans_le (min_le_right _ _))
  simp only [Pi.add_apply]; linear_combination h4 + h5

/-- two trivialisations differ by a constant on a preconnected set -/
theorem Wit.const (h : Wit K t u) (h' : Wit K t v) (hK : IsPreconnected K) (hx : x ∈ K) (hy : y ∈ K) : u x + v x = u y + v y := by
  obtain ⟨ε, he, h⟩ := h
  obtain ⟨δ, hd, h'⟩ := h'
  refine hK.induction₂ (fun x y => u x + v x = u y + v y) (fun x hx => ?_) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) hx hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (lt_min he hd)), self_mem_nhdsWithin] with y hy hyK
  rw [mem_ball, dist_comm] at hy
  have h1 := h x hx y hyK (hy.trans_le (min_le_left _ _))
  have h2 := h' x hx y hyK (hy.trans_le (min_le_right _ _))
  grind

/-- local agreement of two trivialisations -/
theorem Wit.loc (h : Wit K t u) (h' : Wit K t v) : ∃ ε > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < ε → u x + v x = u y + v y := by
  obtain ⟨ε, he, h⟩ := h
  obtain ⟨δ, hd, h'⟩ := h'
  refine ⟨min ε δ, lt_min he hd, fun x hx y hy hxy => ?_⟩
  have h1 := h x hx y hy (hxy.trans_le (min_le_left _ _))
  have h2 := h' x hx y hy (hxy.trans_le (min_le_right _ _))
  grind

theorem Wit.shift (h : Wit K t u) (c : Z2) : Wit K t (fun x => u x + c) := by
  obtain ⟨ε, he, h⟩ := h
  refine ⟨ε, he, fun x hx y hy hxy => ?_⟩
  have h1 := h x hx y hy hxy
  grind

theorem near2 (h1 : IsCompact K1) (h2 : IsCompact K2) (he : 0 < ε) : ∃ δ > 0, ∀ x ∈ K1, ∀ y ∈ K2, dist x y < δ →
    ∃ z ∈ K1 ∩ K2, dist x z < ε ∧ dist y z < ε := by
  by_contra! H
  have hP : IsCompact ((K1 ×ˢ K2) ∩ {r : X × X | ∀ z ∈ K1 ∩ K2, ε ≤ dist r.1 z ∨ ε ≤ dist r.2 z}) := by
    refine (h1.prod h2).inter_right ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun z => isClosed_iInter fun _ => ?_
    exact (isClosed_le continuous_const (continuous_fst.dist continuous_const)).union (isClosed_le continuous_const (continuous_snd.dist continuous_const))
  obtain ⟨x, hx, y, hy, hxy, h3⟩ := H 1 one_pos
  have hf : ContinuousOn (fun r : X × X => dist r.1 r.2) ((K1 ×ˢ K2) ∩ {r : X × X | ∀ z ∈ K1 ∩ K2, ε ≤ dist r.1 z ∨ ε ≤ dist r.2 z}) := by fun_prop
  obtain ⟨⟨m, n⟩, ⟨hm, hm'⟩, h4⟩ := hP.exists_isMinOn ⟨(x, y), ⟨hx, hy⟩, fun z hz => (lt_or_ge (dist x z) ε).elim (fun h => Or.inr (h3 z hz h)) Or.inl⟩ hf
  have h5 : 0 < dist m n := by
    refine dist_pos.2 ?_
    rintro rfl
    rcases hm' m ⟨hm.1, hm.2⟩ with h | h <;> simp at h <;> linarith
  obtain ⟨x, hx, y, hy, hxy, h3⟩ := H _ h5
  have := h4 (a := (x, y)) ⟨⟨hx, hy⟩, fun z hz => (lt_or_ge (dist x z) ε).elim (fun h => Or.inr (h3 z hz h)) Or.inl⟩
  simp only [Set.mem_ofPred_eq] at this
  linarith

/-- gluing of trivialisations which differ by a constant on the intersection -/
theorem glue2 (h1 : IsCompact K1) (h2 : IsCompact K2) (ht : Coc (K1 ∪ K2) t) (hu : Wit K1 t u) (hv : Wit K2 t v) (c : Z2)
    (h : ∀ x ∈ K1 ∩ K2, u x + v x = c) : ∃ u', Wit (K1 ∪ K2) t u' ∧ (∀ x ∈ K1, u' x = u x) ∧ ∀ x ∈ K2, u' x = v x + c := by
  classical
  obtain ⟨ε0, he0, ht⟩ := ht
  obtain ⟨ε1, he1, hu⟩ := hu
  obtain ⟨ε2, he2, hv⟩ := hv
  have he : 0 < min ε0 (min ε1 ε2) := by positivity
  obtain ⟨δ, hd, h3⟩ := near2 h1 h2 he
  have h7 : ∀ x ∈ K2, (if x ∈ K1 then u x else v x + c) = v x + c := by
    intro x hx
    split_ifs with h'
    · have := h x ⟨h', hx⟩; grind
    · rfl
  have key : ∀ x ∈ K1, ∀ y ∈ K2, dist x y < min δ ε0 → t x y = u x + (v y + c) ∧ t y x = (v y + c) + u x := by
    intro x hx y hy hxy
    obtain ⟨z, hz, h4, h5⟩ := h3 x hx y hy (hxy.trans_le (min_le_left _ _))
    simp only [lt_min_iff] at h4 h5 hxy
    have a1 := hu x hx z hz.1 h4.2.1
    have a2 := hv y hy z hz.2 h5.2.2
    have a3 := ht x (Or.inl hx) y (Or.inr hy) z (Or.inl hz.1) hxy.2 h5.1 h4.1
    have a4 := ht y (Or.inr hy) x (Or.inl hx) z (Or.inl hz.1) (by rw [dist_comm]; exact hxy.2) h4.1 h5.1
    have a5 := h z hz
    constructor <;> grind
  refine ⟨fun x => if x ∈ K1 then u x else v x + c, ⟨min (min δ ε0) (min ε1 ε2), by positivity, ?_⟩, fun x hx => by simp [hx], h7⟩
  intro x hx y hy hxy
  have e1 := hxy.trans_le (min_le_left _ _)
  have e2 := hxy.trans_le (min_le_right _ _)
  simp only [lt_min_iff] at e2
  by_cases hx1 : x ∈ K1
  · by_cases hy1 : y ∈ K1
    · simp only [hx1, hy1, if_true]; exact hu x hx1 y hy1 e2.1
    · simp only [hx1, hy1, if_true, if_false]
      exact (key x hx1 y (hy.resolve_left hy1) e1).1
  · have hx2 := hx.resolve_left hx1
    by_cases hy1 : y ∈ K1
    · simp only [hx1, hy1, if_true, if_false]
      exact (key y hy1 x hx2 (by rw [dist_comm]; exact e1)).2
    · have := hv x hx2 y (hy.resolve_left hy1) e2.2
      simp only [hx1, hy1, if_false]; grind

theorem glueC (h1 : IsCompact K1) (h2 : IsCompact K2) (ht : Coc (K1 ∪ K2) t) (hu : Cob K1 t) (hv : Cob K2 t)
    (h : IsPreconnected (K1 ∩ K2)) : Cob (K1 ∪ K2) t := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  rcases (K1 ∩ K2).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · obtain ⟨u', h', -⟩ := glue2 h1 h2 ht hu hv 0 (by simp [h0])
    exact ⟨u', h'⟩
  · obtain ⟨u', h', -⟩ := glue2 h1 h2 ht hu hv (u x + v x) fun y hy =>
      (hu.mono inter_subset_left).const (hv.mono inter_subset_right) h hy hx
    exact ⟨u', h'⟩

theorem cobS (h : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, t x y + t y z + t x z = 0) : Cob K t := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨0, 1, one_pos, by simp⟩
  · refine ⟨t c, 1, one_pos, fun x hx y hy _ => ?_⟩
    have := h c hc x hx y hy
    grind

theorem cob_ball (h : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, dist x y < ε → dist y z < ε → dist x z < ε → t x y + t y z + t x z = 0)
    (hK : K ⊆ ball c (ε / 2)) : Cob K t := by
  have h1 : ∀ x ∈ K, ∀ y ∈ K, dist x y < ε := fun x hx y hy => by
    have h1 := hK hx
    have h2 := hK hy
    rw [mem_ball] at h1 h2
    linarith [dist_triangle_right x y c]
  exact cobS fun x hx y hy z hz => h x hx y hy z hz (h1 x hx y hy) (h1 y hy z hz) (h1 x hx z hz)

theorem Arc.cob (hA : Arc A p q) (ht : Coc A t) : Cob A t := by
  obtain ⟨γ, a, b, hab, h1, h2, -, -, rfl⟩ := hA
  have ht0 := ht
  obtain ⟨ε, he, ht⟩ := ht
  refine real_ind (P := fun s => Cob (γ '' Icc a s) t) hab.le (fun r hr => ?_) ?_
  · obtain ⟨δ, hd, h3⟩ := Metric.continuousOn_iff.1 h1 r hr (ε / 2) (by positivity)
    refine ⟨δ / 2, by positivity, fun s hs s' hs' h4 h5 h6 h7 => ?_⟩
    have e1 : Icc a s' = Icc a s ∪ Icc s s' := (Icc_union_Icc_eq_Icc hs.1 h5).symm
    have m1 : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    have m2 : Icc s s' ⊆ Icc a b := Icc_subset_Icc hs.1 hs'.2
    rw [e1, image_union]
    refine glueC (isCompact_Icc.image_of_continuousOn (h1.mono m1)) (isCompact_Icc.image_of_continuousOn (h1.mono m2))
      (ht0.mono (by rw [← image_union]; exact image_mono (union_subset m1 m2))) h7 (cob_ball (c := γ r) (ε := ε) (fun x hx y hy z hz =>
        ht x (image_mono m2 hx) y (image_mono m2 hy) z (image_mono m2 hz)) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact h3 x (m2 hx) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    · rw [← h2.image_inter m1 m2, Icc_inter_Icc_eq_singleton hs.1 h5, image_singleton]
      exact isPreconnected_singleton
  · simp only [Icc_self, image_singleton]
    exact cobS (by simp only [mem_singleton_iff]; rintro x rfl y rfl z rfl; exact ht _ ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩ _ ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩ _ ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩ (by simp [he]) (by simp [he]) (by simp [he]))

/-- holonomy criterion for two arcs with common ends -/
theorem jcob (hA : Arc A p q) (hB : Arc B p q) (hAB : A ∩ B = {p, q}) (ht : Coc (A ∪ B) t) (hu : Wit A t u) (hv : Wit B t v) :
    Cob (A ∪ B) t ↔ u p + u q = v p + v q := by
  constructor
  · rintro ⟨w, hw⟩
    have h1 := (hw.mono subset_union_left).const hu hA.con hA.l hA.r
    have h2 := (hw.mono subset_union_right).const hv hB.con hB.l hB.r
    grind
  · intro h
    obtain ⟨u', h', -⟩ := glue2 hA.cpt hB.cpt ht hu hv (u p + v p) (by
      rw [hAB]; rintro x (rfl | rfl)
      · rfl
      · grind)
    exact ⟨u', h'⟩

/-- parity of nontrivial cycles in a theta curve -/
theorem theta3 (hA : Arc A p q) (hB : Arc B p q) (hE : Arc E p q) (hAB : A ∩ B = {p, q}) (hAE : A ∩ E = {p, q}) (hBE : B ∩ E = {p, q})
    (ht : Coc (A ∪ B ∪ E) t) : (Cob (A ∪ E) t → (Cob (B ∪ E) t ↔ Cob (A ∪ B) t)) ∧ (¬ Cob (A ∪ E) t → (Cob (B ∪ E) t ↔ ¬ Cob (A ∪ B) t)) := by
  have m1 : A ⊆ A ∪ B ∪ E := fun x hx => Or.inl (Or.inl hx)
  have m2 : B ⊆ A ∪ B ∪ E := fun x hx => Or.inl (Or.inr hx)
  have m3 : E ⊆ A ∪ B ∪ E := fun x hx => Or.inr hx
  obtain ⟨u, hu⟩ := hA.cob (ht.mono m1)
  obtain ⟨v, hv⟩ := hB.cob (ht.mono m2)
  obtain ⟨w, hw⟩ := hE.cob (ht.mono m3)
  rw [jcob hA hB hAB (ht.mono (union_subset m1 m2)) hu hv, jcob hA hE hAE (ht.mono (union_subset m1 m3)) hu hw,
    jcob hB hE hBE (ht.mono (union_subset m2 m3)) hv hw]
  generalize u p = a1, u q = a2, v p = a3, v q = a4, w p = a5, w q = a6
  revert a1 a2 a3 a4 a5 a6
  decide

/-- two nontrivial classes on a circle have trivial sum -/
theorem two_cob (hA : Arc A p q) (hB : Arc B p q) (hAB : A ∩ B = {p, q}) (ht : Coc (A ∪ B) t) (hs : Coc (A ∪ B) s)
    (h1 : ¬ Cob (A ∪ B) t) (h2 : ¬ Cob (A ∪ B) s) : Cob (A ∪ B) (t + s) := by
  obtain ⟨u, hu⟩ := hA.cob (ht.mono subset_union_left)
  obtain ⟨v, hv⟩ := hB.cob (ht.mono subset_union_right)
  obtain ⟨u', hu'⟩ := hA.cob (hs.mono subset_union_left)
  obtain ⟨v', hv'⟩ := hB.cob (hs.mono subset_union_right)
  rw [jcob hA hB hAB ht hu hv] at h1
  rw [jcob hA hB hAB hs hu' hv'] at h2
  rw [jcob hA hB hAB (ht.add hs) (hu.add hu') (hv.add hv')]
  simp only [Pi.add_apply]
  revert h1 h2
  generalize u p = a1, u q = a2, v p = a3, v q = a4, u' p = a5, u' q = a6, v' p = a7, v' q = a8
  revert a1 a2 a3 a4 a5 a6 a7 a8
  decide

/-- connection of two points off a set -/
def Con (K : Set X) (a b : X) : Prop := ∃ C, IsPreconnected C ∧ Disjoint C K ∧ a ∈ C ∧ b ∈ C

theorem con_iff : Con K a b ↔ b ∈ connectedComponentIn Kᶜ a := by
  constructor
  · rintro ⟨C, h1, h2, h3, h4⟩
    exact h1.subset_connectedComponentIn h3 (subset_compl_iff_disjoint_right.2 h2) h4
  · intro h
    refine ⟨_, isPreconnected_connectedComponentIn, subset_compl_iff_disjoint_right.1 (connectedComponentIn_subset _ _), ?_, h⟩
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, h⟩)
theorem Con.symm (h : Con K a b) : Con K b a := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  exact ⟨C, h1, h2, h4, h3⟩
theorem Con.trans (h : Con K a b) (h' : Con K b c) : Con K a c := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  obtain ⟨C', h1', h2', h3', h4'⟩ := h'
  exact ⟨C ∪ C', h1.union b h4 h3' h1', disjoint_union_left.2 ⟨h2, h2'⟩, Or.inl h3, Or.inr h4'⟩
theorem Con.mono (h : Con K a b) (h' : K1 ⊆ K) : Con K1 a b := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  exact ⟨C, h1, h2.mono_right h', h3, h4⟩
theorem Con.off (h : Con K a b) : a ∉ K ∧ b ∉ K := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  exact ⟨disjoint_left.1 h2 h3, disjoint_left.1 h2 h4⟩
theorem Con.rfl' (h : a ∉ K) : Con K a a := ⟨{a}, isPreconnected_singleton, disjoint_singleton_left.2 h, by simp⟩
theorem Con.near [LocallyConnectedSpace X] (hK : IsClosed K) (h : a ∉ K) : ∀ᶠ y in 𝓝 a, Con K a y := by
  have := connectedComponentIn_mem_nhds (hK.isOpen_compl.mem_nhds h)
  filter_upwards [this] with y hy using con_iff.2 hy

/-- a connected set avoiding a compact set avoids a neighbourhood of it -/
theorem Con.thick [LocallyConnectedSpace X] (hK : IsClosed K) (h : Con K a b) : ∃ r > 0, Con (cthickening r K) a b := by
  obtain ⟨C, h1, h2, h3, h4⟩ := h
  refine h1.induction₂ (fun a b => ∃ r > 0, Con (cthickening r K) a b) (fun x hx => ?_) (fun x y z _ _ _ => ?_) (fun x y _ _ => ?_) h3 h4
  · have hx' : x ∉ K := disjoint_left.1 h2 hx
    obtain ⟨r, hr, h5⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x hx'
    have h6 : x ∉ cthickening (r / 2) K := by
      intro h
      rw [cthickening_eq_iInter_thickening (by positivity)] at h
      simp only [mem_iInter] at h
      obtain ⟨y, hy, h7⟩ := mem_thickening_iff.1 (h r (by linarith))
      exact h5 (by rw [mem_ball, dist_comm]; exact h7) hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Con.near isClosed_cthickening h6)] with y hy
    exact ⟨_, by positivity, hy⟩
  · rintro ⟨r, hr, h⟩ ⟨r', hr', h'⟩
    exact ⟨min r r', lt_min hr hr', (h.mono (cthickening_mono (min_le_left _ _) _)).trans (h'.mono (cthickening_mono (min_le_right _ _) _))⟩
  · rintro ⟨r, hr, h⟩; exact ⟨r, hr, h.symm⟩

/-- Jordan curves with marked points -/
def JC2 (J : Set X) (p q : X) : Prop := ∃ A B, Arc A p q ∧ Arc B p q ∧ A ∩ B = {p, q} ∧ J = A ∪ B
def JC (J : Set X) : Prop := ∃ p q, JC2 J p q

theorem JC2.symm (h : JC2 J p q) : JC2 J q p := by
  obtain ⟨A, B, h1, h2, h3, h4⟩ := h
  exact ⟨A, B, h1.symm, h2.symm, by rw [h3, pair_comm], h4⟩
theorem JC2.mv (h : JC2 J p q) (hx : x ∈ J) (hxq : x ≠ q) : JC2 J x q := by
  obtain ⟨A, B, h1, h2, h3, rfl⟩ := h
  by_cases hxp : x = p
  · subst hxp; exact ⟨A, B, h1, h2, h3, rfl⟩
  wlog hA : x ∈ A generalizing A B
  · have := this B A h2 h1 (by rw [inter_comm, h3]) (by rwa [union_comm]) (hx.resolve_left hA)
    rwa [union_comm] at this
  obtain ⟨A1, A2, a1, a2, a3, a4⟩ := h1.split hA hxp hxq
  have b1 : A1 ⊆ A := a3 ▸ subset_union_left
  have b2 : A2 ⊆ A := a3 ▸ subset_union_right
  have b3 : A1 ∩ B = {p} := by
    refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨a1.l, h2.l⟩)
    rcases (h3 ▸ (⟨b1 hy.1, hy.2⟩ : y ∈ A ∩ B) : y ∈ ({p, q} : Set X)) with h | h
    · exact h
    · rw [mem_singleton_iff] at h; subst h
      exact absurd (a4 ▸ (⟨hy.1, a2.r⟩ : y ∈ A1 ∩ A2) : y ∈ ({x} : Set X)) fun h => hxq h.symm
  refine ⟨A2, A1 ∪ B, a2, a1.symm.trans h2 b3, ?_, by rw [← a3, union_comm A1 A2, union_assoc]⟩
  rw [inter_union_distrib_left, inter_comm A2 A1, a4]
  refine Subset.antisymm (union_subset (by simp) fun y hy => ?_) ?_
  · rcases (h3 ▸ (⟨b2 hy.1, hy.2⟩ : y ∈ A ∩ B) : y ∈ ({p, q} : Set X)) with h | h
    · subst h
      exact absurd (a4 ▸ (⟨a1.l, hy.1⟩ : y ∈ A1 ∩ A2) : y ∈ ({x} : Set X)) fun h => hxp h.symm
    · rw [mem_singleton_iff] at h; subst h; simp
  · rintro y (rfl | rfl)
    · simp
    · exact Or.inr ⟨a2.r, h2.r⟩
theorem JC2.ne (h : JC2 J p q) : p ≠ q := by obtain ⟨A, B, h, -⟩ := h; exact h.ne
theorem JC2.l (h : JC2 J p q) : p ∈ J := by obtain ⟨A, B, h, -, -, rfl⟩ := h; exact Or.inl h.l
theorem JC.two (h : JC J) (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≠ y) : JC2 J x y := by
  obtain ⟨p, q, h⟩ := h
  by_cases hq : x = q
  · subst hq
    exact (h.mv hy hxy.symm).symm
  · exact ((h.mv hx hq).symm.mv hy hxy.symm).symm
theorem JC.ex (h : JC J) (hx : x ∈ J) : ∃ y, JC2 J x y := by
  obtain ⟨p, q, h⟩ := h
  by_cases hq : x = q
  · subst hq; exact ⟨p, h.symm⟩
  · exact ⟨q, h.mv hx hq⟩
theorem JC.cpt (h : JC J) : IsCompact J := by
  obtain ⟨p, q, A, B, h1, h2, h3, rfl⟩ := h
  exact h1.cpt.union h2.cpt
theorem JC.con (h : JC J) : IsPreconnected J := by
  obtain ⟨p, q, A, B, h1, h2, h3, rfl⟩ := h
  exact h1.con.union p h1.l h2.l h2.con
/-- a Jordan curve minus a small neighbourhood of a point -/
theorem JC.cut (h : JC J) (hx : x ∈ J) (he : 0 < ε) : ∃ L, IsCompact L ∧ IsPreconnected L ∧ L ⊆ J ∧ x ∉ L ∧ J \ L ⊆ ball x ε ∧ ∃ p q, Arc L p q := by
  obtain ⟨q, A, B, h1, h2, h3, rfl⟩ := h.ex hx
  obtain ⟨x1, a1, a2, A1, A2, a3, a4, a5, a6, a7⟩ := h1.near he
  obtain ⟨x2, b1, b2, B1, B2, b3, b4, b5, b6, b7⟩ := h2.near he
  have c1 : A2 ⊆ A := a5 ▸ subset_union_right
  have c2 : B2 ⊆ B := b5 ▸ subset_union_right
  have c3 : x ∉ A2 := fun h => a1 (a6 ▸ (⟨a3.l, h⟩ : x ∈ A1 ∩ A2) : x ∈ ({x1} : Set X)).symm
  have c4 : x ∉ B2 := fun h => b1 (b6 ▸ (⟨b3.l, h⟩ : x ∈ B1 ∩ B2) : x ∈ ({x2} : Set X)).symm
  have c5 : Arc (A2 ∪ B2) x1 x2 := by
    refine a4.trans b4.symm (Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨a4.r, b4.r⟩))
    rcases (h3 ▸ (⟨c1 hy.1, c2 hy.2⟩ : y ∈ A ∩ B) : y ∈ ({x, q} : Set X)) with h | h
    · subst h; exact absurd hy.1 c3
    · exact h
  refine ⟨A2 ∪ B2, c5.cpt, c5.con, union_subset_union c1 c2, fun h => h.elim c3 c4, ?_, _, _, c5⟩
  rw [← a5, ← b5]
  rintro y ⟨(h | h) | (h | h), h'⟩
  · exact a7 h
  · exact absurd (Or.inl h) h'
  · exact b7 h
  · exact absurd (Or.inr h) h'

/-- passing over the gaps of a closed set of reals -/
theorem gapT {T : Set ℝ} (hT : IsClosed T) {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b) (ha : a ∈ T) (hb : b ∈ T) (h0 : P a)
    (h1 : ∀ x ∈ T, x ∈ Icc a b → ∃ δ > 0, ∀ y ∈ T, ∀ z ∈ T, y ∈ Icc a b → z ∈ Icc a b → |y - x| < δ → |z - x| < δ → P y → P z)
    (h2 : ∀ s ∈ T, ∀ s' ∈ T, a ≤ s → s < s' → s' ≤ b → Disjoint (Ioo s s') T → P s → P s') : P b := by
  have key : ∀ r ∈ T, r ∈ Icc a b → Disjoint (Ioc r b) T → P r := by
    refine real_ind (P := fun s => ∀ r ∈ T, r ∈ Icc a s → Disjoint (Ioc r s) T → P r) hab (fun t ht => ?_) ?_
    · have : ∃ δ > 0, ∀ s ∈ Icc a b, ∀ r ∈ T, ∀ s' ∈ Icc a b, t - δ ≤ s → s < r → r ≤ s' → s' ≤ t + δ →
          ∀ y ∈ T, s ≤ y → y ≤ r → P y → P r := by
        by_cases htT : t ∈ T
        · obtain ⟨δ, hd, h3⟩ := h1 t htT ht
          refine ⟨δ / 2, by positivity, fun s hs r hr s' hs' h4 h5 h6 h7 y hy h8 h9 => ?_⟩
          refine h3 y hy r hr ⟨hs.1.trans h8, h9.trans (h6.trans hs'.2)⟩ ⟨hs.1.trans h5.le, h6.trans hs'.2⟩ ?_ ?_ <;>
            rw [abs_lt] <;> constructor <;> linarith
        · obtain ⟨δ, hd, h3⟩ := Metric.isOpen_iff.1 hT.isOpen_compl t htT
          refine ⟨δ / 2, by positivity, fun s hs r hr s' hs' h4 h5 h6 h7 => absurd hr (h3 ?_)⟩
          rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      obtain ⟨δ, hd, h3⟩ := this
      refine ⟨δ, hd, fun s hs s' hs' h4 h5 h6 h7 r hr hrs hd' => ?_⟩
      rcases le_or_gt r s with h8 | h8
      · exact h7 r hr ⟨hrs.1, h8⟩ (hd'.mono_left (Ioc_subset_Ioc_right h5))
      obtain ⟨r1, ⟨a1, a2⟩, a3⟩ := (isCompact_Icc.inter_left hT : IsCompact (T ∩ Icc a s)).exists_isGreatest ⟨a, ha, le_rfl, hs.1⟩
      obtain ⟨r2, ⟨b1, b2⟩, b3⟩ := (isCompact_Icc.inter_left hT : IsCompact (T ∩ Icc s r)).exists_isLeast ⟨r, hr, h8.le, le_rfl⟩
      have c1 : P r1 := h7 r1 a1 a2 (disjoint_left.2 fun y hy hyT => absurd (a3 ⟨hyT, a2.1.trans hy.1.le, hy.2⟩) (not_le.2 hy.1))
      have c2 : P r2 := by
        rcases eq_or_lt_of_le (a2.2.trans b2.1) with h | h
        · rwa [← h]
        · refine h2 r1 a1 r2 b1 a2.1 h (b2.2.trans (hrs.2.trans hs'.2)) (disjoint_left.2 fun y hy hyT => ?_) c1
          rcases le_or_gt y s with h9 | h9
          · exact absurd (a3 ⟨hyT, a2.1.trans hy.1.le, h9⟩) (not_le.2 hy.1)
          · exact absurd (b3 ⟨hyT, h9.le, hy.2.le.trans b2.2⟩) (not_le.2 hy.2)
      exact h3 s hs r hr s' hs' h4 h8 hrs.2 h6 r2 b1 b2.1 b2.2 c2
    · intro r _ hr _
      rwa [le_antisymm hr.2 hr.1]
  exact key b hb ⟨hab, le_rfl⟩ (by simp)

end plane
end SL

open Set Metric Topology Filter
namespace SL

section plane
variable {X : Type*} [MetricSpace X] [LocallyConnectedSpace X] [LocallyCompactSpace X]
  {A B E J K K0 K1 K2 L U U1 V : Set X} {p q x y z a b c w : X} {θ : X → X → X → Z2} {ε δ : ℝ}

/-- planar separation structure -/
structure Pl (θ : X → X → X → Z2) (U U1 : Set X) (w : X) : Prop where
  oU : IsOpen U
  oU1 : IsOpen U1
  sub : U ⊆ U1
  cpt : IsCompact (closure U1)
  w1 : w ∉ U1
  z0 : θ w = 0
  far : ∀ K, IsCompact K → K ⊆ U → ∀ z, z ∉ U1 → Con K z w
  coc : ∀ K, IsCompact K → K ⊆ U → ∀ a, a ∉ K → Coc K (θ a)
  sep : ∀ K, IsCompact K → K ⊆ U → ∀ a b, a ∉ K → b ∉ K → (Con K a b ↔ Cob K (θ a + θ b))
  jor : ∀ J, JC J → J ⊆ U → ∃ a b, a ∉ J ∧ b ∉ J ∧ ¬ Con J a b

def Inn (w : X) (K : Set X) : Set X := {z | z ∉ K ∧ ¬ Con K z w}
def cI (w : X) (K : Set X) : Set X := Inn w K ∪ K

theorem acc (hV : IsOpen V) (h : frontier V ⊆ K0) (hL : K0 \ L ⊆ ball x ε) {C : Set X} (hC : IsPreconnected C)
    (hCL : Disjoint C L) (h1 : (C ∩ V).Nonempty) (h2 : (C \ V).Nonempty) : (V ∩ ball x ε).Nonempty := by
  have : (C ∩ frontier V).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have h3 : C ⊆ V ∪ (closure V)ᶜ := by
      intro y hy
      by_cases hyV : y ∈ V
      · exact Or.inl hyV
      · refine Or.inr fun h' => ?_
        have : y ∈ C ∩ frontier V := ⟨hy, h', by rwa [hV.interior_eq]⟩
        rw [h0] at this; exact this
    obtain ⟨y, hy, h4, h5⟩ := hC V (closure V)ᶜ hV isClosed_closure.isOpen_compl h3 h1
      (by obtain ⟨y, hy, hyV⟩ := h2; exact ⟨y, hy, (h3 hy).resolve_left hyV⟩)
    exact h5 (subset_closure h4)
  obtain ⟨y, hy, h3⟩ := this
  have h4 : y ∈ ball x ε := hL ⟨h h3, disjoint_left.1 hCL hy⟩
  obtain ⟨z, hz⟩ := mem_closure_iff.1 h3.1 _ isOpen_ball h4
  exact ⟨z, hz.2, hz.1⟩

namespace Pl
variable (P : Pl θ U U1 w)
include P

theorem wU : w ∉ U := fun h => P.w1 (P.sub h)
theorem sepw (hK : IsCompact K) (h : K ⊆ U) (ha : a ∉ K) : Con K a w ↔ Cob K (θ a) := by
  rw [P.sep K hK h a w ha fun h' => P.wU (h h'), P.z0, add_zero]

theorem jan (h1 : IsCompact K1) (h2 : IsCompact K2) (h1U : K1 ⊆ U) (h2U : K2 ⊆ U) (h : IsPreconnected (K1 ∩ K2))
    (ha : Con K1 a b) (hb : Con K2 a b) : Con (K1 ∪ K2) a b := by
  have hU := union_subset h1U h2U
  have hc := h1.union h2
  have h3 : a ∉ K1 ∪ K2 := fun h => h.elim ha.off.1 hb.off.1
  have h4 : b ∉ K1 ∪ K2 := fun h => h.elim ha.off.2 hb.off.2
  rw [P.sep _ hc hU a b h3 h4]
  exact glueC h1 h2 ((P.coc _ hc hU a h3).add (P.coc _ hc hU b h4)) ((P.sep K1 h1 h1U a b ha.off.1 ha.off.2).1 ha)
    ((P.sep K2 h2 h2U a b hb.off.1 hb.off.2).1 hb) h

theorem arc (hA : Arc A p q) (hU : A ⊆ U) (ha : a ∉ A) (hb : b ∉ A) : Con A a b :=
  (P.sep _ hA.cpt hU a b ha hb).2 (hA.cob ((P.coc _ hA.cpt hU a ha).add (P.coc _ hA.cpt hU b hb)))

theorem single (hx : x ∈ U) (ha : a ≠ x) (hb : b ≠ x) : Con {x} a b := by
  have hU : {x} ⊆ U := singleton_subset_iff.2 hx
  refine (P.sep _ isCompact_singleton hU a b ha hb).2 ?_
  obtain ⟨ε, he, h⟩ := (P.coc _ isCompact_singleton hU a ha).add (P.coc _ isCompact_singleton hU b hb)
  refine cobS ?_
  simp only [mem_singleton_iff]; rintro y rfl z rfl t rfl
  exact h _ rfl _ rfl _ rfl (by simp [he]) (by simp [he]) (by simp [he])

theorem inn1 (hK : IsCompact K) (hU : K ⊆ U) : Inn w K ⊆ U1 := fun z hz => by
  by_contra h; exact hz.2 (P.far K hK hU z h)

theorem innO (hK : IsCompact K) : IsOpen (Inn w K) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  filter_upwards [Con.near hK.isClosed hz.1] with y hy
  exact ⟨hy.off.2, fun h => hz.2 (hy.trans h)⟩

theorem cIc (hK : IsCompact K) (hU : K ⊆ U) : IsCompact (cI w K) := by
  have : IsClosed (cI w K) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    have h1 : z ∉ K := fun h => hz (Or.inr h)
    have h2 : Con K z w := by by_contra h; exact hz (Or.inl ⟨h1, h⟩)
    filter_upwards [Con.near hK.isClosed h1] with y hy
    rintro (h | h)
    · exact h.2 (hy.symm.trans h2)
    · exact hy.off.2 h
  exact P.cpt.of_isClosed_subset this (union_subset ((P.inn1 hK hU).trans subset_closure) (hU.trans (P.sub.trans subset_closure)))

theorem frK (hK : IsCompact K) (hU : K ⊆ U) : frontier (Inn w K) ⊆ K := by
  intro z hz
  have h1 : z ∈ cI w K := closure_minimal subset_union_left (P.cIc hK hU).isClosed hz.1
  rcases h1 with h | h
  · exact absurd (by rwa [(P.innO hK).interior_eq]) hz.2
  · exact h

theorem jne (hJ : JC J) (hU : J ⊆ U) : (Inn w J).Nonempty := by
  obtain ⟨a, b, ha, hb, h⟩ := P.jor J hJ hU
  by_contra h0
  rw [not_nonempty_iff_eq_empty] at h0
  have h1 : ∀ z, z ∉ J → Con J z w := fun z hz => by
    by_contra h'
    have : z ∈ Inn w J := ⟨hz, h'⟩
    rw [h0] at this; exact this
  exact h ((h1 a ha).trans (h1 b hb).symm)

theorem jcon (hJ : JC J) (hU : J ⊆ U) (ha : a ∈ Inn w J) (hb : b ∈ Inn w J) : Con J a b := by
  rw [P.sep J hJ.cpt hU a b ha.1 hb.1]
  have h1 := ha.2
  have h2 := hb.2
  rw [P.sepw hJ.cpt hU ha.1] at h1
  rw [P.sepw hJ.cpt hU hb.1] at h2
  have h3 := P.coc J hJ.cpt hU a ha.1
  have h4 := P.coc J hJ.cpt hU b hb.1
  obtain ⟨p, q, A, B, hA, hB, hAB, rfl⟩ := hJ
  exact two_cob hA hB hAB h3 h4 h1 h2

omit [LocallyCompactSpace X] in
omit P in
theorem inn_of_con (ha : a ∈ Inn w K) (h : Con K a b) : b ∈ Inn w K := ⟨h.off.2, fun h' => ha.2 (h.trans h')⟩

theorem jcls (hJ : JC J) (hU : J ⊆ U) (ha : a ∈ Inn w J) : Con J a b ↔ b ∈ Inn w J :=
  ⟨fun h => inn_of_con ha h, fun h => P.jcon hJ hU ha h⟩

omit [LocallyCompactSpace X] [LocallyConnectedSpace X] in
omit P in
/-- a set all of whose points are connected inside it -/
theorem pre_of (h : ∀ a ∈ V, ∀ b, Con K a b ↔ b ∈ V) : IsPreconnected V := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact isPreconnected_empty
  have : V = connectedComponentIn Kᶜ a := by ext b; rw [← con_iff, h a ha]
  rw [this]; exact isPreconnected_connectedComponentIn

theorem jpre (hJ : JC J) (hU : J ⊆ U) : IsPreconnected (Inn w J) := pre_of fun a ha b => P.jcls (b := b) hJ hU ha

theorem jacc (hJ : JC J) (hU : J ⊆ U) (hx : x ∈ J) (he : 0 < ε) : (Inn w J ∩ ball x ε).Nonempty ∧ ∃ z ∈ ball x ε, Con J z w := by
  obtain ⟨L, h1, h2, h3, h4, h5, p, q, h6⟩ := hJ.cut hx he
  obtain ⟨z, hz⟩ := P.jne hJ hU
  obtain ⟨C, c1, c2, c3, c4⟩ := P.arc h6 (h3.trans hU) (fun h => hz.1 (h3 h)) (fun h => P.wU (hU (h3 h))) (a := z) (b := w)
  have hw : w ∉ J := fun h => P.wU (hU h)
  constructor
  · exact acc (P.innO hJ.cpt) (P.frK hJ.cpt hU) h5 c1 c2 ⟨z, c3, hz⟩ ⟨w, c4, fun h => h.2 (Con.rfl' hw)⟩
  · have hO : IsOpen {z | Con J w z} := by
      have : {z | Con J w z} = connectedComponentIn Jᶜ w := by ext z; exact con_iff
      rw [this]; exact hJ.cpt.isClosed.isOpen_compl.connectedComponentIn
    have hf : frontier {z | Con J w z} ⊆ J := by
      intro y hy
      by_contra h
      obtain ⟨t, ht⟩ := mem_closure_iff_nhds.1 hy.1 _ (Con.near hJ.cpt.isClosed h)
      have : y ∈ {z | Con J w z} := Con.trans ht.2 (Con.symm ht.1)
      exact hy.2 (by rwa [hO.interior_eq])
    obtain ⟨t, ht, ht'⟩ := acc hO hf h5 c1 c2 ⟨w, c4, Con.rfl' hw⟩ ⟨z, c3, fun h => hz.2 h.symm⟩
    exact ⟨t, ht', ht.symm⟩

/-- small sets do not separate distant points -/
theorem small (hx : x ∈ U) (he : 0 < ε) : ∃ δ > 0, closedBall x δ ⊆ U ∧ IsCompact (closedBall x δ) ∧ ∀ K ⊆ closedBall x δ, ∀ z, z ∉ ball x ε → Con K z w := by
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 P.oU x hx
  have h2 : ∀ δ, δ < r → closedBall x δ ⊆ U := fun δ h => (closedBall_subset_ball h).trans h1
  have h3 : ∀ δ, δ < r → IsCompact (closedBall x δ) := fun δ h => P.cpt.of_isClosed_subset isClosed_closedBall ((h2 δ h).trans (P.sub.trans subset_closure))
  have h4 : IsCompact (closure U1 \ ball x ε) := P.cpt.diff isOpen_ball
  have h5 : ∃ δ > 0, δ < r ∧ ∀ z ∈ closure U1 \ ball x ε, Con (closedBall x δ) z w := by
    refine h4.induction_on (p := fun S => ∃ δ > 0, δ < r ∧ ∀ z ∈ S, Con (closedBall x δ) z w) ⟨r / 2, by positivity, by linarith, by simp⟩
      (fun s t hst => ?_) (fun s t => ?_) (fun z hz => ?_)
    · rintro ⟨δ, h, h', h''⟩; exact ⟨δ, h, h', fun z hz => h'' z (hst hz)⟩
    · rintro ⟨δ, h, h', h''⟩ ⟨δ', k, k', k''⟩
      refine ⟨min δ δ', lt_min h k, (min_le_left _ _).trans_lt h', ?_⟩
      rintro z (hz | hz)
      · exact (h'' z hz).mono (closedBall_subset_closedBall (min_le_left _ _))
      · exact (k'' z hz).mono (closedBall_subset_closedBall (min_le_right _ _))
    · have hzx : z ≠ x := by rintro rfl; exact hz.2 (mem_ball_self he)
      obtain ⟨s, hs, h6⟩ := (P.single hx hzx (by rintro rfl; exact P.wU hx) : Con {x} z w).thick isClosed_singleton
      rw [cthickening_singleton _ hs.le] at h6
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (Con.near isClosed_closedBall h6.off.1), min s (r / 2), by positivity, (min_le_right _ _).trans_lt (by linarith), fun y hy => ?_⟩
      exact (Con.trans (Con.symm hy) h6).mono (closedBall_subset_closedBall (min_le_left _ _))
  obtain ⟨δ, hd, h6, h7⟩ := h5
  refine ⟨δ, hd, h2 δ h6, h3 δ h6, fun K hK z hz => Con.mono ?_ hK⟩
  by_cases h : z ∈ U1
  · exact h7 z ⟨subset_closure h, hz⟩
  · exact P.far _ (h3 δ h6) (h2 δ h6) z h

/-- local connectedness of a complementary domain at a boundary point -/
theorem lcx (hK : IsCompact K0) (hU : K0 ⊆ U) (hx : x ∈ U)
    (h : ∀ ε > 0, ∃ L, IsCompact L ∧ IsPreconnected L ∧ L ⊆ K0 ∧ x ∉ L ∧ K0 \ L ⊆ ball x ε)
    (hV : ∀ a ∈ V, ∀ b, Con K0 a b ↔ b ∈ V) : Lp V x := by
  intro ε0 he0
  obtain ⟨r, hr, h1, h2, -⟩ := P.small hx one_pos
  have he : 0 < min ε0 r := by positivity
  set ε := min ε0 r
  obtain ⟨L, l1, l2, l3, l4, l5⟩ := h (ε / 2) (by positivity)
  have hS : IsCompact (closedBall x ε \ ball x (ε / 2)) :=
    (h2.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (min_le_right _ _))).diff isOpen_ball
  have hSU : closedBall x ε \ ball x (ε / 2) ⊆ U := diff_subset.trans ((closedBall_subset_closedBall (min_le_right _ _)).trans h1)
  have h3 : K0 ∩ (L ∪ closedBall x ε \ ball x (ε / 2)) = L := by
    refine Subset.antisymm ?_ fun y hy => ⟨l3 hy, Or.inl hy⟩
    rintro y ⟨hy, hy' | hy'⟩
    · exact hy'
    · by_contra h; exact hy'.2 (l5 ⟨hy, h⟩)
  have h4 : x ∉ L ∪ closedBall x ε \ ball x (ε / 2) := by
    rintro (h | h)
    · exact l4 h
    · exact h.2 (mem_ball_self (by positivity))
  obtain ⟨δ, hd, h5⟩ := Metric.eventually_nhds_iff_ball.1 (Con.near (l1.union hS).isClosed h4)
  refine ⟨min δ (ε / 2), by positivity, fun a ha b hb hax hbx => ?_⟩
  have h6 := P.jan hK (l1.union hS) hU (union_subset (l3.trans hU) hSU) (by rw [h3]; exact l2) ((hV a ha b).2 hb)
    ((h5 a (hax.trans_le (min_le_left _ _))).symm.trans (h5 b (hbx.trans_le (min_le_left _ _))))
  obtain ⟨C, c1, c2, c3, c4⟩ := h6
  refine ⟨C, c1, fun y hy => (hV a ha y).1 ⟨C, c1, c2.mono_right subset_union_left, c3, hy⟩, ?_, c3, c4⟩
  have h7 : C ⊆ ball x (ε / 2) := by
    refine c1.subset_left_of_subset_union isOpen_ball (isClosed_closedBall (x := x) (ε := ε)).isOpen_compl ?_ (fun y hy => ?_) ⟨a, c3, hax.trans_le (min_le_right _ _)⟩
    · exact disjoint_compl_right_iff_subset.2 (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
    · by_cases h : y ∈ ball x (ε / 2)
      · exact Or.inl h
      · exact Or.inr fun h' => disjoint_left.1 c2 hy (Or.inr (Or.inr ⟨h', h⟩))
  exact h7.trans (ball_subset_ball (by have := min_le_left ε0 r; linarith))

variable [PolishSpace X]

theorem cc1 (hJ : JC J) (hU : J ⊆ U) (hp : p ∈ J) (hq : q ∈ J) (hpq : p ≠ q) : ∃ E, Arc E p q ∧ E ⊆ Inn w J ∪ {p, q} := by
  have h : ∀ x ∈ J, x ∈ closure (Inn w J) ∧ Lp (Inn w J) x := fun x hx => by
    refine ⟨Metric.mem_closure_iff.2 fun ε he => ?_, P.lcx hJ.cpt hU (hU hx) (fun ε he => ?_) fun a ha b => P.jcls hJ hU ha⟩
    · obtain ⟨z, hz, hz'⟩ := (P.jacc hJ hU hx he).1
      exact ⟨z, hz, by rw [dist_comm]; exact hz'⟩
    · obtain ⟨L, h1, h2, h3, h4, h5, -⟩ := hJ.cut hx he
      exact ⟨L, h1, h2, h3, h4, h5⟩
  exact arcV (P.innO hJ.cpt) (P.jpre hJ hU) (h p hp).1 (h q hq).1 hpq (h p hp).2 (h q hq).2

/-- crosscut through a given point with given ends -/
theorem cc2 (hJ : JC J) (hU : J ⊆ U) (hI : Inn w J ⊆ U) (hy : y ∈ Inn w J) (ha : a ∈ J) (hb : b ∈ J) (hab : a ≠ b) :
    ∃ E, Arc E a b ∧ E ⊆ Inn w J ∪ {a, b} ∧ y ∈ E := by
  have hcl : ∀ x ∈ J, x ∈ closure (Inn w J) := fun x hx => Metric.mem_closure_iff.2 fun ε he => by
    obtain ⟨z, hz, hz'⟩ := (P.jacc hJ hU hx he).1
    exact ⟨z, hz, by rw [dist_comm]; exact hz'⟩
  have hlp : Lp (Inn w J) a := P.lcx hJ.cpt hU (hU ha) (fun ε he => by
    obtain ⟨L, h1, h2, h3, h4, h5, -⟩ := hJ.cut ha he
    exact ⟨L, h1, h2, h3, h4, h5⟩) fun a ha b => P.jcls hJ hU ha
  have hay : a ≠ y := by rintro rfl; exact hy.1 ha
  obtain ⟨E1, e1, e2⟩ := arcV (P.innO hJ.cpt) (P.jpre hJ hU) (hcl a ha) (subset_closure hy) hay hlp (lp_int (P.innO hJ.cpt) hy)
  have e3 : J ∩ E1 = {a} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 ⟨ha, e1.l⟩)
    rcases e2 hz.2 with h | h | h
    · exact absurd hz.1 h.1
    · exact h
    · rw [mem_singleton_iff] at h; subst h; exact absurd hz.1 hy.1
  have e4 : E1 ⊆ U := fun z hz => by
    rcases e2 hz with h | h | h
    · exact hI h
    · rw [h]; exact hU ha
    · rw [mem_singleton_iff] at h; rw [h]; exact hI hy
  have hK : IsCompact (J ∪ E1) := hJ.cpt.union e1.cpt
  have hKU : J ∪ E1 ⊆ U := union_subset hU e4
  have hV : ∀ z ∈ Inn w J \ E1, ∀ z', Con (J ∪ E1) z z' ↔ z' ∈ Inn w J \ E1 := by
    intro z hz z'
    constructor
    · intro h
      exact ⟨inn_of_con hz.1 (h.mono subset_union_left), fun h' => h.off.2 (Or.inr h')⟩
    · intro h
      exact P.jan hJ.cpt e1.cpt hU e4 (by rw [e3]; exact isPreconnected_singleton) (P.jcon hJ hU hz.1 h.1) (P.arc e1 e4 hz.2 h.2)
  have hVo : IsOpen (Inn w J \ E1) := (P.innO hJ.cpt).sdiff e1.cpt.isClosed
  have hbE : b ∉ E1 := fun h => hab (e3 ▸ (⟨hb, h⟩ : b ∈ J ∩ E1) : b ∈ ({a} : Set X)).symm
  have hbV : b ∈ closure (Inn w J \ E1) := by
    rw [diff_eq, inter_comm]
    exact e1.cpt.isClosed.isOpen_compl.inter_closure ⟨hbE, hcl b hb⟩
  have hLy : ∀ ε > 0, ∃ L, IsCompact L ∧ IsPreconnected L ∧ L ⊆ J ∪ E1 ∧ y ∉ L ∧ (J ∪ E1) \ L ⊆ ball y ε ∧ ∀ z ∈ Inn w J \ E1, Con L z y := by
    intro ε he
    obtain ⟨m, m1, m2, M1, M2, m3, m4, m5, m6, m7⟩ := e1.symm.near he
    have m8 : M2 ⊆ E1 := m5 ▸ subset_union_right
    have m9 : y ∉ M2 := fun h => m1 (m6 ▸ (⟨m3.l, h⟩ : y ∈ M1 ∩ M2) : y ∈ ({m} : Set X)).symm
    have m10 : J ∩ M2 = {a} := Subset.antisymm (fun z hz => e3 ▸ ⟨hz.1, m8 hz.2⟩) (singleton_subset_iff.2 ⟨ha, m4.r⟩)
    refine ⟨J ∪ M2, hJ.cpt.union m4.cpt, hJ.con.union a ha m4.r m4.con, union_subset_union_right _ m8, fun h => h.elim hy.1 m9, ?_, fun z hz => ?_⟩
    · rintro z ⟨h | h, h'⟩
      · exact absurd (Or.inl h) h'
      · rw [← m5] at h
        exact h.elim (fun h => m7 h) fun h => absurd (Or.inr h) h'
    · exact P.jan hJ.cpt m4.cpt hU (m8.trans e4) (by rw [m10]; exact isPreconnected_singleton) (P.jcon hJ hU hz.1 hy) (P.arc m4 (m8.trans e4) (fun h => hz.2 (m8 h)) m9)
  have hyV : y ∈ closure (Inn w J \ E1) := Metric.mem_closure_iff.2 fun ε he => by
    obtain ⟨L, l1, l2, l3, l4, l5, l6⟩ := hLy ε he
    obtain ⟨z, hz⟩ : (Inn w J \ E1).Nonempty := closure_nonempty_iff.1 ⟨b, hbV⟩
    obtain ⟨C, c1, c2, c3, c4⟩ := l6 z hz
    have hf : frontier (Inn w J \ E1) ⊆ J ∪ E1 := by
      intro t ht
      by_contra h
      obtain ⟨s, hs⟩ := mem_closure_iff_nhds.1 ht.1 _ (Con.near hK.isClosed h)
      exact ht.2 (by rw [hVo.interior_eq]; exact (hV s hs.2 t).1 (Con.symm hs.1))
    obtain ⟨t, ht, ht'⟩ := acc hVo hf l5 c1 c2 ⟨z, c3, hz⟩ ⟨y, c4, fun h => h.2 e1.r⟩
    exact ⟨t, ht, by rw [dist_comm]; exact ht'⟩
  have hyb : y ≠ b := by rintro rfl; exact hy.1 hb
  obtain ⟨E2, f1, f2⟩ := arcV hVo (pre_of hV) hyV hbV hyb
    (P.lcx hK hKU (hI hy) (fun ε he => by obtain ⟨L, l1, l2, l3, l4, l5, l6⟩ := hLy ε he; exact ⟨L, l1, l2, l3, l4, l5⟩) hV)
    (P.lcx hK hKU (hU hb) (fun ε he => by
      obtain ⟨L, l1, l2, l3, l4, l5, -⟩ := hJ.cut hb (ε := min ε (dist a b)) (lt_min he (dist_pos.2 hab))
      have haL : a ∈ L := by
        by_contra h
        have := l5 ⟨ha, h⟩
        exact absurd (mem_ball.1 this) (not_lt.2 (min_le_right _ _))
      refine ⟨L ∪ E1, l1.union e1.cpt, l2.union a haL e1.l e1.con, union_subset_union_left _ l3, fun h => h.elim l4 hbE, ?_⟩
      rintro z ⟨h | h, h'⟩
      · exact ball_subset_ball (min_le_left _ _) (l5 ⟨h, fun h'' => h' (Or.inl h'')⟩)
      · exact absurd (Or.inr h) h') hV)
  have f3 : E1 ∩ E2 = {y} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 ⟨e1.r, f1.l⟩)
    rcases f2 hz.2 with h | h | h
    · exact absurd hz.1 h.2
    · exact h
    · rw [mem_singleton_iff] at h; subst h; exact absurd hz.1 hbE
  refine ⟨E1 ∪ E2, e1.trans f1 f3, ?_, Or.inl e1.r⟩
  rintro z (hz | hz)
  · rcases e2 hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [mem_singleton_iff] at h; subst h; exact Or.inl hy
  · rcases f2 hz with h | h | h
    · exact Or.inl h.1
    · rw [h]; exact Or.inl hy
    · exact Or.inr (Or.inr h)

end Pl
end plane
end SL

open Set Metric Topology Filter
namespace SL

section plane
variable {X : Type*} [MetricSpace X] {A B E J K M N : Set X} {p q x y z a b c w m : X} {t : X → X → Z2} {u v : X → Z2} {e e' : Z2} {ε δ : ℝ}

theorem Arc.sub2 (h : Arc B x y) (hp : p ∈ B) (hq : q ∈ B) (hpq : p ≠ q) : ∃ B' ⊆ B, Arc B' p q := by
  obtain ⟨γ, a, b, hab, h1, h2, -, -, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨s', hs', rfl⟩ := hq
  rcases lt_trichotomy s s' with h | h | h
  · exact ⟨_, image_mono (Icc_subset_Icc hs.1 hs'.2), sub_arc h1 h2 hs.1 h hs'.2⟩
  · exact absurd (by rw [h]) hpq
  · exact ⟨_, image_mono (Icc_subset_Icc hs'.1 hs.2), (sub_arc h1 h2 hs'.1 h hs.2).symm⟩

/-- first point of an arc on a closed set -/
theorem Arc.hit (h : Arc A x y) (hB : IsClosed B) (hy : y ∈ B) (hx : x ∉ B) : ∃ m ∈ B, m ≠ x ∧ ∃ A1 ⊆ A, Arc A1 x m ∧ A1 ∩ B = {m} := by
  obtain ⟨γ, a, b, hab, h1, h2, rfl, rfl, rfl⟩ := h
  have hT : IsCompact (Icc a b ∩ γ ⁻¹' B) := isCompact_Icc.of_isClosed_subset (h1.preimage_isClosed_of_isClosed isClosed_Icc hB) inter_subset_left
  obtain ⟨r, ⟨hr, hr'⟩, h3⟩ := hT.exists_isLeast ⟨b, ⟨hab.le, le_rfl⟩, hy⟩
  have h4 : a < r := lt_of_le_of_ne hr.1 (by rintro rfl; exact hx hr')
  refine ⟨γ r, hr', fun h => h4.ne' (h2 hr ⟨le_rfl, hab.le⟩ h), _, image_mono (Icc_subset_Icc_right hr.2), sub_arc h1 h2 le_rfl h4 hr.2, ?_⟩
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨r, ⟨h4.le, le_rfl⟩, rfl⟩, hr'⟩)
  rintro _ ⟨⟨s, hs, rfl⟩, hs'⟩
  rw [mem_singleton_iff, le_antisymm hs.2 (h3 ⟨⟨hs.1, hs.2.trans hr.2⟩, hs'⟩)]

def Ha (N : Set X) (t : X → X → Z2) (x y : X) (e : Z2) : Prop := (x = y ∧ e = 0) ∨ ∃ A u, Arc A x y ∧ A ⊆ N ∧ Wit A t u ∧ u x + u y = e

theorem uniqA (ht : Coc N t) (hJ : ∀ J ⊆ N, JC J → Cob J t) (hA : Arc A x y) (hB : Arc B x y) (hAN : A ⊆ N) (hBN : B ⊆ N)
    (hu : Wit A t u) (hv : Wit B t v) : u x + u y = v x + v y := by
  have hA0 := hA
  obtain ⟨γ, a, b, hab, h1, h2, rfl, rfl, rfl⟩ := hA
  have hT : IsClosed (Icc a b ∩ γ ⁻¹' B) := h1.preimage_isClosed_of_isClosed isClosed_Icc hB.cpt.isClosed
  have := gapT hT (P := fun s => u (γ s) + v (γ s) = u (γ a) + v (γ a)) hab.le ⟨⟨le_rfl, hab.le⟩, hB.l⟩ ⟨⟨hab.le, le_rfl⟩, hB.r⟩ rfl ?_ ?_
  · grind
  · obtain ⟨ε, he, h3⟩ := (hu.mono (inter_subset_left : γ '' Icc a b ∩ B ⊆ _)).loc (hv.mono inter_subset_right)
    intro s hs _
    obtain ⟨δ, hd, h4⟩ := Metric.continuousOn_iff.1 h1 s hs.1 (ε / 2) (by positivity)
    refine ⟨δ, hd, fun r hr r' hr' _ _ h5 h6 h7 => ?_⟩
    have h8 := h4 r hr.1 h5
    have h9 := h4 r' hr'.1 h6
    rw [← h3 (γ r) ⟨mem_image_of_mem _ hr.1, hr.2⟩ (γ r') ⟨mem_image_of_mem _ hr'.1, hr'.2⟩ (by linarith [dist_triangle_right (γ r) (γ r') (γ s)])]
    exact h7
  · intro s hs s' hs' _ hss _ hd h3
    have a1 := sub_arc h1 h2 hs.1.1 hss hs'.1.2
    have m1 : γ '' Icc s s' ⊆ γ '' Icc a b := image_mono (Icc_subset_Icc hs.1.1 hs'.1.2)
    obtain ⟨B', b1, b2⟩ := hB.sub2 hs.2 hs'.2 a1.ne
    have h4 : γ '' Icc s s' ∩ B' = {γ s, γ s'} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨r, hr, rfl⟩, hr'⟩
        rcases eq_or_lt_of_le hr.1 with h | h
        · subst h; simp
        rcases eq_or_lt_of_le hr.2 with h' | h'
        · subst h'; simp
        · exact absurd ⟨⟨hs.1.1.trans hr.1, hr.2.trans hs'.1.2⟩, b1 hr'⟩ (disjoint_left.1 hd ⟨h, h'⟩)
      · rintro _ (rfl | rfl)
        exacts [⟨a1.l, b2.l⟩, ⟨a1.r, b2.r⟩]
    have hN : γ '' Icc s s' ∪ B' ⊆ N := union_subset (m1.trans hAN) (b1.trans hBN)
    have := (jcob a1 b2 h4 (ht.mono hN) (hu.mono m1) (hv.mono b1)).1 (hJ _ hN ⟨_, _, _, _, a1, b2, h4, rfl⟩)
    grind

theorem Ha.uniq (ht : Coc N t) (hJ : ∀ J ⊆ N, JC J → Cob J t) (h : Ha N t x y e) (h' : Ha N t x y e') : e = e' := by
  rcases h with ⟨h, rfl⟩ | ⟨A, u, h1, h2, h3, rfl⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨A', u', h1', h2', h3', rfl⟩
  · rfl
  · exact absurd h h1'.ne
  · exact absurd h' h1.ne
  · exact uniqA ht hJ h1 h1' h2 h2' h3 h3'
theorem Ha.symm (h : Ha N t x y e) : Ha N t y x e := by
  rcases h with ⟨rfl, rfl⟩ | ⟨A, u, h1, h2, h3, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨A, u, h1.symm, h2, h3, add_comm _ _⟩
theorem Arc.ha (h : Arc A x y) (hAN : A ⊆ N) (hu : Wit A t u) (hm : m ∈ A) (hz : z ∈ A) : Ha N t m z (u m + u z) := by
  by_cases hmz : m = z
  · subst hmz; exact Or.inl ⟨rfl, by grind⟩
  · obtain ⟨B, b1, b2⟩ := h.sub2 hm hz hmz
    exact Or.inr ⟨B, u, b2, b1.trans hAN, hu.mono b1, rfl⟩
theorem Ha.trans (ht : Coc N t) (hJ : ∀ J ⊆ N, JC J → Cob J t) (h : Ha N t x y e) (h' : Ha N t y z e') : Ha N t x z (e + e') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨A, u, h1, h2, h3, rfl⟩
  · rwa [zero_add]
  rcases h' with ⟨rfl, rfl⟩ | ⟨B, v, h1', h2', h3', rfl⟩
  · rw [add_zero]; exact Or.inr ⟨A, u, h1, h2, h3, rfl⟩
  have key : ∀ m ∈ A, m ∈ B → Ha N t x z (u x + u m + (v m + v z)) → Ha N t x z (u x + u y + (v y + v z)) := by
    intro m hm hm' h
    have := (h1.ha h2 h3 hm h1.r).uniq ht hJ (h1'.ha h2' h3' hm' h1'.l)
    convert h using 1; grind
  by_cases hx : x ∈ B
  · refine key x h1.l hx ?_
    convert h1'.ha h2' h3' hx h1'.r using 1; grind
  obtain ⟨m, m1, m2, A1, a1, a2, a3⟩ := h1.hit h1'.cpt.isClosed h1'.l hx
  refine key m (a1 a2.r) m1 ?_
  by_cases hz : m = z
  · subst hz
    convert h1.ha h2 h3 h1.l (a1 a2.r) using 1; grind
  obtain ⟨B1, b1, b2⟩ := h1'.sub2 m1 h1'.r hz
  have h4 := a2.trans b2 (Subset.antisymm ((inter_subset_inter_right _ b1).trans a3.subset) (singleton_subset_iff.2 ⟨a2.r, b2.l⟩))
  have h5 : A1 ∪ B1 ⊆ N := union_subset (a1.trans h2) (b1.trans h2')
  obtain ⟨w, hw⟩ := h4.cob (ht.mono h5)
  refine Or.inr ⟨_, w, h4, h5, hw, ?_⟩
  have e1 := (hw.mono subset_union_left).const (h3.mono a1) a2.con a2.l a2.r
  have e2 := (hw.mono subset_union_right).const (h3'.mono b1) b2.con b2.l b2.r
  grind

/-- a set with small arcs which carries a nontrivial class contains a nontrivial Jordan curve -/
theorem jcl (ht : Coc N t) (hJ : ∀ J ⊆ N, JC J → Cob J t) (hM : M ⊆ N)
    (h : ∀ η > 0, ∃ δ > 0, ∀ x ∈ M, ∀ y ∈ M, x ≠ y → dist x y < δ → ∃ A, Arc A x y ∧ A ⊆ N ∧ A ⊆ ball x η) : Cob M t := by
  classical
  let rep : X → X := fun z => Classical.epsilon (h := ⟨z⟩) fun b => ∃ e, Ha N t b z e
  have hrep : ∀ z, ∃ e, Ha N t (rep z) z e := fun z => Classical.epsilon_spec (p := fun b => ∃ e, Ha N t b z e) ⟨z, 0, Or.inl ⟨rfl, rfl⟩⟩
  choose u hu using hrep
  obtain ⟨ε, he, ht'⟩ := ht
  obtain ⟨δ, hd, h1⟩ := h (ε / 2) (by positivity)
  refine ⟨u, δ, hd, fun x hx y hy hxy => ?_⟩
  have t0 : ∀ x ∈ N, t x x = 0 := fun x hx => by
    have := ht' x hx x hx x hx (by simp [he]) (by simp [he]) (by simp [he]); grind
  by_cases hxy' : x = y
  · subst hxy'; rw [t0 x (hM hx)]; grind
  obtain ⟨A, a1, a2, a3⟩ := h1 x hx y hy hxy' hxy
  have h2 : Wit A t (t x) := by
    refine ⟨ε, he, fun z hz z' hz' h => ?_⟩
    have := ht' x (hM hx) z (a2 hz) z' (a2 hz') (by have := a3 hz; rw [mem_ball, dist_comm] at this; linarith) h (by have := a3 hz'; rw [mem_ball, dist_comm] at this; linarith)
    grind
  have h3 : Ha N t x y (t x y) := by
    have := a1.ha a2 h2 a1.l a1.r
    rwa [t0 x (hM hx), zero_add] at this
  have ht0 : Coc N t := ⟨ε, he, ht'⟩
  have h4 : rep x = rep y := by
    have : (fun b => ∃ e, Ha N t b x e) = fun b => ∃ e, Ha N t b y e := by
      funext b
      exact propext ⟨fun ⟨e, h⟩ => ⟨_, h.trans ht0 hJ h3⟩, fun ⟨e, h⟩ => ⟨_, h.trans ht0 hJ h3.symm⟩⟩
    show @Classical.epsilon X ⟨x⟩ _ = @Classical.epsilon X ⟨y⟩ _
    rw [this]
  have h5 := (hu x).trans ht0 hJ h3
  rw [h4] at h5
  have := h5.uniq ht0 hJ (hu y)
  grind

/-- crosscut data -/
structure Ct (w : X) (J A B E : Set X) (p q : X) : Prop where
  a : Arc A p q
  b : Arc B p q
  e : Arc E p q
  ab : A ∩ B = {p, q}
  j : J = A ∪ B
  s : E ⊆ Inn w J ∪ {p, q}

theorem Ct.symm (h : Ct w J A B E p q) : Ct w J B A E p q := ⟨h.b, h.a, h.e, by rw [inter_comm, h.ab], by rw [h.j, union_comm], h.s⟩
theorem Ct.jc (h : Ct w J A B E p q) : JC J := ⟨p, q, A, B, h.a, h.b, h.ab, h.j⟩
theorem Ct.pJ (h : Ct w J A B E p q) : p ∈ J := by rw [h.j]; exact Or.inl h.a.l
theorem Ct.qJ (h : Ct w J A B E p q) : q ∈ J := by rw [h.j]; exact Or.inl h.a.r
theorem Ct.aJ (h : Ct w J A B E p q) : A ⊆ J := by rw [h.j]; exact subset_union_left
theorem Ct.ej (h : Ct w J A B E p q) : E ∩ J = {p, q} := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · exact (h.s hz.1).resolve_left fun h' => h'.1 hz.2
  · rintro z (rfl | rfl)
    exacts [⟨h.e.l, h.pJ⟩, ⟨h.e.r, h.qJ⟩]
theorem Ct.ae (h : Ct w J A B E p q) : A ∩ E = {p, q} := by
  refine Subset.antisymm (fun z hz => h.ej ▸ ⟨hz.2, h.aJ hz.1⟩) ?_
  rintro z (rfl | rfl)
  exacts [⟨h.a.l, h.e.l⟩, ⟨h.a.r, h.e.r⟩]
theorem Ct.j1 (h : Ct w J A B E p q) : JC (A ∪ E) := ⟨p, q, A, E, h.a, h.e, h.ae, rfl⟩
theorem Ct.ecI (h : Ct w J A B E p q) : E ⊆ cI w J := fun z hz => by
  rcases h.s hz with h' | rfl | h'
  · exact Or.inl h'
  · exact Or.inr h.pJ
  · rw [mem_singleton_iff] at h'; subst h'; exact Or.inr h.qJ

variable [LocallyConnectedSpace X] [LocallyCompactSpace X] {θ : X → X → X → Z2} {U U1 : Set X}

theorem Pl.wJ (P : Pl θ U U1 w) (hU : cI w J ⊆ U) : w ∉ J := fun h => P.wU (hU (Or.inr h))

theorem Ct.off (P : Pl θ U U1 w) (h : Ct w J A B E p q) (hU : cI w J ⊆ U) (hz : Con J z w) : Con (J ∪ E) z w := by
  obtain ⟨C, c1, c2, c3, c4⟩ := hz
  refine ⟨C, c1, disjoint_union_right.2 ⟨c2, disjoint_left.2 fun y hy hyE => ?_⟩, c3, c4⟩
  rcases h.s hyE with h' | h' | h'
  · exact h'.2 ⟨C, c1, c2, hy, c4⟩
  · exact disjoint_left.1 c2 hy (by rw [h']; exact h.pJ)
  · exact disjoint_left.1 c2 hy (by rw [mem_singleton_iff] at h'; rw [h']; exact h.qJ)

theorem Ct.inn (P : Pl θ U U1 w) (h : Ct w J A B E p q) (hU : cI w J ⊆ U) : Inn w (A ∪ E) ⊆ Inn w J \ E := by
  have h1 : A ∪ E ⊆ J ∪ E := union_subset_union_left _ h.aJ
  intro z hz
  have hzE : z ∉ E := fun h => hz.1 (Or.inr h)
  refine ⟨⟨fun hzJ => ?_, fun h' => hz.2 ((h.off P hU h').mono h1)⟩, hzE⟩
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 (Con.near (h.a.cpt.union h.e.cpt).isClosed hz.1)
  obtain ⟨y, hy, hy'⟩ := (P.jacc h.jc (subset_union_right.trans hU) hzJ hr).2
  exact hz.2 ((h2 y hy).trans ((h.off P hU hy').mono h1))

theorem Ct.spl (P : Pl θ U U1 w) (h : Ct w J A B E p q) (hU : cI w J ⊆ U) :
    Disjoint (Inn w (A ∪ E)) (Inn w (B ∪ E)) ∧ Inn w J \ E ⊆ Inn w (A ∪ E) ∪ Inn w (B ∪ E) := by
  have hJU : J ⊆ U := subset_union_right.trans hU
  have hK : IsCompact (A ∪ B ∪ E) := (h.a.cpt.union h.b.cpt).union h.e.cpt
  have hKU : A ∪ B ∪ E ⊆ U := union_subset (h.j ▸ hJU) (h.ecI.trans hU)
  have m1 : A ∪ E ⊆ A ∪ B ∪ E := union_subset_union_left _ subset_union_left
  have m2 : B ∪ E ⊆ A ∪ B ∪ E := union_subset_union_left _ subset_union_right
  have key : ∀ z, z ∈ Inn w J \ E → (Cob (A ∪ E) (θ z) ↔ ¬ Cob (B ∪ E) (θ z)) ∧ z ∉ A ∪ E ∧ z ∉ B ∪ E := by
    intro z hz
    have h0 : z ∉ A ∪ B ∪ E := fun h' => h'.elim (fun h' => hz.1.1 (h.j ▸ h')) hz.2
    have h2 := hz.1.2
    rw [P.sepw h.jc.cpt hJU hz.1.1, h.j] at h2
    have := theta3 h.a h.b h.e h.ab h.ae h.symm.ae (P.coc _ hK hKU z h0)
    exact ⟨by tauto, fun h' => h0 (m1 h'), fun h' => h0 (m2 h')⟩
  constructor
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨h1, h2, h3⟩ := key z (h.inn P hU hz)
    have a1 := hz.2
    have a2 := hz'.2
    rw [P.sepw (h.a.cpt.union h.e.cpt) (m1.trans hKU) h2] at a1
    rw [P.sepw (h.b.cpt.union h.e.cpt) (m2.trans hKU) h3] at a2
    tauto
  · intro z hz
    obtain ⟨h1, h2, h3⟩ := key z hz
    by_contra h'
    have a1 : Con (A ∪ E) z w := by by_contra h4; exact h' (Or.inl ⟨h2, h4⟩)
    have a2 : Con (B ∪ E) z w := by by_contra h4; exact h' (Or.inr ⟨h3, h4⟩)
    rw [P.sepw (h.a.cpt.union h.e.cpt) (m1.trans hKU) h2] at a1
    rw [P.sepw (h.b.cpt.union h.e.cpt) (m2.trans hKU) h3] at a2
    tauto

theorem Ct.cI1 (P : Pl θ U U1 w) (h : Ct w J A B E p q) (hU : cI w J ⊆ U) : cI w (A ∪ E) ⊆ cI w J := by
  rintro z (hz | hz | hz)
  · exact Or.inl (h.inn P hU hz).1
  · exact Or.inr (h.aJ hz)
  · exact h.ecI hz

theorem Ct.cIu (P : Pl θ U U1 w) (h : Ct w J A B E p q) (hU : cI w J ⊆ U) : cI w J ⊆ cI w (A ∪ E) ∪ cI w (B ∪ E) := by
  rintro z (hz | hz)
  · by_cases hE : z ∈ E
    · exact Or.inl (Or.inr (Or.inr hE))
    · exact ((h.spl P hU).2 ⟨hz, hE⟩).imp Or.inl Or.inl
  · rw [h.j] at hz
    exact hz.imp (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inl h)

theorem Ct.cIi (P : Pl θ U U1 w) (h : Ct w J A B E p q) (hU : cI w J ⊆ U) : cI w (A ∪ E) ∩ cI w (B ∪ E) ⊆ E := by
  rintro z ⟨h1, h2⟩
  by_contra hE
  have hJ : ∀ {x}, x ∈ A ∪ B → x ∈ J := fun h' => h.j ▸ h'
  rcases h1 with h1 | h1 | h1
  · rcases h2 with h2 | h2 | h2
    · exact disjoint_left.1 (h.spl P hU).1 h1 h2
    · exact (h.inn P hU h1).1.1 (hJ (Or.inr h2))
    · exact hE h2
  · rcases h2 with h2 | h2 | h2
    · exact (h.symm.inn P hU h2).1.1 (hJ (Or.inl h1))
    · have : z ∈ A ∩ B := ⟨h1, h2⟩
      rw [h.ab, ← h.ae] at this
      exact hE this.2
    · exact hE h2
  · exact hE h1

end plane
end SL

open Set Metric Topology Filter
namespace SL

section plane
variable {X : Type*} [MetricSpace X] {A B E J K K1 K2 M N S : Set X} {p q x y z a b c w m : X} {t : X → X → Z2} {u v : X → Z2} {ε δ : ℝ}

/-- uniform local connectedness -/
def ULC (K : Set X) : Prop := ∀ η > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → ∃ D ⊆ K, IsPreconnected D ∧ x ∈ D ∧ y ∈ D ∧ D ⊆ ball x η

theorem Arc.ulc (h : Arc A p q) : ULC A := by
  obtain ⟨γ, a, b, hab, h1, h2, rfl, rfl, rfl⟩ := h
  intro η he
  obtain ⟨ρ, hr, h3⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous h1) η he
  have hC : IsCompact ((Icc a b ×ˢ Icc a b) ∩ {r : ℝ × ℝ | ρ ≤ dist r.1 r.2}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const (by fun_prop))
  have key : ∃ δ > 0, ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, dist (γ s) (γ r) < δ → dist s r < ρ := by
    rcases ((Icc a b ×ˢ Icc a b) ∩ {r : ℝ × ℝ | ρ ≤ dist r.1 r.2}).eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun s hs r hr _ => ?_⟩
      by_contra h
      have : (s, r) ∈ (Icc a b ×ˢ Icc a b) ∩ {r : ℝ × ℝ | ρ ≤ dist r.1 r.2} := ⟨⟨hs, hr⟩, not_lt.1 h⟩
      rw [h0] at this; exact this
    · have hf : ContinuousOn (fun r : ℝ × ℝ => dist (γ r.1) (γ r.2)) ((Icc a b ×ˢ Icc a b) ∩ {r : ℝ × ℝ | ρ ≤ dist r.1 r.2}) :=
        continuous_dist.comp_continuousOn ((ContinuousOn.comp h1 continuousOn_fst fun r hr => hr.1.1).prodMk (ContinuousOn.comp h1 continuousOn_snd fun r hr => hr.1.2))
      obtain ⟨⟨m, n⟩, ⟨⟨hm, hn⟩, hmn⟩, h4⟩ := hC.exists_isMinOn h0 hf
      refine ⟨dist (γ m) (γ n), dist_pos.2 fun h => ?_, fun s hs r hr h => ?_⟩
      · have h5 : m = n := h2 hm hn h
        subst h5
        simp only [mem_ofPred_eq, dist_self] at hmn; linarith
      · by_contra h'
        have := h4 (a := (s, r)) ⟨⟨hs, hr⟩, not_lt.1 h'⟩
        simp only [mem_ofPred_eq] at this; linarith
  obtain ⟨δ, hd, h4⟩ := key
  refine ⟨δ, hd, ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨r, hr', rfl⟩ h5
  have h6 := h4 s hs r hr' h5
  have h7 : uIcc s r ⊆ Icc a b := uIcc_subset_Icc hs hr'
  refine ⟨γ '' uIcc s r, image_mono h7, isPreconnected_uIcc.image _ (h1.mono h7), mem_image_of_mem _ left_mem_uIcc, mem_image_of_mem _ right_mem_uIcc, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  refine h3 m (h7 hm) s hs (lt_of_le_of_lt ?_ h6)
  rw [dist_comm]
  exact Real.dist_left_le_of_mem_uIcc hm

theorem ULC.union (h1 : ULC K1) (h2 : ULC K2) (c1 : IsCompact K1) (c2 : IsCompact K2) : ULC (K1 ∪ K2) := by
  intro η he
  obtain ⟨δ1, d1, e1⟩ := h1 (η / 2) (by positivity)
  obtain ⟨δ2, d2, e2⟩ := h2 (η / 2) (by positivity)
  obtain ⟨δ, hd, h3⟩ := near2 c1 c2 (show 0 < min (min δ1 δ2) (η / 2) by positivity)
  have key : ∀ x ∈ K1, ∀ y ∈ K2, dist x y < δ → ∃ D ⊆ K1 ∪ K2, IsPreconnected D ∧ x ∈ D ∧ y ∈ D ∧ D ⊆ ball x η ∧ D ⊆ ball y η := by
    intro x hx y hy hxy
    obtain ⟨z, hz, h4, h5⟩ := h3 x hx y hy hxy
    simp only [lt_min_iff] at h4 h5
    obtain ⟨D, a1, a2, a3, a4, a5⟩ := e1 z hz.1 x hx (by rw [dist_comm]; exact h4.1.1)
    obtain ⟨D', b1, b2, b3, b4, b5⟩ := e2 z hz.2 y hy (by rw [dist_comm]; exact h5.1.2)
    have h6 : D ∪ D' ⊆ ball z (η / 2) := union_subset a5 b5
    refine ⟨D ∪ D', union_subset_union a1 b1, a2.union z a3 b3 b2, Or.inl a4, Or.inr b4, ?_, ?_⟩ <;>
    · intro m hm
      have := h6 hm
      rw [mem_ball] at this ⊢
      linarith [dist_triangle_right m x z, dist_triangle_right m y z]
  refine ⟨min δ (min δ1 δ2), by positivity, ?_⟩
  intro x hx y hy hxy
  simp only [lt_min_iff] at hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨D, a1, a2, a3, a4, a5⟩ := e1 x hx y hy hxy.2.1
    exact ⟨D, a1.trans subset_union_left, a2, a3, a4, a5.trans (ball_subset_ball (by linarith))⟩
  · obtain ⟨D, a1, a2, a3, a4, a5, a6⟩ := key x hx y hy hxy.1
    exact ⟨D, a1, a2, a3, a4, a5⟩
  · obtain ⟨D, a1, a2, a3, a4, a5, a6⟩ := key y hy x hx (by rw [dist_comm]; exact hxy.1)
    exact ⟨D, a1, a2, a4, a3, a6⟩
  · obtain ⟨D, a1, a2, a3, a4, a5⟩ := e2 x hx y hy hxy.2.2
    exact ⟨D, a1.trans subset_union_right, a2, a3, a4, a5.trans (ball_subset_ball (by linarith))⟩

theorem JC.ulc (h : JC J) : ULC J := by
  obtain ⟨p, q, A, B, h1, h2, h3, rfl⟩ := h
  exact h1.ulc.union h2.ulc h1.cpt h2.cpt

/-- finitely many gaps of an arc carry all its information relative to a locally connected compact set -/
theorem gapE (hA : Arc A x y) (hK : IsClosed K) (hx : x ∈ K) (hy : y ∈ K) (hd : 0 < δ) : ∃ L : List (Set X),
    (∀ E ∈ L, ∃ p ∈ K, ∃ q ∈ K, Arc E p q ∧ E ⊆ A ∧ E ∩ K = {p, q}) ∧ (∀ E ∈ L, ∀ E' ∈ L, E = E' ∨ Disjoint (E \ K) (E' \ K)) ∧
    ∀ t u v δ1, Wit (K ∪ {z | ∃ E ∈ L, z ∈ E}) t u → Wit A t v → δ ≤ δ1 → (∀ z ∈ A, Cob (closedBall z δ1) t) →
      (∀ x ∈ K, ∀ y ∈ K, dist x y < δ → ∃ D ⊆ K, IsPreconnected D ∧ x ∈ D ∧ y ∈ D ∧ D ⊆ ball x δ1) → ∀ z ∈ A ∩ K, u z + v z = u x + v x := by
  classical
  obtain ⟨γ, a, b, hab, h1, h2, rfl, rfl, rfl⟩ := hA
  have hT : IsClosed (Icc a b ∩ γ ⁻¹' K) := h1.preimage_isClosed_of_isClosed isClosed_Icc hK
  set T := Icc a b ∩ γ ⁻¹' K
  obtain ⟨ρ, hr, h3⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous h1) δ hd
  obtain ⟨g, g1, g2, g3⟩ := (isCompact_Icc (a := a) (b := b)).finite_cover_balls (e := ρ / 2) (by positivity)
  have h4 : ∀ r ∈ Icc a b, r ∉ T → ∃ s ∈ T, ∃ s' ∈ T, s < r ∧ r < s' ∧ Disjoint (Ioo s s') T := by
    intro r hr hrT
    obtain ⟨s, ⟨a1, a2⟩, a3⟩ := (isCompact_Icc.inter_left hT : IsCompact (T ∩ Icc a r)).exists_isGreatest ⟨a, ⟨⟨le_rfl, hab.le⟩, hx⟩, le_rfl, hr.1⟩
    obtain ⟨s', ⟨b1, b2⟩, b3⟩ := (isCompact_Icc.inter_left hT : IsCompact (T ∩ Icc r b)).exists_isLeast ⟨b, ⟨⟨hab.le, le_rfl⟩, hy⟩, hr.2, le_rfl⟩
    have c1 : s < r := lt_of_le_of_ne a2.2 (by rintro rfl; exact hrT a1)
    have c2 : r < s' := lt_of_le_of_ne b2.1 (by rintro rfl; exact hrT b1)
    refine ⟨s, a1, s', b1, c1, c2, disjoint_left.2 fun m hm hmT => ?_⟩
    rcases le_total m r with h | h
    · exact absurd (a3 ⟨hmT, hmT.1.1, h⟩) (not_le.2 hm.1)
    · exact absurd (b3 ⟨hmT, h, hmT.1.2⟩) (not_le.2 hm.2)
  choose! s s1 s' s2 s3 s4 s5 using h4
  have huniq : ∀ r ∈ Icc a b, r ∉ T → ∀ m ∈ T, ∀ m' ∈ T, m < r → r < m' → Disjoint (Ioo m m') T → m = s r ∧ m' = s' r := by
    intro r hr hrT m hm m' hm' h5 h6 h7
    constructor
    · rcases lt_trichotomy m (s r) with h | h | h
      · exact absurd (s1 r hr hrT) (disjoint_left.1 h7 ⟨h, (s3 r hr hrT).trans h6⟩)
      · exact h
      · exact absurd hm (disjoint_left.1 (s5 r hr hrT) ⟨h, h5.trans (s4 r hr hrT)⟩)
    · rcases lt_trichotomy m' (s' r) with h | h | h
      · exact absurd hm' (disjoint_left.1 (s5 r hr hrT) ⟨(s3 r hr hrT).trans h6, h⟩)
      · exact h
      · exact absurd (s2 r hr hrT) (disjoint_left.1 h7 ⟨h5.trans (s4 r hr hrT), h⟩)
  have hL : ∀ E, E ∈ ((g2.toFinset.filter fun r => r ∉ T).toList.map fun r => γ '' Icc (s r) (s' r)) ↔ ∃ r ∈ g, r ∉ T ∧ γ '' Icc (s r) (s' r) = E := by
    intro E; simp [and_assoc]
  have hoff : ∀ r ∈ Icc a b, r ∉ T → γ '' Icc (s r) (s' r) ∩ K ⊆ {γ (s r), γ (s' r)} := by
    rintro r hr hrT _ ⟨⟨m, hm, rfl⟩, hmK⟩
    have hmT : m ∈ T := ⟨⟨(s1 r hr hrT).1.1.trans hm.1, hm.2.trans (s2 r hr hrT).1.2⟩, hmK⟩
    rcases eq_or_lt_of_le hm.1 with h | h
    · rw [h]; simp
    rcases eq_or_lt_of_le hm.2 with h' | h'
    · rw [h']; simp
    exact absurd hmT (disjoint_left.1 (s5 r hr hrT) ⟨h, h'⟩)
  refine ⟨(g2.toFinset.filter fun r => r ∉ T).toList.map fun r => γ '' Icc (s r) (s' r), fun E hE => ?_, fun E hE E' hE' => ?_, ?_⟩
  · obtain ⟨r, hr, hrT, rfl⟩ := (hL E).1 hE
    have hr' := g1 hr
    refine ⟨γ (s r), (s1 r hr' hrT).2, γ (s' r), (s2 r hr' hrT).2, sub_arc h1 h2 (s1 r hr' hrT).1.1 ((s3 r hr' hrT).trans (s4 r hr' hrT)) (s2 r hr' hrT).1.2,
      image_mono (Icc_subset_Icc (s1 r hr' hrT).1.1 (s2 r hr' hrT).1.2), Subset.antisymm (hoff r hr' hrT) ?_⟩
    have h5 := ((s3 r hr' hrT).trans (s4 r hr' hrT)).le
    rintro _ (rfl | rfl)
    exacts [⟨⟨_, ⟨le_rfl, h5⟩, rfl⟩, (s1 r hr' hrT).2⟩, ⟨⟨_, ⟨h5, le_rfl⟩, rfl⟩, (s2 r hr' hrT).2⟩]
  · obtain ⟨r, hr, hrT, rfl⟩ := (hL E).1 hE
    obtain ⟨m, hm, hmT, rfl⟩ := (hL E').1 hE'
    have hr' := g1 hr
    have hm' := g1 hm
    by_contra! H
    obtain ⟨h5, h6⟩ := H
    rw [not_disjoint_iff] at h6
    obtain ⟨_, ⟨⟨n, hn, rfl⟩, hnK⟩, ⟨n', hn', h7⟩, -⟩ := h6
    have i1 : n ∈ Icc a b := ⟨(s1 r hr' hrT).1.1.trans hn.1, hn.2.trans (s2 r hr' hrT).1.2⟩
    have i2 : n' ∈ Icc a b := ⟨(s1 m hm' hmT).1.1.trans hn'.1, hn'.2.trans (s2 m hm' hmT).1.2⟩
    have := h2 i2 i1 h7
    subst this
    have hnT : n' ∉ T := fun h => hnK h.2
    have j1 := huniq n' i1 hnT _ (s1 r hr' hrT) _ (s2 r hr' hrT) (lt_of_le_of_ne hn.1 (by rintro h; exact hnT (h ▸ s1 r hr' hrT)))
      (lt_of_le_of_ne hn.2 (by rintro h; exact hnT (h ▸ s2 r hr' hrT))) (s5 r hr' hrT)
    have j2 := huniq n' i1 hnT _ (s1 m hm' hmT) _ (s2 m hm' hmT) (lt_of_le_of_ne hn'.1 (by rintro h; exact hnT (h ▸ s1 m hm' hmT)))
      (lt_of_le_of_ne hn'.2 (by rintro h; exact hnT (h ▸ s2 m hm' hmT))) (s5 m hm' hmT)
    exact h5 (by rw [j1.1, j1.2, ← j2.1, ← j2.2])
  · rintro t u v δ1 hu hv hd1 h5 h6 _ ⟨⟨r, hr0, rfl⟩, hrK⟩
    have hrT : r ∈ T := ⟨hr0, hrK⟩
    refine gapT hT (P := fun m => u (γ m) + v (γ m) = u (γ a) + v (γ a)) hr0.1 ⟨⟨le_rfl, hab.le⟩, hx⟩ hrT rfl ?_ ?_
    · obtain ⟨η, he, h7⟩ := (hu.mono (inter_subset_right.trans subset_union_left : γ '' Icc a b ∩ K ⊆ _)).loc (hv.mono inter_subset_left)
      intro m hm _
      obtain ⟨δ', hd', h8⟩ := Metric.continuousOn_iff.1 h1 m hm.1 (η / 2) (by positivity)
      refine ⟨δ', hd', fun n hn n' hn' _ _ k1 k2 k3 => ?_⟩
      have k4 := h8 n hn.1 k1
      have k5 := h8 n' hn'.1 k2
      rw [← h7 (γ n) ⟨mem_image_of_mem _ hn.1, hn.2⟩ (γ n') ⟨mem_image_of_mem _ hn'.1, hn'.2⟩ (by linarith [dist_triangle_right (γ n) (γ n') (γ m)])]
      exact k3
    · intro m hm m' hm' _ hmm _ hdis h7
      have m1 : Icc m m' ⊆ Icc a b := Icc_subset_Icc hm.1.1 hm'.1.2
      have hpc : IsPreconnected (γ '' Icc m m') := isPreconnected_Icc.image _ (h1.mono m1)
      have i1 : γ m ∈ γ '' Icc m m' := ⟨m, ⟨le_rfl, hmm.le⟩, rfl⟩
      have i2 : γ m' ∈ γ '' Icc m m' := ⟨m', ⟨hmm.le, le_rfl⟩, rfl⟩
      by_cases hg : ∃ n ∈ g, n ∈ Ioo m m'
      · obtain ⟨n, hn, hn'⟩ := hg
        have hnT : n ∉ T := disjoint_left.1 hdis hn'
        obtain ⟨e1, e2⟩ := huniq n (g1 hn) hnT m hm m' hm' hn'.1 hn'.2 hdis
        have h8 : γ '' Icc m m' ⊆ K ∪ {z | ∃ E ∈ ((g2.toFinset.filter fun r => r ∉ T).toList.map fun r => γ '' Icc (s r) (s' r)), z ∈ E} := by
          intro z hz
          exact Or.inr ⟨_, (hL _).2 ⟨n, hn, hnT, rfl⟩, by rw [← e1, ← e2]; exact hz⟩
        rw [← h7]
        exact (hu.mono h8).const (hv.mono (image_mono m1)) hpc i2 i1
      · push Not at hg
        have h8 : m' - m < ρ := by
          by_contra h8
          have h9 : (m + m') / 2 ∈ Icc a b := m1 ⟨by linarith, by linarith⟩
          obtain ⟨n, hn, hn'⟩ := mem_iUnion₂.1 (g3 h9)
          rw [mem_ball, Real.dist_eq, abs_lt] at hn'
          exact hg n hn ⟨by linarith, by linarith⟩
        have h9 : γ '' Icc m m' ⊆ closedBall (γ m) δ1 := by
          rintro _ ⟨n, hn, rfl⟩
          exact ((h3 n (m1 hn) m hm.1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hn.1, hn.2])).trans_le hd1).le
        obtain ⟨D, d1, d2, d3, d4, d5⟩ := h6 (γ m) hm.2 (γ m') hm'.2 (by
          rw [dist_comm]; exact h3 m' hm'.1 m hm.1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
        obtain ⟨w, hw⟩ := h5 (γ m) (mem_image_of_mem _ hm.1)
        have k1 := (hv.mono (image_mono m1)).const (hw.mono h9) hpc i1 i2
        have k2 := (hu.mono (d1.trans subset_union_left)).const (hw.mono (d5.trans ball_subset_closedBall)) d2 d3 d4
        grind

/-- trees of crosscuts -/
inductive Tr (w : X) : Set X → List (Set X) → Prop
  | leaf (J : Set X) : Tr w J [J]
  | node {J A B E : Set X} {p q : X} {l1 l2 : List (Set X)} : Ct w J A B E p q → Tr w (A ∪ E) l1 → Tr w (B ∪ E) l2 → Tr w J (l1 ++ l2)

theorem Tr.bind {Φ : Set X → Set X → Prop} {l : List (Set X)} (h : Tr w J l) : (∀ c ∈ l, ∃ l', Tr w c l' ∧ ∀ d ∈ l', Φ c d) →
    ∃ l', Tr w J l' ∧ ∀ d ∈ l', ∃ c ∈ l, Φ c d := by
  induction h with
  | leaf J =>
    intro H
    obtain ⟨l', h1, h2⟩ := H J (by simp)
    exact ⟨l', h1, fun d hd => ⟨J, by simp, h2 d hd⟩⟩
  | node h h1 h2 i1 i2 =>
    intro H
    obtain ⟨l1, a1, a2⟩ := i1 fun c hc => H c (by simp [hc])
    obtain ⟨l2, b1, b2⟩ := i2 fun c hc => H c (by simp [hc])
    refine ⟨_, Tr.node h a1 b1, fun d hd => ?_⟩
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨c, hc, h⟩ := a2 d hd; exact ⟨c, by simp [hc], h⟩
    · obtain ⟨c, hc, h⟩ := b2 d hd; exact ⟨c, by simp [hc], h⟩

variable [LocallyConnectedSpace X] [LocallyCompactSpace X] {θ : X → X → X → Z2} {U U1 : Set X}

theorem Tr.prop (P : Pl θ U U1 w) {l : List (Set X)} (h : Tr w J l) : JC J → cI w J ⊆ U →
    (∀ c ∈ l, JC c ∧ Inn w c ⊆ Inn w J ∧ cI w c ⊆ cI w J ∧ ∀ d ∈ l, Disjoint (Inn w c) d) ∧ ∀ z ∈ J, ∃ c ∈ l, z ∈ c := by
  induction h with
  | leaf J =>
    intro hJ hU
    simp only [List.mem_singleton]
    exact ⟨by rintro c rfl; exact ⟨hJ, le_rfl, le_rfl, by rintro d rfl; exact disjoint_left.2 fun z hz => hz.1⟩, fun z hz => ⟨J, rfl, hz⟩⟩
  | node h h1 h2 i1 i2 =>
    intro hJ hU
    have u1 := (h.cI1 P hU).trans hU
    have u2 := (h.symm.cI1 P hU).trans hU
    obtain ⟨a1, a2⟩ := i1 h.j1 u1
    obtain ⟨b1, b2⟩ := i2 h.symm.j1 u2
    refine ⟨fun c hc => ?_, fun z hz => ?_⟩
    · rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨c1, c2, c3, c4⟩ := a1 c hc
        refine ⟨c1, fun z hz => (h.inn P hU (c2 hz)).1, c3.trans (h.cI1 P hU), fun d hd => ?_⟩
        rcases List.mem_append.1 hd with hd | hd
        · exact c4 d hd
        · refine disjoint_left.2 fun z hz hz' => ?_
          exact (h.inn P hU (c2 hz)).2 (h.cIi P hU ⟨Or.inl (c2 hz), (b1 d hd).2.2.1 (Or.inr hz')⟩)
      · obtain ⟨c1, c2, c3, c4⟩ := b1 c hc
        refine ⟨c1, fun z hz => (h.symm.inn P hU (c2 hz)).1, c3.trans (h.symm.cI1 P hU), fun d hd => ?_⟩
        rcases List.mem_append.1 hd with hd | hd
        · refine disjoint_left.2 fun z hz hz' => ?_
          exact (h.symm.inn P hU (c2 hz)).2 (h.symm.cIi P hU ⟨Or.inl (c2 hz), (a1 d hd).2.2.1 (Or.inr hz')⟩)
        · exact c4 d hd
    · rw [h.j] at hz
      rcases hz with hz | hz
      · obtain ⟨c, hc, h⟩ := a2 z (Or.inl hz); exact ⟨c, by simp [hc], h⟩
      · obtain ⟨c, hc, h⟩ := b2 z (Or.inl hz); exact ⟨c, by simp [hc], h⟩

def Cr (w : X) (J E : Set X) : Prop := ∃ p q, p ∈ J ∧ q ∈ J ∧ Arc E p q ∧ E ⊆ Inn w J ∪ {p, q}

theorem Cr.ct {J E : Set X} (hJ : JC J) (h : Arc E p q) (hp : p ∈ J) (hq : q ∈ J) (hE : E ⊆ Inn w J ∪ {p, q}) : ∃ A B, Ct w J A B E p q := by
  obtain ⟨A, B, h1, h2, h3, h4⟩ := hJ.two hp hq h.ne
  exact ⟨A, B, h1, h2, h, h3, h4, hE⟩

/-- insertion of finitely many disjoint crosscuts -/
theorem multi (P : Pl θ U U1 w) : ∀ (n : ℕ) (L : List (Set X)), L.length ≤ n → ∀ J, JC J → cI w J ⊆ U → (∀ E ∈ L, Cr w J E) →
    (∀ E ∈ L, ∀ E' ∈ L, E = E' ∨ Disjoint (E \ J) (E' \ J)) → ∃ l, Tr w J l ∧ ∀ E ∈ L, ∀ z ∈ E, ∃ c ∈ l, z ∈ c := by
  classical
  intro n
  induction n with
  | zero =>
    intro L hL J hJ hU h1 h2
    rw [Nat.le_zero, List.length_eq_zero_iff] at hL
    subst hL
    exact ⟨_, Tr.leaf J, by simp⟩
  | succ n ih =>
    intro L hL J hJ hU h1 h2
    cases L with
    | nil => exact ⟨_, Tr.leaf J, by simp⟩
    | cons E L =>
      obtain ⟨p, q, hp, hq, hE, hE'⟩ := h1 E (by simp)
      obtain ⟨A, B, hc⟩ := Cr.ct hJ hE hp hq hE'
      have key : ∀ A B, Ct w J A B E p q → ∀ E' ∈ L, E' \ J ⊆ Inn w (A ∪ E) → Cr w (A ∪ E) E' := by
        intro A B hc E' hE1 h3
        obtain ⟨p', q', hp', hq', a1, a2⟩ := h1 E' (by simp [hE1])
        have a3 : E' \ {p', q'} ⊆ E' \ J := fun z hz => ⟨hz.1, ((a2 hz.1).resolve_right hz.2).1⟩
        have a4 : E' ⊆ cI w (A ∪ E) := (a1.int.2.2.trans (closure_mono (a3.trans h3))).trans
          (closure_minimal subset_union_left (P.cIc hc.j1.cpt (subset_union_right.trans ((hc.cI1 P hU).trans hU))).isClosed)
        have a5 : ∀ z ∈ J, z ∈ E' → z ∈ A ∪ E := fun z hz hz' => (a4 hz').resolve_left fun h => (hc.inn P hU h).1.1 hz
        refine ⟨p', q', a5 _ hp' a1.l, a5 _ hq' a1.r, a1, fun z hz => ?_⟩
        by_cases h : z ∈ ({p', q'} : Set X)
        · exact Or.inr h
        · exact Or.inl (h3 (a3 ⟨hz, h⟩))
      have key2 : ∀ A B, Ct w J A B E p q → ∃ l, Tr w (A ∪ E) l ∧ ∀ E' ∈ L, E' \ J ⊆ Inn w (A ∪ E) → ∀ z ∈ E', ∃ c ∈ l, z ∈ c := by
        intro A B hc
        obtain ⟨l, a1, a2⟩ := ih (L.filter fun E' => E' \ J ⊆ Inn w (A ∪ E)) (by
            have := List.length_filter_le (fun E' => decide (E' \ J ⊆ Inn w (A ∪ E))) L
            simp only [List.length_cons] at hL; omega) (A ∪ E) hc.j1 ((hc.cI1 P hU).trans hU)
          (fun E' hE' => by
            simp only [List.mem_filter, decide_eq_true_eq] at hE'
            exact key A B hc E' hE'.1 hE'.2)
          (fun E' hE' E'' hE'' => by
            simp only [List.mem_filter, decide_eq_true_eq] at hE' hE''
            refine (h2 E' (by simp [hE'.1]) E'' (by simp [hE''.1])).imp id fun h => ?_
            have hh : ∀ F ∈ L, F \ J ⊆ Inn w (A ∪ E) → F \ (A ∪ E) ⊆ F \ J := by
              intro F hF hF' z hz
              refine ⟨hz.1, fun hzJ => ?_⟩
              obtain ⟨p', q', b1, b2, b3, b4⟩ := key A B hc F hF hF'
              exact (hc.inn P hU ((b4 hz.1).resolve_right (by rintro (rfl | rfl); exacts [hz.2 b1, hz.2 b2]))).1.1 hzJ
            exact h.mono (hh _ hE'.1 hE'.2) (hh _ hE''.1 hE''.2))
        exact ⟨l, a1, fun E' hE' h => a2 E' (by simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hE', h⟩)⟩
      obtain ⟨l1, a1, a2⟩ := key2 A B hc
      obtain ⟨l2, b1, b2⟩ := key2 B A hc.symm
      refine ⟨_, Tr.node hc a1 b1, fun E' hE' z hz => ?_⟩
      have hEl : ∀ z ∈ E, ∃ c ∈ l1 ++ l2, z ∈ c := fun z hz => by
        obtain ⟨c, hc, h⟩ := (a1.prop P hc.j1 ((hc.cI1 P hU).trans hU)).2 z (Or.inr hz)
        exact ⟨c, by simp [hc], h⟩
      rcases List.mem_cons.1 hE' with rfl | hE'
      · exact hEl z hz
      rcases h2 E (by simp) E' (by simp [hE']) with rfl | h3
      · exact hEl z hz
      obtain ⟨p', q', hp', hq', c1, c2⟩ := h1 E' (by simp [hE'])
      have c3 : E' \ J = E' \ {p', q'} := by
        ext y
        refine ⟨fun hy => ⟨hy.1, by rintro (rfl | rfl); exacts [hy.2 hp', hy.2 hq']⟩, fun hy => ⟨hy.1, ((c2 hy.1).resolve_right hy.2).1⟩⟩
      have c4 : E' \ J ⊆ Inn w (A ∪ E) ∪ Inn w (B ∪ E) := fun y hy => (hc.spl P hU).2
        ⟨(c2 hy.1).resolve_right (by rintro (rfl | rfl); exacts [hy.2 hp', hy.2 hq']), fun h => disjoint_left.1 h3 ⟨h, hy.2⟩ hy⟩
      rcases (c3 ▸ c1.int.1 : IsPreconnected (E' \ J)).subset_or_subset (P.innO hc.j1.cpt) (P.innO hc.symm.j1.cpt) (hc.spl P hU).1 c4 with h | h
      · obtain ⟨c, hc, h⟩ := a2 E' hE' h z hz; exact ⟨c, by simp [hc], h⟩
      · obtain ⟨c, hc, h⟩ := b2 E' hE' h z hz; exact ⟨c, by simp [hc], h⟩

theorem Pl.smallU (P : Pl θ U U1 w) (hS : IsCompact S) (hSU : S ⊆ U) (he : 0 < ε) : ∃ δ > 0, ∀ z ∈ S, closedBall z δ ⊆ U ∧
    IsCompact (closedBall z δ) ∧ ∀ a, ε ≤ dist z a → Con (closedBall z δ) a w := by
  refine hS.induction_on (p := fun S => ∃ δ > 0, ∀ z ∈ S, closedBall z δ ⊆ U ∧ IsCompact (closedBall z δ) ∧ ∀ a, ε ≤ dist z a → Con (closedBall z δ) a w)
    ⟨1, one_pos, by simp⟩ (fun s t hst ⟨δ, h, h'⟩ => ⟨δ, h, fun z hz => h' z (hst hz)⟩) (fun s t => ?_) fun z hz => ?_
  · rintro ⟨δ, h, h'⟩ ⟨δ', k, k'⟩
    have hh : ∀ {z δ δ'}, δ' ≤ δ → (closedBall z δ ⊆ U ∧ IsCompact (closedBall z δ) ∧ ∀ a, ε ≤ dist z a → Con (closedBall z δ) a w) →
        (closedBall z δ' ⊆ U ∧ IsCompact (closedBall z δ') ∧ ∀ a, ε ≤ dist z a → Con (closedBall z δ') a w) := fun h ⟨a1, a2, a3⟩ =>
      ⟨(closedBall_subset_closedBall h).trans a1, a2.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall h),
        fun a ha => (a3 a ha).mono (closedBall_subset_closedBall h)⟩
    refine ⟨min δ δ', lt_min h k, ?_⟩
    rintro z (hz | hz)
    · exact hh (min_le_left _ _) (h' z hz)
    · exact hh (min_le_right _ _) (k' z hz)
  · obtain ⟨δ, hd, h1, h2, h3⟩ := P.small (hSU hz) (half_pos he)
    refine ⟨ball z (min (δ / 2) (ε / 2)), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)), δ / 2, by positivity, fun y hy => ?_⟩
    simp only [mem_ball, lt_min_iff] at hy
    have h4 : closedBall y (δ / 2) ⊆ closedBall z δ := closedBall_subset_closedBall' (by linarith)
    refine ⟨h4.trans h1, h2.of_isClosed_subset isClosed_closedBall h4, fun a ha => h3 _ h4 a fun h => ?_⟩
    rw [mem_ball, dist_comm] at h
    linarith [dist_triangle y z a]

/-- cutting along a Jordan curve through two points of the boundary -/
theorem blkS (P : Pl θ U U1 w) (hJ : JC J) (hU : cI w J ⊆ U) (hS : JC2 S x y) (hSU : S ⊆ U) (hx : x ∈ J) (hy : y ∈ J) (he : 0 < ε) :
    ∃ l, Tr w J l ∧ ∀ c ∈ l, ∀ a ∈ Inn w c, ∀ b ∈ Inn w c, (∀ z ∈ S, ε ≤ dist z a) → (∀ z ∈ S, ε ≤ dist z b) → Con S a b := by
  classical
  have hSc : IsCompact S := JC.cpt ⟨_, _, hS⟩
  obtain ⟨A, B, hA, hB, hAB, rfl⟩ := hS
  obtain ⟨δ1, d1, h1⟩ := P.smallU hSc hSU he
  obtain ⟨δ2, d2, h2⟩ := hJ.ulc δ1 d1
  have hd : 0 < min δ1 δ2 := lt_min d1 d2
  obtain ⟨L1, a1, a2, a3⟩ := gapE hA hJ.cpt.isClosed hx hy hd
  obtain ⟨L2, b1, b2, b3⟩ := gapE hB hJ.cpt.isClosed hx hy hd
  have c1 : ∀ E ∈ L1 ++ L2, ∃ p ∈ J, ∃ q ∈ J, Arc E p q ∧ E ⊆ A ∪ B ∧ E ∩ J = {p, q} := by
    intro E hE
    rcases List.mem_append.1 hE with h | h
    · obtain ⟨p, hp, q, hq, h1, h2, h3⟩ := a1 E h; exact ⟨p, hp, q, hq, h1, h2.trans subset_union_left, h3⟩
    · obtain ⟨p, hp, q, hq, h1, h2, h3⟩ := b1 E h; exact ⟨p, hp, q, hq, h1, h2.trans subset_union_right, h3⟩
  have c2 : ∀ E ∈ L1, ∀ E' ∈ L2, Disjoint (E \ J) (E' \ J) := by
    intro E hE E' hE'
    obtain ⟨p, hp, q, hq, h1, h2, h3⟩ := a1 E hE
    obtain ⟨p', hp', q', hq', h1', h2', h3'⟩ := b1 E' hE'
    refine disjoint_left.2 fun z hz hz' => ?_
    rcases (hAB ▸ ⟨h2 hz.1, h2' hz'.1⟩ : z ∈ ({x, y} : Set X)) with rfl | rfl
    exacts [hz.2 hx, hz.2 hy]
  have c3 : ∀ E ∈ L1 ++ L2, ∀ E' ∈ L1 ++ L2, E = E' ∨ Disjoint (E \ J) (E' \ J) := by
    intro E hE E' hE'
    rcases List.mem_append.1 hE with h | h <;> rcases List.mem_append.1 hE' with h' | h'
    · exact a2 E h E' h'
    · exact Or.inr (c2 E h E' h')
    · exact Or.inr (c2 E' h' E h).symm
    · exact b2 E h E' h'
  have hJU : J ⊆ U := subset_union_right.trans hU
  have c4 : ∀ E ∈ L1 ++ L2, (E \ J ⊆ Inn w J ∧ Cr w J E) ∨ Disjoint E (Inn w J) := by
    intro E hE
    obtain ⟨p, hp, q, hq, h1, h2, h3⟩ := c1 E hE
    have h4 : E \ J = E \ {p, q} := by rw [← h3, diff_self_inter]
    have h5 : E \ J ⊆ Inn w J ∪ (cI w J)ᶜ := fun z hz => by
      by_cases h : z ∈ Inn w J
      · exact Or.inl h
      · exact Or.inr fun h' => h'.elim h hz.2
    rcases (h4 ▸ h1.int.1 : IsPreconnected (E \ J)).subset_or_subset (P.innO hJ.cpt) (P.cIc hJ.cpt hJU).isClosed.isOpen_compl
      (disjoint_compl_right_iff_subset.2 subset_union_left) h5 with h | h
    · refine Or.inl ⟨h, p, q, hp, hq, h1, fun z hz => ?_⟩
      by_cases hzJ : z ∈ J
      · exact Or.inr (h3 ▸ ⟨hz, hzJ⟩)
      · exact Or.inl (h ⟨hz, hzJ⟩)
    · exact Or.inr (disjoint_left.2 fun z hz hz' => h ⟨hz, hz'.1⟩ (Or.inl hz'))
  obtain ⟨l, e1, e2⟩ := multi P _ ((L1 ++ L2).filter fun E => E \ J ⊆ Inn w J ∧ Cr w J E) le_rfl J hJ hU
    (fun E hE => by simp only [List.mem_filter, decide_eq_true_eq] at hE; exact hE.2.2)
    (fun E hE E' hE' => c3 E (List.mem_of_mem_filter hE) E' (List.mem_of_mem_filter hE'))
  obtain ⟨f1, f2⟩ := e1.prop P hJ hU
  refine ⟨l, e1, fun c hc a ha b hb hSa hSb => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := f1 c hc
  set K := J ∪ {z | ∃ E ∈ L1 ++ L2, z ∈ E}
  have hKc : IsCompact K := by
    refine hJ.cpt.union ?_
    have : {z | ∃ E ∈ L1 ++ L2, z ∈ E} = ⋃ E ∈ {E | E ∈ L1 ++ L2}, E := by ext z; simp
    rw [this]
    exact (List.finite_toSet _).isCompact_biUnion fun E hE => by obtain ⟨p, _, q, _, h, -⟩ := c1 E hE; exact h.cpt
  have hKU : K ⊆ U := union_subset hJU (by rintro z ⟨E, hE, hz⟩; obtain ⟨p, _, q, _, -, h, -⟩ := c1 E hE; exact hSU (h hz))
  have hcK : Disjoint (Inn w c) K := by
    refine disjoint_left.2 fun z hz => ?_
    rintro (h | ⟨E, hE, h⟩)
    · exact (g2 hz).1 h
    · rcases c4 E hE with h' | h'
      · obtain ⟨d, hd, h''⟩ := e2 E (by simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hE, h'⟩) z h
        exact disjoint_left.1 (g4 d hd) hz h''
      · exact disjoint_left.1 h' h (g2 hz)
  have hcon : Con K a b := ⟨_, P.jpre g1 (subset_union_right.trans (g3.trans hU)), hcK, ha, hb⟩
  obtain ⟨u, hu⟩ := (P.sep K hKc hKU a b hcon.off.1 hcon.off.2).1 hcon
  have haS : a ∉ A ∪ B := fun h => by have := hSa a h; simp at this; linarith
  have hbS : b ∉ A ∪ B := fun h => by have := hSb b h; simp at this; linarith
  have hct : Coc (A ∪ B) (θ a + θ b) := (P.coc _ hSc hSU a haS).add (P.coc _ hSc hSU b hbS)
  have hball : ∀ z ∈ A ∪ B, Cob (closedBall z δ1) (θ a + θ b) := fun z hz => by
    obtain ⟨k1, k2, k3⟩ := h1 z hz
    have k4 := (k3 a (hSa z hz)).trans (k3 b (hSb z hz)).symm
    exact (P.sep _ k2 k1 a b k4.off.1 k4.off.2).1 k4
  obtain ⟨v, hv⟩ := hA.cob (hct.mono subset_union_left)
  obtain ⟨v', hv'⟩ := hB.cob (hct.mono subset_union_right)
  have k1 := a3 _ u v δ1 (hu.mono (union_subset_union_right _ fun z ⟨E, hE, hz⟩ => ⟨E, by simp [hE], hz⟩)) hv (min_le_left _ _)
    (fun z hz => hball z (Or.inl hz)) (fun x hx y hy h => h2 x hx y hy (h.trans_le (min_le_right _ _)))
  have k2 := b3 _ u v' δ1 (hu.mono (union_subset_union_right _ fun z ⟨E, hE, hz⟩ => ⟨E, by simp [hE], hz⟩)) hv' (min_le_left _ _)
    (fun z hz => hball z (Or.inr hz)) (fun x hx y hy h => h2 x hx y hy (h.trans_le (min_le_right _ _)))
  have haJ : a ∉ J := (g2 ha).1
  have hbJ : b ∉ J := (g2 hb).1
  have hctJ : Coc (J ∪ A ∪ B) (θ a + θ b) := by
    have h3 : IsCompact (J ∪ A ∪ B) := (hJ.cpt.union hA.cpt).union hB.cpt
    have h4 : J ∪ A ∪ B ⊆ U := by rw [union_assoc]; exact union_subset hJU hSU
    exact (P.coc _ h3 h4 a (by rw [union_assoc]; exact fun h => h.elim haJ haS)).add (P.coc _ h3 h4 b (by rw [union_assoc]; exact fun h => h.elim hbJ hbS))
  obtain ⟨u1, m1, m2, m3⟩ := glue2 hJ.cpt hA.cpt (hctJ.mono subset_union_left) (hu.mono subset_union_left) hv (u x + v x) fun z hz => k1 z ⟨hz.2, hz.1⟩
  obtain ⟨u2, n1, -⟩ := glue2 (hJ.cpt.union hA.cpt) hB.cpt hctJ m1 hv' (u x + v' x) fun z hz => by
    have hzJ : z ∈ J := by
      rcases hz.1 with h | h
      · exact h
      · rcases (hAB ▸ ⟨h, hz.2⟩ : z ∈ ({x, y} : Set X)) with rfl | rfl
        exacts [hx, hy]
    rw [m2 z hzJ]; exact k2 z ⟨hz.2, hzJ⟩
  refine (P.sep _ hSc hSU a b haS hbS).2 ⟨u2, n1.mono (union_subset (fun z hz => Or.inl (Or.inr hz)) subset_union_right)⟩

end plane
end SL

open Set Metric Topology Filter
namespace SL

section plane
variable {X : Type*} [MetricSpace X] [LocallyConnectedSpace X] [LocallyCompactSpace X] [PolishSpace X]
  {A B E J K K1 K2 M N S V : Set X} {p q x y z a b c w m : X} {ε δ : ℝ} {θ : X → X → X → Z2} {U U1 : Set X}

omit [LocallyCompactSpace X] in
/-- points of a connected open set are joined by arcs -/
theorem arcO (hV : IsOpen V) (hc : IsPreconnected V) (hx : x ∈ V) (hy : y ∈ V) (h : x ≠ y) : ∃ A ⊆ V, Arc A x y := by
  obtain ⟨E, h1, h2⟩ := arcV hV hc (subset_closure hx) (subset_closure hy) h (lp_int hV hx) (lp_int hV hy)
  exact ⟨E, h2.trans (union_subset le_rfl (by rintro z (rfl | rfl) <;> assumption)), h1⟩

omit [LocallyCompactSpace X] in
theorem uarc (hM : IsCompact M) (hN : IsOpen N) (hMN : M ⊆ N) {η : ℝ} (he : 0 < η) :
    ∃ δ > 0, ∀ x ∈ M, ∀ y, x ≠ y → dist x y < δ → ∃ A, Arc A x y ∧ A ⊆ N ∧ A ⊆ ball x η := by
  refine hM.induction_on (p := fun M => ∃ δ > 0, ∀ x ∈ M, ∀ y, x ≠ y → dist x y < δ → ∃ A, Arc A x y ∧ A ⊆ N ∧ A ⊆ ball x η)
    ⟨1, one_pos, by simp⟩ (fun s t hst ⟨δ, h, h'⟩ => ⟨δ, h, fun z hz => h' z (hst hz)⟩) (fun s t => ?_) fun z hz => ?_
  · rintro ⟨δ, h, h'⟩ ⟨δ', k, k'⟩
    refine ⟨min δ δ', lt_min h k, ?_⟩
    rintro x (hx | hx) y hxy hd
    · exact h' x hx y hxy (hd.trans_le (min_le_left _ _))
    · exact k' x hx y hxy (hd.trans_le (min_le_right _ _))
  · obtain ⟨W, w1, w2, w3, w4⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      (inferInstance : LocallyConnectedSpace X) z (N ∩ ball z (η / 2)) (inter_mem (hN.mem_nhds (hMN hz)) (ball_mem_nhds _ (by positivity)))
    obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 w2 z w3
    refine ⟨ball z (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)), r / 2, by positivity, fun x hx y hxy hd => ?_⟩
    have h2 : y ∈ ball z r := by
      rw [mem_ball] at hx ⊢; linarith [dist_triangle_left y z x]
    have h3 := h1 (ball_subset_ball (by linarith) hx : x ∈ ball z r)
    obtain ⟨A, a1, a2⟩ := arcO w2 w4.isPreconnected h3 (h1 h2) hxy
    refine ⟨A, a2, fun t ht => (w1 (a1 ht)).1, fun t ht => ?_⟩
    have h4 := (w1 (a1 ht)).2
    have h5 := (w1 h3).2
    rw [mem_ball] at h4 h5 ⊢
    linarith [dist_triangle_right t x z]

/-- small Jordan curves around points -/
theorem jcx (P : Pl θ U U1 w) (hx : x ∈ U) (he : 0 < ε) : ∃ S r, JC S ∧ S ⊆ U ∧ S ⊆ ball x ε ∧ 0 < r ∧ (∀ z ∈ S, r ≤ dist z x) ∧ x ∈ Inn w S ∧
    (∀ b, b ∉ ball x ε → Con S b w) ∧ ∀ a ∈ ball x r, Con S x a := by
  obtain ⟨δ, hd, h1, h2, h3⟩ := P.small hx he
  have hwx : δ < dist w x := by by_contra h; exact P.wU (h1 (not_lt.1 h))
  have hδε : ∀ b ∈ ball x δ, b ∈ ball x ε ∨ ε ≤ δ := fun b hb => by
    rcases le_or_gt ε δ with h | h
    · exact Or.inr h
    · exact Or.inl (ball_subset_ball h.le hb)
  set ρ := min δ ε / 2 with hρ
  have hρ0 : 0 < ρ := by have := lt_min hd he; positivity
  have hρ1 : 2 * ρ ≤ δ := by have := min_le_left δ ε; linarith
  have hρ2 : 2 * ρ ≤ ε := by have := min_le_right δ ε; linarith
  have hKc : IsCompact (closedBall x (2 * ρ) \ ball x (ρ / 2)) := (h2.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hρ1)).diff isOpen_ball
  have hKU : closedBall x (2 * ρ) \ ball x (ρ / 2) ⊆ U := (sdiff_subset.trans (closedBall_subset_closedBall hρ1)).trans h1
  have hxK : x ∉ closedBall x (2 * ρ) \ ball x (ρ / 2) := fun h => h.2 (mem_ball_self (by positivity))
  have hNK : ball x (2 * ρ) \ closedBall x (ρ / 2) ⊆ closedBall x (2 * ρ) \ ball x (ρ / 2) := sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
  have hcoc := P.coc _ hKc hKU x hxK
  have hMN : sphere x ρ ⊆ ball x (2 * ρ) \ closedBall x (ρ / 2) := fun z hz => by
    rw [mem_sphere] at hz
    exact ⟨by rw [mem_ball]; linarith, by rw [mem_closedBall]; linarith⟩
  have hMc : IsCompact (sphere x ρ) := h2.of_isClosed_subset isClosed_sphere (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  have hMU : sphere x ρ ⊆ U := hMN.trans (hNK.trans hKU)
  have hxM : x ∉ sphere x ρ := by simp [hρ0.ne]
  have hncob : ¬ Cob (sphere x ρ) (θ x) := by
    rw [← P.sepw hMc hMU hxM]
    rintro ⟨C, c1, c2, c3, c4⟩
    obtain ⟨z, hz, hz'⟩ := c1.intermediate_value c3 c4 (f := fun z => dist z x) (by fun_prop) (show ρ ∈ Icc (dist x x) (dist w x) by
      rw [dist_self]; exact ⟨hρ0.le, by linarith⟩)
    exact disjoint_left.1 c2 hz hz'
  have hex : ∃ S ⊆ ball x (2 * ρ) \ closedBall x (ρ / 2), JC S ∧ ¬ Cob S (θ x) := by
    by_contra! H
    refine hncob (jcl (hcoc.mono hNK) H hMN fun η he => ?_)
    obtain ⟨δ', hd', h4⟩ := uarc hMc (isOpen_ball.sdiff isClosed_closedBall) hMN he
    exact ⟨δ', hd', fun x hx y hy => h4 x hx y⟩
  obtain ⟨S, s1, s2, s3⟩ := hex
  have hSU := s1.trans (hNK.trans hKU)
  have hxS : x ∉ S := fun h => hxK (hNK (s1 h))
  have hSb : S ⊆ closedBall x δ := fun z hz => closedBall_subset_closedBall hρ1 (ball_subset_closedBall (s1 hz).1)
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 (Con.near s2.cpt.isClosed hxS)
  refine ⟨S, min r (ρ / 2), s2, hSU, fun z hz => ball_subset_ball hρ2 (s1 hz).1, by positivity, fun z hz => ?_, ⟨hxS, ?_⟩, fun b hb => h3 S hSb b hb,
    fun a ha => h4 a (ball_subset_ball (min_le_left _ _) ha)⟩
  · have := (s1 hz).2
    rw [mem_closedBall, not_le] at this
    exact (min_le_right _ _).trans this.le
  · rwa [P.sepw s2.cpt hSU hxS]

/-- a leaf meets both the small ball and the outside of the big one -/
def Bad (w x : X) (r ε : ℝ) (c : Set X) : Prop := (∃ a ∈ Inn w c, a ∈ ball x r) ∧ ∃ b ∈ Inn w c, b ∉ ball x ε

theorem stepS (P : Pl θ U U1 w) (hx : x ∈ U) (he : 0 < ε) : ∃ r > 0, ∀ c, JC c → cI w c ⊆ U → ∃ l, Tr w c l ∧ ∀ d ∈ l, ¬ Bad w x r ε d := by
  obtain ⟨S, r, s1, s2, s3, s4, s5, s6, s7, s8⟩ := jcx P hx (half_pos he)
  have hnc : ∀ a ∈ ball x r, ∀ b, b ∉ ball x (ε / 2) → ¬ Con S a b := fun a ha b hb h => s6.2 ((s8 a ha).trans (h.trans (s7 b hb)))
  have hb1 : ∀ b, b ∉ ball x ε → b ∉ ball x (ε / 2) := fun b hb h => hb (ball_subset_ball (by linarith) h)
  refine ⟨r / 2, by positivity, ?_⟩
  -- two points on the boundary
  have p3 : ∀ c, JC c → cI w c ⊆ U → ∀ y ∈ c, ∀ y' ∈ c, y ∈ S → y' ∈ S → y ≠ y' → ∃ l, Tr w c l ∧ ∀ d ∈ l, ¬ Bad w x (r / 2) ε d := by
    intro c hc hU y hy y' hy' hyS hyS' hyy
    obtain ⟨l, l1, l2⟩ := blkS P hc hU (s1.two hyS hyS' hyy) s2 hy hy' (show 0 < min (r / 2) (ε / 2) by positivity)
    refine ⟨l, l1, fun d hd => ?_⟩
    rintro ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
    refine hnc a (ball_subset_ball (by linarith) ha') b (hb1 b hb') (l2 d hd a ha b hb (fun z hz => ?_) fun z hz => ?_)
    · refine (min_le_left _ _).trans ?_
      have h1 := s5 z hz
      rw [mem_ball] at ha'
      linarith [dist_triangle z a x]
    · refine (min_le_right _ _).trans ?_
      have h1 := s3 hz
      rw [mem_ball] at h1 hb'
      linarith [dist_triangle_left b x z]
  have p0 : ∀ c, JC c → cI w c ⊆ U → Disjoint (Inn w c) S → ∃ l, Tr w c l ∧ ∀ d ∈ l, ¬ Bad w x (r / 2) ε d := by
    intro c hc hU hdis
    refine ⟨_, Tr.leaf c, ?_⟩
    simp only [List.mem_singleton]
    rintro d rfl ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
    exact hnc a (ball_subset_ball (by linarith) ha') b (hb1 b hb') ⟨_, P.jpre hc (subset_union_right.trans hU), hdis, ha, hb⟩
  have p1 : ∀ c, JC c → cI w c ⊆ U → ∀ y ∈ Inn w c, ∀ a ∈ c, ∀ b ∈ c, a ≠ b → (∀ c', JC c' → cI w c' ⊆ U → a ∈ c' → y ∈ c' →
      ∃ l, Tr w c' l ∧ ∀ d ∈ l, ¬ Bad w x (r / 2) ε d) → ∃ l, Tr w c l ∧ ∀ d ∈ l, ¬ Bad w x (r / 2) ε d := by
    intro c hc hU y hy a ha b hb hab H
    obtain ⟨E, e1, e2, e3⟩ := P.cc2 hc (subset_union_right.trans hU) (subset_union_left.trans hU) hy ha hb hab
    obtain ⟨A, B, h⟩ := Cr.ct hc e1 ha hb e2
    obtain ⟨l1, a1, a2⟩ := H _ h.j1 ((h.cI1 P hU).trans hU) (Or.inl h.a.l) (Or.inr e3)
    obtain ⟨l2, b1, b2⟩ := H _ h.symm.j1 ((h.symm.cI1 P hU).trans hU) (Or.inl h.b.l) (Or.inr e3)
    exact ⟨_, Tr.node h a1 b1, fun d hd => (List.mem_append.1 hd).elim (a2 d) (b2 d)⟩
  have p2 : ∀ c, JC c → cI w c ⊆ U → ∀ y ∈ c, y ∈ S → ∃ l, Tr w c l ∧ ∀ d ∈ l, ¬ Bad w x (r / 2) ε d := by
    intro c hc hU y hy hyS
    by_cases hdis : Disjoint (Inn w c) S
    · exact p0 c hc hU hdis
    obtain ⟨y', hy', hyS'⟩ := not_disjoint_iff.1 hdis
    obtain ⟨b, hb⟩ := hc.ex hy
    refine p1 c hc hU y' hy' y hy b hb.symm.l hb.ne fun c' hc' hU' h1 h2 => p3 c' hc' hU' y h1 y' h2 hyS hyS' ?_
    rintro rfl; exact hy'.1 hy
  intro c hc hU
  by_cases hdis : Disjoint (Inn w c) S
  · exact p0 c hc hU hdis
  obtain ⟨y, hy, hyS⟩ := not_disjoint_iff.1 hdis
  obtain ⟨p, q, hpq⟩ := hc
  exact p1 c ⟨p, q, hpq⟩ hU y hy p hpq.l q hpq.symm.l hpq.ne fun c' hc' hU' _ h2 => p2 c' hc' hU' y h2 hyS

theorem Pl.jcl' (P : Pl θ U U1 w) (hJ : JC J) (hU : cI w J ⊆ U) : cI w J = closure (Inn w J) := by
  have hJU : J ⊆ U := subset_union_right.trans hU
  refine Subset.antisymm (union_subset subset_closure fun x hx => ?_) (closure_minimal subset_union_left (P.cIc hJ.cpt hJU).isClosed)
  refine Metric.mem_closure_iff.2 fun ε he => ?_
  obtain ⟨z, hz, hz'⟩ := (P.jacc hJ hJU hx he).1
  exact ⟨z, hz, by rw [dist_comm]; exact hz'⟩

/-- trees with small leaves -/
theorem meshT (P : Pl θ U U1 w) (hJ : JC J) (hU : cI w J ⊆ U) (he : 0 < ε) : ∃ l, Tr w J l ∧ ∀ c ∈ l, ∀ x ∈ cI w c, ∀ y ∈ cI w c, dist x y < ε := by
  have h1 : ∀ x ∈ U, ∃ r > 0, ∀ c, JC c → cI w c ⊆ U → ∃ l, Tr w c l ∧ ∀ d ∈ l, ¬ Bad w x r (ε / 4) d := fun x hx => stepS P hx (by positivity)
  choose! r hr h1 using h1
  have hJc := P.cIc hJ.cpt (subset_union_right.trans hU)
  obtain ⟨Q, hQ, hQ'⟩ := hJc.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds _ (hr x (hU hx))
  have key : ∀ L : List X, (∀ x ∈ L, x ∈ U) → ∀ c, JC c → cI w c ⊆ U → ∃ l, Tr w c l ∧ ∀ d ∈ l, ∀ x ∈ L, ¬ Bad w x (r x) (ε / 4) d := by
    intro L
    induction L with
    | nil => intro _ c hc hU; exact ⟨_, Tr.leaf c, by simp⟩
    | cons x L ih =>
      intro hL c hc hU
      obtain ⟨l, l1, l2⟩ := h1 x (hL x (by simp)) c hc hU
      have hl := (l1.prop P hc hU).1
      obtain ⟨l', m1, m2⟩ := l1.bind (Φ := fun c d => Inn w d ⊆ Inn w c ∧ ∀ x ∈ L, ¬ Bad w x (r x) (ε / 4) d) (fun c' hc' => by
        obtain ⟨k1, k2, k3, -⟩ := hl c' hc'
        obtain ⟨l', n1, n2⟩ := ih (fun x hx => hL x (by simp [hx])) c' k1 (k3.trans hU)
        exact ⟨l', n1, fun d hd => ⟨((n1.prop P k1 (k3.trans hU)).1 d hd).2.1, n2 d hd⟩⟩)
      refine ⟨l', m1, fun d hd x' hx' => ?_⟩
      obtain ⟨c', hc', k1, k2⟩ := m2 d hd
      rcases List.mem_cons.1 hx' with rfl | hx'
      · rintro ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
        exact l2 c' hc' ⟨⟨a, k1 ha, ha'⟩, b, k1 hb, hb'⟩
      · exact k2 x' hx'
  obtain ⟨l, l1, l2⟩ := key Q.toList (fun x hx => hU (hQ x (Finset.mem_toList.1 hx))) J hJ hU
  refine ⟨l, l1, fun c hc => ?_⟩
  obtain ⟨k1, k2, k3, -⟩ := (l1.prop P hJ hU).1 c hc
  obtain ⟨a, ha⟩ := P.jne k1 (subset_union_right.trans (k3.trans hU))
  obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (hQ' (k3 (Or.inl ha)))
  have h3 : Inn w c ⊆ ball x (ε / 4) := fun b hb => by
    by_contra h
    exact l2 c hc x (Finset.mem_toList.2 hx) ⟨⟨a, ha, hax⟩, b, hb, h⟩
  have h4 : cI w c ⊆ closedBall x (ε / 4) := by
    rw [P.jcl' k1 (k3.trans hU)]
    exact closure_minimal (h3.trans ball_subset_closedBall) isClosed_closedBall
  intro y hy z hz
  have h5 := h4 hy
  have h6 := h4 hz
  rw [mem_closedBall] at h5 h6
  linarith [dist_triangle_right y z x]

end plane
end SL

open Set Metric Topology Filter
namespace SL

theorem compact_inv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {K : Set X} {f : X → Y} {g : Y → X} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hg : ∀ x ∈ K, g (f x) = x) : ContinuousOn g (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (K ∩ t), ((hK.inter_right ht).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h, x, hx, rfl⟩
    rw [mem_preimage, hg x hx] at h
    exact ⟨⟨x, ⟨hx, h⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨by rw [mem_preimage, hg x hx.1]; exact hx.2, h⟩

section two
variable {X : Type*} [MetricSpace X] {X' : Type*} [MetricSpace X']

theorem Arc.homeo {E : Set X} {E' : Set X'} {p q : X} {p' q' : X'} (h : Arc E p q) (h' : Arc E' p' q') :
    ∃ φ : X → X', ContinuousOn φ E ∧ InjOn φ E ∧ φ '' E = E' ∧ φ p = p' ∧ φ q = q' := by
  obtain ⟨γ, a, b, hab, h1, h2, rfl, rfl, rfl⟩ := h
  obtain ⟨γ', c, d, hcd, h1', h2', rfl, rfl, rfl⟩ := h'
  have hba : 0 < b - a := sub_pos.2 hab
  have hdc : 0 < d - c := sub_pos.2 hcd
  let f : ℝ → ℝ := fun t => c + (t - a) / (b - a) * (d - c)
  have hf : MapsTo f (Icc a b) (Icc c d) := fun t ht => by
    have h3 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) hba.le
    have h4 : (t - a) / (b - a) ≤ 1 := (div_le_one hba).2 (by linarith [ht.2])
    constructor <;> simp only [f] <;> nlinarith
  have hfs : SurjOn f (Icc a b) (Icc c d) := fun s hs => by
    refine ⟨a + (s - c) / (d - c) * (b - a), ?_, ?_⟩
    · have h3 : 0 ≤ (s - c) / (d - c) := div_nonneg (by linarith [hs.1]) hdc.le
      have h4 : (s - c) / (d - c) ≤ 1 := (div_le_one hdc).2 (by linarith [hs.2])
      constructor <;> nlinarith
    · simp only [f]; field_simp; ring
  have hfi : InjOn f (Icc a b) := fun s _ t _ h => by
    simp only [f] at h
    have h3 := mul_right_cancel₀ hdc.ne' (add_left_cancel h)
    rw [div_left_inj' hba.ne'] at h3
    linarith
  let g : X → ℝ := Function.invFunOn γ (Icc a b)
  have hg : ∀ t ∈ Icc a b, g (γ t) = t := fun t ht => h2.leftInvOn_invFunOn ht
  have e : ∀ t ∈ Icc a b, (γ' ∘ f ∘ g) (γ t) = γ' (f t) := fun t ht => by simp only [Function.comp, hg t ht]
  refine ⟨γ' ∘ f ∘ g, ?_, ?_, ?_, ?_, ?_⟩
  · refine h1'.comp ((by fun_prop : Continuous f).comp_continuousOn (compact_inv isCompact_Icc h1 hg)) ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Function.comp, hg t ht]; exact hf ht
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩ h
    rw [e t ht, e s hs] at h
    rw [hfi ht hs (h2' (hf ht) (hf hs) h)]
  · ext y
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rw [e t ht]; exact mem_image_of_mem _ (hf ht)
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hfs hs
      exact ⟨γ t, mem_image_of_mem _ ht, e t ht⟩
  · rw [e a ⟨le_rfl, hab.le⟩]; simp [f]
  · rw [e b ⟨hab.le, le_rfl⟩]; simp only [f]; rw [div_self hba.ne']; congr 1; ring

/-- homeomorphism of compact sets given by a function -/
def Bd (c : Set X) (c' : Set X') (h : X → X') : Prop := ContinuousOn h c ∧ InjOn h c ∧ h '' c = c'

theorem Bd.congr {c : Set X} {c' : Set X'} {h k : X → X'} (H : Bd c c' h) (e : ∀ z ∈ c, k z = h z) : Bd c c' k :=
  ⟨H.1.congr e, fun x hx y hy hxy => H.2.1 hx hy (by rwa [e x hx, e y hy] at hxy), by rw [← H.2.2]; exact image_congr e⟩

/-- pairs of matched subdivisions of two discs -/
inductive Sr (w : X) (w' : X') : Set X → Set X' → (X → X') → List (Set X × Set X') → Prop
  | leaf {c c' h} : JC c → Bd c c' h → Sr w w' c c' h [(c, c')]
  | node {c c' h k A B E p q A' B' E' l1 l2} : Ct w c A B E p q → Ct w' c' A' B' E' (k p) (k q) → (∀ z ∈ c, k z = h z) → ContinuousOn k (c ∪ E) →
      InjOn k (c ∪ E) → k '' A = A' → k '' B = B' → k '' E = E' → Sr w w' (A ∪ E) (A' ∪ E') k l1 → Sr w w' (B ∪ E) (B' ∪ E') k l2 →
      Sr w w' c c' h (l1 ++ l2)

variable {w : X} {w' : X'} {c : Set X} {c' : Set X'} {h : X → X'} {l : List (Set X × Set X')}

theorem Sr.bd (H : Sr w w' c c' h l) : JC c ∧ Bd c c' h := by
  cases H with
  | leaf h1 h2 => exact ⟨h1, h2⟩
  | node h1 h2 h3 h4 h5 h6 h7 h8 _ _ =>
    refine ⟨h1.jc, (Bd.congr (h := _) ⟨h4.mono subset_union_left, h5.mono subset_union_left, ?_⟩ fun z hz => (h3 z hz).symm)⟩
    rw [h1.j, image_union, h6, h7, h2.j]

theorem Sr.congr {k : X → X'} (H : Sr w w' c c' h l) (e : ∀ z ∈ c, k z = h z) : Sr w w' c c' k l := by
  cases H with
  | leaf h1 h2 => exact Sr.leaf h1 (h2.congr e)
  | node h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact Sr.node h1 h2 (fun z hz => by rw [h3 z hz, e z hz]) h4 h5 h6 h7 h8 h9 h10

theorem Sr.swap (H : Sr w w' c c' h l) : ∀ h' : X' → X, (∀ z ∈ c, h' (h z) = z) → Sr w' w c' c h' (l.map Prod.swap) := by
  have inv : ∀ {c : Set X} {h : X → X'} {h' : X' → X}, (∀ z ∈ c, h' (h z) = z) → h' '' (h '' c) = c := by
    intro c h h' e
    rw [image_image]
    exact (image_congr e).trans (image_id' c)
  induction H with
  | leaf h1 h2 =>
    intro h' e
    obtain ⟨p, q, A, B, a1, a2, a3, rfl⟩ := h1
    have e1 := a1.img (h2.1.mono subset_union_left) (h2.2.1.mono subset_union_left)
    have e2 := a2.img (h2.1.mono subset_union_right) (h2.2.1.mono subset_union_right)
    refine Sr.leaf ⟨_, _, _, _, e1, e2, ?_, by rw [← image_union, h2.2.2]⟩ ⟨?_, ?_, ?_⟩
    · rw [← h2.2.1.image_inter subset_union_left subset_union_right, a3, image_pair]
    · rw [← h2.2.2]; exact compact_inv (a1.cpt.union a2.cpt) h2.1 e
    · rw [← h2.2.2]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      rw [e x hx, e y hy] at hxy; rw [hxy]
    · rw [← h2.2.2]; exact inv e
  | @node c c' h k A B E p q A' B' E' l1 l2 h1 h2 h3 h4 h5 h6 h7 h8 _ _ i1 i2 =>
    intro h' e
    rcases isEmpty_or_nonempty X with hX | hX
    · exact (hX.false p).elim
    let k' : X' → X := Function.invFunOn k (c ∪ E)
    have hk : ∀ z ∈ c ∪ E, k' (k z) = z := fun z hz => h5.leftInvOn_invFunOn hz
    have mA : A ⊆ c ∪ E := h1.aJ.trans subset_union_left
    have mB : B ⊆ c ∪ E := h1.symm.aJ.trans subset_union_left
    have mE : E ⊆ c ∪ E := subset_union_right
    have hc' : k '' (c ∪ E) = c' ∪ E' := by rw [h1.j, image_union, image_union, h6, h7, h8, h2.j]
    have hKc : IsCompact (c ∪ E) := h1.jc.cpt.union h1.e.cpt
    rw [List.map_append]
    refine Sr.node h2 (k := k') ?_ (fun z hz => ?_) ?_ ?_ (by rw [← h6]; exact inv fun z hz => hk z (mA hz)) (by rw [← h7]; exact inv fun z hz => hk z (mB hz))
      (by rw [← h8]; exact inv fun z hz => hk z (mE hz)) (i1 k' fun z hz => hk z (union_subset mA mE hz)) (i2 k' fun z hz => hk z (union_subset mB mE hz))
    · rw [hk p (mE h1.e.l), hk q (mE h1.e.r)]; exact h1
    · have : c' = k '' c := by rw [h1.j, image_union, h6, h7, h2.j]
      rw [this] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [hk y (Or.inl hy), h3 y hy, e y hy]
    · rw [← hc']; exact compact_inv hKc h4 hk
    · rw [← hc']; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      rw [hk x hx, hk y hy] at hxy; rw [hxy]

theorem Sr.refine {Φ : Set X × Set X' → Set X × Set X' → Prop} (H : Sr w w' c c' h l) : (∀ e ∈ l, ∀ k, JC e.1 → Bd e.1 e.2 k → ∃ l', Sr w w' e.1 e.2 k l' ∧
    ∀ e' ∈ l', Φ e e') → ∃ l', Sr w w' c c' h l' ∧ ∀ e' ∈ l', ∃ e ∈ l, Φ e e' := by
  induction H with
  | @leaf c c' h h1 h2 =>
    intro H
    obtain ⟨l', a1, a2⟩ := H (c, c') (by simp) h h1 h2
    exact ⟨l', a1, fun e' he' => ⟨_, by simp, a2 e' he'⟩⟩
  | node h1 h2 h3 h4 h5 h6 h7 h8 _ _ i1 i2 =>
    intro H
    obtain ⟨l1, a1, a2⟩ := i1 fun e he => H e (by simp [he])
    obtain ⟨l2, b1, b2⟩ := i2 fun e he => H e (by simp [he])
    refine ⟨_, Sr.node h1 h2 h3 h4 h5 h6 h7 h8 a1 b1, fun d hd => ?_⟩
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨c, hc, h⟩ := a2 d hd; exact ⟨c, by simp [hc], h⟩
    · obtain ⟨c, hc, h⟩ := b2 d hd; exact ⟨c, by simp [hc], h⟩

variable [LocallyConnectedSpace X] [LocallyCompactSpace X] {θ : X → X → X → Z2} {U U1 : Set X}
  [LocallyConnectedSpace X'] [LocallyCompactSpace X'] {θ' : X' → X' → X' → Z2} {U' U1' : Set X'}

theorem Sr.prop (P : Pl θ U U1 w) (P' : Pl θ' U' U1' w') (H : Sr w w' c c' h l) : cI w c ⊆ U → cI w' c' ⊆ U' →
    (∀ e ∈ l, JC e.1 ∧ cI w e.1 ⊆ cI w c ∧ cI w' e.2 ⊆ cI w' c') ∧ (∀ z ∈ c, ∀ e ∈ l, z ∈ cI w e.1 → h z ∈ cI w' e.2) ∧
    (∀ z ∈ cI w c, ∃ e ∈ l, z ∈ cI w e.1) ∧ ∀ z, ∀ e ∈ l, ∀ e' ∈ l, z ∈ cI w e.1 → z ∈ cI w e'.1 → ∃ z', z' ∈ cI w' e.2 ∧ z' ∈ cI w' e'.2 := by
  induction H with
  | leaf h1 h2 =>
    intro hU hU'
    simp only [List.mem_singleton, forall_eq, exists_eq_left]
    refine ⟨⟨h1, le_rfl, le_rfl⟩, fun z hz _ => Or.inr (h2.2.2 ▸ mem_image_of_mem _ hz), fun z hz => hz, fun z hz _ => ?_⟩
    obtain ⟨p, q, h3⟩ := h1
    exact ⟨_, Or.inr (h2.2.2 ▸ mem_image_of_mem _ h3.l), Or.inr (h2.2.2 ▸ mem_image_of_mem _ h3.l)⟩
  | @node c c' h k A B E p q A' B' E' l1 l2 h1 h2 h3 h4 h5 h6 h7 h8 _ _ i1 i2 =>
    intro hU hU'
    obtain ⟨a1, a2, a3, a4⟩ := i1 ((h1.cI1 P hU).trans hU) ((h2.cI1 P' hU').trans hU')
    obtain ⟨b1, b2, b3, b4⟩ := i2 ((h1.symm.cI1 P hU).trans hU) ((h2.symm.cI1 P' hU').trans hU')
    have mix : ∀ z, ∀ e ∈ l1, ∀ e' ∈ l2, z ∈ cI w e.1 → z ∈ cI w e'.1 → k z ∈ cI w' e.2 ∧ k z ∈ cI w' e'.2 := by
      intro z e he e' he' hz hz'
      have hE := h1.cIi P hU ⟨(a1 e he).2.1 hz, (b1 e' he').2.1 hz'⟩
      exact ⟨a2 z (Or.inr hE) e he hz, b2 z (Or.inr hE) e' he' hz'⟩
    refine ⟨fun e he => ?_, fun z hz e he hze => ?_, fun z hz => ?_, fun z e he e' he' hz hz' => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨c1, c2, c3⟩ := a1 e he; exact ⟨c1, c2.trans (h1.cI1 P hU), c3.trans (h2.cI1 P' hU')⟩
      · obtain ⟨c1, c2, c3⟩ := b1 e he; exact ⟨c1, c2.trans (h1.symm.cI1 P hU), c3.trans (h2.symm.cI1 P' hU')⟩
    · rw [← h3 z hz]
      rcases List.mem_append.1 he with he | he
      · exact a2 z (((a1 e he).2.1 hze).resolve_left fun h => (h1.inn P hU h).1.1 hz) e he hze
      · exact b2 z (((b1 e he).2.1 hze).resolve_left fun h => (h1.symm.inn P hU h).1.1 hz) e he hze
    · rcases h1.cIu P hU hz with h | h
      · obtain ⟨e, he, h⟩ := a3 z h; exact ⟨e, by simp [he], h⟩
      · obtain ⟨e, he, h⟩ := b3 z h; exact ⟨e, by simp [he], h⟩
    · rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he' with he' | he'
      · exact a4 z e he e' he' hz hz'
      · exact ⟨_, mix z e he e' he' hz hz'⟩
      · obtain ⟨m1, m2⟩ := mix z e' he' e he hz' hz; exact ⟨_, m2, m1⟩
      · exact b4 z e he e' he' hz hz'

theorem Bd.jc (hc : JC c) (h1 : Bd c c' h) : JC c' := by
  obtain ⟨p, q, A, B, a1, a2, a3, rfl⟩ := hc
  refine ⟨_, _, _, _, a1.img (h1.1.mono subset_union_left) (h1.2.1.mono subset_union_left), a2.img (h1.1.mono subset_union_right) (h1.2.1.mono subset_union_right), ?_, ?_⟩
  · rw [← h1.2.1.image_inter subset_union_left subset_union_right, a3, image_pair]
  · rw [← image_union, h1.2.2]

variable [PolishSpace X']
/-- a tree of crosscuts can be copied to the other side -/
theorem Tr.lift (P : Pl θ U U1 w) (P' : Pl θ' U' U1' w') {l : List (Set X)} (H : Tr w c l) : JC c → cI w c ⊆ U → ∀ (c' : Set X') (h : X → X'), Bd c c' h →
    cI w' c' ⊆ U' → ∃ l', Sr w w' c c' h l' ∧ ∀ e ∈ l', e.1 ∈ l := by
  classical
  induction H with
  | leaf J => intro hJ _ c' h hb _; exact ⟨_, Sr.leaf hJ hb, by simp⟩
  | @node J A B E p q l1 l2 h1 _ _ i1 i2 =>
    intro hJ hU c' h hb hU'
    have hc' := hb.jc hJ
    have mem : ∀ {z}, z ∈ J → h z ∈ c' := fun hz => hb.2.2 ▸ mem_image_of_mem _ hz
    obtain ⟨E', e1, e2⟩ := P'.cc1 hc' (subset_union_right.trans hU') (mem h1.pJ) (mem h1.qJ) (fun h' => h1.a.ne (hb.2.1 h1.pJ h1.qJ h'))
    obtain ⟨φ, f1, f2, f3, f4, f5⟩ := h1.e.homeo e1
    let k : X → X' := fun z => if z ∈ J then h z else φ z
    have k1 : ∀ z ∈ J, k z = h z := fun z hz => if_pos hz
    have k2 : ∀ z ∈ E, k z = φ z := fun z hz => by
      by_cases hzJ : z ∈ J
      · rw [k1 z hzJ]
        rcases (h1.ej ▸ ⟨hz, hzJ⟩ : z ∈ ({p, q} : Set X)) with rfl | rfl
        · exact f4.symm
        · exact f5.symm
      · exact if_neg hzJ
    have k3 : k '' E = E' := by rw [image_congr k2, f3]
    have k4 : ContinuousOn k (J ∪ E) := (hb.1.congr k1).union_of_isClosed (f1.congr k2) hJ.cpt.isClosed h1.e.cpt.isClosed
    have kp : k p = h p := k1 p h1.pJ
    have kq : k q = h q := k1 q h1.qJ
    have k6 : ∀ x ∈ J, ∀ y ∈ E, k x = k y → x = y := by
      intro x hx y hy hxy
      have h3 : k y ∈ E' := k3 ▸ mem_image_of_mem _ hy
      have h4 : k y ∈ c' := by rw [← hxy, k1 x hx]; exact mem hx
      rcases e2 h3 with h5 | h5 | h5
      · exact absurd h4 h5.1
      · rw [← f4, ← k2 p h1.e.l] at h5
        have h6 : y = p := by rw [k2 y hy, k2 p h1.e.l] at h5; exact f2 hy h1.e.l h5
        rw [h6] at hxy ⊢
        rw [k1 x hx, kp] at hxy; exact hb.2.1 hx h1.pJ hxy
      · rw [mem_singleton_iff, ← f5, ← k2 q h1.e.r] at h5
        have h6 : y = q := by rw [k2 y hy, k2 q h1.e.r] at h5; exact f2 hy h1.e.r h5
        rw [h6] at hxy ⊢
        rw [k1 x hx, kq] at hxy; exact hb.2.1 hx h1.qJ hxy
    have k5 : InjOn k (J ∪ E) := by
      rintro x (hx | hx) y (hy | hy) hxy
      · rw [k1 x hx, k1 y hy] at hxy; exact hb.2.1 hx hy hxy
      · exact k6 x hx y hy hxy
      · exact (k6 y hy x hx hxy.symm).symm
      · rw [k2 x hx, k2 y hy] at hxy; exact f2 hx hy hxy
    have mA : A ⊆ J ∪ E := h1.aJ.trans subset_union_left
    have mB : B ⊆ J ∪ E := h1.symm.aJ.trans subset_union_left
    have hct : Ct w' c' (k '' A) (k '' B) E' (k p) (k q) := by
      refine ⟨h1.a.img (k4.mono mA) (k5.mono mA), h1.b.img (k4.mono mB) (k5.mono mB), by rw [kp, kq]; exact e1, ?_, ?_, by rw [kp, kq]; exact e2⟩
      · rw [← k5.image_inter mA mB, h1.ab, image_pair]
      · rw [← image_union, ← h1.j, image_congr k1, hb.2.2]
    have hbd : ∀ S ⊆ J ∪ E, Bd S (k '' S) k := fun S hS => ⟨k4.mono hS, k5.mono hS, rfl⟩
    obtain ⟨l1', a1, a2⟩ := i1 h1.j1 ((h1.cI1 P hU).trans hU) (k '' A ∪ E') k (by rw [← k3, ← image_union]; exact hbd _ (union_subset mA subset_union_right)) ((hct.cI1 P' hU').trans hU')
    obtain ⟨l2', b1, b2⟩ := i2 h1.symm.j1 ((h1.symm.cI1 P hU).trans hU) (k '' B ∪ E') k (by rw [← k3, ← image_union]; exact hbd _ (union_subset mB subset_union_right)) ((hct.symm.cI1 P' hU').trans hU')
    refine ⟨_, Sr.node h1 hct k1 k4 k5 rfl rfl k3 a1 b1, fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · exact List.mem_append_left _ (a2 e he)
    · exact List.mem_append_right _ (b2 e he)

def Rfn (w : X) (w' : X') (l l' : List (Set X × Set X')) : Prop := ∀ e' ∈ l', ∃ e ∈ l, cI w e'.1 ⊆ cI w e.1 ∧ cI w' e'.2 ⊆ cI w' e.2
def Thin (w : X) (ε : ℝ) (l : List (Set X × Set X')) : Prop := ∀ e ∈ l, ∀ x ∈ cI w e.1, ∀ y ∈ cI w e.1, dist x y < ε

variable [PolishSpace X] {ε : ℝ}
theorem Sr.half (P : Pl θ U U1 w) (P' : Pl θ' U' U1' w') (H : Sr w w' c c' h l) (hU : cI w c ⊆ U) (hU' : cI w' c' ⊆ U') (he : 0 < ε) :
    ∃ l', Sr w w' c c' h l' ∧ Rfn w w' l l' ∧ Thin w ε l' := by
  have h1 := (H.prop P P' hU hU').1
  obtain ⟨l', a1, a2⟩ := H.refine (Φ := fun e e' => (cI w e'.1 ⊆ cI w e.1 ∧ cI w' e'.2 ⊆ cI w' e.2) ∧ ∀ x ∈ cI w e'.1, ∀ y ∈ cI w e'.1, dist x y < ε)
    (fun e he' k hJ hb => by
      obtain ⟨b1, b2, b3⟩ := h1 e he'
      obtain ⟨l, c1, c2⟩ := meshT P hJ (b2.trans hU) he
      obtain ⟨l', d1, d2⟩ := c1.lift P P' hJ (b2.trans hU) e.2 k hb (b3.trans hU')
      have := (d1.prop P P' (b2.trans hU) (b3.trans hU')).1
      exact ⟨l', d1, fun e' he' => ⟨(this e' he').2, c2 _ (d2 e' he')⟩⟩)
  exact ⟨l', a1, fun e' he' => by obtain ⟨e, h1, h2⟩ := a2 e' he'; exact ⟨e, h1, h2.1⟩, fun e' he' => by obtain ⟨e, h1, h2⟩ := a2 e' he'; exact h2.2⟩

theorem Sr.inv (H : Sr w w' c c' h l) : ∃ h', Sr w' w c' c h' (l.map Prod.swap) := by
  obtain ⟨⟨p, q, hJ⟩, h1, h2, h3⟩ := H.bd
  haveI : Nonempty X := ⟨p⟩
  exact ⟨_, H.swap (Function.invFunOn h c) fun z hz => h2.leftInvOn_invFunOn hz⟩

theorem Sr.step (P : Pl θ U U1 w) (P' : Pl θ' U' U1' w') (H : Sr w w' c c' h l) (hU : cI w c ⊆ U) (hU' : cI w' c' ⊆ U') (he : 0 < ε) :
    ∃ l', Sr w w' c c' h l' ∧ Rfn w w' l l' ∧ Thin w ε l' ∧ Thin w' ε (l'.map Prod.swap) := by
  obtain ⟨l1, a1, a2, a3⟩ := H.half P P' hU hU' he
  obtain ⟨⟨p, q, hJ⟩, h1, h2, h3⟩ := H.bd
  haveI : Nonempty X := ⟨p⟩
  have hinv : ∀ z ∈ c, Function.invFunOn h c (h z) = z := fun z hz => h2.leftInvOn_invFunOn hz
  obtain ⟨l2, b1, b2, b3⟩ := (a1.swap _ hinv).half P' P hU' hU he
  have b4 := b1.swap h (fun z hz => by
    rw [← h3] at hz; obtain ⟨y, hy, rfl⟩ := hz; rw [hinv y hy])
  have hr : ∀ e' ∈ l2.map Prod.swap, ∃ e ∈ l1, cI w e'.1 ⊆ cI w e.1 ∧ cI w' e'.2 ⊆ cI w' e.2 := by
    intro e' he'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he'
    obtain ⟨e, he, h4, h5⟩ := b2 f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
    exact ⟨g, hg, h5, h4⟩
  refine ⟨_, b4, fun e' he' => ?_, fun e' he' x hx y hy => ?_, ?_⟩
  · obtain ⟨e, he, h4, h5⟩ := hr e' he'
    obtain ⟨g, hg, h6, h7⟩ := a2 e he
    exact ⟨g, hg, h4.trans h6, h5.trans h7⟩
  · obtain ⟨e, he, h4, h5⟩ := hr e' he'
    exact a3 e he x (h4 hx) y (h4 hy)
  · rw [List.map_map]
    simpa using b3

/-- closed Jordan domains are homeomorphic, with prescribed boundary values -/
theorem homeoT (P : Pl θ U U1 w) (P' : Pl θ' U' U1' w') (hc : JC c) (hb : Bd c c' h) (hU : cI w c ⊆ U) (hU' : cI w' c' ⊆ U') :
    ∃ φ : X → X', Bd (cI w c) (cI w' c') φ ∧ ∀ z ∈ c, φ z = h z := by
  let T := {l : List (Set X × Set X') // Sr w w' c c' h l}
  have hs : ∀ (n : ℕ) (l : T), ∃ l' : T, Rfn w w' l.1 l'.1 ∧ Thin w (1 / ((n : ℝ) + 1)) l'.1 ∧ Thin w' (1 / ((n : ℝ) + 1)) (l'.1.map Prod.swap) := by
    rintro n ⟨l, hl⟩
    obtain ⟨l', h1, h2, h3, h4⟩ := hl.step P P' hU hU' (show 0 < 1 / ((n : ℝ) + 1) by positivity)
    exact ⟨⟨l', h1⟩, h2, h3, h4⟩
  choose f f1 f2 f3 using hs
  let s : ℕ → T := fun n => Nat.rec ⟨_, Sr.leaf hc hb⟩ (fun n l => f n l) n
  have s1 : ∀ n, Rfn w w' (s n).1 (s (n + 1)).1 := fun n => f1 n (s n)
  have s2 : ∀ n : ℕ, Thin w (1 / ((n : ℝ) + 1)) (s (n + 1)).1 := fun n => f2 n (s n)
  have s3 : ∀ n : ℕ, Thin w' (1 / ((n : ℝ) + 1)) ((s (n + 1)).1.map Prod.swap) := fun n => f3 n (s n)
  let R : ℕ → X → X' → Prop := fun n z z' => ∃ e ∈ (s n).1, z ∈ cI w e.1 ∧ z' ∈ cI w' e.2
  have pr := fun n => (s n).2.prop P P' hU hU'
  have R1 : ∀ n z z', R (n + 1) z z' → R n z z' := by
    rintro n z z' ⟨e, he, h1, h2⟩
    obtain ⟨e', he', h3, h4⟩ := s1 n e he
    exact ⟨e', he', h3 h1, h4 h2⟩
  obtain ⟨h', -⟩ : ∃ h' : X' → X, True := by obtain ⟨p, q, hJ⟩ := hc; exact ⟨fun _ => p, trivial⟩
  have pr' : ∀ n, (∀ z' ∈ cI w' c', ∃ e ∈ (s n).1, z' ∈ cI w' e.2) ∧ ∀ z', ∀ e ∈ (s n).1, ∀ e' ∈ (s n).1, z' ∈ cI w' e.2 → z' ∈ cI w' e'.2 → ∃ z, z ∈ cI w e.1 ∧ z ∈ cI w e'.1 := by
    intro n
    obtain ⟨g, hg⟩ := (s n).2.inv
    obtain ⟨-, -, h1, h2⟩ := hg.prop P' P hU' hU
    refine ⟨fun z hz => ?_, fun z e he e' he' h3 h4 => h2 z e.swap (List.mem_map_of_mem he) e'.swap (List.mem_map_of_mem he') h3 h4⟩
    obtain ⟨e, he, h3⟩ := h1 z hz
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact ⟨e', he', h3⟩
  have hcl : ∀ n, ∀ e ∈ (s n).1, IsCompact (cI w e.1) ∧ IsCompact (cI w' e.2) := by
    intro n e he
    obtain ⟨h1, h2, h3⟩ := (pr n).1 e he
    obtain ⟨g, hg⟩ := (s n).2.inv
    have h4 := ((hg.prop P' P hU' hU).1 e.swap (List.mem_map_of_mem he)).1
    exact ⟨P.cIc h1.cpt (subset_union_right.trans (h2.trans hU)), P'.cIc h4.cpt (subset_union_right.trans (h3.trans hU'))⟩
  have hc' := hb.jc hc
  have hK := P.cIc hc.cpt (subset_union_right.trans hU)
  have hK' := P'.cIc hc'.cpt (subset_union_right.trans hU')
  have hex : ∀ z ∈ cI w c, ∃ z', ∀ n, R n z z' := by
    intro z hz
    have hcpt : ∀ n, IsCompact {z' | R n z z'} := fun n => by
      have : {z' | R n z z'} = ⋃ e ∈ {e | e ∈ (s n).1 ∧ z ∈ cI w e.1}, cI w' e.2 := by
        ext z'; simp only [R, mem_ofPred_eq, mem_iUnion, exists_prop, and_assoc]
      rw [this]
      exact ((List.finite_toSet (s n).1).subset fun e he => he.1).isCompact_biUnion fun e he => (hcl n e he.1).2
    obtain ⟨z', h1⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {z' | R n z z'}) (fun n z' h => R1 n z z' h)
      (fun n => by
        obtain ⟨e, he, h1⟩ := (pr n).2.2.1 z hz
        obtain ⟨z', h2, -⟩ := (pr n).2.2.2 z e he e he h1 h1
        exact ⟨z', e, he, h1, h2⟩) (hcpt 0) fun n => (hcpt n).isClosed
    exact ⟨z', fun n => mem_iInter.1 h1 n⟩
  have hex' : ∀ z' ∈ cI w' c', ∃ z, ∀ n, R n z z' := by
    intro z' hz
    have hcpt : ∀ n, IsCompact {z | R n z z'} := fun n => by
      have : {z | R n z z'} = ⋃ e ∈ {e | e ∈ (s n).1 ∧ z' ∈ cI w' e.2}, cI w e.1 := by
        ext z; simp only [R, mem_ofPred_eq, mem_iUnion, exists_prop, and_assoc, and_comm (a := z ∈ _)]
      rw [this]
      exact ((List.finite_toSet (s n).1).subset fun e he => he.1).isCompact_biUnion fun e he => (hcl n e he.1).1
    obtain ⟨z, h1⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {z | R n z z'}) (fun n z h => R1 n z z' h)
      (fun n => by
        obtain ⟨e, he, h1⟩ := (pr' n).1 z' hz
        obtain ⟨z, h2, -⟩ := (pr' n).2 z' e he e he h1 h1
        exact ⟨z, e, he, h2, h1⟩) (hcpt 0) fun n => (hcpt n).isClosed
    exact ⟨z, fun n => mem_iInter.1 h1 n⟩
  have small : ∀ ε > 0, ∃ n : ℕ, 2 * (1 / ((n : ℝ) + 1)) < ε := fun ε he => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos he)
    exact ⟨n, by linarith⟩
  have uni : ∀ n, ∀ e ∈ (s (n + 1)).1, ∀ e' ∈ (s (n + 1)).1, ∀ z z1 z2, z ∈ cI w e.1 → z ∈ cI w e'.1 → z1 ∈ cI w' e.2 → z2 ∈ cI w' e'.2 → dist z1 z2 < 2 * (1 / ((n : ℝ) + 1)) := by
    intro n e he e' he' z z1 z2 h1 h2 h3 h4
    obtain ⟨m, h5, h6⟩ := (pr (n + 1)).2.2.2 z e he e' he' h1 h2
    have h7 := s3 n e.swap (List.mem_map_of_mem he) z1 h3 m h5
    have h8 := s3 n e'.swap (List.mem_map_of_mem he') z2 h4 m h6
    linarith [dist_triangle_right z1 z2 m]
  have u1 : ∀ z z1 z2, (∀ n, R n z z1) → (∀ n, R n z z2) → z1 = z2 := by
    intro z z1 z2 h1 h2
    refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε he => ?_)
    obtain ⟨n, hn⟩ := small ε he
    obtain ⟨e, he, h3, h4⟩ := h1 (n + 1)
    obtain ⟨e', he', h5, h6⟩ := h2 (n + 1)
    linarith [uni n e he e' he' z z1 z2 h3 h5 h4 h6]
  have u2 : ∀ z' z1 z2, (∀ n, R n z1 z') → (∀ n, R n z2 z') → z1 = z2 := by
    intro z' z1 z2 h1 h2
    refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε he => ?_)
    obtain ⟨n, hn⟩ := small ε he
    obtain ⟨e, he, h3, h4⟩ := h1 (n + 1)
    obtain ⟨e', he', h5, h6⟩ := h2 (n + 1)
    obtain ⟨m, h5', h6'⟩ := (pr' (n + 1)).2 z' e he e' he' h4 h6
    have h7 := s2 n e he z1 h3 m h5'
    have h8 := s2 n e' he' z2 h5 m h6'
    linarith [dist_triangle_right z1 z2 m]
  have hn' : Nonempty X' := by obtain ⟨p, q, hJ⟩ := hc'; exact ⟨p⟩
  choose! φ hφ using hex
  have m1 : ∀ z ∈ cI w c, φ z ∈ cI w' c' := fun z hz => by
    obtain ⟨e, he, h1, h2⟩ := hφ z hz 0
    exact ((pr 0).1 e he).2.2 h2
  have m2 : ∀ z ∈ c, φ z = h z := fun z hz => by
    refine u1 z _ _ (hφ z (Or.inr hz)) fun n => ?_
    obtain ⟨e, he, h1⟩ := (pr n).2.2.1 z (Or.inr hz)
    exact ⟨e, he, h1, (pr n).2.1 z hz e he h1⟩
  refine ⟨φ, ⟨?_, fun z hz z1 hz1 h1 => u2 (φ z) z z1 (hφ z hz) (h1 ▸ hφ z1 hz1), Subset.antisymm (image_subset_iff.2 m1) fun z' hz' => ?_⟩, m2⟩
  · rw [Metric.continuousOn_iff]
    intro z hz ε he
    obtain ⟨n, hn⟩ := small ε he
    have hcl' : IsClosed (⋃ e ∈ {e | e ∈ (s (n + 1)).1 ∧ z ∉ cI w e.1}, cI w e.1) :=
      ((List.finite_toSet (s (n + 1)).1).subset fun e he => he.1).isClosed_biUnion fun e he => (hcl (n + 1) e he.1).1.isClosed
    obtain ⟨δ, hd, h1⟩ := Metric.isOpen_iff.1 hcl'.isOpen_compl z (by simp only [mem_compl_iff, mem_iUnion]; rintro ⟨e, he, h⟩; exact he.2 h)
    refine ⟨δ, hd, fun y hy hyz => ?_⟩
    obtain ⟨e, he, h3, h4⟩ := hφ y hy (n + 1)
    obtain ⟨e', he', h5, h6⟩ := hφ z hz (n + 1)
    have h7 : z ∈ cI w e.1 := by
      by_contra h
      exact h1 hyz (mem_iUnion₂.2 ⟨e, ⟨he, h⟩, h3⟩)
    exact (uni n e he e' he' z _ _ h7 h5 h4 h6).trans hn
  · obtain ⟨z, hz⟩ := hex' z' hz'
    have hzc : z ∈ cI w c := by obtain ⟨e, he, h1, h2⟩ := hz 0; exact ((pr 0).1 e he).2.1 h1
    exact ⟨z, hzc, u1 z _ _ (hφ z hzc) hz⟩

end two
end SL

open Set Metric Topology Filter

namespace SL
section D1
variable {n k : ℕ} {A F O O' O1 Oa C1 V V' W W' K J : Set E3} {g : E3 → E3} {a b a' b' c w : E3}

def fl {E R : Type*} [Zero R] (t : E → E → R) : List E → R | [x, y] => t x y | _ => 0

theorem z2c : ∀ r : Z2, r = 0 ∨ r = 1 := by decide

theorem cobM {K : Set E3} (f : List E3 → Z2) : (∃ u : Mo Z2 K 1, dM u = cl K 2 f) ↔ Cob K (fun x y => f [x, y]) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := pt_surj u
    rw [dM_cl, eq_comm, cl_eq] at hu
    obtain ⟨ε, he, h⟩ := (pt_Eqv v f).1 hu
    exact ⟨v, ε, he, fun x hx y hy hd => (h x hx y hy hd).trans (by grind)⟩
  · rintro ⟨v, ε, he, h⟩
    refine ⟨cl K 1 (pt v), ?_⟩
    rw [dM_cl, eq_comm, cl_eq]
    exact (pt_Eqv v f).2 ⟨ε, he, fun x hx y hy hd => (h x hx y hy hd).trans (by grind)⟩

theorem cobF (t : E3 → E3 → Z2) : (∃ u : Mo Z2 K 1, dM u = cl K 2 (fl t)) ↔ Cob K t := cobM (fl t)

theorem cocF {t : E3 → E3 → Z2} (h : dM (cl K 2 (fl t)) = 0) : Coc K t := by
  rw [dM_cl, cl_zero] at h
  obtain ⟨ε, he, h⟩ := h
  refine ⟨ε, he, fun x hx y hy z hz h1 h2 h3 => ?_⟩
  have := h [x, y, z] rfl ⟨by simp [hx, hy, hz], by
    simp [h1, h2, h3, dist_comm y x, dist_comm z x, dist_comm z y, he]⟩
  simp only [dd_cons, dd_nil, fl, Pi.zero_apply, sub_zero] at this
  rw [← this]; grind

/-- support matters only on A -/
theorem Wo_on {R : Type*} [CommRing R] (hA : IsCompact A) (h : A ∩ O ⊆ O') {x : Mo R A n} (hx : x ∈ Wo R A O n) : x ∈ Wo R A O' n := by
  obtain ⟨f, ⟨C, c1, c2, c3⟩, rfl⟩ := hx
  refine Wo_mk ⟨A ∩ C, hA.inter c1, fun z hz => h ⟨hz.1, c2 hz.2⟩, fun l hl hf => ?_⟩
  obtain ⟨z, hz, hz'⟩ := c3 l hf
  exact ⟨z, hz, hl z hz, hz'⟩

/-- dual classes of points of a mirror -/
def Pt (S : St 2 A F g) (C1 V : Set E3) (e : Mo Z2 F 3) : Prop :=
  ∃ ω ∈ Wo Z2 A (C1 ∩ V) 4, dM ω = 0 ∧ (¬ ∃ y ∈ Wo Z2 A C1 3, dM y = ω) ∧
    ∃ u ∈ Wo Z2 A V 3, TM S.ac u = u ∧ dM u = NM 2 S.ac ω ∧ e = rsM S.FA u

structure Mc (A F : Set E3) (g : E3 → E3) (O' : Set E3) (a b : E3) (O1 C1 : Set E3) : Prop where
  S : St 2 A F g
  i : Iv A g O'
  D : Sd A F g O1 C1
  h1 : O1 ⊆ Bx a b
  h2 : Bx a b ⊆ O'
  loc : ∀ c ∈ F ∩ O1, ∀ V, IsOpen V → c ∈ V → ∃ a' b' Oa, Bx a' b' ⊆ V ∩ O1 ∧ Oa ⊆ Bx a' b' ∧ c ∈ Oa ∧ Sd A F g Oa (C1 ∩ Oa)
  nd : ∀ y ∈ A, ∀ V, IsOpen V → y ∈ V → y ∈ O' → ∃ z ∈ V, z ∉ F
  lc : ∀ z ∈ F ∩ O', ∀ V, IsOpen V → z ∈ V → ∃ V' C, IsOpen V' ∧ z ∈ V' ∧ IsPreconnected C ∧ F ∩ V' ⊆ C ∧ C ⊆ F ∩ V

variable {S : St 2 A F g} {e e' ew : Mo Z2 F 3}

theorem Pt.mono (h : Pt S C1 V e) (hV : V ⊆ V') : Pt S C1 V' e := by
  obtain ⟨ω, h1, h2, h3, u, h4, h5⟩ := h
  exact ⟨ω, Wo_mono (inter_subset_inter_right _ hV) h1, h2, h3, u, Wo_mono hV h4, h5⟩

theorem Pt.wo (h : Pt S C1 V e) : e ∈ Wo Z2 F V 3 := by
  obtain ⟨ω, h1, h2, h3, u, h4, h5, h6, rfl⟩ := h; exact Wo_rs _ h4

theorem Mc.O1O (M : Mc A F g O' a b O1 C1) : O1 ⊆ O' := M.h1.trans M.h2

theorem Mc.NF (M : Mc A F g O' a b O1 C1) {x : Mo Z2 A n} (hx : x ∈ Wo Z2 A C1 n) : rsM M.S.FA (NM 2 M.S.ac x) = 0 :=
  rs_off M.S.FA (WoU (p := 2) M.S.ac M.S.Fi M.D.iv.inv true (Wo_mono M.D.sub hx)) disjoint_sdiff_left

theorem Pt.d (M : Mc A F g O' a b O1 C1) (h : Pt M.S C1 V e) : dM e = 0 := by
  obtain ⟨ω, h1, h2, h3, u, h4, h5, h6, rfl⟩ := h
  rw [← rs_d, h6, M.NF (Wo_mono inter_subset_left h1)]

/-- the class in a side is unique -/
theorem Mc.key (M : Mc A F g O' a b O1 C1) (Dc : Sd A F g Oa (C1 ∩ Oa)) : ∃ w ∈ Wo Z2 A (C1 ∩ Oa) 4, dM w = 0 ∧
    (∀ O, IsOpen O → O ⊆ A → ¬ ∃ y ∈ Wo Z2 A O 3, dM y = w) ∧
    ∀ x ∈ Wo Z2 A (C1 ∩ Oa) 4, dM x = 0 → ∃ r : Z2, ∃ y ∈ Wo Z2 A (C1 ∩ Oa) 3, dM y = x - r • w := by
  obtain ⟨c, hc⟩ := Dc.ne
  obtain ⟨a1, a2, h12, -, h3⟩ := box_at Dc.op hc
  have h4 := (Bx_sub _ _).trans h3
  have hs : C1 ∩ Oa ⊆ A := inter_subset_right.trans Dc.iv.sub
  obtain ⟨w, w1, w2, w3, w4⟩ := H3 Z2 M.S.ac.cpt h12 (h4.trans hs)
  refine ⟨w, Wo_mono h4 w1, w2, ?_, fun x hx hd => w4 _ Dc.op hs Dc.con h4 x hx hd⟩
  rintro O hO hOA ⟨y, y1, y2⟩
  exact one_ne_zero (w3 O hO hOA 1 ⟨y, y1, by rw [y2, one_smul]⟩)

theorem Mc.uq (M : Mc A F g O' a b O1 C1) (Dc : Sd A F g Oa (C1 ∩ Oa)) {ω ω' : Mo Z2 A 4} (h : ω ∈ Wo Z2 A (C1 ∩ Oa) 4)
    (hd : dM ω = 0) (hn : ¬ ∃ y ∈ Wo Z2 A C1 3, dM y = ω) (h' : ω' ∈ Wo Z2 A (C1 ∩ Oa) 4) (hd' : dM ω' = 0) :
    ∃ r : Z2, ((¬ ∃ y ∈ Wo Z2 A C1 3, dM y = ω') → r = 1) ∧ ∃ y ∈ Wo Z2 A (C1 ∩ Oa) 3, dM y = ω' - r • ω := by
  obtain ⟨w, w1, w2, w3, w4⟩ := M.key Dc
  obtain ⟨r, y, y1, y2⟩ := w4 ω h hd
  obtain ⟨r', y', y1', y2'⟩ := w4 ω' h' hd'
  have hr : r = 1 := by
    rcases z2c r with rfl | h; swap; · exact h
    exact absurd ⟨y, Wo_mono inter_subset_left y1, by rw [y2, zero_smul, sub_zero]⟩ hn
  subst hr
  refine ⟨r', fun hn' => ?_, y' - r' • y, Submodule.sub_mem _ y1' (Submodule.smul_mem _ _ y1), ?_⟩
  · rcases z2c r' with rfl | h; swap; · exact h
    exact absurd ⟨y', Wo_mono inter_subset_left y1', by rw [y2', zero_smul, sub_zero]⟩ hn'
  · rw [d_sub, d_smul, y2, y2', one_smul, smul_sub]; abel

theorem Mc.two (M : Mc A F g O' a b O1 C1) (Dc : Sd A F g Oa (C1 ∩ Oa)) (h1 : Oa ⊆ Bx a' b') (h2 : Bx a' b' ⊆ O') (hV : V ⊆ Oa) (hV' : V' ⊆ Oa)
    (h : Pt M.S C1 V e) (h' : Pt M.S C1 V' e') : ∃ θ ∈ Wo Z2 F (Bx a' b') 2, dM θ = e - e' := by
  obtain ⟨ω, o1, o2, o3, u, u1, u2, u3, rfl⟩ := h
  obtain ⟨ω', o1', o2', o3', u', u1', u2', u3', rfl⟩ := h'
  obtain ⟨r, r1, y, y1, y2⟩ := M.uq Dc (Wo_mono (inter_subset_inter_right _ hV') o1') o2' o3' (Wo_mono (inter_subset_inter_right _ hV) o1) o2
  rw [r1 o3, one_smul] at y2
  have hab : ∀ i, a' i < b' i := by
    obtain ⟨c, hc⟩ := Dc.ne
    exact fun i => ((h1 hc.2) i).1.trans ((h1 hc.2) i).2
  obtain ⟨q, q1, q2⟩ := vanA hab (h2.trans M.i.sub) (k := 2) (by omega) (x := u - u' - NM 2 M.S.ac y)
    (Submodule.sub_mem _ (Submodule.sub_mem _ (Wo_mono (hV.trans h1) u1) (Wo_mono (hV'.trans h1) u1'))
      (Wo_mono h1 (WoI M.S.ac Dc.iv.inv true (Wo_mono inter_subset_right y1))))
    (by rw [d_sub, d_sub, u3, u3', ← N_d, y2, N_sub, sub_self])
  exact ⟨rsM M.S.FA q, Wo_rs _ q1, by rw [← rs_d, q2, rs_sub, rs_sub, M.NF (Wo_mono inter_subset_left y1), sub_zero]⟩

theorem Mc.nz (M : Mc A F g O' a b O1 C1) (hV : V ⊆ O1) (h : Pt M.S C1 V e) : ¬ ∃ q ∈ Wo Z2 F O' 2, dM q = e := by
  obtain ⟨ω, o1, o2, o3, u, u1, u2, u3, rfl⟩ := h
  have hC : C1 ⊆ O1 := M.D.sub.trans diff_subset
  have D' : Sd A F g O1 (C1 ∩ O1) := by rw [inter_eq_left.2 hC]; exact M.D
  refine bnz M.S M.i (ω := ω) (Wo_mono (show C1 ∩ V ⊆ O' \ F from fun x hx => ⟨M.O1O (hV hx.2), (M.D.sub hx.1).2⟩) o1) o2 ?_
    (Wo_mono (hV.trans M.O1O) u1) u2 u3
  rintro ⟨y, y1, y2⟩
  obtain ⟨w, w1, w2, w3, w4⟩ := M.key D'
  obtain ⟨r, z, z1, z2⟩ := w4 ω (Wo_mono (inter_subset_inter_right _ hV) o1) o2
  rcases z2c r with rfl | rfl
  · exact o3 ⟨z, Wo_mono inter_subset_left z1, by rw [z2, zero_smul, sub_zero]⟩
  · refine w3 O' M.i.o M.i.sub ⟨y - z, Submodule.sub_mem _ y1 (Wo_mono (inter_subset_right.trans M.O1O) z1), ?_⟩
    rw [d_sub, y2, z2, one_smul]; abel

theorem Mc.ex (M : Mc A F g O' a b O1 C1) (hc : c ∈ F ∩ O1) (hV : IsOpen V) (hcV : c ∈ V) : ∃ e, Pt M.S C1 V e := by
  obtain ⟨a', b', Oa, h1, h2, h3, Dc⟩ := M.loc c hc V hV hcV
  obtain ⟨w, w1, w2, w3, -⟩ := M.key Dc
  obtain ⟨u, u1, u2, u3⟩ := b0 M.S Dc w1 w2
  have hOV : Oa ⊆ V := (h2.trans h1).trans inter_subset_left
  exact ⟨_, w, Wo_mono (inter_subset_inter_right _ hOV) w1, w2, w3 C1 M.D.op (M.D.sub.trans (diff_subset.trans M.D.iv.sub)), u, Wo_mono hOV u1, u2, u3, rfl⟩

/-- local rank one -/
theorem Mc.lr (M : Mc A F g O' a b O1 C1) (Dc : Sd A F g Oa (C1 ∩ Oa)) (h1 : Oa ⊆ Bx a' b') (h2 : Bx a' b' ⊆ O')
    (h : Pt M.S C1 Oa e) {x : Mo Z2 F 3} (hx : x ∈ Wo Z2 F Oa 3) (hd : dM x = 0) : ∃ r : Z2, ∃ q ∈ Wo Z2 F (Bx a' b') 2, dM q = x - r • e := by
  obtain ⟨ω, o1, o2, o3, u, u1, u2, u3, rfl⟩ := h
  obtain ⟨f, f1, f2, f3, f4⟩ := exti0 M.S.ac M.S.op two_pos M.S.FA M.S.gF Dc.iv.o hx
  obtain ⟨z, z1, z2, z3⟩ := split2N M.S Dc (f4 hd) (by rw [T_d, f2])
  obtain ⟨r, -, y, y1, y2⟩ := M.uq Dc o1 o2 o3 z1 (z3 (d_d f))
  have hab : ∀ i, a' i < b' i := by
    obtain ⟨c, hc⟩ := Dc.ne
    exact fun i => ((h1 hc.2) i).1.trans ((h1 hc.2) i).2
  obtain ⟨q, q1, q2⟩ := vanA hab (h2.trans M.i.sub) (k := 2) (by omega) (x := f - r • u - NM 2 M.S.ac y)
    (Wo_mono h1 (Submodule.sub_mem _ (Submodule.sub_mem _ f1 (Submodule.smul_mem _ _ u1))
      (WoI M.S.ac Dc.iv.inv true (Wo_mono inter_subset_right y1))))
    (by rw [d_sub, d_sub, d_smul, u3, z2, ← N_d, y2, N_sub, N_smul, sub_self])
  exact ⟨r, rsM M.S.FA q, Wo_rs _ q1, by rw [← rs_d, q2, rs_sub, rs_sub, rs_smul, f3, M.NF (Wo_mono inter_subset_left y1), sub_zero]⟩

/-- pointed cochain functions -/
def Tt (S : St 2 A F g) (C1 O' : Set E3) (ew : Mo Z2 F 3) (c : E3) (t : E3 → E3 → Z2) : Prop :=
  ∀ V, IsOpen V → c ∈ V → ∃ e, ∃ θ ∈ Wo Z2 F O' 2, Pt S C1 V e ∧ dM θ = e - ew ∧ ∀ K (hK : K ⊆ F), Disjoint K V → rsM hK θ = cl K 2 (fl t)

theorem Mc.tt (M : Mc A F g O' a b O1 C1) (hc : c ∈ F ∩ O1) (hw : Pt M.S C1 O1 ew) : ∃ t, Tt M.S C1 O' ew c t := by
  classical
  have st : ∀ n : ℕ, ∀ O, IsOpen O ∧ c ∈ O → ∃ a' b' Oa, Bx a' b' ⊆ (O ∩ ball c (1 / ((n : ℝ) + 1))) ∩ O1 ∧ Oa ⊆ Bx a' b' ∧ c ∈ Oa ∧ Sd A F g Oa (C1 ∩ Oa) :=
    fun n O hO => M.loc c hc _ (hO.1.inter isOpen_ball) ⟨hO.2, mem_ball_self (by positivity)⟩
  choose! a' b' N s1 s2 s3 s4 using st
  let Os : ℕ → Set E3 := fun n => Nat.rec O1 (fun n O => N n O) n
  have hO : ∀ n, IsOpen (Os n) ∧ c ∈ Os n := by
    intro n
    induction n with
    | zero => exact ⟨M.D.iv.o, hc.2⟩
    | succ n ih => exact ⟨(s4 n _ ih).iv.o, s3 n _ ih⟩
  have hB : ∀ n, Bx (a' n (Os n)) (b' n (Os n)) ⊆ O' := fun n x hx => M.O1O (s1 n _ (hO n) hx).2
  choose ε he using fun n => M.ex hc (hO n).1 (hO n).2
  have hC : C1 ⊆ O1 := M.D.sub.trans diff_subset
  have D' : Sd A F g O1 (C1 ∩ O1) := by rw [inter_eq_left.2 hC]; exact M.D
  have h1 : ∀ n, Os (n + 1) ⊆ Bx (a' n (Os n)) (b' n (Os n)) := fun n => s2 n _ (hO n)
  have h2 : ∀ n, Os (n + 2) ⊆ Os (n + 1) := fun n x hx => (s1 (n + 1) _ (hO (n + 1)) (h1 (n + 1) hx)).1.1
  obtain ⟨θ0, p1, p2⟩ := M.two D' M.h1 M.h2 (V := Os 1) (V' := O1) (fun x hx => (s1 0 _ (hO 0) (h1 0 hx)).2) le_rfl (he 1) hw
  have h3 : ∀ n, ∃ θ ∈ Wo Z2 F (Bx (a' n (Os n)) (b' n (Os n))) 2, dM θ = ε (n + 2) - ε (n + 1) := fun n =>
    M.two (s4 n _ (hO n)) (h1 n) (hB n) (h2 n) le_rfl (he (n + 2)) (he (n + 1))
  choose θ q1 q2 using h3
  obtain ⟨f0, f0c, rfl⟩ := p1
  choose f fc ff using q1
  refine ⟨fun x y => f0 [x, y] + ∑ᶠ n, f n [x, y], fun V hV hcV => ?_⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV c hcV
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  have hBm : ∀ n, m ≤ n → Bx (a' n (Os n)) (b' n (Os n)) ⊆ V := fun n hn x hx => hrV (by
    have := (s1 n _ (hO n) hx).1.2
    rw [mem_ball] at this ⊢
    refine this.trans (lt_of_le_of_lt ?_ hm)
    have : (m : ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (by positivity) (by linarith))
  refine ⟨ε (m + 1), cl F 2 f0 + ∑ n ∈ Finset.range m, θ n, Submodule.add_mem _ (Wo_mono M.h2 ⟨f0, f0c, rfl⟩)
    (Submodule.sum_mem _ fun n _ => Wo_mono (hB n) ⟨f n, fc n, ff n⟩), (he (m + 1)).mono ((h1 m).trans (hBm m le_rfl)), ?_, fun K hK hKV => ?_⟩
  · rw [d_add, d_sum, p2, Finset.sum_congr rfl (fun n _ => q2 n), Finset.sum_range_sub (fun n => ε (n + 1))]; abel
  · have e1 : cl K 2 f0 + ∑ n ∈ Finset.range m, cl K 2 (f n) = cl K 2 (f0 + ∑ n ∈ Finset.range m, f n) := by
      rw [cl_add, cl, cl, map_sum]; rfl
    rw [rs_add, rs_sum, rs_cl, Finset.sum_congr rfl (fun n _ => by rw [← ff n, rs_cl]), e1, cl_eq]
    refine ⟨1, one_pos, fun l hl hs => ?_⟩
    match l, hl with
    | [x, y], _ =>
      have hx := hs.1 x (by simp); have hy := hs.1 y (by simp)
      simp only [Pi.add_apply, Finset.sum_apply, fl]
      congr 1
      refine (finsum_eq_sum_of_support_subset _ fun n hn => ?_).symm
      rw [Finset.coe_range, mem_Iio]
      by_contra hmn
      obtain ⟨C, -, c2, c3⟩ := fc n
      obtain ⟨z, hz, hzC⟩ := c3 _ hn
      have hzV := hBm n (not_lt.1 hmn) (c2 hzC)
      rcases List.mem_pair.1 hz with rfl | rfl
      exacts [disjoint_left.1 hKV hx hzV, disjoint_left.1 hKV hy hzV]
end D1
end SL

open Set Metric Topology Filter

namespace SL
section D2
variable {n k : ℕ} {A F O O' O0 O1 Oa Ow C1 V V' W W' K J D0 : Set E3} {g : E3 → E3} {a b a' b' c c' w x0 : E3}
  {t t' : E3 → E3 → Z2}

theorem cobD : (∃ u : Mo Z2 K 1, dM u = cl K 2 (fl t) - cl K 2 (fl t')) ↔ Cob K (t + t') := by
  rw [← cl_sub, cobM]
  have : (fun x y => (fl t - fl t') [x, y]) = t + t' := by
    funext x y; simp only [Pi.sub_apply, fl, Pi.add_apply]; grind
  rw [this]

structure Kl (F D0 V' : Set E3) : Prop where
  c : IsClosed D0
  sub : V' ⊆ D0
  kill : ∀ θ : Mo Z2 F 2, dM (rsM (inter_subset_left : F ∩ D0 ⊆ F) θ) = 0 → ∀ J (hJ : J ⊆ F), J ⊆ V' → ∃ u : Mo Z2 J 1, dM u = rsM hJ θ

theorem Mc.relK (M : Mc A F g O' a b O1 C1) (hK : IsCompact K) (hKF : K ⊆ F) (hKO : K ⊆ O') {θ : Mo Z2 F 2} (hθ : θ ∈ Wo Z2 F O' 2)
    {x : Mo Z2 F 3} (hx : x ∈ Wo Z2 F (O' \ K) 3) (hd : dM θ = x) (h : ∃ u : Mo Z2 K 1, dM u = rsM hKF θ) :
    ∃ y ∈ Wo Z2 F (O' \ K) 2, dM y = x := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, v1, v2, v3, -⟩ := exti0 (Ac_id M.S.Fk) (p := 1) (fun x _ => rfl) one_pos hKF (fun _ _ => rfl) M.i.o (Wo_all hK hKO u)
  exact relBM M.i.o hKF hK.isClosed (y := θ - dM v) hx (Submodule.sub_mem _ hθ (Wo_d v1)) (by rw [d_sub, d_d, hd, sub_zero])
    (by rw [rs_sub, rs_d, v3, hu, sub_self])

theorem Mc.nosp (M : Mc A F g O' a b O1 C1) (hK : IsCompact K) (hKF : K ⊆ F) (hKO : K ⊆ O') (h1 : IsOpen W) (h2 : IsOpen W')
    (hc : F ∩ (O' \ K) ⊆ W ∪ W') (hd : F ∩ (W ∩ W') = ∅) {ea eb : Mo Z2 F 3} (ha : ea ∈ Wo Z2 F (W ∩ (O' \ K)) 3) (hb : eb ∈ Wo Z2 F (W' ∩ (O' \ K)) 3)
    {θ : Mo Z2 F 2} (hθ : θ ∈ Wo Z2 F O' 2) (e : dM θ = ea - eb) (h : ∃ u : Mo Z2 K 1, dM u = rsM hKF θ) : ∃ q ∈ Wo Z2 F O' 2, dM q = ea := by
  have hO := M.i.o.sdiff hK.isClosed
  obtain ⟨y, y1, y2⟩ := M.relK hK hKF hKO hθ (Submodule.sub_mem _ (Wo_mono inter_subset_right ha) (Wo_mono inter_subset_right hb)) e h
  obtain ⟨z, z1, z', z1', rfl⟩ := supW M.S.Fk (h1.inter hO) (h2.inter hO) (Wo_on M.S.Fk (O' := (W ∩ (O' \ K)) ∪ (W' ∩ (O' \ K)))
    (fun x hx => (hc hx).imp (fun h => ⟨h, hx.2⟩) (fun h => ⟨h, hx.2⟩)) y1)
  have h3 : dM z - ea = 0 := by
    have e1 : dM z - ea = - (dM z' + eb) := by
      rw [d_add] at y2; rw [← sub_eq_zero] at y2 ⊢; rw [← y2]; abel
    have := infW (h2.inter hO) (Submodule.sub_mem _ (Wo_d z1) ha) (by rw [e1]; exact Submodule.neg_mem _ (Submodule.add_mem _ (Wo_d z1') hb))
    refine Wo_empty (Wo_on M.S.Fk (O' := ∅) (fun x hx => ?_) this) rfl
    have : x ∈ F ∩ (W ∩ W') := ⟨hx.1, hx.2.1.1, hx.2.2.1⟩
    rwa [hd] at this
  exact ⟨z, Wo_mono (inter_subset_right.trans diff_subset) z1, sub_eq_zero.1 h3⟩

theorem Mc.cmp (M : Mc A F g O' a b O1 C1) (hK : IsClosed K) (c : E3) : ∃ W W', IsOpen W ∧ IsOpen W' ∧ F ∩ (O' \ K) ⊆ W ∪ W' ∧ F ∩ (W ∩ W') = ∅ ∧
    connectedComponentIn (F ∩ (O' \ K)) c = F ∩ W ∧ ∀ z ∈ F ∩ (O' \ K), z ∉ connectedComponentIn (F ∩ (O' \ K)) c → z ∈ W' := by
  set T := connectedComponentIn (F ∩ (O' \ K)) c with hT
  have hTF : T ⊆ F ∩ (O' \ K) := connectedComponentIn_subset _ _
  have key : ∀ z ∈ F ∩ (O' \ K), ∃ V' C, IsOpen V' ∧ z ∈ V' ∧ IsPreconnected C ∧ F ∩ V' ⊆ C ∧ C ⊆ F ∩ (O' \ K) := fun z hz =>
    M.lc z ⟨hz.1, hz.2.1⟩ _ (M.i.o.sdiff hK) hz.2
  have h2 : ∀ z ∈ F ∩ (O' \ K), z ∉ T → z ∈ (closure T)ᶜ := by
    intro z hz hzT hcl
    obtain ⟨V', C, k1, k2, k3, k4, k5⟩ := key z hz
    obtain ⟨y, hy, hyT⟩ := mem_closure_iff.1 hcl V' k1 k2
    have hyC := k4 ⟨(hTF hyT).1, hy⟩
    apply hzT
    rw [hT, connectedComponentIn_eq hyT]
    exact k3.subset_connectedComponentIn hyC k5 (k4 ⟨hz.1, k2⟩)
  have h1 : T ⊆ ⋃₀ {V' | IsOpen V' ∧ F ∩ V' ⊆ T} := by
    intro z hz
    obtain ⟨V', C, k1, k2, k3, k4, k5⟩ := key z (hTF hz)
    refine ⟨V', ⟨k1, k4.trans ?_⟩, k2⟩
    rw [hT, connectedComponentIn_eq hz]
    exact k3.subset_connectedComponentIn (k4 ⟨(hTF hz).1, k2⟩) k5
  have h3 : F ∩ ⋃₀ {V' | IsOpen V' ∧ F ∩ V' ⊆ T} ⊆ T := by
    rintro x ⟨hx, V', hV', hxV⟩; exact hV'.2 ⟨hx, hxV⟩
  refine ⟨⋃₀ {V' | IsOpen V' ∧ F ∩ V' ⊆ T}, (closure T)ᶜ, isOpen_sUnion fun V' h => h.1, isClosed_closure.isOpen_compl, fun z hz => ?_, ?_, ?_, h2⟩
  · by_cases h : z ∈ T
    exacts [Or.inl (h1 h), Or.inr (h2 z hz h)]
  · rw [eq_empty_iff_forall_notMem]
    exact fun x hx => hx.2.2 (subset_closure (h3 ⟨hx.1, hx.2.1⟩))
  · exact Subset.antisymm (fun z hz => ⟨(hTF hz).1, h1 hz⟩) h3

variable {ew : Mo Z2 F 3}

theorem Mc.sep1 (M : Mc A F g O' a b O1 C1) (hK : IsCompact K) (hKF : K ⊆ F) (hKO : K ⊆ O')
    (hc : c ∈ F ∩ O1) (hcK : c ∉ K) (hc' : c' ∈ F ∩ O1) (hcK' : c' ∉ K) (ht : Tt M.S C1 O' ew c t) (ht' : Tt M.S C1 O' ew c' t') (h : Cob K (t + t')) :
    c' ∈ connectedComponentIn (F ∩ (O' \ K)) c := by
  by_contra hn
  obtain ⟨W, W', h1, h2, h3, h4, h5, h6⟩ := M.cmp hK.isClosed c
  have hO := M.D.iv.o.sdiff hK.isClosed
  have hcW : c ∈ W := by
    have := mem_connectedComponentIn (show c ∈ F ∩ (O' \ K) from ⟨hc.1, M.O1O hc.2, hcK⟩)
    rw [h5] at this; exact this.2
  obtain ⟨e, θ, a1, a2, a3, a4⟩ := ht _ (h1.inter hO) ⟨hcW, hc.2, hcK⟩
  obtain ⟨e', θ', b1, b2, b3, b4⟩ := ht' _ (h2.inter hO) ⟨h6 c' ⟨hc'.1, M.O1O hc'.2, hcK'⟩ hn, hc'.2, hcK'⟩
  have h7 : ∀ W : Set E3, W ∩ (O1 \ K) ⊆ W ∩ (O' \ K) := fun W x hx => ⟨hx.1, M.O1O hx.2.1, hx.2.2⟩
  refine M.nz (fun x hx => hx.2.1) a2 (M.nosp hK hKF hKO h1 h2 h3 h4 (Wo_mono (h7 _) a2.wo) (Wo_mono (h7 _) b2.wo) (Submodule.sub_mem _ a1 b1)
    (by rw [d_sub, a3, b3]; abel) ?_)
  rw [rs_sub, a4 K hKF (disjoint_left.2 fun x hx hx' => hx'.2.2 hx), b4 K hKF (disjoint_left.2 fun x hx hx' => hx'.2.2 hx)]
  exact cobD.2 h

theorem Mc.far1 (M : Mc A F g O' a b O1 C1) (Q : Kl F D0 V') (hw : ew ∈ Wo Z2 F D0ᶜ 3) (hKF : K ⊆ F) (hKV : K ⊆ V')
    (hcD : c ∉ D0) (ht : Tt M.S C1 O' ew c t) : Cob K t := by
  obtain ⟨e, θ, a1, a2, a3, a4⟩ := ht _ Q.c.isOpen_compl hcD
  have h1 := Q.kill θ (by
    rw [← rs_d, a3, rs_off _ (Submodule.sub_mem _ a2.wo hw) (disjoint_compl_left.mono_right inter_subset_right)]) K hKF hKV
  rw [a4 K hKF (disjoint_compl_right.mono_left (hKV.trans Q.sub))] at h1
  exact (cobF t).1 h1

theorem Mc.loc1 (M : Mc A F g O' a b O1 C1) (Q : Kl F D0 V') (hK : IsClosed K) (hKF : K ⊆ F) (hKV : K ⊆ V')
    (hc : c ∈ F ∩ O1) (hcK : c ∉ K) (ht : Tt M.S C1 O' ew c t) :
    ∃ N, IsOpen N ∧ c ∈ N ∧ ∀ c' ∈ F ∩ N, ∀ t', Tt M.S C1 O' ew c' t' → Cob K (t + t') := by
  obtain ⟨a', b', Oa, h1, h2, h3, Dc⟩ := M.loc c hc Kᶜ hK.isOpen_compl hcK
  refine ⟨Oa, Dc.iv.o, h3, fun c' hc' t' ht' => ?_⟩
  obtain ⟨e, θ, a1, a2, a3, a4⟩ := ht _ Dc.iv.o h3
  obtain ⟨e', θ', b1, b2, b3, b4⟩ := ht' _ Dc.iv.o hc'.2
  have hB : Bx a' b' ⊆ O' := fun x hx => M.O1O (h1 hx).2
  obtain ⟨θ2, d1, d2⟩ := M.two Dc h2 hB le_rfl le_rfl a2 b2
  have hd : dM (θ - θ' - θ2) = 0 := by rw [d_sub, d_sub, a3, b3, d2]; abel
  have hKB : Disjoint (Bx a' b') K := disjoint_left.2 fun x hx hx' => (h1 hx).1 hx'
  have hKO : Disjoint K Oa := (hKB.mono_left h2).symm
  have h4 := Q.kill _ (by rw [← rs_d, hd, rs_0]) K hKF hKV
  rw [rs_sub, rs_sub, a4 K hKF hKO, b4 K hKF hKO, rs_off _ d1 hKB, sub_zero] at h4
  exact cobD.1 h4

theorem Mc.jor1 (M : Mc A F g O' a b O1 C1) (Q : Kl F D0 V') (hO0 : IsOpen O0) (h01 : O0 ⊆ O1) (hV0 : V' ⊆ O0) (hw : Pt M.S C1 (O1 \ D0) ew)
    (hJ : IsCompact J) (hJF : J ⊆ F) (hJV : J ⊆ V') (hs : ∀ y ∈ F ∩ (O0 \ J), ∃ t, Tt M.S C1 O' ew y t ∧ Cob J t) (θ : Mo Z2 J 2) (hd : dM θ = 0) :
    ∃ u, dM u = θ := by
  have hJO : J ⊆ O' := (hJV.trans hV0).trans (h01.trans M.O1O)
  have hO := hO0.sdiff hJ.isClosed
  have h1' : O1 \ D0 ⊆ O' \ J := fun x hx => ⟨M.O1O hx.1, fun h => hx.2 (Q.sub (hJV h))⟩
  have h0' : O0 \ J ⊆ O' \ J := diff_subset_diff_left (h01.trans M.O1O)
  obtain ⟨f, f1, -, f3, f4⟩ := exti0 (Ac_id M.S.Fk) (p := 1) (fun x _ => rfl) one_pos hJF (fun _ _ => rfl) hO0 (Wo_all hJ (hJV.trans hV0) θ)
  have hv := van3 (R := Z2) M.S hO (diff_subset.trans (h01.trans M.D.iv.sub)) (fun y hy V hV hyV => M.nd y (M.D.iv.sub (h01 hy.1)) V hV hyV (M.O1O (h01 hy.1)))
  have key : dM f ∈ dWo Z2 F (O' \ J) 2 ⊔ Submodule.span Z2 {ew} := by
    refine DLd M.S.Fk _ hv (fun y hy => ?_) hO (f4 hd) (d_d f)
    obtain ⟨a', b', Oa, k1, k2, k3, Dc⟩ := M.loc y ⟨hy.1, h01 hy.2.1⟩ _ hO hy.2
    refine ⟨Oa, Dc.iv.o, k3, fun x hx hdx => ?_⟩
    obtain ⟨t, t1, t2⟩ := hs y hy
    obtain ⟨e, ϑ, a1, a2, a3, a4⟩ := t1 _ Dc.iv.o k3
    have hB : Bx a' b' ⊆ O' \ J := fun x hx => h0' (k1 hx).1
    obtain ⟨r, q, q1, q2⟩ := M.lr Dc k2 (hB.trans diff_subset) a2 (Wo_mono inter_subset_left hx) hdx
    obtain ⟨y', y1, y2⟩ := M.relK hJ hJF hJO a1 (Submodule.sub_mem _ (Wo_mono (k2.trans hB) a2.wo) (Wo_mono h1' hw.wo)) a3
      (by rw [a4 J hJF (disjoint_left.2 fun x hx hx' => (hB (k2 hx')).2 hx)]; exact (cobF t).2 t2)
    refine Submodule.mem_sup.2 ⟨dM (q + r • y'), mem_dWo.2 ⟨_, Submodule.add_mem _ (Wo_mono hB q1) (Submodule.smul_mem _ _ y1), rfl⟩, r • ew,
      Submodule.mem_span_singleton.2 ⟨r, rfl⟩, ?_⟩
    rw [d_add, d_smul, q2, y2, smul_sub]; abel
  obtain ⟨z, hz, z', hz', e⟩ := Submodule.mem_sup.1 key
  obtain ⟨v, v1, rfl⟩ := mem_dWo.1 hz
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz'
  rcases z2c r with rfl | rfl
  · rw [zero_smul, add_zero] at e
    have h5 := Q.kill (f - v) (by rw [← rs_d, d_sub, e, sub_self, rs_0]) J hJF hJV
    rwa [rs_sub, f3, rs_off _ v1 disjoint_sdiff_left, sub_zero] at h5
  · exact absurd ⟨f - v, Submodule.sub_mem _ (Wo_mono (h01.trans M.O1O) f1) (Wo_mono diff_subset v1), by rw [d_sub, ← e, one_smul]; abel⟩
      (M.nz diff_subset hw)

/-- the mirror leaves small balls -/
theorem sph (S : St 2 A F g) (D : Sd A F g O1 C1) (hn : ∀ y ∈ O1, ∀ V, IsOpen V → y ∈ V → ∃ z ∈ V, z ∉ F) (hx : x0 ∈ F) {r : ℝ} (hr : 0 < r)
    (hB : closedBall x0 r ⊆ O1) : (F ∩ sphere x0 r).Nonempty := by
  by_contra hc
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hc
  have hgg : ∀ x ∈ A, g (g x) = x := fun x hx => S.op x hx
  have hgC : IsOpen {x | x ∈ O1 ∧ g x ∈ C1} := (S.ac.cont.mono D.iv.sub).isOpen_inter_preimage D.iv.o D.op
  have hgc : IsPreconnected {x | x ∈ O1 ∧ g x ∈ C1} := by
    have : {x | x ∈ O1 ∧ g x ∈ C1} = g '' C1 := by
      ext x; constructor
      · rintro ⟨h1, h2⟩; exact ⟨g x, h2, hgg x (D.iv.sub h1)⟩
      · rintro ⟨y, hy, rfl⟩
        have hy1 := (D.sub hy).1
        exact ⟨(D.iv.inv y (D.iv.sub hy1)).2 hy1, by rwa [hgg y (D.iv.sub hy1)]⟩
    rw [this]; exact D.con.image _ (S.ac.cont.mono (D.sub.trans (diff_subset.trans D.iv.sub)))
  have hx1 : x0 ∈ O1 := hB (mem_closedBall_self hr.le)
  have main : ∀ P : Set E3, IsPreconnected P → P ⊆ O1 → Disjoint P (sphere x0 r) → (∀ x ∈ O1, x ∉ F → x ∈ P ∨ g x ∈ P) → False := by
    intro P hP hPO hPs hPa
    have h1 : (P ∩ ball x0 r).Nonempty := by
      have hB' : IsOpen {x | x ∈ O1 ∩ ball x0 r ∧ g x ∈ ball x0 r} :=
        (S.ac.cont.mono (inter_subset_left.trans D.iv.sub)).isOpen_inter_preimage (D.iv.o.inter isOpen_ball) isOpen_ball
      obtain ⟨z, hz, hzF⟩ := hn x0 hx1 _ hB' ⟨⟨hx1, mem_ball_self hr⟩, by rw [S.gF x0 hx]; exact mem_ball_self hr⟩
      rcases hPa z hz.1.1 hzF with h | h
      exacts [⟨z, h, hz.1.2⟩, ⟨g z, h, hz.2⟩]
    have h2 : P ⊆ ball x0 r := by
      refine hP.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl (u := ball x0 r) (v := (closedBall x0 r)ᶜ)
        (disjoint_compl_right.mono_left ball_subset_closedBall) (fun x hx => ?_) h1
      by_contra hc'
      rw [mem_union, not_or, mem_ball, not_lt, mem_compl_iff, not_not, mem_closedBall] at hc'
      exact disjoint_left.1 hPs hx (mem_sphere.2 (le_antisymm hc'.2 hc'.1))
    have hT : IsCompact (closedBall x0 r ∪ g '' closedBall x0 r) :=
      (isCompact_closedBall _ _).union ((isCompact_closedBall _ _).image_of_continuousOn (S.ac.cont.mono (hB.trans D.iv.sub)))
    have h3 : O1 = closedBall x0 r ∪ g '' closedBall x0 r := by
      apply Subset.antisymm
      · intro y hy
        by_contra hy'
        obtain ⟨z, hz, hzF⟩ := hn y hy _ (D.iv.o.inter hT.isClosed.isOpen_compl) ⟨hy, hy'⟩
        rcases hPa z hz.1 hzF with h | h
        · exact hz.2 (Or.inl (ball_subset_closedBall (h2 h)))
        · exact hz.2 (Or.inr ⟨g z, ball_subset_closedBall (h2 h), hgg z (D.iv.sub hz.1)⟩)
      · refine union_subset hB ?_
        rintro _ ⟨y, hy, rfl⟩
        exact (D.iv.inv y (D.iv.sub (hB hy))).2 (hB hy)
    have h4 : IsClopen O1 := ⟨by rw [h3]; exact hT.isClosed, D.iv.o⟩
    have h5 := h4.eq_univ ⟨x0, hx1⟩
    rw [h5] at h3
    exact noncompact_univ E3 (by rw [h3]; exact hT)
  have hs : IsPreconnected (sphere x0 r) := isPreconnected_sphere (by simp [rank_fun']) x0 r
  have hsub : sphere x0 r ⊆ C1 ∪ {x | x ∈ O1 ∧ g x ∈ C1} := fun x hx =>
    (D.all x).1 ⟨hB (sphere_subset_closedBall hx), fun h => hc x ⟨h, hx⟩⟩
  have hdis : Disjoint C1 {x | x ∈ O1 ∧ g x ∈ C1} := disjoint_left.2 fun x h h' => D.dis x h h'.2
  have hall : ∀ x ∈ O1, x ∉ F → x ∈ C1 ∨ x ∈ O1 ∧ g x ∈ C1 := fun x h h' => (D.all x).1 ⟨h, h'⟩
  rcases hs.subset_or_subset D.op hgC hdis hsub with h | h
  · refine main _ hgc (fun x hx => hx.1) (hdis.symm.mono_right h) fun x h h' => ?_
    rcases hall x h h' with h1 | h1
    · exact Or.inr ⟨(D.iv.inv x (D.iv.sub h)).2 h, by rwa [hgg x (D.iv.sub h)]⟩
    · exact Or.inl h1
  · exact main _ D.con (D.sub.trans diff_subset) (hdis.mono_right h) fun x h h' => (hall x h h').imp id And.right
end D2
end SL

open Set Metric Topology Filter

namespace SL
section D3
variable {p n k : ℕ} {Ω A F O O' O1 Oa C1 C' V V' W K : Set E3} {g : E3 → E3} {a b c w x0 : E3}

theorem Sd.cut (S : St 2 A F g) (D : Sd A F g O1 C1) (D' : Sd A F g Oa C') (h : Oa ⊆ O1) : Sd A F g Oa (C1 ∩ Oa) := by
  have hgg : ∀ x ∈ A, g (g x) = x := fun x hx => S.op x hx
  have hgC : IsOpen {x | x ∈ O1 ∧ g x ∈ C1} := (S.ac.cont.mono D.iv.sub).isOpen_inter_preimage D.iv.o D.op
  have hsub : C' ⊆ C1 ∪ {x | x ∈ O1 ∧ g x ∈ C1} := fun x hx => (D.all x).1 ⟨h (D'.sub hx).1, (D'.sub hx).2⟩
  have hdis : Disjoint C1 {x | x ∈ O1 ∧ g x ∈ C1} := disjoint_left.2 fun x h h' => D.dis x h h'.2
  rcases D'.con.subset_or_subset D.op hgC hdis hsub with h1 | h1
  · have e : C1 ∩ Oa = C' := by
      apply Subset.antisymm
      · rintro x ⟨hx, hx'⟩
        rcases (D'.all x).1 ⟨hx', (D.sub hx).2⟩ with h2 | h2
        exacts [h2, absurd (h1 h2.2) (D.dis x hx)]
      · exact fun x hx => ⟨h1 hx, (D'.sub hx).1⟩
    rw [e]; exact D'
  · have e : C1 ∩ Oa = {x | x ∈ Oa ∧ g x ∈ C'} := by
      ext x; constructor
      · rintro ⟨hx, hx'⟩
        rcases (D'.all x).1 ⟨hx', (D.sub hx).2⟩ with h2 | h2
        exacts [absurd (h1 h2).2 (D.dis x hx), h2]
      · rintro ⟨hx, hx'⟩
        have := (h1 hx').2
        rw [hgg x (D'.iv.sub hx)] at this
        exact ⟨this, hx⟩
    have e2 : {x | x ∈ Oa ∧ g x ∈ C'} = g '' C' := by
      ext x; constructor
      · rintro ⟨h1, h2⟩; exact ⟨g x, h2, hgg x (D'.iv.sub h1)⟩
      · rintro ⟨y, hy, rfl⟩
        have hy1 := (D'.sub hy).1
        exact ⟨(D'.iv.inv y (D'.iv.sub hy1)).2 hy1, by rwa [hgg y (D'.iv.sub hy1)]⟩
    refine ⟨D'.iv, D.op.inter D'.iv.o, ?_, ?_, fun x hx hx' => D.dis x hx.1 hx'.1, fun x => ?_⟩
    · rw [e, e2]; exact D'.ne.image _
    · rw [e, e2]; exact D'.con.image _ (S.ac.cont.mono (D'.sub.trans (diff_subset.trans D'.iv.sub)))
    · rw [e]; constructor
      · intro hx
        rcases (D'.all x).1 hx with h2 | h2
        · exact Or.inr ⟨hx.1, (D'.iv.inv x (D'.iv.sub hx.1)).2 hx.1, by rwa [hgg x (D'.iv.sub hx.1)]⟩
        · exact Or.inl h2
      · rintro (h2 | h2)
        · exact (D'.all x).2 (Or.inr h2)
        · have := h2.2.2; rw [hgg x (D'.iv.sub h2.1)] at this; exact (D'.all x).2 (Or.inl this)

theorem mcfg (h : Oq 2 Ω g) (hx : x0 ∈ Fx Ω g) (hm : ¬ NMr Ω g x0) (hV : IsOpen V) (hxV : x0 ∈ V) :
    ∃ O' a b O1 C1 O V' w, ∃ r : ℝ, Nb Ω g x0 O' ∧ O' ⊆ V ∧ Mc (closure O') (Fx Ω g ∩ closure O') g O' a b O1 C1 ∧ 0 < r ∧
      closedBall x0 r ⊆ O1 ∧ closure O ⊆ ball x0 r ∧ IsOpen O ∧ IsOpen V' ∧ x0 ∈ V' ∧ V' ⊆ O ∧
      Kl (Fx Ω g ∩ closure O') (closure O) V' ∧ w ∈ Fx Ω g ∩ closure O' ∧ w ∈ sphere x0 r := by
  obtain ⟨-, Om, Nm, hmm⟩ := mir h hx hm
  obtain ⟨O', N, hN⟩ := Nb.ex h.oc two_pos hx (hV.inter Nm.o) ⟨hxV, Nm.mem⟩
  have hO'm : O' ⊆ Om := subset_closure.trans (hN.trans inter_subset_right)
  obtain ⟨a, b, hab, hxb, hb⟩ := box_at N.o N.mem
  obtain ⟨O1, N1, hN1⟩ := Nb.ex h.oc two_pos hx (Bx_open a b) hxb
  have h1 : O1 ⊆ Bx a b := subset_closure.trans hN1
  have h2 : Bx a b ⊆ O' := (Bx_sub a b).trans hb
  have h12 := h1.trans h2
  obtain ⟨-, C1, D⟩ := N.sd h.oc N1 (h12.trans subset_closure) (hmm x0 ⟨hx, Nm.mem⟩ O1 N1 (h12.trans hO'm))
  obtain ⟨r, hr, hrB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (N1.o.mem_nhds N1.mem)
  obtain ⟨O, V', NO, hO, hV', hxV', hV'O, hkill⟩ := cofix h.oc hx isOpen_ball (mem_ball_self hr)
  have S := N.st h.oc
  have hnd : ∀ y ∈ closure O', ∀ V, IsOpen V → y ∈ V → ∃ z ∈ V, z ∉ Fx Ω g ∩ closure O' := by
    intro y hy V hV hyV
    obtain ⟨z, h3, h4⟩ := h.nd (N.sub hy) hV hyV
    exact ⟨z, h3, fun h' => h4 h'.1⟩
  have M : Mc (closure O') (Fx Ω g ∩ closure O') g O' a b O1 C1 := by
    refine ⟨S, N.iv N subset_closure, D, h1, h2, ?_, fun y hy V hV hyV _ => hnd y hy V hV hyV, ?_⟩
    · intro c hc V hV hcV
      obtain ⟨a', b', -, hcb, hbV⟩ := box_at (hV.inter N1.o) ⟨hcV, hc.2⟩
      obtain ⟨Oa, Na, hNa⟩ := Nb.ex h.oc two_pos hc.1.1 (Bx_open a' b') hcb
      have h3 : Oa ⊆ Bx a' b' := subset_closure.trans hNa
      have h4 : Bx a' b' ⊆ V ∩ O1 := (Bx_sub _ _).trans hbV
      have h5 : Oa ⊆ O1 := h3.trans (h4.trans inter_subset_right)
      obtain ⟨-, C', D'⟩ := N.sd h.oc Na ((h5.trans h12).trans subset_closure) (hmm c ⟨hc.1.1, hO'm (h12 hc.2)⟩ Oa Na ((h5.trans h12).trans hO'm))
      exact ⟨a', b', Oa, h4, h3, Na.mem, D.cut S D' h5⟩
    · intro z hz V hV hzV
      obtain ⟨V2, C, h3, h4, h5, h6, h7⟩ := lcF h.oc hz.1.1 (hV.inter N.o) ⟨hzV, hz.2⟩
      exact ⟨V2, C, h3, h4, h5, fun y hy => h6 ⟨hy.1.1, hy.2⟩, fun y hy => ⟨⟨(h7 hy).1, subset_closure (h7 hy).2.2⟩, (h7 hy).2.1⟩⟩
  have hxA : x0 ∈ Fx Ω g ∩ closure O' := ⟨hx, subset_closure N.mem⟩
  obtain ⟨w, hw1, hw2⟩ := sph S D (fun y hy => hnd y (D.iv.sub hy)) hxA hr hrB
  have hOO : closure O ⊆ closure O' := (hO.trans (ball_subset_closedBall.trans hrB)).trans D.iv.sub
  refine ⟨O', a, b, O1, C1, O, V', w, r, N, (subset_closure.trans hN).trans inter_subset_left, M, hr, hrB, hO, NO.o, hV', hxV', hV'O,
    ⟨isClosed_closure, hV'O.trans subset_closure, fun θ hθ J hJ hJV => ?_⟩, hw1, hw2⟩
  have i1 : Fx Ω g ∩ closure O ⊆ Fx Ω g ∩ closure O' := inter_subset_inter_right _ hOO
  have i2 : Fx Ω g ∩ closure O ⊆ (Fx Ω g ∩ closure O') ∩ closure O := fun x hx => ⟨i1 hx, hx.2⟩
  obtain ⟨u, hu⟩ := hkill (rsM i1 θ) (by
    have := congrArg (rsM i2) hθ
    rwa [rs_d, rs_rs, rs_0] at this) J (fun x hx => ⟨(hJ hx).1, subset_closure (hV'O (hJV hx))⟩) hJV
  exact ⟨u, hu.trans (rs_rs _ _ _)⟩

theorem instF [hpp : Fact p.Prime] (h : Oc p Ω g) (hW : IsOpen W) (hWO : W ⊆ Ω) :
    LocallyConnectedSpace ↥(Fx Ω g ∩ W) ∧ LocallyCompactSpace ↥(Fx Ω g ∩ W) ∧ PolishSpace ↥(Fx Ω g ∩ W) := by
  have hF : IsOpen (Ω \ Fx Ω g) := fixcO h fun x hx => ⟨fun h' => h'.2, fun h' => ⟨hx, h'⟩⟩
  have e : Fx Ω g ∩ W = W ∩ (Ω \ Fx Ω g)ᶜ := by
    ext x; constructor
    · exact fun hx => ⟨hx.2, fun h' => h'.2 hx.1⟩
    · exact fun hx => ⟨by by_contra hc; exact hx.2 ⟨hWO hx.1, hc⟩, hx.1⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [locallyConnectedSpace_iff_connected_subsets]
    intro x U hU
    obtain ⟨V, hV, hVU⟩ := mem_nhds_subtype _ _ _ |>.1 hU
    obtain ⟨V0, h1, h2, h3⟩ := _root_.mem_nhds_iff.1 hV
    obtain ⟨V', C, h4, h5, h6, h7, h8⟩ := lcF h x.2.1 (h2.inter hW) ⟨h3, x.2.2⟩
    refine ⟨Subtype.val ⁻¹' C, ?_, ?_, fun y hy => hVU (h1 (h8 hy).2.1)⟩
    · refine mem_of_superset ((h4.preimage continuous_subtype_val).mem_nhds h5) fun y hy => h7 ⟨y.2.1, hy⟩
    · rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_eq_self_of_subset_right (show C ⊆ Fx Ω g ∩ W from fun y hy => ⟨(h8 hy).1, (h8 hy).2.2⟩)]
      exact h6
  · rw [e]; exact (hW.isLocallyClosed.inter hF.isClosed_compl.isLocallyClosed).locallyCompactSpace
  · haveI := hW.polishSpace
    have hi : IsClosedEmbedding (inclusion (inter_subset_right : Fx Ω g ∩ W ⊆ W)) := by
      refine ⟨IsEmbedding.inclusion _, ?_⟩
      rw [range_inclusion]
      have : {x : W | (x : E3) ∈ Fx Ω g ∩ W} = Subtype.val ⁻¹' (Ω \ Fx Ω g)ᶜ := by
        ext x; rw [mem_ofPred_eq, e]; exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
      rw [this]; exact hF.isClosed_compl.preimage continuous_subtype_val
    exact hi.polishSpace

/-- a circle carries a nontrivial class -/
theorem jnt {X : Type*} [MetricSpace X] {J : Set X} (h : JC J) : ∃ t, Coc J t ∧ ¬ Cob J t := by
  classical
  obtain ⟨p, q, A, B, hA, hB, hAB, rfl⟩ := h
  have hpq : 0 < dist p q := dist_pos.2 hA.ne
  set r := dist p q / 2 with hr
  have hr0 : 0 < r := by positivity
  let f : X → Z2 := fun x => if x ∈ A then 1 else 0
  let t : X → X → Z2 := fun x y => if dist x p < r ∧ dist y p < r then f x + f y else 0
  obtain ⟨δ, hd, hn⟩ := near2 hA.cpt hB.cpt (ε := r / 2) (by positivity)
  have key : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, dist x y < δ → r / 2 ≤ dist x p → r / 2 ≤ dist x q → r / 2 ≤ dist y p → r / 2 ≤ dist y q → f x = f y := by
    intro x hx y hy hxy h1 h2 h3 h4
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · simp [f, hxA, hyA]
    · obtain ⟨z, hz, h5, h6⟩ := hn x hxA y (hy.resolve_left hyA) hxy
      rw [hAB] at hz; rcases hz with rfl | rfl <;> linarith
    · obtain ⟨z, hz, h5, h6⟩ := hn y hyA x (hx.resolve_left hxA) (by rwa [dist_comm])
      rw [hAB] at hz; rcases hz with rfl | rfl <;> linarith
    · simp [f, hxA, hyA]
  have two : ∀ x y, dist x y < min δ (r / 2) → r ≤ dist y p → dist x p < r → r / 2 ≤ dist x p ∧ r / 2 ≤ dist x q := by
    intro x y h1 h2 h3
    have h4 := lt_min_iff.1 h1
    have h5 := dist_triangle y x p
    have h6 := dist_triangle p x q
    rw [dist_comm y x] at h5; rw [dist_comm p x] at h6
    constructor <;> linarith [h4.2]
  have ht : Coc (A ∪ B) t := by
    refine ⟨min δ (r / 2), lt_min hd (by positivity), fun x hx y hy z hz h1 h2 h3 => ?_⟩
    have e1 := two x y h1; have e2 := two y x (by rwa [dist_comm]); have e3 := two y z h2; have e4 := two z y (by rwa [dist_comm])
    have e5 := two x z h3; have e6 := two z x (by rwa [dist_comm])
    have k1 := key x hx y hy (lt_min_iff.1 h1).1; have k2 := key y hy z hz (lt_min_iff.1 h2).1; have k3 := key x hx z hz (lt_min_iff.1 h3).1
    simp only [t]
    by_cases a1 : dist x p < r <;> by_cases a2 : dist y p < r <;> by_cases a3 : dist z p < r <;>
      simp only [a1, a2, a3, true_and, and_true, and_false, false_and, if_true, if_false, zero_add, add_zero]
    · grind
    · rw [k1 (e5 (not_lt.1 a3) a1).1 (e5 (not_lt.1 a3) a1).2 (e3 (not_lt.1 a3) a2).1 (e3 (not_lt.1 a3) a2).2]; grind
    · rw [k3 (e1 (not_lt.1 a2) a1).1 (e1 (not_lt.1 a2) a1).2 (e4 (not_lt.1 a2) a3).1 (e4 (not_lt.1 a2) a3).2]; grind
    · rw [k2 (e2 (not_lt.1 a1) a2).1 (e2 (not_lt.1 a1) a2).2 (e6 (not_lt.1 a1) a3).1 (e6 (not_lt.1 a1) a3).2]; grind
  refine ⟨t, ht, ?_⟩
  have h1 : Wit A t 0 := ⟨1, one_pos, fun x hx y hy _ => by show t x y = 0 + 0; simp only [t, f, hx, hy, if_true]; split_ifs <;> decide⟩
  have hBA : ∀ x ∈ B, x ∈ A ↔ x = p ∨ x = q := fun x hx => ⟨fun h' => by have : x ∈ A ∩ B := ⟨h', hx⟩; rwa [hAB] at this, by rintro (rfl | rfl); exacts [hA.l, hA.r]⟩
  have h2 : Wit B t fun x => if x = p then 1 else 0 := by
    refine ⟨r, hr0, fun x hx y hy hxy => ?_⟩
    have hq : ∀ z, dist z p < r → z ≠ q := by
      rintro z hz rfl; rw [dist_comm] at hz; linarith
    have hf : ∀ z ∈ B, dist z p < r → f z = if z = p then 1 else 0 := fun z hz h' => by
      simp only [f, hBA z hz, hq z h', or_false]
    simp only [t]
    split_ifs with h3 h4 h5 h5 h4 h5 h5
    all_goals first
      | (rw [hf x hx h3.1, hf y hy h3.2]; simp [*])
      | (exfalso; subst_vars; simp_all [dist_comm]; done)
      | rfl
      | decide
  rw [jcob hA hB hAB ht h1 h2]
  simp [hA.ne.symm]

theorem cobCoe {s : Set E3} {K : Set s} {t : E3 → E3 → Z2} : Cob K (fun x y => t x y) ↔ Cob (Subtype.val '' K) t := by
  classical
  constructor
  · rintro ⟨u, ε, he, h⟩
    refine ⟨fun x => if h : x ∈ s then u ⟨x, h⟩ else 0, ε, he, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hd
    simpa using h x hx y hy hd
  · rintro ⟨u, ε, he, h⟩
    exact ⟨fun x => u x, ε, he, fun x hx y hy hd => h x ⟨x, hx, rfl⟩ y ⟨y, hy, rfl⟩ hd⟩

theorem dfl {K : Set E3} {t : E3 → E3 → Z2} (h : Coc K t) : dM (cl K 2 (fl t)) = 0 := by
  obtain ⟨ε, he, h⟩ := h
  rw [dM_cl, cl_zero]
  refine ⟨ε, he, fun l hl hs => ?_⟩
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 hl
  have h1 := hs.1; have h2 := hs.2
  have := h x (h1 x (by simp)) y (h1 y (by simp)) z (h1 z (by simp)) (h2 x (by simp) y (by simp)) (h2 y (by simp) z (by simp)) (h2 x (by simp) z (by simp))
  simp only [dd_cons, dd_nil, fl, Pi.zero_apply, sub_zero]
  rw [← this]; grind
end D3
end SL

open Set Metric Topology Filter

namespace SL
section D4
variable {Ω V K : Set E3} {g : E3 → E3} {x0 : E3}

/-- the fixed set of a reflection has planar separation properties near a mirror point -/
theorem mirPl (h : Oq 2 Ω g) (hx : x0 ∈ Fx Ω g) (hm : ¬ NMr Ω g x0) (hV : IsOpen V) (hxV : x0 ∈ V) :
    ∃ W, IsOpen W ∧ W ⊆ V ∧ W ⊆ Ω ∧ ∃ hx0 : x0 ∈ Fx Ω g ∩ W, ∃ (θ : ↥(Fx Ω g ∩ W) → ↥(Fx Ω g ∩ W) → ↥(Fx Ω g ∩ W) → Z2)
      (U U1 : Set ↥(Fx Ω g ∩ W)) (w : ↥(Fx Ω g ∩ W)), Pl θ U U1 w ∧ ⟨x0, hx0⟩ ∈ U := by
  classical
  obtain ⟨O', a, b, O1, C1, O, V', w, r, N, hOV, M, hr, hrB, hOr, hO, hV', hxV', hV'O, Q, hwF, hwS⟩ := mcfg h hx hm hV hxV
  have e0 : (Fx Ω g ∩ closure O') ∩ O' = Fx Ω g ∩ O' := by
    ext x; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, subset_closure h.2⟩, h.2⟩⟩
  have hbO : ball x0 r ⊆ O1 := ball_subset_closedBall.trans hrB
  have hwO1 : w ∈ O1 := hrB (sphere_subset_closedBall hwS)
  have hwb : w ∉ ball x0 r := fun h => (mem_ball.1 h).ne hwS
  have hwD : w ∉ closure O := fun h => hwb (hOr h)
  obtain ⟨ew, hew⟩ := M.ex ⟨hwF, hwO1⟩ (M.D.iv.o.sdiff isClosed_closure) ⟨hwO1, hwD⟩
  have hew1 := hew.mono (diff_subset : O1 \ closure O ⊆ O1)
  have hewD : ew ∈ Wo Z2 (Fx Ω g ∩ closure O') (closure O)ᶜ 3 := Wo_mono (fun x hx => hx.2) hew.wo
  choose! T hT using fun c (hc : c ∈ (Fx Ω g ∩ closure O') ∩ O1) => M.tt hc hew1
  have hxO1 : x0 ∈ O1 := hrB (mem_closedBall_self hr.le)
  have hxF : x0 ∈ (Fx Ω g ∩ closure O') ∩ O1 := ⟨⟨hx, subset_closure N.mem⟩, hxO1⟩
  have hY0 : ∀ c ∈ (Fx Ω g ∩ closure O') ∩ O1, c ∈ connectedComponentIn (Fx Ω g ∩ O') x0 := by
    intro c hc
    have := M.sep1 isCompact_empty (empty_subset _) (empty_subset _) hxF (notMem_empty _) hc (notMem_empty _) (hT _ hxF) (hT _ hc)
      ⟨0, 1, one_pos, fun x hx => hx.elim⟩
    rwa [diff_empty, e0] at this
  obtain ⟨W, hW, hWO, hWY⟩ : ∃ W, IsOpen W ∧ W ⊆ O' ∧ Fx Ω g ∩ W = connectedComponentIn (Fx Ω g ∩ O') x0 := by
    haveI := (instF h.oc N.o N.subO).1
    have h1 := isOpen_connectedComponent (x := (⟨x0, hx, N.mem⟩ : ↥(Fx Ω g ∩ O')))
    obtain ⟨W0, h2, h3⟩ := isOpen_induced_iff.1 h1
    refine ⟨O' ∩ W0, N.o.inter h2, inter_subset_left, ?_⟩
    rw [connectedComponentIn_eq_image (F := Fx Ω g ∩ O') ⟨hx, N.mem⟩, ← h3, Subtype.image_preimage_coe, inter_assoc]
  have hWΩ : W ⊆ Ω := hWO.trans N.subO
  obtain ⟨i1, i2, i3⟩ := instF h.oc hW hWΩ
  have hY : ∀ c ∈ (Fx Ω g ∩ closure O') ∩ O1, c ∈ Fx Ω g ∩ W := fun c hc => by rw [hWY]; exact hY0 c hc
  haveI : PreconnectedSpace ↥(Fx Ω g ∩ W) := by
    rw [← isPreconnected_iff_preconnectedSpace, hWY]; exact isPreconnected_connectedComponentIn
  have hXF : ∀ z : ↥(Fx Ω g ∩ W), (z : E3) ∈ Fx Ω g ∩ closure O' := fun z => ⟨z.2.1, subset_closure (hWO z.2.2)⟩
  let w' : ↥(Fx Ω g ∩ W) := ⟨w, hY w ⟨hwF, hwO1⟩⟩
  let θ : ↥(Fx Ω g ∩ W) → ↥(Fx Ω g ∩ W) → ↥(Fx Ω g ∩ W) → Z2 := fun a => if (a : E3) ∈ ball x0 r then fun x y => T a x y else 0
  have hU : ∀ K : Set ↥(Fx Ω g ∩ W), K ⊆ Subtype.val ⁻¹' V' → Subtype.val '' K ⊆ Fx Ω g ∩ closure O' ∧ Subtype.val '' K ⊆ V' ∧ Subtype.val '' K ⊆ O' := by
    intro K hK
    refine ⟨?_, image_subset_iff.2 hK, ?_⟩
    · rintro _ ⟨z, -, rfl⟩; exact hXF z
    · rintro _ ⟨z, -, rfl⟩; exact hWO z.2.2
  have hKb : ∀ K : Set ↥(Fx Ω g ∩ W), K ⊆ Subtype.val ⁻¹' V' → ∀ z ∈ K, (z : E3) ∈ ball x0 r := fun K hK z hz => hOr (subset_closure (hV'O (hK hz)))
  have him : ∀ (K : Set ↥(Fx Ω g ∩ W)) (z : ↥(Fx Ω g ∩ W)), z ∉ K → (z : E3) ∉ Subtype.val '' K := fun K z hz h' => by
    obtain ⟨y, hy, h2⟩ := h'; exact hz (Subtype.ext h2 ▸ hy)
  have far0 : ∀ K : Set ↥(Fx Ω g ∩ W), K ⊆ Subtype.val ⁻¹' V' → ∀ c ∈ (Fx Ω g ∩ closure O') ∩ O1, c ∉ closure O → Cob (Subtype.val '' K) (T c) :=
    fun K hK c hc hcD => M.far1 Q hewD (hU K hK).1 (hU K hK).2.1 hcD (hT c hc)
  have hcomp : ∀ (K : Set ↥(Fx Ω g ∩ W)) (z z' : ↥(Fx Ω g ∩ W)), (z' : E3) ∈ connectedComponentIn ((Fx Ω g ∩ closure O') ∩ (O' \ Subtype.val '' K)) z → Con K z z' := by
    intro K z z' hz
    have h1 := connectedComponentIn_nonempty_iff.1 ⟨_, hz⟩
    have h2 : connectedComponentIn ((Fx Ω g ∩ closure O') ∩ (O' \ Subtype.val '' K)) z ⊆ Fx Ω g ∩ W := by
      have h3 : (z : E3) ∈ connectedComponentIn (Fx Ω g ∩ O') x0 := by rw [← hWY]; exact z.2
      refine Subset.trans ?_ hWY.ge
      rw [connectedComponentIn_eq h3]
      exact connectedComponentIn_mono _ fun y hy => ⟨hy.1.1, hy.2.1⟩
    refine ⟨Subtype.val ⁻¹' connectedComponentIn ((Fx Ω g ∩ closure O') ∩ (O' \ Subtype.val '' K)) z, ?_, ?_, mem_connectedComponentIn h1, hz⟩
    · rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_eq_self_of_subset_right h2]
      exact isPreconnected_connectedComponentIn
    · exact disjoint_left.2 fun y hy hyK => (connectedComponentIn_subset _ _ hy).2.2 ⟨y, hyK, rfl⟩
  have sep0 : ∀ K, IsCompact K → K ⊆ Subtype.val ⁻¹' V' → ∀ z z' : ↥(Fx Ω g ∩ W), (z : E3) ∈ O1 → (z' : E3) ∈ O1 → z ∉ K → z' ∉ K →
      Cob (Subtype.val '' K) (T z + T z') → Con K z z' := fun K hK hKU z z' hz hz' hzK hzK' hc =>
    hcomp K z z' (M.sep1 (hK.image continuous_subtype_val) (hU K hKU).1 (hU K hKU).2.2 ⟨hXF z, hz⟩ (him K z hzK) ⟨hXF z', hz'⟩ (him K z' hzK')
      (hT _ ⟨hXF z, hz⟩) (hT _ ⟨hXF z', hz'⟩) hc)
  have far : ∀ K, IsCompact K → K ⊆ Subtype.val ⁻¹' V' → ∀ z : ↥(Fx Ω g ∩ W), (z : E3) ∉ ball x0 r → Con K z w' := by
    intro K hK hKU z hz
    have hw'K : w' ∉ K := fun h => hwb (hKb K hKU _ h)
    have f1 : ∀ z : ↥(Fx Ω g ∩ W), (z : E3) ∈ O1 → (z : E3) ∉ ball x0 r → Con K z w' := fun z hz1 hz =>
      sep0 K hK hKU z w' hz1 hwO1 (fun h => hz (hKb K hKU _ h)) hw'K
        ((far0 K hKU z ⟨hXF z, hz1⟩ fun h => hz (hOr h)).add (far0 K hKU w ⟨hwF, hwO1⟩ hwD))
    by_cases hz1 : (z : E3) ∈ O1
    · exact f1 z hz1 hz
    by_contra hc
    have hzK : z ∉ K := fun h => hz (hKb K hKU _ h)
    set Z := connectedComponentIn Kᶜ z
    have hzZ : z ∈ Z := mem_connectedComponentIn hzK
    have g1 : ∀ y ∈ Z, (y : E3) ∈ O1 → (y : E3) ∈ ball x0 r := fun y hy hy1 => by
      by_contra hy2; exact hc ((con_iff.2 hy).trans (f1 y hy1 hy2))
    have g2 : Z ⊆ (Subtype.val ⁻¹' (closedBall x0 r))ᶜ := by
      refine isPreconnected_connectedComponentIn.subset_right_of_subset_union (isOpen_ball.preimage continuous_subtype_val)
        (isClosed_closedBall.preimage continuous_subtype_val).isOpen_compl
        (disjoint_left.2 fun y hy hy' => hy' (ball_subset_closedBall hy)) (fun y hy => ?_) ⟨z, hzZ, fun h => hz1 (hrB h)⟩
      by_cases hy1 : (y : E3) ∈ O1
      · exact Or.inl (g1 y hy hy1)
      · exact Or.inr fun h => hy1 (hrB h)
    have g3 : closure Z ⊆ Kᶜ := fun y hy hyK => by
      have : closure Z ⊆ (Subtype.val ⁻¹' (ball x0 r))ᶜ := closure_minimal (g2.trans (compl_subset_compl.2 (preimage_mono ball_subset_closedBall)))
        (isOpen_ball.preimage continuous_subtype_val).isClosed_compl
      exact this hy (hKb K hKU _ hyK)
    have g4 : IsClopen Z := ⟨closure_subset_iff_isClosed.1 (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure hzZ) g3),
      hK.isClosed.isOpen_compl.connectedComponentIn⟩
    have g5 := g4.eq_univ ⟨z, hzZ⟩
    exact g2 (show w' ∈ Z by rw [g5]; trivial) (sphere_subset_closedBall hwS)
  have hθ0 : ∀ z : ↥(Fx Ω g ∩ W), (z : E3) ∉ ball x0 r → θ z = 0 := fun z hz => if_neg hz
  have hθ1 : ∀ z : ↥(Fx Ω g ∩ W), (z : E3) ∈ ball x0 r → θ z = fun x y : ↥(Fx Ω g ∩ W) => T z x y := fun z hz => if_pos hz
  have cobT : ∀ K, K ⊆ Subtype.val ⁻¹' V' → ∀ z : ↥(Fx Ω g ∩ W), (z : E3) ∈ O1 → (z : E3) ∉ closure O → Cob K (θ z) := by
    intro K hKU z hz hzO
    by_cases hzb : (z : E3) ∈ ball x0 r
    · rw [hθ1 z hzb]; exact cobCoe.2 (far0 K hKU z ⟨hXF z, hz⟩ hzO)
    · rw [hθ0 z hzb]; exact ⟨0, 1, one_pos, fun _ _ _ _ _ => rfl⟩
  have dbl : ∀ t : ↥(Fx Ω g ∩ W) → ↥(Fx Ω g ∩ W) → Z2, t + t = 0 := fun t => by funext x y; exact CharTwo.add_self_eq_zero _
  have cob0 : ∀ K : Set ↥(Fx Ω g ∩ W), Cob K 0 := fun K => ⟨0, 1, one_pos, fun _ _ _ _ _ => rfl⟩
  have sep : ∀ K, IsCompact K → K ⊆ Subtype.val ⁻¹' V' → ∀ a b, a ∉ K → b ∉ K → (Con K a b ↔ Cob K (θ a + θ b)) := by
    intro K hK hKU a b ha hb
    constructor
    · rintro ⟨C, c1, c2, c3, c4⟩
      refine c1.induction₂' (fun a b => Cob K (θ a + θ b)) (fun c hc => ?_) (fun x y z _ _ _ h1 h2 => ?_) c3 c4
      · have hcK : c ∉ K := disjoint_left.1 c2 hc
        suffices h' : ∀ᶠ y in 𝓝 c, Cob K (θ c + θ y) by
          filter_upwards [nhdsWithin_le_nhds h'] with y hy
          exact ⟨hy, by rwa [add_comm]⟩
        by_cases hcb : (c : E3) ∈ ball x0 r
        · obtain ⟨N0, n1, n2, n3⟩ := M.loc1 Q (hK.image continuous_subtype_val).isClosed (hU K hKU).1 (hU K hKU).2.1 ⟨hXF c, hbO hcb⟩ (him K c hcK) (hT _ ⟨hXF c, hbO hcb⟩)
          filter_upwards [((n1.inter isOpen_ball).preimage continuous_subtype_val).mem_nhds (show c ∈ Subtype.val ⁻¹' (N0 ∩ ball x0 r) from ⟨n2, hcb⟩)] with y hy
          rw [hθ1 c hcb, hθ1 y hy.2]
          exact cobCoe.2 (n3 y ⟨hXF y, hy.1⟩ _ (hT _ ⟨hXF y, hbO hy.2⟩))
        · rw [hθ0 c hcb]
          filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_subtype_val).mem_nhds (show c ∈ Subtype.val ⁻¹' (closure O)ᶜ from fun h => hcb (hOr h))] with y hy
          rw [zero_add]
          by_cases hyb : (y : E3) ∈ ball x0 r
          · exact cobT K hKU y (hbO hyb) hy
          · rw [hθ0 y hyb]; exact cob0 K
      · have := h1.add h2
        have e : θ x + θ y + (θ y + θ z) = θ x + θ z := by rw [add_assoc, ← add_assoc (θ y), dbl, zero_add]
        rwa [e] at this
    · intro hc
      have R : ∀ z, z ∉ K → ∃ z' : ↥(Fx Ω g ∩ W), (z' : E3) ∈ O1 ∧ z' ∉ K ∧ Con K z z' ∧ Cob K (θ z + fun x y : ↥(Fx Ω g ∩ W) => T z' x y) := by
        intro z hz
        by_cases hzb : (z : E3) ∈ ball x0 r
        · refine ⟨z, hbO hzb, hz, Con.rfl' hz, ?_⟩
          rw [hθ1 z hzb, dbl]; exact cob0 K
        · refine ⟨w', hwO1, fun h => hwb (hKb K hKU _ h), far K hK hKU z hzb, ?_⟩
          rw [hθ0 z hzb, zero_add]
          exact cobCoe.2 (far0 K hKU w ⟨hwF, hwO1⟩ hwD)
      obtain ⟨a', a1, a2, a3, a4⟩ := R a ha
      obtain ⟨b', b1, b2, b3, b4⟩ := R b hb
      refine a3.trans (Con.trans (sep0 K hK hKU a' b' a1 b1 a2 b2 (cobCoe.1 ?_)) b3.symm)
      have := (a4.add hc).add b4
      have e : (θ a + fun x y : ↥(Fx Ω g ∩ W) => T a' x y) + (θ a + θ b) + (θ b + fun x y : ↥(Fx Ω g ∩ W) => T b' x y) = (fun x y : ↥(Fx Ω g ∩ W) => (T a' + T b') x y) := by
        funext x y; simp only [Pi.add_apply]; grind
      rwa [e] at this
  refine ⟨W, hW, hWO.trans hOV, hWΩ, hY x0 hxF, θ, Subtype.val ⁻¹' V', Subtype.val ⁻¹' (ball x0 r), w', ?_, hxV'⟩
  refine ⟨hV'.preimage continuous_subtype_val, isOpen_ball.preimage continuous_subtype_val, fun z hz => hOr (subset_closure (hV'O hz)), ?_, hwb,
    hθ0 w' hwb, far, ?_, sep, ?_⟩
  · have h1 : IsCompact ((Fx Ω g ∩ closure O') ∩ closedBall x0 r) := M.S.Fk.inter_right isClosed_closedBall
    have h2 : IsCompact (Subtype.val ⁻¹' ((Fx Ω g ∩ closure O') ∩ closedBall x0 r) : Set ↥(Fx Ω g ∩ W)) := by
      refine IsInducing.subtypeVal.isCompact_preimage' h1 fun y hy => ?_
      rw [Subtype.range_coe]; exact hY y ⟨hy.1, hrB hy.2⟩
    exact h2.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy => ⟨hXF y, ball_subset_closedBall hy⟩) h2.isClosed)
  · intro K hK hKU a ha
    by_cases hab : (a : E3) ∈ ball x0 r
    · have hK' := (hK.image continuous_subtype_val).isClosed
      obtain ⟨e, θ0, -, h2, h3, h4⟩ := hT a ⟨hXF a, hbO hab⟩ _ hK'.isOpen_compl (him K a ha)
      have h5 := h4 _ (hU K hKU).1 disjoint_compl_right
      have h6 : Coc (Subtype.val '' K) (T a) := by
        refine cocF ?_
        rw [← h5, ← rs_d, h3, rs_sub, rs_off _ h2.wo disjoint_compl_left, rs_off _ hewD, sub_zero]
        exact disjoint_left.2 fun y hy hyK => hy (subset_closure (hV'O ((hU K hKU).2.1 hyK)))
      rw [hθ1 a hab]
      obtain ⟨ε, he, h6⟩ := h6
      exact ⟨ε, he, fun x hx y hy z hz => h6 x ⟨x, hx, rfl⟩ y ⟨y, hy, rfl⟩ z ⟨z, hz, rfl⟩⟩
    · rw [hθ0 a hab]; exact ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ => by simp⟩
  · intro J hJ hJU
    by_contra! hc
    have hJc := hJ.cpt
    have hw'J : w' ∉ J := fun h => hwb (hKb J hJU _ h)
    have hJ' : JC (Subtype.val '' J) := by
      obtain ⟨p, q, A, B, h1, h2, h3, rfl⟩ := hJ
      exact ⟨p, q, _, _, h1.img continuous_subtype_val.continuousOn Subtype.val_injective.injOn, h2.img continuous_subtype_val.continuousOn Subtype.val_injective.injOn,
        by rw [← image_inter Subtype.val_injective, h3, image_pair], image_union _ _ _⟩
    obtain ⟨t, t1, t2⟩ := jnt hJ'
    refine t2 ((cobF t).1 (M.jor1 Q hO ((subset_closure.trans hOr).trans hbO) hV'O hew (hJc.image continuous_subtype_val) (hU J hJU).1 (hU J hJU).2.1 (fun y hy => ?_) _ (dfl t1)))
    have hyb : y ∈ ball x0 r := hOr (subset_closure hy.2.1)
    have hyX := hY y ⟨hy.1, hbO hyb⟩
    refine ⟨T y, hT y ⟨hy.1, hbO hyb⟩, cobCoe.1 ?_⟩
    have hyJ : (⟨y, hyX⟩ : ↥(Fx Ω g ∩ W)) ∉ J := fun h => hy.2.2 ⟨_, h, rfl⟩
    have := (sep J hJc hJU ⟨y, hyX⟩ w' hyJ hw'J).1 (hc _ _ hyJ hw'J)
    rwa [hθ1 ⟨y, hyX⟩ hyb, hθ0 w' hwb, add_zero] at this
end D4
end SL

open Set Metric Topology Filter

namespace SL
abbrev E2 := Fin 2 → ℝ
section P0

theorem cobMap {X Y : Type*} [MetricSpace X] [MetricSpace Y] {K : Set X} {s : X → Y} {i : Y → X} {c : ℝ} (hc : 0 < c) (hi : ∀ x ∈ K, i (s x) = x)
    (hd : ∀ x ∈ K, ∀ y ∈ K, dist (s x) (s y) = c * dist x y) {t : Y → Y → Z2} : Cob K (fun x y => t (s x) (s y)) ↔ Cob (s '' K) t := by
  constructor
  · rintro ⟨u, ε, he, h⟩
    refine ⟨u ∘ i, c * ε, by positivity, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h'
    rw [hd x hx y hy] at h'
    simp only [Function.comp, hi x hx, hi y hy]
    exact h x hx y hy (lt_of_mul_lt_mul_left h' hc.le)
  · rintro ⟨u, ε, he, h⟩
    refine ⟨u ∘ s, ε / c, by positivity, fun x hx y hy h' => h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ?_⟩
    rw [hd x hx y hy, mul_comm]; exact (lt_div_iff₀ hc).1 h'

def rf : E3 → E3 := fun x => ![x 0, x 1, -x 2]
theorem rf_cont : Continuous rf := by
  refine continuous_pi fun i => ?_
  fin_cases i
  exacts [continuous_apply 0, continuous_apply 1, (continuous_apply (2 : Fin 3)).neg]
theorem rf_rf (x : E3) : rf (rf x) = x := by ext i; fin_cases i <;> simp [rf]
theorem rf_fix (x : E3) : rf x = x ↔ x 2 = 0 := by
  constructor
  · intro h; have := congrFun h 2; simp [rf] at this; linarith
  · intro h; ext i; fin_cases i <;> simp [rf, h]

theorem rf_oq : Oq 2 univ rf := by
  refine ⟨⟨isOpen_univ, mapsTo_univ _ _, rf_cont.continuousOn, fun x _ => rf_rf x⟩, isPreconnected_univ, fun _ => 1, trivial, fun h => ?_⟩
  have := (rf_fix _).1 h; norm_num at this

theorem rf_mir : ¬ NMr univ rf 0 := by
  rintro ⟨-, h⟩
  obtain ⟨O, N, -, h1⟩ := h univ isOpen_univ trivial
  obtain ⟨ε, he, hB⟩ := Metric.isOpen_iff.1 N.o 0 N.mem
  have hm : ∀ s : ℝ, |s| < ε → (![0, 0, s] : E3) ∈ O := fun s hs => hB (by
    rw [mem_ball_zero_iff, pi_norm_lt_iff he]; intro i; fin_cases i <;> simp [he, hs])
  have hF : ∀ s : ℝ, s ≠ 0 → (![0, 0, s] : E3) ∉ Fx univ rf := fun s hs h' => hs (by simpa using (rf_fix _).1 h'.2)
  obtain ⟨z, hz, h2, h3⟩ := h1 {x | 0 < x 2} {x | x 2 < 0} (isOpen_lt continuous_const (continuous_apply _)) (isOpen_lt (continuous_apply _) continuous_const)
    (fun x hx => by
      rcases lt_trichotomy (x 2) 0 with h | h | h
      exacts [Or.inr h, absurd ⟨trivial, (rf_fix x).2 h⟩ hx.2, Or.inl h])
    ⟨![0, 0, ε / 2], ⟨hm _ (by rw [abs_of_pos (by positivity)]; linarith), hF _ (by positivity)⟩, by simp [he]⟩
    ⟨![0, 0, -(ε / 2)], ⟨hm _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith), hF _ (by simp [he.ne'])⟩, by simp [he]⟩
  exact lt_asymm (show 0 < z 2 from h2) h3

def cla (R : ℝ) (z : E2) : E2 := fun i => max (-R) (min R (z i))
theorem cla_cont (R : ℝ) : Continuous (cla R) := by unfold cla; fun_prop
theorem cla_mem {R : ℝ} (hR : 0 < R) (z : E2) : cla R z ∈ closedBall (0 : E2) R := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR.le]; intro i
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
theorem cla_id {R : ℝ} (hR : 0 < R) {z : E2} (hz : z ∈ closedBall (0 : E2) R) : cla R z = z := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR.le] at hz
  ext i; have := abs_le.1 (hz i)
  simp only [cla]; rw [min_eq_right this.2, max_eq_right this.1]
theorem cla_out {R : ℝ} (hR : 0 < R) {z : E2} (hz : z ∉ ball (0 : E2) R) : ∃ i, R ≤ |z i| ∧ |cla R z i| = R ∧ ∀ t ∈ Icc (0 : ℝ) 1, R ≤ |(1 - t) * z i + t * cla R z i| := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff hR] at hz; push Not at hz
  obtain ⟨i, hi⟩ := hz
  rw [Real.norm_eq_abs] at hi
  refine ⟨i, hi, ?_⟩
  rcases le_abs.1 hi with h | h
  · have e : cla R z i = R := by simp only [cla]; rw [min_eq_left h, max_eq_right (by linarith)]
    rw [e]; exact ⟨abs_of_pos hR, fun t ht => le_abs.2 (Or.inl (by nlinarith [ht.1, ht.2]))⟩
  · have e : cla R z i = -R := by simp only [cla]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    rw [e]; exact ⟨by rw [abs_neg]; exact abs_of_pos hR, fun t ht => le_abs.2 (Or.inr (by nlinarith [ht.1, ht.2]))⟩
theorem cla_out' {R : ℝ} (hR : 0 < R) {z : E2} (hz : cla R z ∈ ball (0 : E2) R) : cla R z = z := by
  by_cases h : z ∈ ball (0 : E2) R
  · exact cla_id hR (ball_subset_closedBall h)
  · obtain ⟨i, -, h2, -⟩ := cla_out hR h
    rw [mem_ball_zero_iff, pi_norm_lt_iff hR] at hz
    exact absurd h2 (hz i).ne
theorem cla_con {R : ℝ} (hR : 0 < R) {K : Set E2} (hK : K ⊆ ball 0 R) {z : E2} (hz : z ∉ K) : Con K z (cla R z) := by
  by_cases h : z ∈ ball (0 : E2) R
  · rw [cla_id hR (ball_subset_closedBall h)]; exact Con.rfl' hz
  · obtain ⟨i, -, -, h2⟩ := cla_out hR h
    refine ⟨(fun t : ℝ => fun j => (1 - t) * z j + t * cla R z j) '' Icc 0 1, isPreconnected_Icc.image _ (by fun_prop), ?_,
      ⟨0, by simp, by ext; simp⟩, ⟨1, by simp, by ext; simp⟩⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ h'
    have := hK h'
    rw [mem_ball_zero_iff, pi_norm_lt_iff hR] at this
    exact absurd (this i) (not_lt.2 (h2 t ht))

/-- the plane is planar -/
theorem plane {R : ℝ} (hR : 0 < R) : ∃ (θ : E2 → E2 → E2 → Z2) (R' : ℝ) (w : E2), R < R' ∧ Pl θ (ball 0 R) (ball 0 R') w := by
  obtain ⟨W, hW, -, -, h0, θ, U, U1, w, P, hxU⟩ := mirPl rf_oq ⟨trivial, (rf_fix _).2 rfl⟩ rf_mir isOpen_univ (mem_univ (0 : E3))
  obtain ⟨I1, I2, I3⟩ := instF rf_oq.oc hW (subset_univ _)
  obtain ⟨ε, he, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds h0.2)
  obtain ⟨δ0, hd0, k1, -, k3⟩ := P.small hxU he
  set δ := min δ0 (ε / 2) with hδ
  have hd : 0 < δ := lt_min hd0 (by positivity)
  have hdε : δ < ε := (min_le_right _ _).trans_lt (by linarith)
  set c := δ / R with hcd
  have hc : 0 < c := by positivity
  have hcR : c * R = δ := by rw [hcd]; field_simp
  set R' := ε / c with hRd
  have hcR' : c * R' = ε := by rw [hRd]; field_simp
  have hRR : R < R' := by by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_left h hc.le]
  have hR' : 0 < R' := hR.trans hRR
  let j : E2 → E3 := fun z => ![c * z 0, c * z 1, 0]
  have hj : ∀ z z', dist (j z) (j z') = c * dist z z' := by
    intro z z'
    have e : j z - j z' = ![c * (z 0 - z' 0), c * (z 1 - z' 1), 0] := by ext i; fin_cases i <;> simp [j, mul_sub]
    rw [dist_eq_norm, dist_eq_norm, e]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
      have h1 := norm_le_pi_norm (z - z') 0; have h2 := norm_le_pi_norm (z - z') 1
      simp only [Pi.sub_apply, Real.norm_eq_abs] at h1 h2
      fin_cases i <;> simp [abs_mul, abs_of_pos hc]
      · exact mul_le_mul_of_nonneg_left h1 hc.le
      · exact mul_le_mul_of_nonneg_left h2 hc.le
      · positivity
    · rw [← le_div_iff₀' hc, pi_norm_le_iff_of_nonneg (by positivity)]; intro i
      rw [le_div_iff₀' hc]
      have h1 := norm_le_pi_norm (![c * (z 0 - z' 0), c * (z 1 - z' 1), 0] : E3) 0
      have h2 := norm_le_pi_norm (![c * (z 0 - z' 0), c * (z 1 - z' 1), 0] : E3) 1
      simp [abs_mul, abs_of_pos hc] at h1 h2
      fin_cases i <;> simpa using by assumption
  have hj0 : j 0 = 0 := by ext i; fin_cases i <;> simp [j]
  have hjm : ∀ z ∈ closedBall (0 : E2) R', j z ∈ Fx univ rf ∩ W := by
    intro z hz
    refine ⟨⟨trivial, (rf_fix _).2 rfl⟩, hB ?_⟩
    rw [mem_closedBall, ← hj0, hj, ← hcR']; exact mul_le_mul_of_nonneg_left hz hc.le
  let s : E2 → ↥(Fx univ rf ∩ W) := fun z => ⟨j (cla R' z), hjm _ (cla_mem hR' z)⟩
  have hsc : Continuous s := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    have := cla_cont R'
    fin_cases i
    · exact continuous_const.mul ((continuous_apply 0).comp this)
    · exact continuous_const.mul ((continuous_apply 1).comp this)
    · exact continuous_const
  let i : ↥(Fx univ rf ∩ W) → E2 := fun x => ![x.1 0 / c, x.1 1 / c]
  have hic : Continuous i := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact ((continuous_apply 0).comp continuous_subtype_val).div_const _
    · exact ((continuous_apply 1).comp continuous_subtype_val).div_const _
  have his : ∀ z, i (s z) = cla R' z := fun z => by ext k; fin_cases k <;> simp [i, s, j, hc.ne']
  have hji : ∀ x : ↥(Fx univ rf ∩ W), j (i x) = x.1 := fun x => by
    have := (rf_fix _).1 x.2.1.2
    ext k; fin_cases k <;> simp [i, j, hc.ne', this]; field_simp; field_simp
  let x : ↥(Fx univ rf ∩ W) := ⟨0, h0⟩
  have hsi : ∀ y, dist y x < ε → s (i y) = y := by
    intro y hy
    apply Subtype.ext
    have h1 : i y ∈ closedBall (0 : E2) R' := by
      have h2 : dist (j (i y)) (j 0) < c * R' := by rw [hji, hj0, hcR']; exact hy
      rw [hj] at h2
      exact (lt_of_mul_lt_mul_left h2 hc.le).le
    show j (cla R' (i y)) = y
    rw [cla_id hR' h1, hji]
  have hb1 : ball (0 : E2) R ⊆ ball 0 R' := ball_subset_ball hRR.le
  have hsK : ∀ z ∈ ball (0 : E2) R, ∀ z', s z' = s z → z' = z := by
    intro z hz z' h
    have h1 := congrArg i h
    rw [his, his, cla_id hR' (ball_subset_closedBall (hb1 hz))] at h1
    rw [← h1]; exact (cla_out' hR' (by rw [h1]; exact hb1 hz)).symm
  have hsd : ∀ z ∈ closedBall (0 : E2) R', ∀ z' ∈ closedBall (0 : E2) R', dist (s z) (s z') = c * dist z z' := by
    intro z hz z' hz'
    show dist (j _) (j _) = _
    rw [cla_id hR' hz, cla_id hR' hz', hj]
  have hsx : s 0 = x := Subtype.ext (by show j (cla R' 0) = 0; rw [cla_id hR' (mem_closedBall_self hR'.le), hj0])
  have hin : ball (0 : E2) R ⊆ closedBall 0 R' := hb1.trans ball_subset_closedBall
  have hsb : ∀ K ⊆ ball (0 : E2) R, s '' K ⊆ closedBall x δ0 := by
    rintro K hK _ ⟨z, hz, rfl⟩
    rw [mem_closedBall, ← hsx, hsd z (hin (hK hz)) 0 (mem_closedBall_self hR'.le)]
    have := mem_ball.1 (hK hz)
    nlinarith [min_le_left δ0 (ε / 2)]
  have hout : ∀ K ⊆ ball (0 : E2) R, ∀ y, y ∉ ball x ε → Con (s '' K) y w := fun K hK => k3 _ (hsb K hK)
  have hso : ∀ z, z ∉ ball (0 : E2) R' → s z ∉ ball x ε := by
    intro z hz h
    obtain ⟨k, -, h2, -⟩ := cla_out hR' hz
    have h3 : dist (j (cla R' z)) (j 0) < c * R' := by rw [hj0, hcR']; exact h
    rw [hj, dist_zero_right] at h3
    have h4 := norm_le_pi_norm (cla R' z) k
    rw [Real.norm_eq_abs, h2] at h4
    nlinarith
  have hcon : ∀ K ⊆ ball (0 : E2) R, ∀ a b, a ∉ K → b ∉ K → (Con K a b ↔ Con (s '' K) (s a) (s b)) := by
    intro K hK a b ha hb
    constructor
    · rintro ⟨C, c1, c2, c3, c4⟩
      refine ⟨s '' C, c1.image _ hsc.continuousOn, disjoint_left.2 ?_, ⟨a, c3, rfl⟩, ⟨b, c4, rfl⟩⟩
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
      have := hsK z' (hK hz') z h.symm
      exact disjoint_left.1 c2 hz (this ▸ hz')
    · rintro ⟨C, c1, c2, c3, c4⟩
      refine (cla_con hR' (hK.trans hb1) ha).trans (Con.trans ?_ (cla_con hR' (hK.trans hb1) hb).symm)
      refine ⟨i '' C, c1.image _ hic.continuousOn, disjoint_left.2 ?_, ⟨_, c3, his a⟩, ⟨_, c4, his b⟩⟩
      rintro _ ⟨y, hy, rfl⟩ h
      refine disjoint_left.1 c2 hy ⟨i y, h, Subtype.ext ?_⟩
      show j (cla R' (i y)) = y
      rw [cla_id hR' (hin (hK h)), hji]
  have hnm : ∀ K ⊆ ball (0 : E2) R, ∀ a, a ∉ K → s a ∉ s '' K := by
    rintro K hK a ha ⟨z, hz, h⟩; exact ha (hsK z (hK hz) a h.symm ▸ hz)
  let w' : E2 := fun _ => R'
  have hw' : w' ∉ ball (0 : E2) R' := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hR']; push Not
    exact ⟨0, by simp [w', abs_of_pos hR']⟩
  have cm : ∀ K ⊆ ball (0 : E2) R, ∀ t : ↥(Fx univ rf ∩ W) → ↥(Fx univ rf ∩ W) → Z2, Cob K (fun x y => t (s x) (s y)) ↔ Cob (s '' K) t :=
    fun K hK t => cobMap (i := i) hc (fun z hz => by rw [his, cla_id hR' (hin (hK hz))]) fun z hz z' hz' => hsd z (hin (hK hz)) z' (hin (hK hz'))
  have cc : ∀ K ⊆ ball (0 : E2) R, ∀ t : ↥(Fx univ rf ∩ W) → ↥(Fx univ rf ∩ W) → Z2, Coc (s '' K) t → Coc K (fun x y => t (s x) (s y)) := by
    rintro K hK t ⟨ε, he, h⟩
    have hh : ∀ z ∈ K, ∀ z' ∈ K, dist z z' < ε / c → dist (s z) (s z') < ε := fun z hz z' hz' h' => by
      rw [hsd z (hin (hK hz)) z' (hin (hK hz')), mul_comm]; exact (lt_div_iff₀ hc).1 h'
    exact ⟨ε / c, by positivity, fun x hx y hy z hz h1 h2 h3 => h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ (hh x hx y hy h1) (hh y hy z hz h2) (hh x hx z hz h3)⟩
  have hU : ∀ K ⊆ ball (0 : E2) R, s '' K ⊆ U := fun K hK => (hsb K hK).trans k1
  refine ⟨fun a x y => θ (s a) (s x) (s y) + θ (s w') (s x) (s y), R', w', hRR, isOpen_ball, isOpen_ball, hb1, isBounded_ball.isCompact_closure, hw', ?_, ?_, ?_, ?_, ?_⟩
  · funext x y; exact CharTwo.add_self_eq_zero _
  · intro K hK hKU z hz
    exact (hcon K hKU z w' (fun h => hz (hb1 (hKU h))) fun h => hw' (hb1 (hKU h))).2 ((hout K hKU _ (hso z hz)).trans (hout K hKU _ (hso w' hw')).symm)
  · intro K hK hKU a ha
    have h1 := cc K hKU _ (P.coc _ (hK.image hsc) (hU K hKU) (s a) (hnm K hKU a ha))
    have h2 := cc K hKU _ (P.coc _ (hK.image hsc) (hU K hKU) (s w') (hnm K hKU w' fun h => hw' (hb1 (hKU h))))
    exact h1.add h2
  · intro K hK hKU a b ha hb
    rw [hcon K hKU a b ha hb, P.sep _ (hK.image hsc) (hU K hKU) _ _ (hnm K hKU a ha) (hnm K hKU b hb), ← cm K hKU]
    have : (fun x y : E2 => (θ (s a) + θ (s b)) (s x) (s y)) = (fun x y => θ (s a) (s x) (s y) + θ (s w') (s x) (s y)) + fun x y => θ (s b) (s x) (s y) + θ (s w') (s x) (s y) := by
      funext x y; simp only [Pi.add_apply]; grind
    rw [this]
  · intro J hJ hJU
    have hinj : InjOn s J := fun z hz z' hz' h => hsK z' (hJU hz') z h
    have hJ' : JC (s '' J) := by
      obtain ⟨p, q, A, B, h1, h2, h3, rfl⟩ := hJ
      exact ⟨s p, s q, _, _, h1.img hsc.continuousOn (hinj.mono subset_union_left), h2.img hsc.continuousOn (hinj.mono subset_union_right),
        by rw [← hinj.image_inter subset_union_left subset_union_right, h3, image_pair], image_union _ _ _⟩
    obtain ⟨a, b, ha, hb, hab⟩ := P.jor _ hJ' (hU J hJU)
    have R0 : ∀ y, y ∉ s '' J → ∃ z, z ∉ J ∧ Con (s '' J) y (s z) := by
      intro y hy
      by_cases h : y ∈ ball x ε
      · have := hsi y h
        exact ⟨i y, fun h' => hy ⟨_, h', this⟩, by rw [this]; exact Con.rfl' hy⟩
      · exact ⟨w', fun h => hw' (hb1 (hJU h)), (hout J hJU _ h).trans (hout J hJU _ (hso w' hw')).symm⟩
    obtain ⟨a', a1, a2⟩ := R0 a ha
    obtain ⟨b', b1, b2⟩ := R0 b hb
    exact ⟨a', b', a1, b1, fun h => hab (a2.trans (((hcon J hJU a' b' a1 b1).1 h).trans b2.symm))⟩
end P0
end SL

open Set Metric Topology Filter

namespace SL
section P2
variable {X X' : Type*} [MetricSpace X] [MetricSpace X'] {A B : Set X} {A' B' : Set X'} {p q x : X} {p' q' : X'} {φ : X → X'} {ρ R ε : ℝ}

theorem bdext (hA : Arc A p q) (hB : Arc B p q) (hAB : A ∩ B = {p, q}) (hB' : Arc B' p' q') (hAB' : A' ∩ B' = {p', q'})
    (h1 : ContinuousOn φ A) (h2 : InjOn φ A) (h3 : φ '' A = A') (h4 : φ p = p') (h5 : φ q = q') :
    ∃ h : X → X', Bd (A ∪ B) (A' ∪ B') h ∧ EqOn h φ A ∧ h '' B = B' := by
  classical
  obtain ⟨ψ, g1, g2, g3, g4, g5⟩ := hB.homeo hB'
  have e1 : EqOn (A.piecewise φ ψ) φ A := piecewise_eqOn _ _ _
  have e2 : EqOn (A.piecewise φ ψ) ψ B := by
    intro z hz
    by_cases hzA : z ∈ A
    · rw [e1 hzA]
      have : z ∈ A ∩ B := ⟨hzA, hz⟩
      rw [hAB] at this
      rcases this with rfl | rfl
      exacts [h4.trans g4.symm, h5.trans g5.symm]
    · exact piecewise_eq_of_notMem _ _ _ hzA
  refine ⟨A.piecewise φ ψ, ⟨(h1.congr e1).union_of_isClosed (g1.congr e2) hA.cpt.isClosed hB.cpt.isClosed, ?_, ?_⟩, e1, by rw [e2.image_eq, g3]⟩
  · have key : ∀ a ∈ A, ∀ b ∈ B, A.piecewise φ ψ a = A.piecewise φ ψ b → a = b := by
      intro a ha b hb h
      rw [e1 ha, e2 hb] at h
      have h6 : φ a ∈ A' ∩ B' := ⟨h3 ▸ mem_image_of_mem _ ha, by rw [h, ← g3]; exact mem_image_of_mem _ hb⟩
      rw [hAB'] at h6
      rcases h6 with h6 | h6
      · rw [h2 ha hA.l (h6.trans h4.symm), g2 hb hB.l (h.symm.trans (h6.trans g4.symm))]
      · rw [h2 ha hA.r (h6.trans h5.symm), g2 hb hB.r (h.symm.trans (h6.trans g5.symm))]
    rintro a (ha | ha) b (hb | hb) h
    · rw [e1 ha, e1 hb] at h; exact h2 ha hb h
    · exact key a ha b hb h
    · exact (key b hb a ha h.symm).symm
    · rw [e2 ha, e2 hb] at h; exact g2 ha hb h
  · rw [image_union, e1.image_eq, e2.image_eq, h3, g3]

theorem bd2 (hA : Arc A p q) (hB : Arc B p q) (hAB : A ∩ B = {p, q}) (hA' : Arc A' p' q') (hB' : Arc B' p' q') (hAB' : A' ∩ B' = {p', q'}) :
    ∃ h : X → X', Bd (A ∪ B) (A' ∪ B') h ∧ h '' A = A' ∧ h '' B = B' ∧ h p = p' ∧ h q = q' := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := hA.homeo hA'
  obtain ⟨h, a1, a2, a3⟩ := bdext hA hB hAB hB' hAB' h1 h2 h3 h4 h5
  exact ⟨h, a1, by rw [a2.image_eq, h3], a3, (a2 hA.l).trans h4, (a2 hA.r).trans h5⟩

theorem ah (hr : 0 < ρ) (k : ℝ) : Arc {z : E2 | z 1 = k ∧ z 0 ∈ Icc (-ρ) ρ} ![-ρ, k] ![ρ, k] := by
  refine ⟨fun t => ![t, k], -ρ, ρ, by linarith, ?_, fun s _ t _ h => by simpa using congrFun h 0, rfl, rfl, ?_⟩
  · exact (continuous_pi fun i => by fin_cases i; exacts [continuous_id, continuous_const]).continuousOn
  · ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
    · rintro ⟨h1, h2⟩; exact ⟨z 0, h2, by ext i; fin_cases i <;> simp [h1]⟩
theorem av (hr : 0 < ρ) (k : ℝ) : Arc {z : E2 | z 0 = k ∧ z 1 ∈ Icc (-ρ) ρ} ![k, -ρ] ![k, ρ] := by
  refine ⟨fun t => ![k, t], -ρ, ρ, by linarith, ?_, fun s _ t _ h => by simpa using congrFun h 1, rfl, rfl, ?_⟩
  · exact (continuous_pi fun i => by fin_cases i; exacts [continuous_const, continuous_id]).continuousOn
  · ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
    · rintro ⟨h1, h2⟩; exact ⟨z 1, h2, by ext i; fin_cases i <;> simp [h1]⟩

theorem sqJ (hr : 0 < ρ) : JC2 (sphere (0 : E2) ρ) ![-ρ, -ρ] ![ρ, ρ] := by
  refine ⟨_, _, (ah hr (-ρ)).trans (av hr ρ) ?_, (av hr (-ρ)).trans (ah hr ρ) ?_, ?_, ?_⟩
  · ext z; constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; ext i; fin_cases i <;> simp [h1, h3]
    · rintro rfl; exact ⟨⟨rfl, by simp; linarith⟩, rfl, by simp; linarith⟩
  · ext z; constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; ext i; fin_cases i <;> simp [h1, h3]
    · rintro rfl; exact ⟨⟨rfl, by simp; linarith⟩, rfl, by simp; linarith⟩
  · ext z; constructor
    · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
      · left; ext i; fin_cases i <;> simp [h1, h3]
      · linarith
      · linarith
      · right; ext i; fin_cases i <;> simp [h1, h3]
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨rfl, by simp; linarith⟩, Or.inl ⟨rfl, by simp; linarith⟩⟩
      · exact ⟨Or.inr ⟨rfl, by simp; linarith⟩, Or.inr ⟨rfl, by simp; linarith⟩⟩
  · ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · intro h
      have h0 := norm_le_pi_norm z 0; have h1 := norm_le_pi_norm z 1
      rw [h, Real.norm_eq_abs, abs_le] at h0 h1
      by_contra hc
      have h2 : ∀ i, ‖z i‖ < ρ := by
        intro i
        rw [Real.norm_eq_abs, abs_lt]
        simp only [mem_union, mem_ofPred_eq, mem_Icc, not_or, not_and, not_le] at hc
        obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
        fin_cases i
        · exact ⟨lt_of_le_of_ne h0.1 fun e => absurd h1.2 (not_le.2 (c3 e.symm h1.1)), lt_of_le_of_ne h0.2 fun e => absurd h1.2 (not_le.2 (c2 e h1.1))⟩
        · exact ⟨lt_of_le_of_ne h1.1 fun e => absurd h0.2 (not_le.2 (c1 e.symm h0.1)), lt_of_le_of_ne h1.2 fun e => absurd h0.2 (not_le.2 (c4 e h0.1))⟩
      exact absurd h ((pi_norm_lt_iff hr).2 h2).ne
    · have key : ∀ i j : Fin 2, (∀ k, k = i ∨ k = j) → |z i| = ρ → |z j| ≤ ρ → ‖z‖ = ρ := by
        intro i j hij h1 h2
        refine le_antisymm ((pi_norm_le_iff_of_nonneg hr.le).2 fun k => ?_) (h1 ▸ norm_le_pi_norm z i)
        rcases hij k with rfl | rfl
        exacts [h1.le, h2]
      have k1 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
      have k2 : ∀ k : Fin 2, k = 1 ∨ k = 0 := by decide
      rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
      · exact key 1 0 k2 (by rw [h1, abs_neg, abs_of_pos hr]) (abs_le.2 h2)
      · exact key 0 1 k1 (by rw [h1, abs_of_pos hr]) (abs_le.2 h2)
      · exact key 0 1 k1 (by rw [h1, abs_neg, abs_of_pos hr]) (abs_le.2 h2)
      · exact key 1 0 k2 (by rw [h1, abs_of_pos hr]) (abs_le.2 h2)

theorem outCon (hr : 0 < ρ) {z z' : E2} (hz : z ∉ closedBall (0 : E2) ρ) (hz' : z' ∉ closedBall (0 : E2) ρ) : Con (sphere (0 : E2) ρ) z z' := by
  rw [mem_closedBall_zero_iff, not_le] at hz hz'
  set r := min ‖z‖ ‖z'‖ with h
  have h1 : ρ < r := lt_min hz hz'
  have hr0 : 0 < r := hr.trans h1
  have hK : sphere (0 : E2) ρ ⊆ ball 0 r := fun x hx => by rw [mem_ball, mem_sphere.1 hx]; exact h1
  have key : ∀ y : E2, r ≤ ‖y‖ → Con (sphere (0 : E2) ρ) y (cla r y) ∧ cla r y ∈ sphere (0 : E2) r := by
    intro y hy
    have hy1 : y ∉ ball (0 : E2) r := by rw [mem_ball_zero_iff, not_lt]; exact hy
    refine ⟨cla_con hr0 hK fun h => hy1 (hK h), ?_⟩
    obtain ⟨i, -, h2, -⟩ := cla_out hr0 hy1
    have h3 := norm_le_pi_norm (cla r y) i
    rw [Real.norm_eq_abs, h2] at h3
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm (mem_closedBall_zero_iff.1 (cla_mem hr0 y)) h3
  obtain ⟨a1, a2⟩ := key z (min_le_left _ _)
  obtain ⟨b1, b2⟩ := key z' (min_le_right _ _)
  refine a1.trans (Con.trans ⟨sphere 0 r, isPreconnected_sphere (by simp [rank_fun']) _ _, ?_, a2, b2⟩ b1.symm)
  exact disjoint_left.2 fun x hx hx' => h1.ne ((mem_sphere.1 hx').symm.trans (mem_sphere.1 hx))

theorem sqI {θ : E2 → E2 → E2 → Z2} {U1 : Set E2} {w : E2} (P : Pl θ (ball 0 R) U1 w) (hr : 0 < ρ) (hR : ρ < R) :
    Inn w (sphere (0 : E2) ρ) = ball 0 ρ ∧ cI w (sphere (0 : E2) ρ) = closedBall 0 ρ := by
  have hw : w ∉ closedBall (0 : E2) ρ := fun h => P.wU (closedBall_subset_ball hR h)
  have h1 : ∀ z z' : E2, z ∈ ball (0 : E2) ρ → z' ∈ ball (0 : E2) ρ → Con (sphere (0 : E2) ρ) z z' := fun z z' hz hz' =>
    ⟨_, (convex_ball _ _).isPreconnected, disjoint_left.2 fun x hx hx' => (mem_ball.1 hx).ne hx', hz, hz'⟩
  have tri : ∀ z : E2, z ∉ sphere (0 : E2) ρ → z ∈ ball (0 : E2) ρ ∨ z ∉ closedBall (0 : E2) ρ := fun z hz => by
    rcases lt_trichotomy (dist z 0) ρ with h | h | h
    exacts [Or.inl h, absurd h hz, Or.inr (not_le.2 h)]
  have e : Inn w (sphere (0 : E2) ρ) = ball 0 ρ := by
    ext z; constructor
    · rintro ⟨h2, h3⟩
      exact (tri z h2).resolve_right fun h => h3 (outCon hr h hw)
    · intro hz
      have hz1 : z ∉ sphere (0 : E2) ρ := fun h => (mem_ball.1 hz).ne h
      refine ⟨hz1, fun hc => ?_⟩
      have h4 : ∀ y, y ∉ sphere (0 : E2) ρ → Con (sphere (0 : E2) ρ) y w := fun y hy => by
        rcases tri y hy with h | h
        exacts [(h1 y z h hz).trans hc, outCon hr h hw]
      obtain ⟨a, b, ha, hb, hab⟩ := P.jor _ ⟨_, _, sqJ hr⟩ fun x hx => by rw [mem_ball, mem_sphere.1 hx]; exact hR
      exact hab ((h4 a ha).trans (h4 b hb).symm)
  exact ⟨e, by rw [cI, e, ball_union_sphere]⟩

variable [LocallyConnectedSpace X] [LocallyCompactSpace X] [PolishSpace X] {θ : X → X → X → Z2} {U U1 : Set X} {w : X} {J : Set X}

/-- every closed Jordan domain is a square, with prescribed boundary map -/
theorem jsq (P : Pl θ U U1 w) (hJ : JC J) (hU : cI w J ⊆ U) {h : E2 → X} (hb : Bd (sphere (0 : E2) 1) J h) :
    ∃ φ : E2 → X, Bd (closedBall 0 1) (cI w J) φ ∧ EqOn φ h (sphere 0 1) ∧ φ '' ball 0 1 = Inn w J := by
  obtain ⟨θ', R', w', -, Q⟩ := plane (R := 2) two_pos
  obtain ⟨e1, e2⟩ := sqI Q one_pos one_lt_two
  obtain ⟨φ, h1, h2⟩ := homeoT Q P ⟨_, _, sqJ one_pos⟩ hb (by rw [e2]; exact closedBall_subset_ball one_lt_two) hU
  rw [e2] at h1
  refine ⟨φ, h1, h2, ?_⟩
  have h3 : φ '' sphere 0 1 = J := by rw [← hb.2.2]; exact image_congr h2
  have h4 : ball (0 : E2) 1 = closedBall 0 1 \ sphere 0 1 := closedBall_diff_sphere.symm
  rw [h4, h1.2.1.image_diff_subset sphere_subset_closedBall, h1.2.2, h3]
  ext z; exact ⟨fun hz => hz.1.resolve_right hz.2, fun hz => ⟨Or.inl hz, hz.1⟩⟩

theorem jcBd (hJ : JC J) : ∃ h : E2 → X, Bd (sphere (0 : E2) 1) J h := by
  obtain ⟨p, q, A, B, h1, h2, h3, rfl⟩ := hJ
  obtain ⟨A', B', g1, g2, g3, g4⟩ := sqJ one_pos
  obtain ⟨h, hb, -⟩ := bd2 g1 g2 g3 h1 h2 h3
  exact ⟨h, by rw [g4]; exact hb⟩

/-- charts of a planar space -/
theorem cht (P : Pl θ U U1 w) (hx : x ∈ U) (he : 0 < ε) :
    ∃ φ : E2 → X, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧ φ 0 = x ∧ IsOpen (φ '' ball 0 1) ∧ φ '' closedBall 0 1 ⊆ ball x ε := by
  obtain ⟨ε', he', hB⟩ := Metric.isOpen_iff.1 P.oU x hx
  obtain ⟨S, r, s1, s2, s3, s4, s5, s6, s7, s8⟩ := jcx P hx (lt_min he he')
  have hS : cI w S ⊆ ball x (min ε ε') := union_subset (fun z hz => by by_contra hc; exact hz.2 (s7 z hc)) s3
  obtain ⟨h, hb⟩ := jcBd s1
  obtain ⟨φ, h1, -, h3⟩ := jsq P s1 (hS.trans ((ball_subset_ball (min_le_right _ _)).trans hB)) hb
  obtain ⟨z0, z1, z2⟩ : x ∈ φ '' ball 0 1 := h3 ▸ s6
  obtain ⟨ρ, hr, hB0⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds z1)
  let a : E2 → E2 := fun z => z0 + ρ • z
  have ha : ∀ z, dist (a z) z0 = ρ * dist z 0 := fun z => by simp [a, dist_eq_norm, norm_smul, abs_of_pos hr]
  have ha1 : MapsTo a (closedBall 0 1) (closedBall z0 ρ) := fun z hz => by
    rw [mem_closedBall, ha]; have := mem_closedBall.1 hz; nlinarith
  have ha2 : a '' ball 0 1 = ball z0 ρ := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; rw [mem_ball, ha]; have := mem_ball.1 hz; nlinarith
    · intro hy
      refine ⟨ρ⁻¹ • (y - z0), ?_, by simp [a, smul_smul, hr.ne']⟩
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm, inv_mul_lt_iff₀ hr, mul_one]; exact hy
  have ha3 : closedBall z0 ρ ⊆ closedBall 0 1 := hB0.trans ball_subset_closedBall
  refine ⟨φ ∘ a, h1.1.comp (by fun_prop) (ha1.mono_right ha3), fun y hy z hz hyz => ?_, by simp [a, z2], ?_, ?_⟩
  · have := h1.2.1 (ha3 (ha1 hy)) (ha3 (ha1 hz)) hyz
    exact smul_right_injective E2 hr.ne' (add_left_cancel this)
  · rw [image_comp, ha2]
    have e : φ '' ball z0 ρ = Inn w S \ φ '' (closedBall 0 1 \ ball z0 ρ) := by
      rw [← h3]; ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨z, hB0 (ball_subset_closedBall hz), rfl⟩, ?_⟩
        rintro ⟨z', hz', h⟩
        exact hz'.2 (h1.2.1 hz'.1 (ha3 (ball_subset_closedBall hz)) h ▸ hz)
      · rintro ⟨⟨z, hz, rfl⟩, h⟩
        by_contra hc
        exact h ⟨z, ⟨ball_subset_closedBall hz, fun h' => hc ⟨z, h', rfl⟩⟩, rfl⟩
    rw [e]
    exact (P.innO s1.cpt).sdiff (((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn (h1.1.mono diff_subset)).isClosed
  · rw [image_comp]
    refine (image_mono (ha1.image_subset.trans ha3)).trans ?_
    rw [h1.2.2]; exact hS.trans (ball_subset_ball (min_le_left _ _))
end P2

/-- a mirror is a surface near a mirror point -/
theorem mchart {Ω V : Set E3} {g : E3 → E3} {x0 : E3} (h : Oq 2 Ω g) (hx : x0 ∈ Fx Ω g) (hm : ¬ NMr Ω g x0) (hV : IsOpen V) (hxV : x0 ∈ V) :
    ∃ χ : E2 → E3, ContinuousOn χ (closedBall 0 1) ∧ InjOn χ (closedBall 0 1) ∧ χ 0 = x0 ∧ χ '' closedBall 0 1 ⊆ Fx Ω g ∩ V ∧
      ∃ V', IsOpen V' ∧ χ '' ball 0 1 = Fx Ω g ∩ V' := by
  obtain ⟨W, hW, hWV, hWO, hx0, θ, U, U1, w, P, hxU⟩ := mirPl h hx hm hV hxV
  obtain ⟨i1, i2, i3⟩ := instF h.oc hW hWO
  obtain ⟨φ, h1, h2, h3, h4, -⟩ := cht P hxU one_pos
  obtain ⟨V', hV', h5⟩ := isOpen_induced_iff.1 h4
  refine ⟨Subtype.val ∘ φ, continuous_subtype_val.comp_continuousOn h1, Subtype.val_injective.comp_injOn h2, by simp [h3], ?_, W ∩ V', hW.inter hV', ?_⟩
  · rintro _ ⟨z, -, rfl⟩; exact ⟨(φ z).2.1, hWV (φ z).2.2⟩
  · rw [image_comp, ← h5, Subtype.image_preimage_coe, inter_assoc]
end SL

open Set Metric Topology Filter SL

theorem OMA.solution : OMA.R_mo_420360_R1.H1 := by
  constructor
  · intro E U g x hU hc hm hg hi hne hx hgx h
    have ho : Oq 2 U g := ⟨⟨hU, hm, hg, hi⟩, hc, hne⟩
    have hmir : ¬ NMr U g x := by
      rintro ⟨_, hn⟩
      obtain ⟨V, hV, h⟩ := h
      obtain ⟨W, hWV, hW, hxW⟩ := _root_.mem_nhds_iff.1 hV
      obtain ⟨O, H, hs, hp⟩ := hn W hW hxW
      apply h O H.o H.con H.mem (subset_inter H.sub (hs.trans hWV)) H.cpt H.inv
      have he : {z ∈ O | g z ≠ z} = O \ Fx U g := by
        ext z
        exact ⟨fun hz ↦ ⟨hz.1, fun h' ↦ hz.2 h'.2⟩,
          fun hz ↦ ⟨hz.1, fun h' ↦ hz.2 ⟨H.subO hz.1, h'⟩⟩⟩
      rwa [he]
    obtain ⟨f, hf, hf', hf0, _, W, hW, he⟩ := mchart ho ⟨hx, hgx⟩ hmir hU hx
    exact ⟨f, hf, hf', hf0, W, hW, he⟩
  · intro D F A C r hr
    obtain ⟨t, s, w, hrs, P⟩ := plane hr
    refine ⟨t, s, w, hrs, P.w1, P.z0, fun K hK hc ↦ ?_⟩
    refine ⟨fun z hz ↦ con_iff.1 (P.far K hc hK z hz), P.coc K hc hK, ?_, ?_⟩
    · intro a b ha hb
      exact con_iff.symm.trans (P.sep K hc hK a b ha hb)
    · intro p q I J hi hj he hk
      obtain ⟨a, b, ha, hb, h⟩ := P.jor K ⟨p, q, I, J, hi, hj, he, hk⟩ hK
      exact ⟨a, b, ha, hb, mt con_iff.2 h⟩
