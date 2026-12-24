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

abbrev E2 := Fin 2 → ℝ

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

section
variable {X : Type*} [MetricSpace X] {A B V : Set X} {x y : X}

theorem Arc.hit (h : Arc A x y) (hB : IsClosed B) (hy : y ∈ B) (hx : x ∉ B) : ∃ m ∈ B, m ≠ x ∧ ∃ A1 ⊆ A, Arc A1 x m ∧ A1 ∩ B = {m} := by
  obtain ⟨γ, a, b, hab, h1, h2, rfl, rfl, rfl⟩ := h
  have hT : IsCompact (Icc a b ∩ γ ⁻¹' B) := isCompact_Icc.of_isClosed_subset (h1.preimage_isClosed_of_isClosed isClosed_Icc hB) inter_subset_left
  obtain ⟨r, ⟨hr, hr'⟩, h3⟩ := hT.exists_isLeast ⟨b, ⟨hab.le, le_rfl⟩, hy⟩
  have h4 : a < r := lt_of_le_of_ne hr.1 (by rintro rfl; exact hx hr')
  refine ⟨γ r, hr', fun h => h4.ne' (h2 hr ⟨le_rfl, hab.le⟩ h), _, image_mono (Icc_subset_Icc_right hr.2), sub_arc h1 h2 le_rfl h4 hr.2, ?_⟩
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨r, ⟨h4.le, le_rfl⟩, rfl⟩, hr'⟩)
  rintro _ ⟨⟨s, hs, rfl⟩, hs'⟩
  rw [mem_singleton_iff, le_antisymm hs.2 (h3 ⟨⟨hs.1, hs.2.trans hr.2⟩, hs'⟩)]

variable [LocallyConnectedSpace X] [PolishSpace X]

theorem arcO (hV : IsOpen V) (hc : IsPreconnected V) (hx : x ∈ V) (hy : y ∈ V) (h : x ≠ y) : ∃ A ⊆ V, Arc A x y := by
  obtain ⟨E, h1, h2⟩ := arcV hV hc (subset_closure hx) (subset_closure hy) h (lp_int hV hx) (lp_int hV hy)
  exact ⟨E, h2.trans (union_subset le_rfl (by rintro z (rfl | rfl) <;> assumption)), h1⟩
end

section
variable {p : ℕ} {Ω W : Set E3} {g : E3 → E3}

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
end
end SL

namespace SL
open Set Metric Topology

theorem ccon {E T : Type*} [MetricSpace E] {K : Set E} (hK : IsPreconnected K) {w : E → T} {ε : ℝ} (he : 0 < ε)
    (h : ∀ s ∈ K, ∀ t ∈ K, dist s t < ε → w s = w t) {s t : E} (hs : s ∈ K) (ht : t ∈ K) : w s = w t := by
  letI : TopologicalSpace T := ⊥
  haveI : DiscreteTopology T := ⟨rfl⟩
  refine hK.constant (f := w) (fun z hz => ?_) hs ht
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z he)] with y hy hy'
  exact h y hy z hz hy'

variable {p : ℕ} {Ω : Set E3} {g : E3 → E3}

theorem extW {R : Type*} [CommRing R] {F O J : Set E3} (hF : IsCompact F) (hO : IsOpen O) (hv : Van R 2 F O) (hJ : IsClosed J)
    (hJF : J ⊆ F) {θ : Mo R J 2} (h0 : θ ∈ Wo R J O 2) (hd : dM θ = 0) : ∃ y ∈ Wo R F O 2, dM y = 0 ∧ rsM hJF y = θ := by
  obtain ⟨y, y1, y2, y3, y4⟩ := exti (Ac_id hF) (p := 1) (fun x _ => rfl) one_pos hJF (fun _ _ => rfl) hO h0 hd
  obtain ⟨v, v1, v2⟩ := hv _ (hO.sdiff hJ) sdiff_subset _ y4 (d_d y)
  exact ⟨y - v, Submodule.sub_mem _ y1 (Wo_mono sdiff_subset v1), by rw [d_sub, v2, sub_self],
    by rw [rs_sub, y3, rs_off hJF v1 disjoint_sdiff_left, sub_zero]⟩

/-- no triods in the fixed set at a point without reflection -/
theorem notri [hpp : Fact p.Prime] (h : Oq p Ω g) {y : E3} (hy : NMr Ω g y) {B : Fin 3 → Set E3} {e : Fin 3 → E3}
    (hB : ∀ i, Arc (B i) y (e i)) (hs : ∀ i, B i ⊆ Fx Ω g) (hd : ∀ i j, i ≠ j → B i ∩ B j ⊆ {y}) : False := by
  classical
  have hV : IsOpen {z : E3 | ∀ i, z ≠ e i} := by
    rw [ofPred_forall]; exact isOpen_iInter_of_finite fun i => isOpen_ne
  obtain ⟨O2, O0, N2, N0, c02, h02, hR⟩ := rank1 h.oc hy.1 hV (fun i => (hB i).ne)
  obtain ⟨O', o1, o2, o3, hv⟩ := nmr_van h hy N2
  have h1 : ∀ i, ∃ m ∈ O2ᶜ, m ≠ y ∧ ∃ A1 ⊆ B i, Arc A1 y m ∧ A1 ∩ O2ᶜ = {m} := fun i =>
    (hB i).hit N2.o.isClosed_compl (fun hh => c02 (subset_closure hh) i rfl) (fun hh => hh N2.mem)
  choose m hm hmy A hAB hA hAm using h1
  have hAc : ∀ i, A i ⊆ closure O2 := fun i => (hA i).int.2.2.trans (closure_mono fun z hz => by
    by_contra hh
    exact hz.2 (Or.inr (hAm i ▸ ⟨hz.1, hh⟩ : z ∈ ({m i} : Set E3))))
  have hAd : ∀ i j, i ≠ j → ∀ z, z ∈ A i → z ∈ A j → z = y := fun i j hij z hz hz' => hd i j hij ⟨hAB i hz, hAB j hz'⟩
  set G : Set E3 := ⋃ i, A i with hG
  have hGc : IsCompact G := isCompact_iUnion fun i => (hA i).cpt
  have hGF : G ⊆ Fx Ω g ∩ closure O2 := iUnion_subset fun i => subset_inter ((hAB i).trans (hs i)) (hAc i)
  have hAG : ∀ i, A i ⊆ G := fun i => subset_iUnion A i
  have hWo : IsOpen (O' ∩ O0) := o1.inter N0.o
  let χ : Fin 3 → E3 → ZMod p := fun i z => if z ∈ A i ∧ z ≠ y then 1 else 0
  have hχ : ∀ i, ∀ z ∈ G, z ≠ y → ∃ ε > 0, ∀ t ∈ G, dist t z < ε → χ i t = χ i z := by
    intro i z hz hzy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    have hcl : IsClosed (⋃ k, if k = j then ({y} : Set E3) else A k ∪ {y}) := isClosed_iUnion_of_finite fun k => by
      split_ifs
      · exact isClosed_singleton
      · exact (hA k).cpt.isClosed.union isClosed_singleton
    have hzn : z ∉ ⋃ k, if k = j then ({y} : Set E3) else A k ∪ {y} := by
      intro hh
      obtain ⟨k, hk⟩ := mem_iUnion.1 hh
      split_ifs at hk with h1
      · exact hzy hk
      · rcases hk with hk | hk
        exacts [hzy (hAd k j h1 z hk hj), hzy hk]
    obtain ⟨ε, he, hε⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z hzn
    refine ⟨ε, he, fun t ht htz => ?_⟩
    have h2 := hε (mem_ball.2 htz)
    have hty : t ≠ y := by
      rintro rfl
      refine h2 (mem_iUnion.2 ⟨j, ?_⟩)
      rw [if_pos rfl]; rfl
    have h3 : ∀ k, k ≠ j → t ∉ A k := fun k hk htk => h2 (mem_iUnion.2 ⟨k, by rw [if_neg hk]; exact Or.inl htk⟩)
    have h4 : t ∈ A j := by
      obtain ⟨k, hk⟩ := mem_iUnion.1 ht
      by_cases hkj : k = j
      · exact hkj ▸ hk
      · exact absurd hk (h3 k hkj)
    by_cases hij : i = j
    · subst hij; simp [χ, h4, hj, hty, hzy]
    · have : z ∉ A i := fun hh => hzy (hAd i j hij z hh hj)
      simp [χ, h3 i hij, this]
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hWo.mem_nhds ⟨o2, N0.mem⟩)
  have hx : ∀ i, cl G 2 (dd (pt (χ i))) ∈ Wo (ZMod p) G (O' ∩ O0) 2 := by
    intro i
    obtain ⟨ε, he, hε⟩ := lcu (hGc.diff isOpen_ball) (χ i) (K := G \ ball y r) fun z hz => by
      obtain ⟨ε, he, hh⟩ := hχ i z hz.1 (by rintro rfl; exact hz.2 (mem_ball_self hr))
      exact ⟨ε, he, fun t ht => hh t ht.1⟩
    have h1 : cl G 2 (dd (pt (χ i))) = cl G 2 (fun l => if ∃ z ∈ l, z ∈ closedBall y r then dd (pt (χ i)) l else 0) := by
      refine cl_eq.2 ⟨ε, he, fun l hl hs => ?_⟩
      obtain ⟨s, t, rfl⟩ := List.length_eq_two.1 hl
      show _ = if _ then _ else _
      split_ifs with hh
      · rfl
      · push Not at hh
        have h1 : s ∈ G \ ball y r := ⟨hs.1 s (by simp), fun h' => hh s (by simp) (ball_subset_closedBall h')⟩
        have h2 : t ∈ G \ ball y r := ⟨hs.1 t (by simp), fun h' => hh t (by simp) (ball_subset_closedBall h')⟩
        rw [dd_pt, hε s h1 t h2 (hs.2 s (by simp) t (by simp)), sub_self]
    rw [h1]
    refine Wo_mk ⟨closedBall y r, isCompact_closedBall y r, hrW, fun l _ hl => ?_⟩
    by_contra hh
    exact hl (if_neg hh)
  have hvW : Van (ZMod p) 2 (Fx Ω g ∩ closure O2) (O' ∩ O0) := fun W a b => hv W a (b.trans inter_subset_left)
  have hc0 : ∀ i, dM (cl G 2 (dd (pt (χ i)))) = 0 := fun i => by rw [← dM_cl, d_d]
  have hFc : IsCompact (Fx Ω g ∩ closure O2) := (N2.st h.oc).Fk
  choose f hf1 hf2 hf3 using fun i => extW hFc hWo hvW hGc.isClosed hGF (hx i) (hc0 i)
  obtain ⟨b1, b2, hb, q, hq, hdq⟩ := hR (f 0) (Wo_mono inter_subset_right (hf1 0)) (f 1) (Wo_mono inter_subset_right (hf1 1)) (hf2 0) (hf2 1)
  obtain ⟨u, hu⟩ := pt_surj (rsM hGF q)
  have hum : ∀ i, u (m i) = 0 := by
    intro i
    obtain ⟨f', hf', hfe⟩ := Wo_rs hGF hq
    have h1 := cl1 (hu.trans hfe.symm) (hAG i (hA i).r)
    obtain ⟨C, _, hC, hC'⟩ := hf'
    have h2 : f' [m i] = 0 := by
      by_contra hh
      obtain ⟨z, hz, hz'⟩ := hC' _ hh
      rw [List.mem_singleton] at hz
      exact hm i (hz ▸ hC hz')
    simpa [pt, h2] using h1
  have hE : cl G 2 (b1 • dd (pt (χ 0)) + b2 • dd (pt (χ 1))) = cl G 2 (dd (pt u)) := by
    rw [← dM_cl, hu, ← rs_d, hdq, rs_add, rs_smul, rs_smul, hf3, hf3, cl_add, cl_smul, cl_smul]
  obtain ⟨ε, he, hε⟩ := (pt_Eqv u _).1 (cl_eq.1 hE)
  let v : E3 → ZMod p := fun z => u z - b1 * χ 0 z - b2 * χ 1 z
  have hv1 : ∀ i, v (m i) = v y := fun i => ccon (hA i).con he (fun s hs t ht hst => by
    have h1 := hε s (hAG i hs) t (hAG i ht) hst
    simp only [Pi.add_apply, Pi.smul_apply, dd_pt, smul_eq_mul] at h1
    simp only [v]; linear_combination h1) (hA i).r (hA i).l
  have hχy : ∀ i, χ i y = 0 := fun i => by simp [χ]
  have hχ1 : ∀ i, χ i (m i) = 1 := fun i => by simp [χ, (hA i).r, hmy i]
  have hχ0 : ∀ i j, i ≠ j → χ i (m j) = 0 := fun i j hij => if_neg fun hh => hh.2 (hAd i j hij _ hh.1 (hA j).r)
  have e2 := hv1 2
  have e0 := hv1 0
  have e1 := hv1 1
  simp only [v, hum, hχy, hχ0 0 2 (by decide), hχ0 1 2 (by decide), hχ1, hχ0 1 0 (by decide), hχ0 0 1 (by decide)] at e0 e1 e2
  exact hb ⟨by linear_combination e2 - e0, by linear_combination e2 - e1⟩

theorem tri3 [hpp : Fact p.Prime] (h : Oq p Ω g) {y a b c : E3} (hy : NMr Ω g y) {A B C : Set E3} (hA : Arc A y a) (hB : Arc B y b)
    (hC : Arc C y c) (sA : A ⊆ Fx Ω g) (sB : B ⊆ Fx Ω g) (sC : C ⊆ Fx Ω g) (h1 : A ∩ B ⊆ {y}) (h2 : A ∩ C ⊆ {y}) (h3 : B ∩ C ⊆ {y}) : False :=
  notri h hy (B := ![A, B, C]) (e := ![a, b, c]) (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun i j hij => by
      have h1' : B ∩ A ⊆ {y} := by rwa [inter_comm]
      have h2' : C ∩ A ⊆ {y} := by rwa [inter_comm]
      have h3' : C ∩ B ⊆ {y} := by rwa [inter_comm]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption)

theorem splt [hpp : Fact p.Prime] (h : Oq p Ω g) {x a m c : E3} {A C : Set E3} (hA : Arc A x a) (hm : m ∈ A) (h1 : m ≠ x) (h2 : m ≠ a)
    (hC : Arc C m c) (hAC : A ∩ C ⊆ {m}) (sA : A ⊆ Fx Ω g) (sC : C ⊆ Fx Ω g) (hy : NMr Ω g m) : False := by
  obtain ⟨A1, A2, a1, a2, a3, a4⟩ := hA.split hm h1 h2
  have s1 : A1 ⊆ A := a3 ▸ subset_union_left
  have s2 : A2 ⊆ A := a3 ▸ subset_union_right
  exact tri3 h hy a1.symm a2 hC (s1.trans sA) (s2.trans sA) sC a4.le ((inter_subset_inter_left _ s1).trans hAC)
    ((inter_subset_inter_left _ s2).trans hAC)

/-- points of the fixed set near `x0` are joined to `x0` by small arcs -/
theorem arcnb [hpp : Fact p.Prime] (h : Oc p Ω g) {x0 : E3} (hx : x0 ∈ Fx Ω g) {V : Set E3} (hV : IsOpen V) (hxV : x0 ∈ V) :
    ∃ V', IsOpen V' ∧ x0 ∈ V' ∧ V' ⊆ V ∧ ∀ y ∈ Fx Ω g ∩ V', y ≠ x0 → ∃ A ⊆ Fx Ω g ∩ V, Arc A y x0 := by
  obtain ⟨i1, i2, i3⟩ := instF h (hV.inter h.o) inter_subset_right
  let x' : ↥(Fx Ω g ∩ (V ∩ Ω)) := ⟨x0, hx, hxV, hx.1⟩
  obtain ⟨V', h1, h2⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := x'))
  refine ⟨V' ∩ (V ∩ Ω), h1.inter (hV.inter h.o), ⟨?_, hxV, hx.1⟩, fun z hz => hz.2.1, fun y hy hne => ?_⟩
  · have : x' ∈ Subtype.val ⁻¹' V' := h2 ▸ mem_connectedComponent
    exact this
  · let y' : ↥(Fx Ω g ∩ (V ∩ Ω)) := ⟨y, hy.1, hy.2.2⟩
    have hy' : y' ∈ connectedComponent x' := h2 ▸ (show y' ∈ Subtype.val ⁻¹' V' from hy.2.1)
    obtain ⟨A, a1, a2⟩ := arcO (isOpen_connectedComponent (x := x')) isPreconnected_connectedComponent hy' mem_connectedComponent
      (fun hh => hne (congrArg Subtype.val hh))
    exact ⟨Subtype.val '' A, by rintro _ ⟨z, _, rfl⟩; exact ⟨z.2.1, z.2.2.1⟩, a2.img continuous_subtype_val.continuousOn Subtype.val_injective.injOn⟩

theorem hitnb [hpp : Fact p.Prime] (h : Oc p Ω g) {x0 : E3} (hx : x0 ∈ Fx Ω g) {V : Set E3} (hV : IsOpen V) (hxV : x0 ∈ V)
    {B : Set E3} (hB : IsClosed B) (hxB : x0 ∈ B) :
    ∃ V', IsOpen V' ∧ x0 ∈ V' ∧ V' ⊆ V ∧ ∀ y ∈ Fx Ω g ∩ V', y ∉ B → ∃ m ∈ B, ∃ A ⊆ Fx Ω g ∩ V, Arc A m y ∧ B ∩ A ⊆ {m} := by
  obtain ⟨V', h1, h2, h3, h4⟩ := arcnb h hx hV hxV
  refine ⟨V', h1, h2, h3, fun y hy hyB => ?_⟩
  obtain ⟨A, a1, a2⟩ := h4 y hy (by rintro rfl; exact hyB hxB)
  obtain ⟨m, hm, _, A1, b1, b2, b3⟩ := a2.hit hB hxB hyB
  exact ⟨m, hm, A1, b1.trans a1, b2.symm, by rw [inter_comm]; exact b3.le⟩

/-- `X` is a finite star at `x` inside `V` -/
def Star {E : Type*} [MetricSpace E] (X : Set E) (x : E) (V V' : Set E) (L : Set (Set E)) : Prop :=
  IsOpen V' ∧ x ∈ V' ∧ V' ⊆ V ∧ L.Finite ∧ (∀ A ∈ L, A ⊆ X ∩ V ∧ ∃ e, Arc A x e) ∧ (∀ A ∈ L, ∀ B ∈ L, A ≠ B → A ∩ B ⊆ {x}) ∧
    ∀ z ∈ X ∩ V', z = x ∨ ∃ A ∈ L, z ∈ A

theorem nstar [hpp : Fact p.Prime] (h : Oq p Ω g) {x0 : E3} (hx : NMr Ω g x0) {V : Set E3} (hV : IsOpen V) (hxV : x0 ∈ V) :
    ∃ V' L, Star (Fx Ω g) x0 V V' L := by
  obtain ⟨O, N, hO⟩ := nmr_open h hx
  have hW : IsOpen (V ∩ O) := hV.inter N.o
  have hxW : x0 ∈ V ∩ O := ⟨hxV, N.mem⟩
  by_cases h0 : ∃ V', IsOpen V' ∧ x0 ∈ V' ∧ ∀ z ∈ Fx Ω g ∩ V', z = x0
  · obtain ⟨V', a, b, c⟩ := h0
    exact ⟨V' ∩ V, ∅, a.inter hV, ⟨b, hxV⟩, inter_subset_right, finite_empty, by simp, by simp, fun z hz => Or.inl (c z ⟨hz.1, hz.2.1⟩)⟩
  push Not at h0
  obtain ⟨V1, a1, a2, a3, a4⟩ := arcnb h.oc hx.1 hW hxW
  obtain ⟨y1, hy1, hy1x⟩ := h0 V1 a1 a2
  obtain ⟨A, hA, hAa⟩ := a4 y1 hy1 hy1x
  replace hAa := hAa.symm
  obtain ⟨V2, b1, b2, b3, b4⟩ := hitnb h.oc hx.1 (hW.inter (isOpen_ne (x := y1))) ⟨hxW, hy1x.symm⟩ hAa.cpt.isClosed hAa.l
  by_cases h1 : ∃ V', IsOpen V' ∧ x0 ∈ V' ∧ ∀ z ∈ Fx Ω g ∩ V', z ∈ A
  · obtain ⟨V', a, b, c⟩ := h1
    refine ⟨V' ∩ V, {A}, a.inter hV, ⟨b, hxV⟩, inter_subset_right, finite_singleton A, ?_, ?_, fun z hz => Or.inr ⟨A, rfl, c z ⟨hz.1, hz.2.1⟩⟩⟩
    · rintro _ rfl; exact ⟨fun z hz => ⟨(hA hz).1, (hA hz).2.1⟩, y1, hAa⟩
    · rintro _ rfl _ rfl hh; exact absurd rfl hh
  push Not at h1
  obtain ⟨z, hz, hzA⟩ := h1 V2 b1 b2
  obtain ⟨m, hm, B, c1, c2, c3⟩ := b4 z hz hzA
  have hmx : m = x0 := by
    by_contra hmx
    exact splt h hAa hm hmx (c1 c2.l).2.2 c2 c3 (hA.trans inter_subset_left) (c1.trans inter_subset_left)
      (hO m ⟨(c1 c2.l).1, (c1 c2.l).2.1.2⟩)
  subst hmx
  have hzx : z ≠ m := c2.ne.symm
  obtain ⟨V3, d1, d2, d3, d4⟩ := hitnb h.oc hx.1 ((hW.inter (isOpen_ne (x := y1))).inter (isOpen_ne (x := z)))
    ⟨⟨hxW, hy1x.symm⟩, hzx.symm⟩ (hAa.cpt.union c2.cpt).isClosed (Or.inl hAa.l)
  refine ⟨V3, {A, B}, d1, d2, fun t ht => (d3 ht).1.1.1, (finite_singleton B).insert A, ?_, ?_, fun t ht => ?_⟩
  · rintro _ (rfl | rfl)
    · exact ⟨fun z hz => ⟨(hA hz).1, (hA hz).2.1⟩, y1, hAa⟩
    · exact ⟨fun z hz => ⟨(c1 hz).1, (c1 hz).2.1.1⟩, z, c2⟩
  · rintro _ (rfl | rfl) _ (rfl | rfl) hh
    · exact absurd rfl hh
    · exact c3
    · rw [inter_comm]; exact c3
    · exact absurd rfl hh
  · right
    by_contra hh
    have htAB : t ∉ A ∪ B := by
      rintro (h' | h')
      exacts [hh ⟨A, Or.inl rfl, h'⟩, hh ⟨B, Or.inr rfl, h'⟩]
    obtain ⟨n, hn, C, e1, e2, e3⟩ := d4 t ht htAB
    have e4 : A ∩ C ⊆ {n} := (inter_subset_inter_left _ subset_union_left).trans e3
    have e5 : B ∩ C ⊆ {n} := (inter_subset_inter_left _ subset_union_right).trans e3
    have hsA := hA.trans inter_subset_left
    have hsB := c1.trans inter_subset_left
    have hsC := e1.trans inter_subset_left
    by_cases hnx : n = m
    · subst hnx
      exact tri3 h hx hAa c2 e2 hsA hsB hsC c3 e4 e5
    · have hnn := hO n ⟨(e1 e2.l).1, (e1 e2.l).2.1.1.2⟩
      rcases hn with hn | hn
      · exact splt h hAa hn hnx (e1 e2.l).2.1.2 e2 e4 hsA hsC hnn
      · exact splt h c2 hn hnx (e1 e2.l).2.2 e2 e5 hsB hsC hnn

end SL

namespace SL
open Set Metric Topology

/-- a group acting effectively on an open connected set -/
structure Ga {L : Type*} [Group L] (Ω : Set E3) (ρ : L → E3 → E3) : Prop where
  o : IsOpen Ω
  con : IsPreconnected Ω
  one : ∀ x ∈ Ω, ρ 1 x = x
  mul : ∀ a b, ∀ x ∈ Ω, ρ (a * b) x = ρ a (ρ b x)
  maps : ∀ a, MapsTo (ρ a) Ω Ω
  cont : ∀ a, ContinuousOn (ρ a) Ω
  eff : ∀ a, a ≠ 1 → ∃ x ∈ Ω, ρ a x ≠ x

variable {L : Type*} [Group L] {Ω : Set E3} {ρ : L → E3 → E3} {x : E3}

theorem Ga.sub (G : Ga Ω ρ) (H : Subgroup L) : Ga Ω (fun h : H => ρ h) :=
  ⟨G.o, G.con, G.one, fun a b => G.mul a b, fun a => G.maps a, fun a => G.cont a, fun a ha => G.eff a (by simpa using ha)⟩

theorem Ga.iter (G : Ga Ω ρ) (a : L) (n : ℕ) : ∀ x ∈ Ω, (ρ a)^[n] x = ρ (a ^ n) x := by
  induction n with
  | zero => intro x hx; simp [G.one x hx]
  | succ n ih => intro x hx; rw [Function.iterate_succ_apply', ih x hx, pow_succ', G.mul _ _ x hx]

theorem Ga.inv (G : Ga Ω ρ) (a : L) (hx : x ∈ Ω) : ρ a⁻¹ (ρ a x) = x := by rw [← G.mul _ _ x hx, inv_mul_cancel, G.one x hx]

theorem Ga.oc (G : Ga Ω ρ) {a : L} {p : ℕ} (ha : a ^ p = 1) : Oc p Ω (ρ a) :=
  ⟨G.o, G.maps a, G.cont a, fun x hx => by rw [G.iter a p x hx, ha, G.one x hx]⟩

theorem Ga.oq (G : Ga Ω ρ) {a : L} {p : ℕ} (hp : p.Prime) (ha : orderOf a = p) : Oq p Ω (ρ a) :=
  ⟨G.oc (ha ▸ pow_orderOf_eq_one a), G.con, G.eff a (by rintro rfl; rw [orderOf_one] at ha; exact hp.one_lt.ne ha)⟩

/-- small invariant neighbourhoods of a common fixed point -/
theorem Ga.nb [Finite L] (G : Ga Ω ρ) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x) {V : Set E3} (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ O, closure O ⊆ V ∧ ∀ a, Nb Ω (ρ a) x O := by
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hV.inter G.o).mem_nhds ⟨hxV, hx⟩)
  set U : Set E3 := ⋂ a, Ω ∩ ρ a ⁻¹' ball x r with hU
  have hUo : IsOpen U := isOpen_iInter_of_finite fun a => (G.cont a).isOpen_inter_preimage G.o isOpen_ball
  have hxU : x ∈ U := mem_iInter.2 fun a => ⟨hx, by rw [mem_preimage, hf]; exact mem_ball_self hr⟩
  have hUb : U ⊆ ball x r := fun z hz => by
    have := mem_iInter.1 hz 1
    have h2 : ρ 1 z ∈ ball x r := this.2
    rwa [G.one z this.1] at h2
  have hUi : ∀ a, MapsTo (ρ a) U U := fun a z hz => mem_iInter.2 fun b => by
    have h1 := mem_iInter.1 hz (b * a)
    exact ⟨G.maps a h1.1, by rw [mem_preimage, ← G.mul _ _ z h1.1]; exact h1.2⟩
  have hUΩ : U ⊆ Ω := fun z hz => (mem_iInter.1 hz 1).1
  have hcl : closure (connectedComponentIn U x) ⊆ closedBall x r :=
    closure_minimal ((connectedComponentIn_subset U x).trans (hUb.trans ball_subset_closedBall)) isClosed_closedBall
  have hi : ∀ a, MapsTo (ρ a) (connectedComponentIn U x) (connectedComponentIn U x) := fun a z hz => by
    have h1 : ρ a '' connectedComponentIn U x ⊆ connectedComponentIn U x := by
      refine (isPreconnected_connectedComponentIn.image _ ((G.cont a).mono ((connectedComponentIn_subset U x).trans hUΩ))).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hxU, hf a⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hUi a (connectedComponentIn_subset U x ht)
    exact h1 ⟨z, hz, rfl⟩
  refine ⟨connectedComponentIn U x, fun z hz => (hrV (hcl hz)).1, fun a => ⟨hUo.connectedComponentIn, isPreconnected_connectedComponentIn,
    mem_connectedComponentIn hxU, (isCompact_closedBall x r).of_isClosed_subset isClosed_closure hcl, fun z hz => (hrV (hcl hz)).2,
    fun z hz => ⟨fun h => ?_, fun h => hi a h⟩⟩⟩
  have := hi a⁻¹ h
  rwa [G.inv a hz] at this

/-- the fold map of a mirror -/
theorem fold {A O C : Set E3} {r : E3 → E3} (hA : Ac A r) (hAO : A ⊆ O) (hop : ∀ z ∈ A, r (r z) = z) (hC : IsOpen C) (hd : ∀ z ∈ C, r z ∉ C)
    (hall : ∀ z ∈ O, z ∈ C ∨ r z ∈ C ∨ r z = z) {f : List E3 → ℤ} (hf : Cc C f) :
    ∃ φ : E3 → E3, ∃ hφ : Ac A φ, (∀ z, φ z = z ∨ φ z = r z) ∧ TM hφ (TM hA (cl A 4 f)) = 0 ∧ TM hφ (cl A 4 f) = cl A 4 f + TM hA (cl A 4 f) := by
  classical
  let φ : E3 → E3 := fun z => if r z ∈ C then r z else z
  have h1 : ∀ z, r z ∈ C → φ z = r z := fun z h => if_pos h
  have h2 : ∀ z, r z ∉ C → φ z = z := fun z h => if_neg h
  have h12 : ∀ z, φ z = z ∨ φ z = r z := fun z => by
    by_cases h : r z ∈ C
    exacts [Or.inr (h1 z h), Or.inl (h2 z h)]
  have hφ : Ac A φ := by
    refine ⟨hA.cpt, fun z hz => by rcases h12 z with h | h <;> rw [h]; exacts [hz, hA.maps hz], fun z hz => ?_⟩
    have hrz := hA.cont z hz
    rcases hall z (hAO hz) with h | h | h
    · refine (continuousWithinAt_id (s := A) (x := z)).congr_of_eventuallyEq ?_ (h2 z (hd z h))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hC.mem_nhds h)] with t ht
      exact h2 t (hd t ht)
    · refine hrz.congr_of_eventuallyEq ?_ (h1 z h)
      filter_upwards [hrz (hC.mem_nhds h)] with t ht
      exact h1 t ht
    · have hz' : φ z = z := by rcases h12 z with h' | h' <;> rw [h']; exact h
      rw [ContinuousWithinAt, hz']
      rw [ContinuousWithinAt, h] at hrz
      intro N hN
      show φ ⁻¹' N ∈ 𝓝[A] z
      filter_upwards [hrz hN, mem_nhdsWithin_of_mem_nhds hN] with t (ht : r t ∈ N) ht'
      show φ t ∈ N
      rcases h12 t with h' | h' <;> rw [h']
      exacts [ht', ht]
  obtain ⟨K, hK, hKC, hKf⟩ := hf
  refine ⟨φ, hφ, h12, ?_, ?_⟩
  · refine cl_zero.2 ⟨1, one_pos, fun l _ hs => ?_⟩
    show f ((l.map φ).map r) = 0
    by_contra hh
    obtain ⟨_, ht, htK⟩ := hKf _ hh
    simp only [List.map_map, List.mem_map, Function.comp] at ht
    obtain ⟨z, hz, rfl⟩ := ht
    by_cases h : r z ∈ C
    · rw [h1 z h] at htK; exact hd _ h (hKC htK)
    · rw [h2 z h] at htK; exact h (hKC htK)
  · obtain ⟨ε, he, hε⟩ := hK.exists_thickening_subset_open hC hKC
    obtain ⟨δ, hd0, hδ⟩ := hA.unif he
    refine cl_eq.2 ⟨min ε δ, lt_min he hd0, fun l _ hs => ?_⟩
    show f (l.map φ) = f l + f (l.map r)
    have hoff : ∀ m : List E3, (∀ z ∈ m, z ∉ C) → f m = 0 := fun m hm => by
      by_contra hh
      obtain ⟨z, hz, hzK⟩ := hKf _ hh
      exact hm z hz (hKC hzK)
    by_cases c1 : ∃ z ∈ l, z ∈ K
    · obtain ⟨z, hz, hzK⟩ := c1
      have hl : ∀ t ∈ l, t ∈ C := fun t ht => hε (mem_thickening_iff.2 ⟨z, hzK, (hs.2 t ht z hz).trans_le (min_le_left _ _)⟩)
      rw [hoff (l.map r) (by simpa using fun t ht => hd t (hl t ht)), add_zero]
      congr 1
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun t ht => h2 t (hd t (hl t ht))
    by_cases c2 : ∃ z ∈ l, r z ∈ K
    · obtain ⟨z, hz, hzK⟩ := c2
      have hl : ∀ t ∈ l, r t ∈ C := fun t ht => hε (mem_thickening_iff.2 ⟨r z, hzK,
        hδ t (hs.1 t ht) z (hs.1 z hz) ((hs.2 t ht z hz).trans_le (min_le_right _ _))⟩)
      rw [hoff l (fun t ht h => hd t h (hl t ht)), zero_add]
      congr 1
      exact List.map_congr_left fun t ht => h1 t (hl t ht)
    push Not at c1 c2
    have hK0 : ∀ m : List E3, (∀ z ∈ m, z ∉ K) → f m = 0 := fun m hm => by
      by_contra hh
      obtain ⟨z, hz, hzK⟩ := hKf _ hh
      exact hm z hz hzK
    rw [hK0 l c1, hK0 (l.map r) (by simpa using c2), hK0 (l.map φ), add_zero]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro t ht
    rcases h12 t with h | h <;> rw [h]
    exacts [c1 t ht, c2 t ht]

/-- the orientation character of the stabilizer; reflections have sign `-1` -/
theorem Ga.sgn [Finite L] (G : Ga Ω ρ) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x) :
    ∃ n : L →* ℤ, ∀ r, orderOf r = 2 → ¬ NMr Ω (ρ r) x → n r = -1 := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : ∀ r : L, ∃ V, IsOpen V ∧ x ∈ V ∧ (orderOf r = 2 → ¬ NMr Ω (ρ r) x → ∀ O1, Nb Ω (ρ r) x O1 → O1 ⊆ V → ¬ IsPreconnected (O1 \ Fx Ω (ρ r))) := by
    intro r
    by_cases h : orderOf r = 2 ∧ ¬ NMr Ω (ρ r) x
    · obtain ⟨-, O, N, hO⟩ := mir (G.oq Nat.prime_two h.1) ⟨hx, hf r⟩ h.2
      exact ⟨O, N.o, N.mem, fun _ _ => hO x ⟨⟨hx, hf r⟩, N.mem⟩⟩
    · exact ⟨univ, isOpen_univ, trivial, fun a b => absurd ⟨a, b⟩ h⟩
  choose V v1 v2 v3 using h1
  obtain ⟨O2, c2, N2⟩ := G.nb hx hf (isOpen_iInter_of_finite v1) (mem_iInter.2 v2)
  obtain ⟨O1, c1, N1⟩ := G.nb hx hf (N2 1).o (N2 1).mem
  set A := closure O1 with hA
  have hAc : ∀ a, Ac A (ρ a) := fun a => (N1 a).ac (G.oc (pow_orderOf_eq_one a))
  have hOA : O1 ⊆ A := subset_closure
  have hAΩ : A ⊆ Ω := (N1 1).sub
  have hOi : ∀ a, ∀ z ∈ A, ρ a z ∈ O1 ↔ z ∈ O1 := fun a z hz => (N1 a).inv z (hAΩ hz)
  obtain ⟨a0, b0, hab, h2, h3⟩ := box_at (N1 1).o (N1 1).mem
  have hbO : Bx a0 b0 ⊆ O1 := (Bx_sub a0 b0).trans h3
  obtain ⟨w, w1, w2, w3, w4⟩ := H3 ℤ (N1 1).cpt hab (hbO.trans hOA)
  have hcon := (N1 1).con
  have hO1 := (N1 1).o
  have hT : ∀ a, ∀ (n : ℕ) (z : Mo ℤ A n), z ∈ Wo ℤ A O1 n → TM (hAc a) z ∈ Wo ℤ A O1 n := fun a n z hz =>
    Wo_T (hAc a) (fun t ht => (hOi a t ht).1) hz
  have hw : w ∈ Wo ℤ A O1 4 := Wo_mono hbO w1
  have h4 : ∀ a, ∃ n : ℤ, ∀ z ∈ Wo ℤ A O1 4, dM z = 0 → ∃ q ∈ Wo ℤ A O1 3, dM q = TM (hAc a) z - n • z := by
    intro a
    obtain ⟨n, y, y1, y2⟩ := w4 O1 hO1 hOA hcon hbO _ (hT a 4 w hw) (by rw [← T_d, w2, T_0])
    refine ⟨n, fun z hz hz' => ?_⟩
    obtain ⟨s, y', y1', y2'⟩ := w4 O1 hO1 hOA hcon hbO z hz hz'
    refine ⟨s • y + (TM (hAc a) y' - n • y'), Submodule.add_mem _ (Submodule.smul_mem _ _ y1)
      (Submodule.sub_mem _ (hT a 3 y' y1') (Submodule.smul_mem _ _ y1')), ?_⟩
    rw [d_add, d_smul, d_sub, d_smul, ← T_d, y2, y2', T_sub, T_smul]
    module
  choose n hn using h4
  have h5 : ∀ a m, (∃ q ∈ Wo ℤ A O1 3, dM q = TM (hAc a) w - m • w) → n a = m := by
    rintro a m ⟨q, q1, q2⟩
    obtain ⟨q', q1', q2'⟩ := hn a w hw w2
    have := w3 O1 hO1 hOA (n a - m) ⟨q - q', Submodule.sub_mem _ q1 q1', by rw [d_sub, q2, q2']; module⟩
    linarith
  have hmul : ∀ a b, TM (hAc (a * b)) w = TM (hAc b) (TM (hAc a) w) := by
    intro a b
    obtain ⟨f, rfl⟩ := cl_surj w
    refine cl_eq.2 ⟨1, one_pos, fun l _ hs => ?_⟩
    show f (l.map _) = f ((l.map _).map _)
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun t ht => G.mul a b t (hAΩ (hs.1 t ht))
  have n1 : n 1 = 1 := h5 1 1 ⟨0, Submodule.zero_mem _, by rw [T_fix (hAc 1) (fun t ht => G.one t (hAΩ ht)), d_0]; simp⟩
  have nm : ∀ a b, n (a * b) = n a * n b := by
    intro a b
    obtain ⟨q, q1, q2⟩ := hn a w hw w2
    obtain ⟨q', q1', q2'⟩ := hn b w hw w2
    refine h5 _ _ ⟨TM (hAc b) q + n a • q', Submodule.add_mem _ (hT b 3 q q1) (Submodule.smul_mem _ _ q1'), ?_⟩
    rw [hmul, d_add, d_smul, ← T_d, q2, q2', T_sub, T_smul]
    module
  refine ⟨⟨⟨n, n1⟩, nm⟩, fun r hr hrx => ?_⟩
  show n r = -1
  have hO2V : O2 ⊆ V r := (subset_closure.trans c2).trans (iInter_subset _ r)
  obtain ⟨-, C, D⟩ := Nb.sd (G.oc (hr ▸ pow_orderOf_eq_one r)) (N2 r) (N2 r) subset_closure (v3 r hr hrx O2 (N2 r) hO2V)
  obtain ⟨y, y1, y2⟩ := (G.oq Nat.prime_two hr).nd hx hO1 (N1 1).mem
  have hF : ∀ z ∈ O2, z ∈ C ∨ ρ r z ∈ C ∨ ρ r z = z := by
    intro z hz
    by_cases h : ρ r z = z
    · exact Or.inr (Or.inr h)
    · rcases (D.all z).1 ⟨hz, fun h' => h h'.1.2⟩ with h' | h'
      exacts [Or.inl h', Or.inr (Or.inl h'.2)]
  have hAO2 : A ⊆ O2 := c1
  obtain ⟨y', y1', y2'⟩ : ∃ y' ∈ O1, y' ∈ C := by
    rcases hF y (hAO2 (hOA y1)) with h | h | h
    · exact ⟨y, y1, h⟩
    · exact ⟨_, (hOi r y (hOA y1)).2 y1, h⟩
    · exact absurd ⟨hAΩ (hOA y1), h⟩ y2
  obtain ⟨a1, b1, hab', k2, k3⟩ := box_at (D.op.inter hO1) ⟨y2', y1'⟩
  have hbO' : Bx a1 b1 ⊆ C ∩ O1 := (Bx_sub a1 b1).trans k3
  obtain ⟨u, u1, u2, u3, -⟩ := H3 ℤ (N1 1).cpt hab' ((hbO'.trans inter_subset_right).trans hOA)
  have hu : u ∈ Wo ℤ A O1 4 := Wo_mono (hbO'.trans inter_subset_right) u1
  obtain ⟨q, q1, q2⟩ := hn r u hu u2
  obtain ⟨f, f1, rfl⟩ := Wo_mono (hbO'.trans inter_subset_left) u1
  have hop : ∀ z ∈ A, ρ r (ρ r z) = z := fun z hz => by
    rw [← G.mul _ _ z (hAΩ hz), ← pow_two, ← hr, pow_orderOf_eq_one, G.one z (hAΩ hz)]
  obtain ⟨φ, hφ, p1, p2, p3⟩ := fold (hAc r) hAO2 hop D.op D.dis hF f1
  have hq : TM hφ q ∈ Wo ℤ A O1 3 := Wo_T hφ (fun z hz h => by
    rcases p1 z with h' | h' <;> rw [h'] at h
    exacts [h, (hOi r z hz).1 h]) q1
  have e1 := congrArg (TM hφ) q2
  rw [T_sub, T_smul, p2, p3, T_d] at e1
  have e2 := u3 O1 hO1 hOA (-(n r * (1 + n r))) ⟨TM hφ q + n r • q, Submodule.add_mem _ hq (Submodule.smul_mem _ _ q1), by
    rw [d_add, d_smul, e1, q2]; module⟩
  have e3 : n r * n r = 1 := by rw [← nm, ← pow_two, ← hr, pow_orderOf_eq_one, n1]
  linarith

end SL

namespace SL
open Set Metric Topology Filter

theorem grp {G : Type*} [Group G] [Finite G] (P : G → Subgroup G) (h1 : ∀ a, a ≠ 1 → a ∈ P a)
    (h2 : ∀ a, a ≠ 1 → ∀ b ∈ P a, b ≠ 1 → P b = P a) (h3 : ∀ a, a ≠ 1 → ∀ c b, b ∈ P (c * a * c⁻¹) ↔ c⁻¹ * b * c ∈ P a)
    (h4 : ∀ a, a ≠ 1 → ∀ c, P (c * a * c⁻¹) = P a → c ∈ P a) : ∀ a, a ≠ 1 → P a = ⊤ := by
  classical
  haveI := Fintype.ofFinite G
  intro a0 ha0
  have hne : ∀ a c : G, a ≠ 1 → c * a * c⁻¹ ≠ 1 := fun a c h h' => h (by simpa using h')
  let X := {Q : Subgroup G // ∃ a, a ≠ 1 ∧ Q = P a}
  have hm : ∀ a, a ≠ 1 → ∀ c, (P a).map (MulAut.conj c).toMonoidHom = P (c * a * c⁻¹) := by
    intro a ha c
    ext b
    rw [h3 a ha, Subgroup.mem_map_equiv]
    simp [MulAut.conj_symm_apply]
  letI : MulAction G X :=
    { smul := fun c Q => ⟨Q.1.map (MulAut.conj c).toMonoidHom, by
        obtain ⟨a, ha, hQ⟩ := Q.2
        exact ⟨c * a * c⁻¹, hne a c ha, by rw [hQ, hm a ha]⟩⟩
      one_smul := fun Q => Subtype.ext (by
        show Q.1.map _ = Q.1
        ext b; rw [Subgroup.mem_map_equiv, map_one]; rfl)
      mul_smul := fun c d Q => Subtype.ext (by
        show Q.1.map _ = (Q.1.map _).map _
        ext b; rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, map_mul]; rfl) }
  have hs : ∀ (c : G) (Q : X), (c • Q).1 = Q.1.map (MulAut.conj c).toMonoidHom := fun _ _ => rfl
  haveI : Fintype X := Fintype.ofFinite X
  haveI : ∀ a : G, Fintype (MulAction.fixedBy X a) := fun a => Fintype.ofFinite _
  haveI : Fintype (Quotient (MulAction.orbitRel G X)) := Fintype.ofFinite _
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have f1 : ∀ c : G, c ≠ 1 → Fintype.card (MulAction.fixedBy X c) = 1 := by
    intro c hc
    refine Fintype.card_eq_one_iff.2 ⟨⟨⟨P c, c, hc, rfl⟩, Subtype.ext ?_⟩, ?_⟩
    · rw [hs, hm c hc]; simp
    · rintro ⟨⟨Q, a, ha, rfl⟩, hQ⟩
      have h5 : (P a).map (MulAut.conj c).toMonoidHom = P a := congrArg Subtype.val hQ
      rw [hm a ha] at h5
      exact Subtype.ext (Subtype.ext (h2 a ha c (h4 a ha c h5) hc).symm)
  have f0 : Fintype.card (MulAction.fixedBy X (1 : G)) = Fintype.card X :=
    Fintype.card_congr ((Equiv.setCongr (by ext; simp)).trans (Equiv.Set.univ X))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), f0, Finset.sum_congr rfl (fun c hc => f1 c (Finset.ne_of_mem_erase hc)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul, mul_one] at hb
  have h5 : Fintype.card X ≤ Fintype.card G - 1 := by
    have : Fintype.card {a : G // a ≠ 1} = Fintype.card G - 1 := by simp
    rw [← this]
    exact Fintype.card_le_of_surjective (fun a : {a : G // a ≠ 1} => (⟨P a, a, a.2, rfl⟩ : X)) (by rintro ⟨Q, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩)
  have h6 : 0 < Fintype.card G := Fintype.card_pos
  have h7 : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨⟨P a0, a0, ha0, rfl⟩⟩
  have h8 : Fintype.card X = 1 := by
    generalize Fintype.card (Quotient (MulAction.orbitRel G X)) = k at hb
    have : k = 1 := by
      rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k
        · omega
        · rfl
      · have := Nat.mul_le_mul_right (Fintype.card G) h
        omega
    subst this; omega
  obtain ⟨Q, hQ⟩ := Fintype.card_eq_one_iff.1 h8
  refine eq_top_iff.2 fun b _ => ?_
  by_cases hb1 : b = 1
  · rw [hb1]; exact one_mem _
  · have e1 := congrArg Subtype.val (hQ ⟨P b, b, hb1, rfl⟩)
    have e2 := congrArg Subtype.val (hQ ⟨P a0, a0, ha0, rfl⟩)
    have e3 : P b = P a0 := e1.trans e2.symm
    exact e3 ▸ h1 b hb1

section germs
variable {E : Type*} [MetricSpace E] {x e e' : E} {A R : Set E}

/-- equality of germs -/
def Ge (x : E) (A B : Set E) : Prop := ∀ᶠ z in 𝓝 x, (z ∈ A ↔ z ∈ B)

theorem Ge.symm {B : Set E} (h : Ge x A B) : Ge x B A := h.mono fun _ h => h.symm
theorem Ge.trans {B C : Set E} (h : Ge x A B) (h' : Ge x B C) : Ge x A C := by filter_upwards [h, h'] with z h h' using h.trans h'

/-- the inverse of a parametrization -/
theorem Arc.coord (h : Arc A x e) : ∃ φ : E → ℝ, ∃ c > 0, ContinuousOn φ A ∧ InjOn φ A ∧ φ x = 0 ∧ φ '' A = Icc 0 c := by
  obtain ⟨γ, a, b, hab, h1, h2, h3, h4, rfl⟩ := h
  have hg : ∀ t ∈ Icc a b, Function.invFunOn γ (Icc a b) (γ t) = t := fun t ht => h2.leftInvOn_invFunOn ht
  have hc := compact_inv isCompact_Icc h1 hg
  refine ⟨fun z => Function.invFunOn γ (Icc a b) z - a, b - a, by linarith, hc.sub continuousOn_const, ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    simp only [hg s hs, hg t ht, sub_left_inj] at hst
    rw [hst]
  · rw [← h3]; simp [hg a ⟨le_rfl, hab.le⟩]
  · ext s
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      simp only [hg t ht]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro hs
      have : s + a ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact ⟨γ (s + a), ⟨_, this, rfl⟩, by simp [hg _ this]⟩

theorem Arc.germ (hR : Arc R x e) (hA : Arc A x e') (h : ∀ᶠ z in 𝓝 x, z ∈ R → z ∈ A) : Ge x R A := by
  obtain ⟨φ, c, hc, p1, p2, p3, p4⟩ := hA.coord
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff_ball.1 h
  obtain ⟨y, y1, y2, R1, R2, r1, r2, r3, r4, r5⟩ := hR.near he
  have hR1 : R1 ⊆ A := fun z hz => hε z (r5 hz) (r3 ▸ Or.inl hz)
  have h1 : IsPreconnected (φ '' R1) := r1.con.image _ (p1.mono hR1)
  have h2 : 0 < φ y := by
    have h3 : φ y ∈ Icc 0 c := p4 ▸ mem_image_of_mem φ (hR1 r1.r)
    refine lt_of_le_of_ne h3.1 fun h' => y1 ?_
    exact p2 (hR1 r1.r) hA.l (by rw [← h', p3])
  have h3 : Icc 0 (φ y) ⊆ φ '' R1 := h1.ordConnected.out ⟨x, r1.l, p3⟩ ⟨y, r1.r, rfl⟩
  have h4 : ∀ᶠ z in 𝓝 x, z ∈ A → φ z < φ y := by
    have := (p1 x hA.l).eventually (gt_mem_nhds (by rw [p3]; exact h2))
    exact eventually_nhdsWithin_iff.1 this
  filter_upwards [h, h4] with z hz hz'
  refine ⟨hz, fun hzA => ?_⟩
  obtain ⟨t, ht, htz⟩ := h3 ⟨(p4 ▸ mem_image_of_mem φ hzA : φ z ∈ Icc 0 c).1, (hz' hzA).le⟩
  rw [← p2 (hR1 ht) hzA htz]
  exact r3 ▸ Or.inl ht

/-- an arc inside a star starts along one of its rays -/
theorem Star.ray {X V V' : Set E} {L : Set (Set E)} (S : Star X x V V' L) (hR : Arc R x e) (h : ∀ᶠ z in 𝓝 x, z ∈ R → z ∈ X) :
    ∃ A ∈ L, Ge x R A := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := S
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (s1.mem_nhds s2))
  obtain ⟨y, y1, y2, R1, R2, r1, r2, r3, r4, r5⟩ := hR.near he
  have h0 : ∀ z ∈ R1 \ {x, y}, ∃ A ∈ L, z ∈ A := fun z hz =>
    (s7 z ⟨(hε z (r5 hz.1)).1 (r3 ▸ Or.inl hz.1), (hε z (r5 hz.1)).2⟩).resolve_left fun h => hz.2 (Or.inl h)
  obtain ⟨i1, ⟨z0, hz0⟩, i3⟩ := r1.int
  obtain ⟨A, hA, hzA⟩ := h0 z0 hz0
  have hAc : ∀ B ∈ L, IsClosed B := fun B hB => (s5 B hB).2.choose_spec.cpt.isClosed
  have hsub : R1 \ {x, y} ⊆ A := by
    have hB : IsClosed (⋃ B ∈ L \ {A}, B) := (s4.sdiff).isClosed_biUnion fun B hB => hAc B hB.1
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 i1) A _ (hAc A hA) hB (fun z hz => by
      obtain ⟨B, hB, hz'⟩ := h0 z hz
      by_cases hBA : B = A
      · exact Or.inl (hBA ▸ hz')
      · exact Or.inr (mem_biUnion (show B ∈ L \ {A} from ⟨hB, hBA⟩) hz')) (by
      refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      obtain ⟨B, hB, hz'⟩ := mem_iUnion₂.1 hz.2.2
      exact hz.1.2 (Or.inl (s6 A hA B hB.1 (fun h => hB.2 h.symm) ⟨hz.2.1, hz'⟩))) with h' | h'
    · exact h'
    · obtain ⟨B, hB, hz'⟩ := mem_iUnion₂.1 (h' hz0)
      exact absurd (s6 A hA B hB.1 (fun h => hB.2 h.symm) ⟨hzA, hz'⟩) fun h => hz0.2 (Or.inl h)
  obtain ⟨-, eA, hAe⟩ := s5 A hA
  have hR1A : R1 ⊆ A := i3.trans (closure_minimal hsub (hAc A hA))
  refine ⟨A, hA, hR.germ hAe ?_⟩
  have h2 : x ∉ R2 := fun hx => y1 ((r4 ▸ ⟨r1.l, hx⟩ : x ∈ ({y} : Set E))).symm
  filter_upwards [r2.cpt.isClosed.isOpen_compl.mem_nhds h2] with z hz hzR
  rcases (r3 ▸ hzR : z ∈ R1 ∪ R2) with h | h
  exacts [hR1A h, absurd h hz]

theorem Star.uniq {X V V' : Set E} {L : Set (Set E)} (S : Star X x V V' L) {R' : Set E} (hR : Arc R x e) (hR' : Arc R' x e')
    (h : ∀ᶠ z in 𝓝 x, z ∈ R → z ∈ X) (h' : ∀ᶠ z in 𝓝 x, z ∈ R' → z ∈ X) (hf : ∃ᶠ z in 𝓝[≠] x, z ∈ R ∧ z ∈ R') : Ge x R R' := by
  obtain ⟨A, hA, h1⟩ := S.ray hR h
  obtain ⟨B, hB, h2⟩ := S.ray hR' h'
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := S
  obtain ⟨z, ⟨hz1, hz2⟩, hz3, hz4, hz5⟩ := (hf.and_eventually ((h1.filter_mono nhdsWithin_le_nhds).and
    ((h2.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
  have hAB : A = B := by
    by_contra hAB
    exact hz5 (s6 A hA B hB hAB ⟨hz3.1 hz1, hz4.1 hz2⟩)
  subst hAB
  exact h1.trans h2.symm

/-- a map of finite order preserving a ray germ is the identity on it -/
theorem rayfix (hA : Arc A x e) {k : E → E} {W : Set E} (hW : W ∈ 𝓝 x) (hk : ContinuousOn k W) (hki : InjOn k W) (hx : k x = x) {n : ℕ} (hn : 0 < n)
    (hkn : ∀ z ∈ W, k^[n] z = z) (h : ∀ᶠ z in 𝓝 x, z ∈ A → k z ∈ A) : ∀ᶠ z in 𝓝 x, z ∈ A → k z = z := by
  obtain ⟨φ, c, hc, p1, p2, p3, p4⟩ := hA.coord
  haveI : Nonempty E := ⟨x⟩
  let ψ := Function.invFunOn φ A
  have hψ : ∀ z ∈ A, ψ (φ z) = z := fun z hz => p2.leftInvOn_invFunOn hz
  have hψc : ContinuousOn ψ (Icc 0 c) := p4 ▸ compact_inv hA.cpt p1 hψ
  have hψA : ∀ t ∈ Icc 0 c, ψ t ∈ A ∧ φ (ψ t) = t := fun t ht => by
    rw [← p4] at ht; exact ⟨Function.invFunOn_mem ht, Function.invFunOn_eq ht⟩
  have hψ0 : ψ 0 = x := by rw [← p3, hψ x hA.l]
  have h1 : ∀ᶠ t in 𝓝[Icc 0 c] (0 : ℝ), ψ t ∈ W ∧ (ψ t ∈ A → k (ψ t) ∈ A) := by
    have := hψc 0 ⟨le_rfl, hc.le⟩
    rw [ContinuousWithinAt, hψ0] at this
    exact this.eventually ((show ∀ᶠ z in 𝓝 x, z ∈ W from hW).and h)
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set d := min (δ / 2) c with hd'
  have hd0 : 0 < d := lt_min (by positivity) hc
  have hdc : d ≤ c := min_le_right _ _
  have h2 : ∀ t ∈ Icc 0 d, ψ t ∈ W ∧ k (ψ t) ∈ A := fun t ht => by
    have ht' : t ∈ Icc 0 c := ⟨ht.1, ht.2.trans hdc⟩
    have := hδ ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2, min_le_left (δ / 2) c], ht'⟩
    exact ⟨this.1, this.2 (hψA t ht').1⟩
  let f : ℝ → ℝ := fun t => φ (k (ψ t))
  have hf0 : f 0 = 0 := by simp only [f]; rw [hψ0, hx, p3]
  have hfm : StrictMonoOn f (Icc 0 d) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc hd0.le ?_ ?_ ?_
    · rw [hf0]; exact (p4 ▸ mem_image_of_mem φ (h2 d ⟨hd0.le, le_rfl⟩).2 : f d ∈ Icc 0 c).1
    · refine p1.comp (hk.comp (hψc.mono (Icc_subset_Icc_right hdc)) fun t ht => (h2 t ht).1) fun t ht => (h2 t ht).2
    · intro s hs t ht hst
      have e1 := hki (h2 s hs).1 (h2 t ht).1 (p2 (h2 s hs).2 (h2 t ht).2 hst)
      rw [← (hψA s ⟨hs.1, hs.2.trans hdc⟩).2, ← (hψA t ⟨ht.1, ht.2.trans hdc⟩).2, e1]
  have hka : ContinuousAt k x := hk.continuousAt hW
  have h3 : ∀ i, ∀ᶠ z in 𝓝 x, z ∈ A → k^[i] z ∈ A ∧ φ (k^[i] z) ≤ d := by
    have h4 : ∀ᶠ z in 𝓝 x, z ∈ A → φ z ≤ d := by
      have := (p1 x hA.l).eventually (gt_mem_nhds (by rw [p3]; exact hd0))
      exact (eventually_nhdsWithin_iff.1 this).mono fun z h hz => (h hz).le
    have h5 : ∀ i, ∀ᶠ z in 𝓝 x, z ∈ A → k^[i] z ∈ A := by
      intro i
      induction i with
      | zero => exact Eventually.of_forall fun z hz => hz
      | succ i ih =>
        have h6 := (hka.iterate hx i).eventually (by rw [Function.iterate_fixed hx i]; exact h)
        filter_upwards [ih, h6] with z a b hz
        rw [Function.iterate_succ_apply']; exact b (a hz)
    intro i
    have h6 := (hka.iterate hx i).eventually (by rw [Function.iterate_fixed hx i]; exact h4)
    filter_upwards [h5 i, h6] with z a b hz using ⟨a hz, b (a hz)⟩
  filter_upwards [(finite_Iic n).eventually_all.2 fun i _ => h3 i, hW] with z hz hzW hzA
  have hs : ∀ i ≤ n, k^[i] z ∈ A ∧ φ (k^[i] z) ∈ Icc 0 d := fun i hi => by
    have := hz i hi hzA
    exact ⟨this.1, (p4 ▸ mem_image_of_mem φ this.1 : φ (k^[i] z) ∈ Icc 0 c).1, this.2⟩
  have hstep : ∀ i ≤ n, φ (k^[i + 1] z) = f (φ (k^[i] z)) := fun i hi => by
    simp only [f]; rw [hψ _ (hs i hi).1, Function.iterate_succ_apply']
  have hkz : k z ∈ A := (hs 1 hn).1
  refine p2 hkz hzA ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h6 : ∀ i, i + 1 ≤ n → φ (k^[i + 1] z) < φ z := by
      intro i
      induction i with
      | zero => intro _; exact hlt
      | succ i ih =>
        intro hi
        have h7 := ih (by omega)
        rw [hstep (i + 1) (by omega)]
        refine lt_trans (hfm (hs (i + 1) (by omega)).2 (hs 0 (by omega)).2 h7) ?_
        have := hstep 0 (by omega)
        change φ (k z) = f (φ z) at this
        rw [Function.iterate_zero, id, ← this]; exact hlt
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := h6 m le_rfl
    rw [hkn z hzW] at this; exact lt_irrefl _ this
  · have h6 : ∀ i, i + 1 ≤ n → φ z < φ (k^[i + 1] z) := by
      intro i
      induction i with
      | zero => intro _; exact hlt
      | succ i ih =>
        intro hi
        have h7 := ih (by omega)
        rw [hstep (i + 1) (by omega)]
        refine lt_trans ?_ (hfm (hs 0 (by omega)).2 (hs (i + 1) (by omega)).2 h7)
        have := hstep 0 (by omega)
        change φ (k z) = f (φ z) at this
        rw [Function.iterate_zero, id, ← this]; exact hlt
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := h6 m le_rfl
    rw [hkn z hzW] at this; exact lt_irrefl _ this
end germs

end SL

namespace SL
open Set Metric Topology Filter

variable {L : Type*} [Group L] {Ω : Set E3} {ρ : L → E3 → E3} {x : E3}

/-- points where some element of prime order is not a reflection -/
def Sg (Ω : Set E3) (ρ : L → E3 → E3) (y : E3) : Prop := ∃ a, (orderOf a).Prime ∧ NMr Ω (ρ a) y

theorem Ga.pr [Finite L] (G : Ga Ω ρ) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x) {n : L →* ℤ} (hn : ∀ r, orderOf r = 2 → ¬ NMr Ω (ρ r) x → n r = -1)
    {c : L} (hc : c ≠ 1) (hnc : n c = 1) : ∃ j : ℕ, (orderOf (c ^ j)).Prime ∧ NMr Ω (ρ (c ^ j)) x := by
  have hq := Nat.minFac_prime (mt orderOf_eq_one_iff.1 hc)
  haveI : Fact (orderOf c).minFac.Prime := ⟨hq⟩
  have h1 : orderOf (c ^ (orderOf c / (orderOf c).minFac)) = (orderOf c).minFac := orderOf_pow_orderOf_div (orderOf_pos c).ne' (Nat.minFac_dvd _)
  refine ⟨_, by rw [h1]; exact hq, ?_⟩
  by_contra h
  have h2 := (mir (G.oq hq h1) ⟨hx, hf _⟩ h).1
  have h3 := hn _ (h1.trans h2) h
  rw [map_pow, hnc, one_pow] at h3
  norm_num at h3

theorem nsq (n : L →* ℤ) (a : L) : n a = 1 ∨ n a = -1 := by
  have h : n a * n a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h)

def Ga.stab (G : Ga Ω ρ) {y : E3} (hy : y ∈ Ω) : Subgroup L where
  carrier := {a | ρ a y = y}
  one_mem' := G.one y hy
  mul_mem' := fun {a b} (ha : ρ a y = y) (hb : ρ b y = y) => by show ρ (a * b) y = y; rw [G.mul _ _ y hy, hb, ha]
  inv_mem' := fun {a} (ha : ρ a y = y) => by show ρ a⁻¹ y = y; conv_lhs => rw [← ha]; rw [G.inv a hy]

/-- away from `Sg` a stabilizer consists of one reflection -/
theorem Ga.two [Finite L] (G : Ga Ω ρ) (hy : x ∈ Ω) (hS : ¬ Sg Ω ρ x) {a : L} (ha : ρ a x = x) (ha1 : a ≠ 1) :
    (orderOf a = 2 ∧ ¬ NMr Ω (ρ a) x) ∧ ∀ b, ρ b x = x → b = 1 ∨ b = a := by
  let H := G.stab hy
  have G' := G.sub H
  have hf : ∀ h : H, ρ h x = x := fun h => h.2
  obtain ⟨n, hn⟩ := G'.sgn hy hf
  have h1 : ∀ c : H, n c = 1 → c = 1 := by
    intro c hc
    by_contra hc1
    obtain ⟨j, j1, j2⟩ := G'.pr hy hf hn hc1 hc
    exact hS ⟨_, by rw [← Subgroup.orderOf_coe] at j1; exact j1, j2⟩
  have h2 : ∀ b c : H, b ≠ 1 → c ≠ 1 → b * c = 1 := fun b c hb hc => h1 _ (by
    rw [map_mul, (nsq n b).resolve_left (mt (h1 b) hb), (nsq n c).resolve_left (mt (h1 c) hc)]; norm_num)
  let a' : H := ⟨a, ha⟩
  have ha' : a' ≠ 1 := fun h => ha1 (congrArg Subtype.val h)
  have h3 : a ^ 2 = 1 := by rw [pow_two]; exact congrArg Subtype.val (h2 a' a' ha' ha')
  have h4 : orderOf a = 2 := orderOf_eq_prime h3 ha1
  refine ⟨⟨h4, fun h => hS ⟨a, by rw [h4]; exact Nat.prime_two, h⟩⟩, fun b hb => ?_⟩
  by_cases hb1 : b = 1
  · exact Or.inl hb1
  · right
    have h5 : b * a = 1 := congrArg Subtype.val (h2 ⟨b, hb⟩ a' (fun h => hb1 (congrArg Subtype.val h)) ha')
    rw [pow_two] at h3
    exact mul_right_cancel (h5.trans h3.symm)

theorem Ga.injO (G : Ga Ω ρ) (c : L) : InjOn (ρ c) Ω := fun y hy z hz h => by rw [← G.inv c hy, h, G.inv c hz]

theorem Ga.im (G : Ga Ω ρ) (c : L) (hc : ρ c x = x) {A : Set E3} {e : E3} (hA : Arc A x e) (hAO : A ⊆ Ω) :
    Arc (ρ c '' A) x (ρ c e) ∧ ρ c '' A ⊆ Ω := by
  have := hA.img ((G.cont c).mono hAO) ((G.injO c).mono hAO)
  rw [hc] at this
  exact ⟨this, by rintro _ ⟨z, hz, rfl⟩; exact G.maps c (hAO hz)⟩

theorem Ga.ca (G : Ga Ω ρ) (hx : x ∈ Ω) (c : L) (hc : ρ c x = x) : Tendsto (ρ c) (𝓝 x) (𝓝 x) := by
  have := (G.cont c).continuousAt (G.o.mem_nhds hx); rwa [ContinuousAt, hc] at this

theorem Ga.fixray [Finite L] (G : Ga Ω ρ) (hx : x ∈ Ω) (c : L) (hc : ρ c x = x) {A : Set E3} {e : E3} (hA : Arc A x e)
    (h : Ge x A (ρ c '' A)) : ∀ᶠ z in 𝓝 x, z ∈ A → ρ c z = z := by
  refine rayfix hA (G.o.mem_nhds hx) (G.cont c) (G.injO c) hc (orderOf_pos c)
    (fun z hz => by rw [G.iter c _ z hz, pow_orderOf_eq_one, G.one z hz]) ?_
  filter_upwards [(G.ca hx c hc).eventually h] with z hz hzA
  exact hz.2 (mem_image_of_mem _ hzA)

/-- a ray of the ultrafilter fixed by `c` -/
def Ry (Ω : Set E3) (ρ : L → E3 → E3) (x : E3) (𝒰 : Ultrafilter E3) (c : L) (A : Set E3) : Prop :=
  (∃ e, Arc A x e) ∧ A ⊆ Ω ∧ A ∈ 𝒰 ∧ ∀ᶠ z in 𝓝 x, z ∈ A → ρ c z = z

/-- all elements of a stabilizer with a common sequence of fixed points fix a common ray -/
theorem Ga.ray [Finite L] (G : Ga Ω ρ) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x) {𝒰 : Ultrafilter E3} (hU : (𝒰 : Filter E3) ≤ 𝓝[≠] x)
    (hF : ∀ a, Fx Ω (ρ a) ∈ 𝒰) {a b : L} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) : ∃ A, ∀ c, Ry Ω ρ x 𝒰 c A := by
  classical
  obtain ⟨n, hn⟩ := G.sgn hx hf
  have hU' : (𝒰 : Filter E3) ≤ 𝓝 x := hU.trans nhdsWithin_le_nhds
  have hfr : ∀ {A B : Set E3}, A ∈ 𝒰 → B ∈ 𝒰 → ∃ᶠ z in 𝓝[≠] x, z ∈ A ∧ z ∈ B := fun hA hB =>
    (Eventually.frequently (f := (𝒰 : Filter E3)) (inter_mem hA hB)).filter_mono hU
  have him : ∀ (c : L) {A : Set E3}, A ∈ 𝒰 → ρ c '' A ∈ 𝒰 := fun c A hA =>
    mem_of_superset (inter_mem hA (hF c)) fun z hz => ⟨z, hz.1, hz.2.2⟩
  have hcong : ∀ {c : L} {A B : Set E3}, Ry Ω ρ x 𝒰 c A → (∃ d, Ry Ω ρ x 𝒰 d B) → Ge x A B → Ry Ω ρ x 𝒰 c B := by
    rintro c A B h ⟨d, h'⟩ hAB
    exact ⟨h'.1, h'.2.1, h'.2.2.1, by filter_upwards [hAB, h.2.2.2] with z h1 h2 h3 using h2 (h1.2 h3)⟩
  have hconj : ∀ {c d : L} {A : Set E3}, Ry Ω ρ x 𝒰 c A → Ry Ω ρ x 𝒰 (d * c * d⁻¹) (ρ d '' A) := by
    rintro c d A ⟨⟨e, h1⟩, h2, h3, h4⟩
    refine ⟨⟨_, (G.im d (hf d) h1 h2).1⟩, (G.im d (hf d) h1 h2).2, him d h3, ?_⟩
    filter_upwards [(G.ca hx d⁻¹ (hf _)).eventually h4] with z hz
    rintro ⟨w, hw, rfl⟩
    rw [G.inv d (h2 hw)] at hz
    rw [G.mul _ _ _ (G.maps d (h2 hw)), G.inv d (h2 hw), G.mul _ _ _ (h2 hw), hz hw]
  have huq : ∀ {c : L} {A B : Set E3}, c ≠ 1 → n c = 1 → Ry Ω ρ x 𝒰 c A → Ry Ω ρ x 𝒰 c B → Ge x A B := by
    rintro c A B hc hnc ⟨⟨e, h1⟩, h2, h3, h4⟩ ⟨⟨e', h1'⟩, h2', h3', h4'⟩
    obtain ⟨j, j1, j2⟩ := G.pr hx hf hn hc hnc
    haveI := Fact.mk j1
    obtain ⟨V', 𝓛, S⟩ := nstar (G.oq j1 rfl) j2 isOpen_univ (mem_univ _)
    have h5 : ∀ {A : Set E3}, A ⊆ Ω → (∀ᶠ z in 𝓝 x, z ∈ A → ρ c z = z) → ∀ᶠ z in 𝓝 x, z ∈ A → z ∈ Fx Ω (ρ (c ^ j)) := fun hA h =>
      h.mono fun z hz hzA => ⟨hA hzA, by rw [← G.iter c j z (hA hzA)]; exact Function.iterate_fixed (hz hzA) j⟩
    exact S.uniq h1 h1' (h5 h2 h4) (h5 h2' h4') (hfr h3 h3')
  have hex : ∀ c : L, c ≠ 1 → n c = 1 → ∃ A, Ry Ω ρ x 𝒰 c A := by
    intro c hc hnc
    obtain ⟨j, j1, j2⟩ := G.pr hx hf hn hc hnc
    haveI := Fact.mk j1
    obtain ⟨V', 𝓛, S⟩ := nstar (G.oq j1 rfl) j2 G.o hx
    have S' := S
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := S'
    have h1 : ⋃₀ 𝓛 ∈ 𝒰 := by
      filter_upwards [hF (c ^ j), hU' (s1.mem_nhds s2), hU self_mem_nhdsWithin] with z z1 z2 z3
      obtain ⟨A, hA, hz⟩ := (s7 z ⟨z1, z2⟩).resolve_left z3
      exact ⟨A, hA, hz⟩
    obtain ⟨A, hA, hAU⟩ := (Ultrafilter.finite_sUnion_mem_iff s4).1 h1
    obtain ⟨hAF, e, hAe⟩ := s5 A hA
    have hAO : A ⊆ Ω := fun z hz => (hAF hz).2
    have hcA := G.im c (hf c) hAe hAO
    refine ⟨A, ⟨e, hAe⟩, hAO, hAU, G.fixray hx c (hf c) hAe (S.uniq hAe hcA.1 (Eventually.of_forall fun z hz => (hAF hz).1)
      (Eventually.of_forall ?_) (hfr hAU (him c hAU)))⟩
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨G.maps c (hAO hz), ?_⟩
    rw [← G.mul _ _ z (hAO hz), ← pow_succ, pow_succ', G.mul _ _ z (hAO hz), (hAF hz).1.2]
  have h1' : ∀ {d : L} {A : Set E3}, Ry Ω ρ x 𝒰 d A → Ge x A (ρ d '' A) := fun {d A} h => by
    have := h.2.2.2
    filter_upwards [this, (G.ca hx d⁻¹ (hf _)).eventually this] with z h1 h2
    constructor
    · intro hz; exact ⟨z, hz, h1 hz⟩
    · rintro ⟨w, hw, rfl⟩
      rw [G.inv d (h.2.1 hw)] at h2
      rwa [h2 hw]
  let K := n.ker
  have hK : ∀ c : K, c ≠ 1 → ∃ A, Ry Ω ρ x 𝒰 (c : L) A := fun c hc => hex c (by simpa using hc) (n.mem_ker.1 c.2)
  let F : K → Set E3 := fun c => if h : c ≠ 1 then (hK c h).choose else ∅
  have hFc : ∀ c : K, c ≠ 1 → Ry Ω ρ x 𝒰 (c : L) (F c) := fun c hc => by
    simp only [F, dif_pos hc]; exact (hK c hc).choose_spec
  have huqK : ∀ {c : K} {A B : Set E3}, c ≠ 1 → Ry Ω ρ x 𝒰 (c : L) A → Ry Ω ρ x 𝒰 (c : L) B → Ge x A B := fun {c} _ _ hc =>
    huq (by simpa using hc) (n.mem_ker.1 c.2)
  let P : K → Subgroup K := fun c =>
    { carrier := {d | ∀ᶠ z in 𝓝 x, z ∈ F c → z ∈ Ω → ρ d z = z}
      one_mem' := Eventually.of_forall fun z _ hz => G.one z hz
      mul_mem' := fun {d d'} (h : ∀ᶠ z in 𝓝 x, z ∈ F c → z ∈ Ω → ρ d z = z) (h' : ∀ᶠ z in 𝓝 x, z ∈ F c → z ∈ Ω → ρ d' z = z) => by
        show ∀ᶠ z in 𝓝 x, z ∈ F c → z ∈ Ω → ρ (d * d') z = z
        filter_upwards [h, h'] with z h1 h2 h3 h4
        rw [G.mul _ _ z h4, h2 h3 h4, h1 h3 h4]
      inv_mem' := fun {d} (h : ∀ᶠ z in 𝓝 x, z ∈ F c → z ∈ Ω → ρ d z = z) => by
        show ∀ᶠ z in 𝓝 x, z ∈ F c → z ∈ Ω → ρ (d : L)⁻¹ z = z
        filter_upwards [h] with z h1 h3 h4
        conv_lhs => rw [← h1 h3 h4]
        rw [G.inv _ h4] }
  have hP : ∀ c d : K, c ≠ 1 → (d ∈ P c ↔ Ry Ω ρ x 𝒰 (d : L) (F c)) := fun c d hc => by
    obtain ⟨h1, h2, h3, h4⟩ := hFc c hc
    exact ⟨fun h => ⟨h1, h2, h3, h.mono fun z h5 hz => h5 hz (h2 hz)⟩, fun h => h.2.2.2.mono fun z h5 hz _ => h5 hz⟩
  have hne : ∀ a c : K, a ≠ 1 → c * a * c⁻¹ ≠ 1 := fun a c h h' => h (by simpa using h')
  have hcj : ∀ a c : K, a ≠ 1 → Ge x (ρ c '' F a) (F (c * a * c⁻¹)) := fun a c ha =>
    huqK (hne a c ha) (hconj (hFc a ha)) (hFc _ (hne a c ha))
  have key := grp P (fun a ha => (hP a a ha).2 (hFc a ha)) (fun a ha b hb hb1 => by
      have hbF := (hP a b ha).1 hb
      have h5 := huqK hb1 hbF (hFc b hb1)
      ext d
      rw [hP a d ha, hP b d hb1]
      exact ⟨fun h => hcong h ⟨_, hbF⟩ h5.symm, fun h => hcong h ⟨_, hFc b hb1⟩ h5⟩) (fun a ha c b => by
      rw [hP _ _ (hne a c ha), hP _ _ ha]
      constructor
      · intro h
        have h5 := hconj (d := ((c : L))⁻¹) (hcong h ⟨_, hconj (d := (c : L)) (hFc a ha)⟩ (hcj a c ha).symm)
        have e1 : ρ (c : L)⁻¹ '' (ρ c '' F a) = F a := by
          rw [image_image]
          exact (image_congr fun z hz => G.inv _ ((hFc a ha).2.1 hz)).trans (image_id _)
        rw [e1, inv_inv] at h5
        exact h5
      · intro h
        have h5 := hconj (d := (c : L)) h
        have e2 : (c : L) * ((c⁻¹ * b * c : K) : L) * (c : L)⁻¹ = b := by push_cast; group
        rw [e2] at h5
        exact hcong h5 ⟨_, hFc _ (hne a c ha)⟩ (hcj a c ha)) (fun a ha c h => by
      have h5 : a ∈ P (c * a * c⁻¹) := h ▸ (hP a a ha).2 (hFc a ha)
      have h6 := huqK ha (hFc a ha) ((hP _ a (hne a c ha)).1 h5)
      obtain ⟨⟨e, h1⟩, h2, h3, h4⟩ := hFc a ha
      exact (hP a c ha).2 ⟨⟨e, h1⟩, h2, h3, G.fixray hx c (hf c) h1 (h6.trans (hcj a c ha).symm)⟩)
  obtain ⟨c0, hc0, hn0⟩ : ∃ c : L, c ≠ 1 ∧ n c = 1 := by
    rcases nsq n a with h | h
    · exact ⟨a, ha, h⟩
    rcases nsq n b with h' | h'
    · exact ⟨b, hb, h'⟩
    by_cases h2 : a * a = 1
    · refine ⟨a * b, fun h3 => hab (mul_left_cancel (h2.trans h3.symm)), by rw [map_mul, h, h']; norm_num⟩
    · exact ⟨a * a, h2, by rw [map_mul, h]; norm_num⟩
  let k0 : K := ⟨c0, n.mem_ker.2 hn0⟩
  have hk0 : k0 ≠ 1 := fun h => hc0 (congrArg Subtype.val h)
  refine ⟨F k0, fun d => ?_⟩
  have hall : ∀ c : K, Ry Ω ρ x 𝒰 (c : L) (F k0) := fun c => (hP k0 c hk0).1 (by rw [key k0 hk0]; trivial)
  have h7 : n (d⁻¹ * c0 * d) = 1 := by
    rw [map_mul, map_mul, hn0, mul_one, ← map_mul, inv_mul_cancel, map_one]
  have h8 := hconj (d := d) (hall ⟨d⁻¹ * c0 * d, n.mem_ker.2 h7⟩)
  have e3 : d * (d⁻¹ * c0 * d) * d⁻¹ = c0 := by group
  rw [e3] at h8
  have h9 := huq hc0 hn0 (hall k0) h8
  obtain ⟨⟨e, h1⟩, h2, h3, h4⟩ := hFc k0 hk0
  exact ⟨⟨e, h1⟩, h2, h3, G.fixray hx d (hf d) h1 h9⟩

end SL

namespace SL
open Set Metric Topology Filter

variable {L : Type*} [Group L] {Ω : Set E3} {ρ : L → E3 → E3} {x : E3}
  {A B : Set E3}

def Branch (Ω : Set E3) (ρ : L → E3 → E3) (x : E3) (A : Set E3) : Prop :=
  (∃ e, Arc A x e) ∧ ∃ a, (orderOf a).Prime ∧ NMr Ω (ρ a) x ∧ A ⊆ Fx Ω (ρ a)

theorem Branch.sub (h : Branch Ω ρ x A) : A ⊆ Ω := by
  obtain ⟨-, a, -, -, h⟩ := h
  exact fun z hz ↦ (h hz).1

theorem Ga.meet [Finite L] (G : Ga Ω ρ) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x)
    (hA : Branch Ω ρ x A) (b : L) (h : ∃ᶠ z in 𝓝[≠] x, z ∈ A ∧ ρ b z = z) :
    ∀ᶠ z in 𝓝 x, z ∈ A → ρ b z = z := by
  obtain ⟨⟨e, har⟩, a, ha, na, haA⟩ := hA
  by_cases hb : b = 1
  · subst b
    exact Eventually.of_forall fun z hz ↦ G.one z (haA hz).1
  by_cases hab : a = b
  · subst b
    exact Eventually.of_forall fun z hz ↦ (haA hz).2
  have ha1 : a ≠ 1 := by rintro rfl; rw [orderOf_one] at ha; exact ha.ne_one rfl
  obtain ⟨𝒰, hu⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 h)
  have hu1 : (𝒰 : Filter E3) ≤ 𝓝[≠] x := hu.trans inf_le_left
  have hu2 : {z | z ∈ A ∧ ρ b z = z} ∈ 𝒰 := le_principal_iff.1 (hu.trans inf_le_right)
  have hu3 : A ∈ 𝒰 := mem_of_superset hu2 fun z hz ↦ hz.1
  let H : Subgroup L :=
    { carrier := {c | Fx Ω (ρ c) ∈ 𝒰}
      one_mem' := mem_of_superset hu3 fun z hz ↦ ⟨(haA hz).1, G.one z (haA hz).1⟩
      mul_mem' := fun {c d} (hc : Fx Ω (ρ c) ∈ 𝒰) (hd : Fx Ω (ρ d) ∈ 𝒰) ↦
        mem_of_superset (inter_mem hc hd) fun z hz ↦
          ⟨hz.1.1, by rw [G.mul _ _ z hz.1.1, hz.2.2, hz.1.2]⟩
      inv_mem' := fun {c} (hc : Fx Ω (ρ c) ∈ 𝒰) ↦
        mem_of_superset hc fun z hz ↦
          ⟨hz.1, by show ρ c⁻¹ z = z; conv_lhs => rw [← hz.2]; rw [G.inv c hz.1]⟩ }
  let a' : H := ⟨a, mem_of_superset hu3 haA⟩
  let b' : H := ⟨b, mem_of_superset hu2 fun z hz ↦ ⟨(haA hz.1).1, hz.2⟩⟩
  obtain ⟨D, hd⟩ := (G.sub H).ray hx (fun c ↦ hf c) hu1 (fun c ↦ c.2)
    (a := a') (b := b') (fun h' ↦ ha1 (congrArg Subtype.val h'))
    (fun h' ↦ hb (congrArg Subtype.val h')) (fun h' ↦ hab (congrArg Subtype.val h'))
  obtain ⟨⟨d, hd1⟩, hd2, hd3, hd4⟩ := hd a'
  have := Fact.mk ha
  obtain ⟨V, K, S⟩ := nstar (G.oq ha rfl) na G.o hx
  have hge := S.uniq har hd1 (Eventually.of_forall fun z ↦ @haA z)
    (hd4.mono fun z hz hzD ↦ ⟨hd2 hzD, hz hzD⟩)
    ((Eventually.frequently (f := (𝒰 : Filter E3)) (inter_mem hu3 hd3)).filter_mono hu1)
  filter_upwards [hge, (hd b').2.2.2] with z h1 h2 h3 using h2 (h1.1 h3)

theorem Ga.interG [Finite L] (G : Ga Ω ρ) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x)
    (hA : Branch Ω ρ x A) (hB : Branch Ω ρ x B) (c : L)
    (h : ∃ᶠ z in 𝓝[≠] x, z ∈ A ∧ ρ c z ∈ B) : Ge x (ρ c '' A) B := by
  obtain ⟨⟨d, hbr⟩, b, hb, nb, hbB⟩ := hB
  have h' := G.meet hx hf hA (c⁻¹ * (b * c)) (h.mono fun z hz ↦
    ⟨hz.1, by rw [G.mul _ _ z (hA.sub hz.1), G.mul _ _ z (hA.sub hz.1),
      (hbB hz.2).2, G.inv c (hA.sub hz.1)]⟩)
  have := Fact.mk hb
  obtain ⟨V, K, S⟩ := nstar (G.oq hb rfl) nb G.o hx
  obtain ⟨e, har⟩ := hA.1
  have hC := G.im c (hf c) har hA.sub
  apply S.uniq hC.1 hbr _ (Eventually.of_forall fun z ↦ @hbB z)
  · have ht : Tendsto (ρ c) (𝓝[≠] x) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(G.ca hx c (hf c)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (G.o.mem_nhds hx)]
        with z hz hzO using fun he ↦ hz (G.injO c hzO hx (he.trans (hf c).symm))
    refine Frequently.filter_mono ?_ ht
    exact frequently_map.2 (h.mono fun z hz ↦ show ρ c z ∈ ρ c '' A ∧ ρ c z ∈ B from
      ⟨mem_image_of_mem _ hz.1, hz.2⟩)
  · filter_upwards [(G.ca hx c⁻¹ (hf _)).eventually h'] with z hz
    rintro ⟨t, ht, rfl⟩
    have htO := hA.sub ht
    rw [G.inv c htO] at hz
    have eq := hz ht
    rw [G.mul _ _ t htO, G.mul _ _ t htO] at eq
    exact ⟨G.maps c htO, G.injO c⁻¹ (G.maps b (G.maps c htO)) (G.maps c htO)
      (eq.trans (G.inv c htO).symm)⟩

theorem Ga.typeAt [Finite L] (G : Ga Ω ρ) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x) :
    ∀ᶠ z in 𝓝 x, ∀ a, (orderOf a).Prime → ρ a z = z →
      (NMr Ω (ρ a) z ↔ NMr Ω (ρ a) x) := by
  refine eventually_all.2 fun a ↦ ?_
  by_cases ha : (orderOf a).Prime
  · have := Fact.mk ha
    by_cases hn : NMr Ω (ρ a) x
    · obtain ⟨V, N, hV⟩ := nmr_open (G.oq ha rfl) hn
      filter_upwards [N.o.mem_nhds N.mem] with z hz _ h
        using iff_of_true (hV z ⟨⟨N.subO hz, h⟩, hz⟩) hn
    · obtain ⟨-, V, N, hV⟩ := mir (G.oq ha rfl) ⟨hx, hf a⟩ hn
      filter_upwards [N.o.mem_nhds N.mem] with z hz _ h
      refine iff_of_false (fun h' ↦ ?_) hn
      obtain ⟨W, NW, hW, hcp⟩ := h'.2 V N.o hz
      exact hV z ⟨⟨N.subO hz, h⟩, hz⟩ W NW (subset_closure.trans hW) hcp
  exact Eventually.of_forall fun _ h ↦ (ha h).elim

theorem Ga.branches [Finite L] (G : Ga Ω ρ) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x) :
    ∃ K : Set (Set E3), K.Finite ∧ (∀ A ∈ K, Branch Ω ρ x A) ∧
      ∀ᶠ z in 𝓝 x, z ≠ x → (Sg Ω ρ z ↔ z ∈ ⋃₀ K) := by
  let I := {a : L // (orderOf a).Prime ∧ NMr Ω (ρ a) x}
  have h : ∀ a : I, ∃ V K, Star (Fx Ω (ρ a)) x Ω V K := by
    intro a
    have := Fact.mk a.property.1
    exact nstar (G.oq a.property.1 rfl) a.property.2 G.o hx
  choose V K hK using h
  refine ⟨⋃ a : I, K a, finite_iUnion fun a ↦ (hK a).2.2.2.1, ?_, ?_⟩
  · intro A hA
    obtain ⟨a, ha⟩ := mem_iUnion.1 hA
    obtain ⟨h1, h2⟩ := (hK a).2.2.2.2.1 A ha
    exact ⟨h2, a, a.property.1, a.property.2, h1.trans inter_subset_left⟩
  · have hv : ∀ᶠ z in 𝓝 x, ∀ a : I, z ∈ V a :=
      eventually_all.2 fun a ↦ (hK a).1.mem_nhds (hK a).2.1
    filter_upwards [G.typeAt hx hf, hv] with z hz hzV hzx
    constructor
    · rintro ⟨a, ha, hna⟩
      let i : I := ⟨a, ha, (hz a ha hna.1.2).1 hna⟩
      obtain ⟨A, hA, hzA⟩ := ((hK i).2.2.2.2.2.2 z ⟨hna.1, hzV i⟩).resolve_left hzx
      exact ⟨A, mem_iUnion.2 ⟨i, hA⟩, hzA⟩
    · rintro ⟨A, hA, hzA⟩
      obtain ⟨a, ha⟩ := mem_iUnion.1 hA
      have ht := ((hK a).2.2.2.2.1 A ha).1 hzA
      exact ⟨a, a.property.1, (hz a a.property.1 ht.1.2).2 a.property.2⟩

section Cull

variable {Y : Type*} [MetricSpace Y] {y : Y} {K : Set (Set Y)} {S : Set Y}

def Fan (S : Set Y) (y : Y) : Prop :=
  ∃ K : Set (Set Y), K.Finite ∧ (∀ A ∈ K, ∃ e, Arc A y e) ∧
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → A ∩ B ⊆ {y}) ∧
    ∀ᶠ z in 𝓝 y, z ∈ S ↔ z = y ∨ z ∈ ⋃₀ K

theorem Arc.short {R : Set Y} {e : Y} (h : Arc R y e) {V : Set Y} (hV : V ∈ 𝓝 y) :
    ∃ R' ⊆ R, R' ⊆ V ∧ (∃ e', Arc R' y e') ∧ Ge y R' R := by
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨z, -, -, R', R'', h', -, hU, -, hs⟩ := h.near hr
  have hR' : R' ⊆ R := hU ▸ subset_union_left
  exact ⟨R', hR', hs.trans hrV, ⟨z, h'⟩, h'.germ h (Eventually.of_forall fun _ ht ↦ hR' ht)⟩

theorem prune (y : Y) (hk : K.Finite) :
    ∃ J ⊆ K, (∀ A ∈ J, ∀ B ∈ J, Ge y A B → A = B) ∧
      ∀ A ∈ K, ∃ B ∈ J, Ge y A B := by
  induction K, hk using Set.Finite.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp, by simp⟩
  | @insert A K hA hk ih =>
    obtain ⟨J, hj, hu, he⟩ := ih
    by_cases h : ∃ B ∈ J, Ge y A B
    · refine ⟨J, hj.trans (subset_insert _ _), hu, ?_⟩
      rintro B (rfl | hB)
      · exact h
      exact he B hB
    · refine ⟨insert A J, insert_subset_insert hj, ?_, ?_⟩
      · rintro B (rfl | hB) C (rfl | hC) hg
        · rfl
        · exact (h ⟨C, hC, hg⟩).elim
        · exact (h ⟨B, hB, hg.symm⟩).elim
        · exact hu B hB C hC hg
      · rintro B (rfl | hB)
        · exact ⟨B, mem_insert _ _, Eventually.of_forall fun z ↦ Iff.rfl⟩
        obtain ⟨C, hC, hg⟩ := he B hB
        exact ⟨C, mem_insert_of_mem _ hC, hg⟩

theorem fanOf (hk : K.Finite) (ha : ∀ A ∈ K, ∃ e, Arc A y e)
    (he : ∀ A ∈ K, ∀ B ∈ K, (∃ᶠ z in 𝓝[≠] y, z ∈ A ∧ z ∈ B) → Ge y A B)
    (hy : y ∈ S) (hc : ∀ᶠ z in 𝓝 y, z ≠ y → (z ∈ S ↔ z ∈ ⋃₀ K)) : Fan S y := by
  classical
  obtain ⟨J, hj, hu, hkj⟩ := prune y hk
  have hjf := hk.subset hj
  have hd : ∀ᶠ z in 𝓝 y, ∀ A ∈ J, ∀ B ∈ J, A ≠ B → z ∈ A → z ∈ B → z = y := by
    refine (eventually_all_finite hjf).2 fun A hA ↦
      (eventually_all_finite hjf).2 fun B hB ↦ ?_
    by_cases h : A = B
    · exact Eventually.of_forall fun z h' ↦ (h' h).elim
    have hn : ¬ ∃ᶠ z in 𝓝[≠] y, z ∈ A ∧ z ∈ B :=
      fun hf ↦ h (hu A hA B hB (he A (hj hA) B (hj hB) hf))
    rw [not_frequently, eventually_nhdsWithin_iff] at hn
    exact hn.mono fun z hz _ h1 h2 ↦ by_contra fun h3 ↦ hz h3 ⟨h1, h2⟩
  have hs : ∀ A : J, ∃ R ⊆ (A : Set Y),
      R ⊆ {z | ∀ A ∈ J, ∀ B ∈ J, A ≠ B → z ∈ A → z ∈ B → z = y} ∧
      (∃ e, Arc R y e) ∧ Ge y R A :=
    fun A ↦ (ha A (hj A.2)).choose_spec.short hd
  choose R hr hr' ha' hg using hs
  have : Finite J := hjf
  refine ⟨range R, finite_range R, forall_mem_range.2 ha', ?_, ?_⟩
  · rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hn z ⟨hz, hz'⟩
    exact hr' A hz A A.2 B B.2 (fun e ↦ hn (congrArg R (Subtype.ext e)))
      (hr A hz) (hr B hz')
  · have hf : ∀ᶠ z in 𝓝 y, ∀ A ∈ K, z ∈ A → z ∈ ⋃₀ range R := by
      refine (eventually_all_finite hk).2 fun A hA ↦ ?_
      obtain ⟨B, hB, ge⟩ := hkj A hA
      let b : J := ⟨B, hB⟩
      exact (ge.trans (hg b).symm).mono fun z hz hzA ↦
        ⟨R b, mem_range_self b, hz.1 hzA⟩
    filter_upwards [hc, hf] with z hz hz'
    by_cases h : z = y
    · subst z; exact iff_of_true hy (Or.inl rfl)
    rw [hz h, or_iff_right h]
    constructor
    · rintro ⟨A, hA, h'⟩
      exact hz' A hA h'
    · rintro ⟨_, ⟨A, rfl⟩, h'⟩
      exact ⟨A, hj A.2, hr A h'⟩

end Cull

end SL

namespace SL
open Set Metric Topology Filter

variable {Y : Type*} [MetricSpace Y]

theorem Fan.out {S : Set Y} {y : Y} (h : Fan S y) :
    ∃ L : Set (Set Y), L.Finite ∧ (∀ A ∈ L, ∃ f : ℝ → Y, ∃ a b, a < b ∧
      ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a = y ∧ f '' Icc a b = A) ∧
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → A ∩ B ⊆ {y}) ∧
    ∀ᶠ z in 𝓝 y, z ∈ S ↔ z = y ∨ z ∈ ⋃₀ L := by
  obtain ⟨K, hk, ha, h1, h2⟩ := h
  refine ⟨K, hk, ?_, h1, h2⟩
  intro A hA
  obtain ⟨_, f, a, b, h, c, i, l, -, r⟩ := ha A hA
  exact ⟨f, a, b, h, c, i, l, r⟩

theorem nearProj {X : Type*} [TopologicalSpace X] {A : Set X} {p : X → Y}
    {x : X} (ha : IsCompact A) (hc : ContinuousOn p A)
    (h : ∀ z ∈ A, p z = p x → z = x) {P : X → Prop} (hp : ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ w in 𝓝 (p x), ∀ z ∈ A, p z = w → P z := by
  obtain ⟨V, hv, vo, xv⟩ := _root_.mem_nhds_iff.1 hp
  have hd : IsClosed (p '' (A \ V)) :=
    ((ha.diff vo).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have hn : p x ∉ p '' (A \ V) := by
    rintro ⟨z, hz, he⟩
    exact hz.2 ((h z hz.1 he).symm ▸ xv)
  filter_upwards [hd.isOpen_compl.mem_nhds hn] with w hw z hz he
  exact hv (by_contra fun hn ↦ hw ⟨z, ⟨hz, hn⟩, he⟩)

variable {L : Type*} [Group L] [Finite L] {Ω : Set E3} {ρ : L → E3 → E3}
  {x : E3} {A B T : Set E3} {p : E3 → Y} {D : Set L}

structure Fib (ρ : L → E3 → E3) (p : E3 → Y) (T : Set E3) (D : Set L) : Prop where
  c : ContinuousOn p T
  eq : ∀ z ∈ T, ∀ w ∈ T, p z = p w ↔ ∃ a ∈ D, ρ a z = w

theorem Ga.subInj (G : Ga Ω ρ) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x)
    (F : Fib ρ p T D) (hA : Branch Ω ρ x A) (ht : ∀ᶠ z in 𝓝 x, z ∈ A → z ∈ T) :
    ∃ R ⊆ A, Branch Ω ρ x R ∧ Ge x R A ∧ R ⊆ T ∧ InjOn p R := by
  have h : ∀ᶠ z in 𝓝 x, ∀ c, z ∈ A → ρ c z ∈ A → ρ c z = z := by
    refine eventually_all.2 fun c ↦ ?_
    by_cases hd : ∃ᶠ z in 𝓝[≠] x, z ∈ A ∧ ρ c z ∈ A
    · have he := (G.interG hx hf hA hA c hd).symm
      exact (G.fixray hx c (hf c) hA.1.choose_spec he).mono fun z hz hzA _ ↦ hz hzA
    rw [not_frequently, eventually_nhdsWithin_iff] at hd
    filter_upwards [hd] with z hz ha hb
    have : z = x := by_contra fun hn ↦ hz hn ⟨ha, hb⟩
    exact this.symm ▸ hf c
  obtain ⟨R, hr, hrt, har, hg⟩ := hA.1.choose_spec.short (ht.and h)
  obtain ⟨-, a, h1, h2, h3⟩ := hA
  have hR : R ⊆ T := fun z hz ↦ (hrt hz).1 (hr hz)
  refine ⟨R, hr, ⟨har, a, h1, h2, hr.trans h3⟩, hg, hR, ?_⟩
  intro z hz w hw he
  obtain ⟨c, -, rfl⟩ := (F.eq z (hR hz) w (hR hw)).1 he
  exact ((hrt hz).2 c (hr hz) (hr hw)).symm

theorem Ga.projInter (G : Ga Ω ρ) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x)
    (F : Fib ρ p T D) (hA : Branch Ω ρ x A) (hB : Branch Ω ρ x B)
    (hAT : A ⊆ T) (hBT : B ⊆ T) (ia : InjOn p A) (ib : InjOn p B)
    (h : ∃ᶠ z in 𝓝[≠] (p x), z ∈ p '' A ∧ z ∈ p '' B) :
    Ge (p x) (p '' A) (p '' B) := by
  have ha := hA.1.choose_spec
  have hb := hB.1.choose_spec
  have he : ∃ c ∈ D, ∃ᶠ z in 𝓝[≠] x, z ∈ A ∧ ρ c z ∈ B := by
    by_contra hn
    have ht : ∀ᶠ z in 𝓝 x, ∀ c ∈ D, z ≠ x → ¬ (z ∈ A ∧ ρ c z ∈ B) := by
      refine (eventually_all_finite (Set.toFinite D)).2 fun c hc ↦ ?_
      exact eventually_nhdsWithin_iff.1 (not_frequently.1 fun hh ↦ hn ⟨c, hc, hh⟩)
    have hm := nearProj ha.cpt (F.c.mono hAT) (fun z hz ↦ ia hz ha.l) ht
    obtain ⟨y, ⟨⟨z, hz, ez⟩, ⟨w, hw, ew⟩⟩, hy, hy'⟩ :=
      (h.and_eventually ((show ∀ᶠ y in 𝓝[≠] (p x), y ≠ p x from self_mem_nhdsWithin).and
        (hm.filter_mono nhdsWithin_le_nhds))).exists
    obtain ⟨c, hc, rfl⟩ := (F.eq z (hAT hz) w (hBT hw)).1 (ez.trans ew.symm)
    exact hy' z hz ez c hc (by rintro rfl; exact hy ez.symm) ⟨hz, hw⟩
  obtain ⟨c, hc, hh⟩ := he
  have he' := G.interG hx hf hA hB c hh
  have h1 := nearProj ha.cpt (F.c.mono hAT) (fun z hz ↦ ia hz ha.l)
    ((G.ca hx c (hf c)).eventually he')
  have h2 := nearProj hb.cpt (F.c.mono hBT) (fun z hz ↦ ib hz hb.l) he'
  filter_upwards [h1, h2] with y hy hy'
  constructor
  · rintro ⟨z, hz, ez⟩
    have hw := (hy z hz ez).1 (mem_image_of_mem _ hz)
    exact ⟨_, hw, ((F.eq z (hAT hz) _ (hBT hw)).2 ⟨c, hc, rfl⟩).symm.trans ez⟩
  · rintro ⟨w, hw, ew⟩
    obtain ⟨z, hz, rfl⟩ := (hy' w hw ew).2 hw
    exact ⟨_, hz, ((F.eq z (hAT hz) _ (hBT hw)).2 ⟨c, hc, rfl⟩).trans ew⟩

theorem Ga.fixedBr (G : Ga Ω ρ) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x) (b : L) :
    ∃ J : Set (Set E3), J.Finite ∧ (∀ A ∈ J, Branch Ω ρ x A) ∧
      ∀ᶠ z in 𝓝 x, z ≠ x → ((Sg Ω ρ z ∧ ρ b z = z) ↔ z ∈ ⋃₀ J) := by
  obtain ⟨K, hk, hA, h⟩ := G.branches hx hf
  let J := {A ∈ K | ∃ᶠ z in 𝓝[≠] x, z ∈ A ∧ ρ b z = z}
  have hj : J.Finite := hk.subset fun _ ha ↦ ha.1
  have h1 : ∀ᶠ z in 𝓝 x, ∀ A ∈ J, z ∈ A → ρ b z = z :=
    (eventually_all_finite hj).2 fun A ha ↦ G.meet hx hf (hA A ha.1) b ha.2
  have h2 : ∀ᶠ z in 𝓝 x, ∀ A ∈ K, z ≠ x → z ∈ A → ρ b z = z → A ∈ J := by
    refine (eventually_all_finite hk).2 fun A ha ↦ ?_
    by_cases h' : A ∈ J
    · exact Eventually.of_forall fun _ _ _ _ ↦ h'
    have hd : ¬ ∃ᶠ z in 𝓝[≠] x, z ∈ A ∧ ρ b z = z := fun hh ↦ h' ⟨ha, hh⟩
    rw [not_frequently, eventually_nhdsWithin_iff] at hd
    exact hd.mono fun z hz hn hzA he ↦ (hz hn ⟨hzA, he⟩).elim
  refine ⟨J, hj, fun A ha ↦ hA A ha.1, ?_⟩
  filter_upwards [h, h1, h2] with z hz hz' hz'' hzx
  rw [hz hzx]
  constructor
  · rintro ⟨⟨A, ha, hza⟩, he⟩
    exact ⟨A, hz'' A ha hzx hza he, hza⟩
  · rintro ⟨A, ha, hza⟩
    exact ⟨⟨A, ha.1, hza⟩, hz' A ha hza⟩

theorem Ga.fan (G : Ga Ω ρ) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x)
    (F : Fib ρ p T D) (hxT : x ∈ T) {S : Set Y} (hS : p x ∈ S) (b : L)
    (hs : ∀ᶠ z in 𝓝 x, Sg Ω ρ z → ρ b z = z → z ∈ T ∧ p z ∈ S)
    (hl : ∀ V ∈ 𝓝 x, ∀ᶠ y in 𝓝 (p x), y ≠ p x → y ∈ S →
      ∃ z ∈ V, Sg Ω ρ z ∧ ρ b z = z ∧ p z = y) :
    Fan S (p x) := by
  obtain ⟨K, hk, hA, h⟩ := G.fixedBr hx hf b
  have hr : ∀ A : K, ∃ R ⊆ (A : Set E3), Branch Ω ρ x R ∧ Ge x R A ∧ R ⊆ T ∧
      InjOn p R := by
    intro A
    refine G.subInj hx hf F (hA A A.2) ?_
    filter_upwards [hs, h] with z hz hz' hzA
    by_cases hn : z = x
    · exact hn.symm ▸ hxT
    obtain ⟨h1, h2⟩ := (hz' hn).2 ⟨_, A.2, hzA⟩
    exact (hz h1 h2).1
  choose R hrA har hg hrt hi using hr
  have : Finite K := hk
  let J := fun A : K ↦ p '' R A
  refine fanOf (finite_range J) (forall_mem_range.2 fun A ↦
    ⟨_, (har A).1.choose_spec.img (F.c.mono (hrt A)) (hi A)⟩) ?_ hS ?_
  · rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact G.projInter hx hf F (har A) (har B) (hrt A) (hrt B) (hi A) (hi B)
  have hl' := hl {z | (z ≠ x → ((Sg Ω ρ z ∧ ρ b z = z) ↔ z ∈ ⋃₀ K)) ∧
      ∀ A : K, z ∈ R A ↔ z ∈ (A : Set E3)} (h.and (eventually_all.2 hg))
  have hq : ∀ᶠ y in 𝓝 (p x), ∀ A : K, y ∈ J A → y ∈ S := by
    refine eventually_all.2 fun A ↦ ?_
    have ha := (har A).1.choose_spec
    filter_upwards [nearProj ha.cpt (F.c.mono (hrt A)) (fun _ hz ↦ hi A hz ha.l)
      (h.and hs)] with y hy
    rintro ⟨z, hz, rfl⟩
    by_cases hn : z = x
    · exact hn.symm ▸ hS
    obtain ⟨h1, h2⟩ := hy z hz rfl
    obtain ⟨h3, h4⟩ := (h1 hn).2 ⟨_, A.2, hrA A hz⟩
    exact (h2 h3 h4).2
  filter_upwards [hl', hq] with y hy hy' hn
  constructor
  · intro hys
    obtain ⟨z, ⟨hz, hz'⟩, h1, h2, he⟩ := hy hn hys
    obtain ⟨A, ha, hzA⟩ := (hz (by rintro rfl; exact hn he.symm)).1 ⟨h1, h2⟩
    let a : K := ⟨A, ha⟩
    exact ⟨_, mem_range_self a, z, (hz' a).2 hzA, he⟩
  · rintro ⟨_, ⟨A, rfl⟩, h'⟩
    exact hy' A h'

def Dp (Ω : Set E3) (ρ : L → E3 → E3) : Set E3 :=
  {z ∈ Ω | ∃ a, a ≠ 1 ∧ ρ a z = z}

structure Lens (Ω : Set E3) (ρ : L → E3 → E3) (x : E3) (p : E3 → Y)
    (S : Set Y) : Prop extends Ga Ω ρ where
  mem : x ∈ Dp Ω ρ
  fix : ∀ a, ρ a x = x
  fib : Fib ρ p (Dp Ω ρ) univ
  op : ∀ V, IsOpen V → IsOpen (p '' (Dp Ω ρ ∩ V))
  sg : ∀ z ∈ Dp Ω ρ, p z ∈ S ↔ Sg Ω ρ z

variable {S : Set Y}

theorem Lens.lift (P : Lens Ω ρ x p S) {V : Set E3} (hV : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (p x), ∃ z ∈ Dp Ω ρ, z ∈ V ∧ p z = y := by
  obtain ⟨W, hw, hwo, hx⟩ := _root_.mem_nhds_iff.1 hV
  filter_upwards [(P.op W hwo).mem_nhds (mem_image_of_mem p ⟨P.mem, hx⟩)] with y hy
  obtain ⟨z, hz, he⟩ := hy
  exact ⟨z, hz.1, hw hz.2, he⟩

theorem Lens.star (P : Lens Ω ρ x p S) (h : p x ∈ S) : Fan S (p x) := by
  refine P.toGa.fan P.mem.1 P.fix P.fib P.mem h 1 ?_ ?_
  · refine Eventually.of_forall fun z hz _ ↦ ?_
    obtain ⟨a, ha, hn⟩ := hz
    have hd : z ∈ Dp Ω ρ := ⟨hn.1.1, a, by
      rintro rfl
      rw [orderOf_one] at ha
      exact ha.ne_one rfl, hn.1.2⟩
    exact ⟨hd, (P.sg z hd).2 ⟨a, ha, hn⟩⟩
  · intro V hv
    filter_upwards [P.lift hv] with y hy _ hys
    obtain ⟨z, hz, hzv, rfl⟩ := hy
    exact ⟨z, hzv, (P.sg z hz).1 hys, P.one z hz.1, rfl⟩

end SL

namespace SL
open Set Metric Topology Filter

variable {L : Type*} [Group L] [Finite L] {Ω O : Set E3} {ρ : L → E3 → E3}
  {x : E3} {U : Set E2} {b : L} {f : E2 → E3} {i : E3 → E2}
  {Y : Type*} [MetricSpace Y] {p : E3 → Y} {S : Set Y}

def MirrorLaw : Prop :=
  let E := Fin 3 → ℝ
  ∀ (U : Set E) (g : E → E) (x : E), IsOpen U → IsPreconnected U → MapsTo g U U → ContinuousOn g U → (∀ z ∈ U, g (g z) = z) → (∃ z ∈ U, g z ≠ z) → x ∈ U → g x = x →
    (∃ V ∈ 𝓝 x, ∀ O : Set E, IsOpen O → IsPreconnected O → x ∈ O → closure O ⊆ U ∩ V → IsCompact (closure O) → (∀ z ∈ U, g z ∈ O ↔ z ∈ O) → ¬ IsPreconnected {z ∈ O | g z ≠ z}) →
    ∃ f : (Fin 2 → ℝ) → E, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧ f 0 = x ∧ ∃ W, IsOpen W ∧ f '' ball 0 1 = {z ∈ U | g z = z} ∩ W

structure Pane (Ω : Set E3) (ρ : L → E3 → E3) (x : E3) (b : L)
    (O : Set E3) (U : Set E2) (f : E2 → E3) (i : E3 → E2) : Prop where
  ne : b ≠ 1
  nb : ∀ a, Nb Ω (ρ a) x O
  op : IsOpen U
  mem : 0 ∈ U
  cf : ContinuousOn f U
  ci : ContinuousOn i (Fx Ω (ρ b) ∩ O)
  zero : f 0 = x
  mf : MapsTo f U (Fx Ω (ρ b) ∩ O)
  mi : MapsTo i (Fx Ω (ρ b) ∩ O) U
  lf : LeftInvOn i f U
  li : LeftInvOn f i (Fx Ω (ρ b) ∩ O)

theorem Ga.pane (G : Ga Ω ρ) (h : MirrorLaw) (hx : x ∈ Ω) (hf : ∀ a, ρ a x = x)
    (hb : orderOf b = 2) (hn : ¬ NMr Ω (ρ b) x) :
    ∃ O U f i, Pane Ω ρ x b O U f i := by
  have h1 : b ≠ 1 := by rintro rfl; simp at hb
  have h2 : ∀ z ∈ Ω, ρ b (ρ b z) = z := by
    intro z hz
    have e : b * b = 1 := by rw [← sq, ← hb, pow_orderOf_eq_one]
    rw [← G.mul _ _ z hz, e, G.one z hz]
  obtain ⟨f, hc, hi, h0, W, hw, him⟩ := h Ω (ρ b) x G.o G.con (G.maps b)
    (G.cont b) h2 (G.eff b h1) hx (hf b) (by
      obtain ⟨-, V, N, H⟩ := mir (G.oq Nat.prime_two hb) ⟨hx, hf b⟩ hn
      refine ⟨V, N.o.mem_nhds N.mem, fun A ho hp ha hs hk hv hpc ↦ ?_⟩
      have hA : A ⊆ Ω := subset_closure.trans (hs.trans inter_subset_left)
      apply H x ⟨⟨hx, hf b⟩, N.mem⟩ A ⟨ho, hp, ha, hk, hs.trans inter_subset_left, hv⟩
        (subset_closure.trans (hs.trans inter_subset_right))
      convert hpc using 1
      ext z
      exact ⟨fun hz ↦ ⟨hz.1, fun he ↦ hz.2 ⟨hA hz.1, he⟩⟩,
        fun hz ↦ ⟨hz.1, fun he ↦ hz.2 he.2⟩⟩)
  change f '' ball 0 1 = Fx Ω (ρ b) ∩ W at him
  have h0b : (0 : E2) ∈ ball 0 1 := mem_ball_self one_pos
  have hwx : x ∈ W := (show x ∈ Fx Ω (ρ b) ∩ W by rw [← him]; exact ⟨_, h0b, h0⟩).2
  obtain ⟨O, hs, hn⟩ := G.nb hx hf hw hwx
  let U := ball 0 1 ∩ f ⁻¹' O
  let i := Function.invFunOn f (closedBall 0 1)
  have hl : ∀ z ∈ closedBall 0 1, i (f z) = z := fun z hz ↦ hi.leftInvOn_invFunOn hz
  have ht : U ⊆ closedBall 0 1 := inter_subset_left.trans ball_subset_closedBall
  have hsub : Fx Ω (ρ b) ∩ O ⊆ f '' ball 0 1 := by
    rw [him]
    exact inter_subset_inter_right _ (subset_closure.trans hs)
  refine ⟨O, U, f, i, h1, hn, (hc.mono ball_subset_closedBall).isOpen_inter_preimage
    isOpen_ball (hn b).o, ⟨h0b, by rw [mem_preimage, h0]; exact (hn b).mem⟩,
    hc.mono ht, (compact_inv (isCompact_closedBall _ _) hc hl).mono
      (hsub.trans (image_mono ball_subset_closedBall)), h0, ?_, ?_, fun z hz ↦ hl z (ht hz), ?_⟩
  · intro z hz
    have h' : f z ∈ f '' ball 0 1 := mem_image_of_mem _ hz.1
    rw [him] at h'
    exact ⟨h'.1, hz.2⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hsub hw
    rw [hl z (ball_subset_closedBall hz)]
    exact ⟨hz, hw.2⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hsub hw
    rw [hl z (ball_subset_closedBall hz)]

theorem Pane.dp (A : Pane Ω ρ x b O U f i) : MapsTo f U (Dp Ω ρ) :=
  fun z hz ↦ ⟨(A.mf hz).1.1, b, A.ne, (A.mf hz).1.2⟩

theorem Lens.center (P : Lens Ω ρ x p S) {z : E3} (hz : z ∈ Dp Ω ρ) (h : p z = p x) :
    z = x := by
  obtain ⟨a, -, ha⟩ := (P.fib.eq x P.mem z hz).1 h.symm
  exact ha.symm.trans (P.fix a)

theorem Lens.orb (P : Lens Ω ρ x p S) (A : Pane Ω ρ x b O U f i) (y : Y) :
    (U ∩ (p ∘ f) ⁻¹' {y}).Finite := by
  by_cases hy : ∃ z ∈ U, p (f z) = y
  · obtain ⟨z, hz, rfl⟩ := hy
    refine (finite_range fun c ↦ i (ρ c (f z))).subset ?_
    rintro w ⟨hw, he⟩
    obtain ⟨a, -, ha⟩ := (P.fib.eq _ (A.dp hz) _ (A.dp hw)).1 (Eq.symm he)
    exact ⟨a, by dsimp; rw [ha, A.lf hw]⟩
  exact finite_empty.subset fun z hz ↦ (hy ⟨z, hz.1, hz.2⟩).elim

theorem Lens.reg (P : Lens Ω ρ x p S) (A : Pane Ω ρ x b O U f i)
    {z : E2} (hz : z ∈ U) (hs : p (f z) ∉ insert (p x) S) :
    ∀ c, ρ c (f z) = f z → c = 1 ∨ c = b :=
  (P.toGa.two (A.dp hz).1 (fun h ↦ hs (Or.inr ((P.sg _ (A.dp hz)).2 h)))
    (A.mf hz).1.2 A.ne).2

theorem Lens.aut (P : Lens Ω ρ x p S) (A : Pane Ω ρ x b O U f i) :
    ∃ G : Set (E2 → E2), G.Finite ∧
      (∀ g ∈ G, ContinuousOn g U ∧ MapsTo g U U ∧ EqOn ((p ∘ f) ∘ g) (p ∘ f) U ∧
        ∃ n : ℕ, 0 < n ∧ EqOn g^[n] id U ∧
          ∀ z ∈ U, p (f z) ∉ insert (p x) S → g z ≠ z) ∧
      ∀ y ∈ U, ∀ z ∈ U, y ≠ z → p (f y) ∉ insert (p x) S →
        p (f y) = p (f z) → ∃ g ∈ G, g y = z := by
  let C : Set L := {c | b * c = c * b ∧ c ≠ 1 ∧ c ≠ b}
  let g := fun c ↦ i ∘ ρ c ∘ f
  have hm : ∀ c ∈ C, MapsTo (ρ c ∘ f) U (Fx Ω (ρ b) ∩ O) := by
    intro c hc z hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := A.mf hz
    refine ⟨⟨P.maps c h1, ?_⟩, ((A.nb c).inv _ h1).2 h3⟩
    rw [Function.comp_apply, ← P.mul _ _ _ h1, hc.1, P.mul _ _ _ h1, h2]
  refine ⟨g '' C, (Set.toFinite _).image _, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    have m : MapsTo (g c) U U := A.mi.comp (hm c hc)
    have e : ∀ z ∈ U, f (g c z) = ρ c (f z) := fun z hz ↦ A.li (hm c hc hz)
    refine ⟨A.ci.comp ((P.cont c).comp A.cf (fun z hz ↦ (A.dp hz).1)) (hm c hc),
      m, fun z hz ↦ ((P.fib.eq _ (A.dp hz) _ (A.dp (m hz))).2
        ⟨c, trivial, (e z hz).symm⟩).symm, orderOf c, orderOf_pos c, ?_, ?_⟩
    · intro z hz
      have he : ∀ n : ℕ, f ((g c)^[n] z) = ρ (c ^ n) (f z) := by
        intro n
        induction n with
        | zero => rw [pow_zero, P.one _ (A.dp hz).1]; rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', e _ (m.iterate n hz), ih, pow_succ',
            P.mul _ _ _ (A.dp hz).1]
      apply A.lf.injOn (m.iterate _ hz) hz
      rw [he, pow_orderOf_eq_one, P.one _ (A.dp hz).1]
    · intro z hz hs he
      have h := (e z hz).symm.trans (congrArg f he)
      exact hc.2.2 ((P.reg A hz hs c h).resolve_left hc.2.1)
  · intro y hy z hz hne hs he
    obtain ⟨c, -, hc⟩ := (P.fib.eq _ (A.dp hy) _ (A.dp hz)).1 he
    have hno : ρ c (f y) ≠ f y := fun h ↦ hne (A.lf.injOn hy hz (h.symm.trans hc))
    have hfy := (A.dp hy).1
    have e : ρ (c⁻¹ * (b * c)) (f y) = f y := by
      rw [P.mul _ _ _ hfy, P.mul _ _ _ hfy, hc, (A.mf hz).1.2, ← hc, P.inv c hfy]
    have hbc := (P.reg A hy hs _ e).resolve_left (by
      intro h
      apply A.ne
      exact mul_right_cancel (b := c) (by
        have h' := congrArg (c * ·) h
        rw [mul_inv_cancel_left, mul_one] at h'
        rw [h', one_mul]))
    have hcC : c ∈ C := by
      refine ⟨?_, fun h ↦ hno (h.symm ▸ P.one _ hfy), fun h ↦ hno (h.symm ▸ (A.mf hy).1.2)⟩
      have h' := congrArg (c * ·) hbc
      rwa [mul_inv_cancel_left] at h'
    exact ⟨g c, mem_image_of_mem g hcC, by change i (ρ c (f y)) = z; rw [hc, A.lf hz]⟩

theorem Lens.fan (P : Lens Ω ρ x p S) (A : Pane Ω ρ x b O U f i) :
    Fan ((p ∘ f) ⁻¹' insert (p x) S) 0 := by
  have he : i x = 0 := by rw [← A.zero, A.lf A.mem]
  have h0 : x ∈ Fx Ω (ρ b) ∩ O := ⟨⟨P.mem.1, P.fix b⟩, (A.nb b).mem⟩
  have F : Fib ρ i (Fx Ω (ρ b) ∩ O) {1} := by
    refine ⟨A.ci, fun z hz w hw ↦ ⟨fun h ↦ ⟨1, rfl, ?_⟩, ?_⟩⟩
    · rw [P.one _ hz.1.1, A.li.injOn hz hw h]
    rintro ⟨c, hc, rfl⟩
    rw [mem_singleton_iff.1 hc, P.one _ hz.1.1]
  rw [← he]
  refine P.toGa.fan P.mem.1 P.fix F h0 ?_ b ?_ ?_
  · rw [mem_preimage, Function.comp_apply, A.li h0]
    exact mem_insert _ _
  · filter_upwards [(A.nb b).o.mem_nhds (A.nb b).mem] with z hz hs hb
    have ho := (A.nb b).subO hz
    have h : z ∈ Fx Ω (ρ b) ∩ O := ⟨⟨ho, hb⟩, hz⟩
    refine ⟨h, ?_⟩
    rw [mem_preimage, Function.comp_apply, A.li h]
    exact Or.inr ((P.sg _ ⟨ho, b, A.ne, hb⟩).2 hs)
  · intro V hv
    rw [he]
    have hc := A.cf.continuousAt (A.op.mem_nhds A.mem)
    rw [← A.zero] at hv
    filter_upwards [A.op.mem_nhds A.mem, hc.preimage_mem_nhds hv] with y hy h'y hn hs
    refine ⟨f y, h'y, (P.sg _ (A.dp hy)).1 ?_, (A.mf hy).1.2, A.lf hy⟩
    refine (mem_insert_iff.1 hs).resolve_left fun h ↦ hn ?_
    exact A.lf.injOn hy A.mem ((P.center (A.dp hy) h).trans A.zero.symm)

theorem Lens.opReg (P : Lens Ω ρ x p S) (A : Pane Ω ρ x b O U f i)
    (V : Set E2) (hv : V ⊆ U \ (p ∘ f) ⁻¹' insert (p x) S) (ho : IsOpen V) :
    IsOpen ((p ∘ f) '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hu, hs⟩ := hv hz
  obtain ⟨⟨h1, h2⟩, h3⟩ := A.mf hu
  have hr : ∀ᶠ w in 𝓝 (f z), ∀ c, c ≠ 1 → ρ c w = w → c = b := by
    refine eventually_all.2 fun c ↦ ?_
    by_cases h : ρ c (f z) = f z
    · exact Eventually.of_forall fun w hc _ ↦ (P.reg A hu hs c h).resolve_left hc
    have hc := (P.cont c).continuousAt (P.o.mem_nhds h1)
    filter_upwards [(hc.prodMk_nhds continuousAt_id).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds h)] with w hw _ he
    exact (hw he).elim
  have hi := (A.ci _ (A.mf hu)).preimage_mem_nhdsWithin
    (ho.mem_nhds (show i (f z) ∈ V by rw [A.lf hu]; exact hz))
  obtain ⟨W, hw, hw'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hi
  obtain ⟨D, hd, hdo, hd0⟩ := _root_.mem_nhds_iff.1
    (hr.and (inter_mem hw ((A.nb b).o.mem_nhds h3)))
  refine mem_of_superset ((P.op D hdo).mem_nhds (mem_image_of_mem p ⟨A.dp hu, hd0⟩)) ?_
  rintro _ ⟨w, ⟨⟨hwO, c, hc, he⟩, hwd⟩, rfl⟩
  obtain ⟨ha, hwW, hwO'⟩ := hd hwd
  have hb : w ∈ Fx Ω (ρ b) ∩ O := ⟨⟨hwO, (ha c hc he) ▸ he⟩, hwO'⟩
  exact ⟨i w, hw' ⟨hwW, hb⟩, congrArg p (A.li hb)⟩

end SL

namespace SL
open Set Metric Topology Filter

variable {L : Type*} [Group L] [Finite L] {Ω : Set E3} {ρ : L → E3 → E3}
  {x : E3} {Y : Type} [MetricSpace Y] {p : E3 → Y} {S : Set Y}

theorem Lens.avoid (P : Lens Ω ρ x p S) (h : p x ∉ S) : Sᶜ ∈ 𝓝 (p x) := by
  filter_upwards [P.lift (P.toGa.typeAt P.mem.1 P.fix)] with y hy
  obtain ⟨z, h1, h2, rfl⟩ := hy
  intro hs
  obtain ⟨a, ha, hn⟩ := (P.sg _ h1).1 hs
  exact h ((P.sg _ P.mem).2 ⟨a, ha, (h2 a ha hn.1.2).1 hn⟩)

theorem Lens.pages (P : Lens Ω ρ x p S) (h : MirrorLaw) :
  let D := E2
  let T := fun {Y : Type} [TopologicalSpace Y] (S : Set Y) (x : Y) ↦
    ∃ L : Set (Set Y), L.Finite ∧ (∀ A ∈ L, ∃ f : ℝ → Y, ∃ a b, a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a = x ∧ f '' Icc a b = A) ∧
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → A ∩ B ⊆ {x}) ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ y = x ∨ y ∈ ⋃₀ L
  let B := insert (p x) S
  let Q := fun (q : D → Y) ↦
    ∃ U, IsOpen U ∧ 0 ∈ U ∧ ContinuousOn q U ∧ q 0 = (p x) ∧ (∀ z ∈ U, q z = (p x) → z = 0) ∧
    (∀ y, (U ∩ q ⁻¹' {y}).Finite) ∧ T (q ⁻¹' B) 0 ∧
    (∀ V ⊆ U \ q ⁻¹' B, IsOpen V → IsOpen (q '' V)) ∧
    ∃ G : Set (D → D), G.Finite ∧
      (∀ g ∈ G, ContinuousOn g U ∧ MapsTo g U U ∧ EqOn (q ∘ g) q U ∧ ∃ n : ℕ, 0 < n ∧ EqOn g^[n] id U ∧ ∀ z ∈ U, q z ∉ B → g z ≠ z) ∧
      ∀ y ∈ U, ∀ z ∈ U, y ≠ z → q y ∉ B → q y = q z → ∃ g ∈ G, g y = z
  ∃ K : Set (D → Y), K.Finite ∧ (∀ q ∈ K, Q q) ∧
    ∀ V ∈ 𝓝 (0 : D), B ∪ (⋃ q ∈ K, q '' V) ∈ 𝓝 (p x) := by
  classical
  let I := {b : L // orderOf b = 2 ∧ ¬ NMr Ω (ρ b) x}
  choose O U f i A using fun b : I ↦ P.toGa.pane h P.mem.1 P.fix b.2.1 b.2.2
  let q := fun b ↦ p ∘ f b
  refine ⟨range q, finite_range _, forall_mem_range.2 fun b ↦ ?_, fun V hv ↦ ?_⟩
  · have a := A b
    refine ⟨U b, a.op, a.mem, P.fib.c.comp a.cf a.dp, congrArg p a.zero, ?_,
      P.orb a, (P.fan a).out, P.opReg a, P.aut a⟩
    intro z hz he
    exact a.lf.injOn hz a.mem ((P.center (a.dp hz) he).trans a.zero.symm)
  have H : ∀ᶠ z in 𝓝 x, ∀ b : I, ρ b z = z → z ∈ f b '' V := by
    refine eventually_all.2 fun b ↦ ?_
    have a := A b
    have h0 : x ∈ Fx Ω (ρ b) ∩ O b := ⟨⟨P.mem.1, P.fix b⟩, (a.nb b).mem⟩
    have he : i b x = 0 := by rw [← a.zero, a.lf a.mem]
    have hc := (a.ci x h0).preimage_mem_nhdsWithin (show V ∈ 𝓝 (i b x) by rwa [he])
    obtain ⟨W, hw, hw'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hc
    filter_upwards [hw, (a.nb b).o.mem_nhds (a.nb b).mem] with z hz ho hf
    have hm : z ∈ Fx Ω (ρ b) ∩ O b := ⟨⟨(a.nb b).subO ho, hf⟩, ho⟩
    exact ⟨i b z, hw' ⟨hz, hm⟩, a.li hm⟩
  filter_upwards [P.lift ((P.toGa.typeAt P.mem.1 P.fix).and H)] with y hy
  obtain ⟨z, hz, ⟨ht, hc⟩, rfl⟩ := hy
  by_cases hs : p z ∈ S
  · exact Or.inl (Or.inr hs)
  obtain ⟨b, hb, hf⟩ := hz.2
  obtain ⟨ho, hn⟩ := (P.toGa.two hz.1 (fun h' ↦ hs ((P.sg _ hz).2 h')) hf hb).1
  let j : I := ⟨b, ho, fun h' ↦ hn ((ht b (by rw [ho]; exact Nat.prime_two) hf).2 h')⟩
  obtain ⟨w, hw, he⟩ := hc j hf
  exact Or.inr (mem_iUnion₂.2 ⟨q j, mem_range_self j, w, hw, congrArg p he⟩)

section
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {W : Set M} {c : M → N} {a : M → M} {b : N → N} {t : M}

def Live (a : M → M) (t : M) : Prop :=
  a t = t ∧ ∀ U : Set M, IsOpen U → t ∈ U → ∃ y ∈ U, a y ≠ y

def Nsep (a : M → M) (t : M) : Prop :=
  ∀ V : Set M, V ∈ 𝓝 t → ∃ U ⊆ V, IsOpen U ∧ t ∈ U ∧ IsPreconnected U ∧
    MapsTo a U U ∧ IsPreconnected {y ∈ U | a y ≠ y}

structure Shift (W : Set M) (c : M → N) (a : M → M) (b : N → N) : Prop where
  o : IsOpen W
  ct : ContinuousOn c W
  inj : InjOn c W
  op : ∀ U ⊆ W, IsOpen U → IsOpen (c '' U)
  maps : MapsTo a W W
  eq : ∀ y ∈ W, b (c y) = c (a y)

theorem Shift.live (d : Shift W c a b) (ht : t ∈ W) (h : Live a t) : Live b (c t) := by
  refine ⟨by rw [d.eq t ht, h.1], fun U ho hu ↦ ?_⟩
  obtain ⟨y, ⟨hy, hyu⟩, hn⟩ := h.2 _ (d.ct.isOpen_inter_preimage d.o ho) ⟨ht, hu⟩
  exact ⟨c y, hyu, fun he ↦ hn (d.inj (d.maps hy) hy ((d.eq _ hy).symm.trans he))⟩

theorem Shift.thin (d : Shift W c a b) (ht : t ∈ W) (h : Nsep a t) : Nsep b (c t) := by
  intro V hv
  obtain ⟨U, hs, ho, hu, hp, hm, hc⟩ := h _
    (inter_mem (d.o.mem_nhds ht) ((d.ct.continuousAt (d.o.mem_nhds ht)).preimage_mem_nhds hv))
  have hw := hs.trans inter_subset_left
  refine ⟨c '' U, image_subset_iff.2 (hs.trans inter_subset_right), d.op U hw ho,
    mem_image_of_mem _ hu, hp.image c (d.ct.mono hw), ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨a y, hm hy, (d.eq y (hw hy)).symm⟩
  have he : {y ∈ c '' U | b y ≠ y} = c '' {y ∈ U | a y ≠ y} := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hn⟩
      exact ⟨y, ⟨hy, fun e ↦ hn (by rw [d.eq y (hw hy), e])⟩, rfl⟩
    rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hy,
      fun e ↦ hn (d.inj (hw (hm hy)) (hw hy) ((d.eq y (hw hy)).symm.trans e))⟩
  rw [he]
  exact hc.image c (d.ct.mono fun _ hy ↦ hw hy.1)

end

theorem Ga.live (G : Ga Ω ρ) (hx : x ∈ Ω) (a : L) :
    Live (ρ a) x ↔ a ≠ 1 ∧ ρ a x = x := by
  constructor
  · intro h
    refine ⟨?_, h.1⟩
    rintro rfl
    obtain ⟨z, hz, hn⟩ := h.2 Ω G.o hx
    exact hn (G.one z hz)
  rintro ⟨ha, he⟩
  refine ⟨he, fun U hu hxU ↦ ?_⟩
  let n := orderOf a / (orderOf a).minFac
  have hq := Nat.minFac_prime (mt orderOf_eq_one_iff.1 ha)
  have : Fact (orderOf a).minFac.Prime := ⟨hq⟩
  have h1 : orderOf (a ^ n) = (orderOf a).minFac :=
    orderOf_pow_orderOf_div (orderOf_pos a).ne' (Nat.minFac_dvd _)
  obtain ⟨z, ⟨hz, hz'⟩, hn⟩ := (G.oq hq h1).nd hx (hu.inter G.o) ⟨hxU, hx⟩
  refine ⟨z, hz, fun h ↦ hn ⟨hz', ?_⟩⟩
  rw [← G.iter a n z hz', Function.iterate_fixed h]

theorem Ga.thin (G : Ga Ω ρ) (hx : x ∈ Ω) (a : L) (he : ρ a x = x) :
    Nsep (ρ a) x ↔ NMr Ω (ρ a) x := by
  have eq : ∀ U ⊆ Ω, {y ∈ U | ρ a y ≠ y} = U \ Fx Ω (ρ a) := by
    intro U hu
    ext z
    exact ⟨fun hz ↦ ⟨hz.1, fun h ↦ hz.2 h.2⟩, fun hz ↦ ⟨hz.1, fun h ↦ hz.2 ⟨hu hz.1, h⟩⟩⟩
  constructor
  · intro h
    refine ⟨⟨hx, he⟩, fun V hv hvx ↦ ?_⟩
    obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hv.inter G.o).mem_nhds ⟨hvx, hx⟩)
    obtain ⟨U, hu, ho, hxU, hp, hm, hc⟩ := h _ (ball_mem_nhds x hr)
    have hk := closure_minimal (hu.trans ball_subset_closedBall) isClosed_closedBall
    have hΩ := hk.trans (hs.trans inter_subset_right)
    rw [eq U (subset_closure.trans hΩ)] at hc
    refine ⟨U, ⟨ho, hp, hxU, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hk,
      hΩ, fun y hy ↦ ⟨fun h' ↦ ?_, fun h' ↦ hm h'⟩⟩, hk.trans (hs.trans inter_subset_left), hc⟩
    have h' := hm.iterate (orderOf a - 1) h'
    rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ orderOf a from orderOf_pos a), G.iter a _ y hy,
      pow_orderOf_eq_one, G.one y hy] at h'
  intro h V hv
  obtain ⟨W, hw, hw', hxW⟩ := _root_.mem_nhds_iff.1 hv
  obtain ⟨U, hn, hs, hc⟩ := h.2 W hw' hxW
  rw [← eq U hn.subO] at hc
  exact ⟨U, subset_closure.trans (hs.trans hw), hn.o, hn.mem, hn.con,
    fun _ hz ↦ (hn.inv _ (hn.subO hz)).2 hz, hc⟩

theorem Ga.mark (G : Ga Ω ρ) (hx : x ∈ Ω) :
    Sg Ω ρ x ↔ ∃ a, Live (ρ a) x ∧ Nsep (ρ a) x := by
  constructor
  · rintro ⟨a, ha, hn⟩
    exact ⟨a, (G.live hx a).2 ⟨mt orderOf_eq_one_iff.2 ha.ne_one, hn.1.2⟩,
      (G.thin hx a hn.1.2).2 hn⟩
  rintro ⟨a, hl, ht⟩
  obtain ⟨ha, he⟩ := (G.live hx a).1 hl
  by_contra hs
  exact (G.two hx hs he ha).1.2 ((G.thin hx a he).1 ht)

section

open OMA.S_mo_420360
variable {Γ M : Type} [Group Γ] [TopologicalSpace M] [MulAction Γ M]
  [ContinuousConstSMul Γ M]

def Act (a : Γ) (y : M) := a • y

theorem conjug (g a : Γ) :
    Shift (univ : Set M) (Act g) (Act a) (Act (g * a * g⁻¹)) := by
  refine ⟨isOpen_univ, (continuous_const_smul g).continuousOn,
    (MulAction.injective g).injOn, fun U _ hu ↦ isOpenMap_smul g U hu,
    mapsTo_univ _ _, fun y _ ↦ ?_⟩
  simp [Act, mul_smul]

def Mark (Γ : Type) [Group Γ] [MulAction Γ M] (y : M) : Prop :=
  ∃ a : Γ, Live (Act a) y ∧ Nsep (Act a) y

def Marked (Γ M : Type) [Group Γ] [TopologicalSpace M] [MulAction Γ M] :
    Set ↥(singularLocus Γ M) :=
  {y | y.val ∈ Quotient.mk (MulAction.orbitRel Γ M) '' {t | Mark Γ t}}

theorem sing_iff (y : M) :
    Quotient.mk (MulAction.orbitRel Γ M) y ∈ singularLocus Γ M ↔
      ∃ a : Γ, Live (Act a) y := by
  constructor
  · rintro ⟨z, ⟨a, ha⟩, he⟩
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1
      (MulAction.orbitRel_apply.1 (Quotient.exact he.symm))
    exact ⟨_, (conjug g a).live trivial ha⟩
  exact fun h ↦ ⟨y, h, rfl⟩

theorem marked_iff (y : M) (u : ↥(singularLocus Γ M))
    (hu : u.val = Quotient.mk (MulAction.orbitRel Γ M) y) : u ∈ Marked Γ M ↔ Mark Γ y := by
  constructor
  · rintro ⟨z, ⟨a, ha, hn⟩, he⟩
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1
      (MulAction.orbitRel_apply.1 (Quotient.exact (hu.symm.trans he.symm)))
    exact ⟨_, (conjug g a).live trivial ha, (conjug g a).thin trivial hn⟩
  exact fun h ↦ ⟨y, h, hu.symm⟩

end

end SL

namespace SL
open Set Metric Topology Filter
open OMA.S_mo_420360
open MulAction (stabilizer)

variable {Γ M : Type} [Group Γ] [TopologicalSpace M] [MulAction Γ M]
  [ContinuousConstSMul Γ M] {t : M} {W : Set M} {c : OpenPartialHomeomorph M E3}

structure Cut (Γ : Type) [Group Γ] [MulAction Γ M] (t : M) (W : Set M)
    (c : OpenPartialHomeomorph M E3) : Prop where
  o : IsOpen W
  mem : t ∈ W
  src : W ⊆ c.source
  con : IsPreconnected W
  maps : ∀ a : stabilizer Γ t, MapsTo (Act a.val) W W
  sep : ∀ a : Γ, ∀ z ∈ W, Act a z ∈ W → a • t = t

theorem sliceAt (Γ : Type) [Group Γ] [MulAction Γ M] [ContinuousConstSMul Γ M]
    [T2Space M] [ChartedSpace E3 M] [ProperlyDiscontinuousSMul Γ M] (t : M) :
    ∃ W c, Cut Γ t W c := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E3 M
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E3 M
  have : Finite (stabilizer Γ t) := ProperlyDiscontinuousSMul.finite_stabilizer t
  obtain ⟨U, hu, hd⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ t
  let c := chartAt E3 t
  obtain ⟨V, hv, ho, ht⟩ := _root_.mem_nhds_iff.1 (inter_mem hu (chart_source_mem_nhds E3 t))
  let A := ⋂ a : stabilizer Γ t, Act a.val ⁻¹' V
  have ha : IsOpen A := isOpen_iInter_of_finite fun a ↦ ho.preimage (continuous_const_smul a.val)
  have hm : t ∈ A := mem_iInter.2 fun a ↦ by
    change a.val • t ∈ V
    rwa [show a.val • t = t from a.property]
  have hs : A ⊆ U ∩ c.source := fun z hz ↦ hv (by
    have h : (1 : Γ) • z ∈ V := mem_iInter.1 hz (1 : stabilizer Γ t)
    rwa [one_smul] at h)
  let W := connectedComponentIn A t
  have hw : W ⊆ U ∩ c.source := (connectedComponentIn_subset A t).trans hs
  refine ⟨W, c, ha.connectedComponentIn, mem_connectedComponentIn hm, hw.trans inter_subset_right,
    isPreconnected_connectedComponentIn, fun a z hz ↦ ?_, fun a z hz he ↦ ?_⟩
  · have h : Act a.val '' W ⊆ W := by
      refine (isPreconnected_connectedComponentIn.image _
        (continuous_const_smul a.val).continuousOn).subset_connectedComponentIn
          ⟨t, mem_connectedComponentIn hm, a.property⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      refine mem_iInter.2 fun b ↦ ?_
      change b.val • (a.val • y) ∈ V
      rw [← mul_smul]
      exact mem_iInter.1 (connectedComponentIn_subset A t hy) (b * a)
    exact h (mem_image_of_mem _ hz)
  exact hd a ⟨_, ⟨z, (hw hz).1, rfl⟩, (hw he).1⟩

namespace Cut

variable (d : Cut Γ t W c)

include d in
def res : stabilizer Γ t →* Equiv.Perm W where
  toFun a :=
    { toFun := fun z ↦ ⟨Act a.val z.val, d.maps a z.property⟩
      invFun := fun z ↦ ⟨Act (a⁻¹).val z.val, d.maps a⁻¹ z.property⟩
      left_inv := fun z ↦ Subtype.ext (inv_smul_smul a.val z.val)
      right_inv := fun z ↦ Subtype.ext (smul_inv_smul a.val z.val) }
  map_one' := Equiv.ext fun z ↦ Subtype.ext (one_smul Γ z.val)
  map_mul' a b := Equiv.ext fun z ↦ Subtype.ext (mul_smul a.val b.val z.val)

noncomputable def rep (a : d.res.range) : stabilizer Γ t :=
  (d.res.rangeRestrict_surjective a).choose

theorem rep_eq (a : d.res.range) (z : W) : Act (d.rep a).val z.val = (a.val z).val := by
  have e : d.res.rangeRestrict (d.rep a) = a := (d.res.rangeRestrict_surjective a).choose_spec
  exact congrArg (fun b : d.res.range ↦ (b.val z).val) e

noncomputable def act (a : d.res.range) (z : E3) : E3 :=
  c (Act (d.rep a).val (c.symm z))

theorem eq (a : d.res.range) {z : M} (hz : z ∈ W) :
    d.act a (c z) = c (Act (d.rep a).val z) := by
  rw [act, c.left_inv (d.src hz)]

theorem eq' (a : d.res.range) (z : W) : d.act a (c z.val) = c (a.val z).val := by
  rw [d.eq a z.property, d.rep_eq]

theorem shift (a : stabilizer Γ t) :
    Shift W c (Act a.val) (d.act (d.res.rangeRestrict a)) := by
  refine ⟨d.o, c.continuousOn.mono d.src, c.injOn.mono d.src,
    fun U hu ho ↦ c.isOpen_image_of_subset_source ho (hu.trans d.src), d.maps a,
    fun z hz ↦ ?_⟩
  exact d.eq' (d.res.rangeRestrict a) ⟨z, hz⟩

include d in
theorem target : c '' W ⊆ c.target := by
  rintro _ ⟨z, hz, rfl⟩
  exact c.map_source (d.src hz)

theorem back (a : d.res.range) :
    Shift (c '' W) c.symm (d.act a) (Act (d.rep a).val) := by
  refine ⟨c.isOpen_image_of_subset_source d.o d.src, c.continuousOn_symm.mono d.target,
    c.symm.injOn.mono d.target,
    fun U hu ho ↦ c.symm.isOpen_image_of_subset_source ho (hu.trans d.target), ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [d.eq a hz]
    exact mem_image_of_mem _ (d.maps (d.rep a) hz)
  rintro _ ⟨z, hz, rfl⟩
  rw [d.eq a hz, c.left_inv (d.src hz), c.left_inv (d.src (d.maps (d.rep a) hz))]

theorem ga : Ga (c '' W) d.act := by
  refine ⟨c.isOpen_image_of_subset_source d.o d.src,
    d.con.image _ (c.continuousOn.mono d.src), ?_, ?_, fun a ↦ (d.back a).maps, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact d.eq' 1 ⟨z, hz⟩
  · rintro a b _ ⟨z, hz, rfl⟩
    let y : W := ⟨z, hz⟩
    exact (d.eq' (a * b) y).trans
      (((congrArg (d.act a) (d.eq' b y)).trans (d.eq' a (b.val y))).symm)
  · intro a
    have hm : MapsTo c.symm (c '' W) W := by
      rintro _ ⟨z, hz, rfl⟩
      rwa [c.left_inv (d.src hz)]
    exact (c.continuousOn.mono d.src).comp
      ((continuous_const_smul (d.rep a).val).continuousOn.comp
        (c.continuousOn_symm.mono d.target) hm) ((d.maps _).comp hm)
  intro a ha
  by_contra! he
  apply ha
  apply Subtype.ext
  apply Equiv.ext
  intro z
  exact Subtype.ext (c.injOn (d.src (a.val z).property) (d.src z.property)
    ((d.eq' a z).symm.trans (he _ (mem_image_of_mem _ z.property))))

theorem fixed (a : d.res.range) : d.act a (c t) = c t := by
  rw [d.eq a d.mem, show Act (d.rep a).val t = t from (d.rep a).property]

theorem finite [ProperlyDiscontinuousSMul Γ M] : Finite d.res.range := by
  have : Finite (stabilizer Γ t) := ProperlyDiscontinuousSMul.finite_stabilizer t
  exact Finite.of_surjective _ d.res.rangeRestrict_surjective

variable [ProperlyDiscontinuousSMul Γ M]

theorem sing {z : M} (hz : z ∈ W) :
    Quotient.mk (MulAction.orbitRel Γ M) z ∈ singularLocus Γ M ↔ c z ∈ Dp (c '' W) d.act := by
  have := d.finite
  rw [sing_iff]
  have h : c z ∈ c '' W := mem_image_of_mem _ hz
  constructor
  · rintro ⟨a, ha⟩
    let b : stabilizer Γ t := ⟨a, d.sep a z hz (ha.1.symm ▸ hz)⟩
    exact ⟨h, _, (d.ga.live h _).1 ((d.shift b).live hz ha)⟩
  rintro ⟨_, a, ha⟩
  have he := (d.back a).live h ((d.ga.live h a).2 ha)
  rw [c.left_inv (d.src hz)] at he
  exact ⟨_, he⟩

theorem mark {z : M} (hz : z ∈ W) :
    Mark Γ z ↔ Sg (c '' W) d.act (c z) := by
  have h : c z ∈ c '' W := mem_image_of_mem _ hz
  have := d.finite
  rw [d.ga.mark h]
  constructor
  · rintro ⟨a, ha, hn⟩
    let b : stabilizer Γ t := ⟨a, d.sep a z hz (ha.1.symm ▸ hz)⟩
    exact ⟨_, (d.shift b).live hz ha, (d.shift b).thin hz hn⟩
  rintro ⟨a, ha, hn⟩
  have he := (d.back a).live h ha
  have ht := (d.back a).thin h hn
  rw [c.left_inv (d.src hz)] at he ht
  exact ⟨_, he, ht⟩

theorem fiber {z w : M} (hz : z ∈ W) (hw : w ∈ W) :
    Quotient.mk (MulAction.orbitRel Γ M) z = Quotient.mk (MulAction.orbitRel Γ M) w ↔
    ∃ a, d.act a (c z) = c w := by
  constructor
  · intro e
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.1
      (MulAction.orbitRel_apply.1 (Quotient.exact e.symm))
    let b : stabilizer Γ t := ⟨a, d.sep a z hz hw⟩
    exact ⟨_, (d.shift b).eq z hz⟩
  rintro ⟨a, he⟩
  rw [d.eq a hz] at he
  exact Eq.symm (Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
    ⟨(d.rep a).val, c.injOn (d.src (d.maps (d.rep a) hz)) (d.src hw) he⟩)))

end Cut
end SL

namespace SL
open Set Metric Topology Filter OMA.S_mo_420360

theorem lenses (h : MirrorLaw) :
  ∀ (Γ M : Type) [Group Γ] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (Fin 3 → ℝ) M] [MulAction Γ M] [ContinuousConstSMul Γ M]
      [ProperlyDiscontinuousSMul Γ M],
  let D := Fin 2 → ℝ
  let X := ↥(singularLocus Γ M)
  let T := fun {Y : Type} [TopologicalSpace Y] (S : Set Y) (x : Y) ↦
    ∃ L : Set (Set Y), L.Finite ∧ (∀ A ∈ L, ∃ f : ℝ → Y, ∃ a b, a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a = x ∧ f '' Icc a b = A) ∧
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → A ∩ B ⊆ {x}) ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ y = x ∨ y ∈ ⋃₀ L
  ∃ S : Set X, IsClosed S ∧ (∀ x ∈ S, T S x) ∧ ∀ x : X,
  let B := insert x S
  let Q := fun (q : D → X) ↦
    ∃ U, IsOpen U ∧ 0 ∈ U ∧ ContinuousOn q U ∧ q 0 = x ∧ (∀ z ∈ U, q z = x → z = 0) ∧
    (∀ y, (U ∩ q ⁻¹' {y}).Finite) ∧ T (q ⁻¹' B) 0 ∧
    (∀ V ⊆ U \ q ⁻¹' B, IsOpen V → IsOpen (q '' V)) ∧
    ∃ G : Set (D → D), G.Finite ∧
      (∀ g ∈ G, ContinuousOn g U ∧ MapsTo g U U ∧ EqOn (q ∘ g) q U ∧ ∃ n : ℕ, 0 < n ∧ EqOn g^[n] id U ∧ ∀ z ∈ U, q z ∉ B → g z ≠ z) ∧
      ∀ y ∈ U, ∀ z ∈ U, y ≠ z → q y ∉ B → q y = q z → ∃ g ∈ G, g y = z
  ∃ L : Set (D → X), L.Finite ∧ (∀ q ∈ L, Q q) ∧
    ∀ V ∈ 𝓝 (0 : D), B ∪ (⋃ q ∈ L, q '' V) ∈ 𝓝 x := by
  classical
  intro Γ M _ _ _ _ _ _ _ _
  let X := ↥(singularLocus Γ M)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin 3 → ℝ) M
  have hπ : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel Γ M)) :=
    MulAction.isOpenQuotientMap_quotientMk
  have : LocallyCompactSpace (Quotient (MulAction.orbitRel Γ M)) := hπ.locallyCompactSpace
  have : SecondCountableTopology (Quotient (MulAction.orbitRel Γ M)) :=
    ContinuousConstSMul.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let π := Quotient.mk (MulAction.orbitRel Γ M)
  have hL : ∀ u : X, ∃ (t : M) (W : Set M) (c : OpenPartialHomeomorph M E3), ∃ (d : Cut Γ t W c) (p : E3 → X),
      p (c t) = u ∧ Lens (c '' W) d.act (c t) p (Marked Γ M) := by
    intro u
    obtain ⟨t, ht⟩ := Quotient.exists_rep u.val
    obtain ⟨W, c, d⟩ := sliceAt Γ t
    let p : E3 → X := fun z ↦
      if h : π (c.symm z) ∈ singularLocus Γ M then ⟨_, h⟩ else u
    have ep : ∀ z ∈ Dp (c '' W) d.act, (p z).val = π (c.symm z) := by
      rintro z ⟨⟨w, hw, rfl⟩, he⟩
      have hm : π (c.symm (c w)) ∈ singularLocus Γ M := by
        rw [c.left_inv (d.src hw)]
        exact (d.sing hw).2 ⟨mem_image_of_mem _ hw, he⟩
      simp only [p, dif_pos hm]
    have ep' : ∀ z ∈ W, c z ∈ Dp (c '' W) d.act → (p (c z)).val = π z := by
      intro z hz hs
      rw [ep _ hs, c.left_inv (d.src hz)]
    have h0 : c t ∈ Dp (c '' W) d.act :=
      (d.sing d.mem).1 (show π t ∈ singularLocus Γ M by rw [show π t = u.val from ht]; exact u.property)
    refine ⟨t, W, c, d, p, Subtype.ext ((ep' t d.mem h0).trans ht), d.ga, h0, d.fixed,
      ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [IsInducing.subtypeVal.continuousOn_iff]
      exact (hπ.continuous.comp_continuousOn
        (c.continuousOn_symm.mono (show Dp (c '' W) d.act ⊆ c.target from
          fun z hz ↦ d.target hz.1))).congr (fun z hz ↦ ep z hz)
    · rintro _ ⟨⟨z, hz, rfl⟩, h⟩ _ ⟨⟨w, hw, rfl⟩, h'⟩
      rw [← Subtype.val_inj, ep' z hz ⟨mem_image_of_mem _ hz, h⟩,
        ep' w hw ⟨mem_image_of_mem _ hw, h'⟩]
      exact (d.fiber hz hw).trans (by simp)
    · intro V hv
      have he : p '' (Dp (c '' W) d.act ∩ V) =
          Subtype.val ⁻¹' (π '' (W ∩ c ⁻¹' V)) := by
        ext y
        constructor
        · rintro ⟨_, ⟨⟨⟨z, hz, rfl⟩, h⟩, hv⟩, rfl⟩
          exact ⟨z, ⟨hz, hv⟩, (ep' z hz ⟨mem_image_of_mem _ hz, h⟩).symm⟩
        rintro ⟨z, hz, he⟩
        have hs : c z ∈ Dp (c '' W) d.act := (d.sing hz.1).1
          (show π z ∈ singularLocus Γ M by rw [he]; exact y.property)
        exact ⟨c z, ⟨hs, hz.2⟩, Subtype.ext ((ep' z hz.1 hs).trans he)⟩
      rw [he]
      exact (hπ.isOpenMap _ ((c.continuousOn.mono d.src).isOpen_inter_preimage d.o hv)).preimage
        continuous_subtype_val
    · rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      exact (marked_iff z _ (ep' z hz ⟨mem_image_of_mem _ hz, h⟩)).trans (d.mark hz)
  refine ⟨Marked Γ M, isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 ?_), ?_, ?_⟩
  · intro u hu
    obtain ⟨t, W, c, d, p, rfl, P⟩ := hL u
    have := d.finite
    exact P.avoid hu
  · intro u hu
    obtain ⟨t, W, c, d, p, rfl, P⟩ := hL u
    have := d.finite
    exact (P.star hu).out
  intro u
  obtain ⟨t, W, c, d, p, rfl, P⟩ := hL u
  have := d.finite
  exact P.pages h

end SL


theorem OMA.solution : OMA.R_mo_420360_R1.H2 := by
  exact SL.lenses

