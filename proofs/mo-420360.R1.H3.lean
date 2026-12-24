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

theorem Rh_cst {A : Set E3} (hp0 : (p : R) = 0) (b : Bool) (h : Ac A g) (r : R) : Rh b p h (cl A 1 (cst r)) = 0 := by
  have h1 : TM h (cl A 1 (cst r)) = cl A 1 (cst r) := by
    rw [T_cl]; congr 1; funext l; simp [pb_apply, cst]
  cases b
  · exact (T_eq_of_D h).2 h1
  · change NM p h _ = 0
    rw [N_fix p h h1, hp0, zero_smul]

end J1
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
abbrev E2 := Fin 2 → ℝ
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

theorem jcBd (hJ : JC J) : ∃ h : E2 → X, Bd (sphere (0 : E2) 1) J h := by
  obtain ⟨p, q, A, B, h1, h2, h3, rfl⟩ := hJ
  obtain ⟨A', B', g1, g2, g3, g4⟩ := sqJ one_pos
  obtain ⟨h, hb, -⟩ := bd2 g1 g2 g3 h1 h2 h3
  exact ⟨h, by rw [g4]; exact hb⟩

end P2
end SL

open Set Metric Topology Filter

namespace SL
section J1
variable {R : Type*} [CommRing R]
variable {n k p : ℕ} {A B O O' F : Set E3} {f f' : List E3 → R} {g : E3 → E3}

structure Tw4 (p : ℕ) (g : E3 → E3) (A : ℕ → Set E3) : Prop where
  ac : ∀ j, Ac (A j) g
  op : Op p (A 0) g
  anti : Antitone A
  bx : ∀ j, j < 4 → ∃ q q', q ≤ q' ∧ A (j + 1) ⊆ Icc q q' ∧ Icc q q' ⊆ A j

variable {A : ℕ → Set E3}
theorem Tw4.op' (T : Tw4 p g A) (j : ℕ) : Op p (A j) g := fun x hx => T.op x (T.anti (Nat.zero_le j) hx)

theorem Tw4.box (T : Tw4 p g A) (j : ℕ) (hj : j < 4) {x : Mo R (A j) (k + 2)} (hd : dM x = 0) :
    ∃ y : Mo R (A (j + 1)) (k + 1), dM y = rsM (T.anti (Nat.le_succ j)) x := by
  obtain ⟨q, q', hq, h1, h2⟩ := T.bx j hj
  obtain ⟨y, hy⟩ := cbox hq (x := rsM h2 x) (by rw [← rs_d, hd, rs_0])
  exact ⟨rsM h1 y, by rw [← rs_d, hy, rs_rs]⟩

theorem Tw4.box0 (T : Tw4 p g A) (j : ℕ) (hj : j < 4) {x : Mo R (A j) 1} (hd : dM x = 0) :
    ∃ r : R, rsM (T.anti (Nat.le_succ j)) x = cl _ 1 (cst r) := by
  obtain ⟨q, q', hq, h1, h2⟩ := T.bx j hj
  obtain ⟨r, hr⟩ := cbox0 hq (x := rsM h2 x) (by rw [← rs_d, hd, rs_0])
  exact ⟨r, by rw [← rs_rs h2 h1, hr]; rfl⟩

theorem Tw4.desc [hpp : Fact p.Prime] (T : Tw4 p g A) (hFc : IsClosed F) (hF : ∀ x ∈ A 0, x ∈ F ↔ g x = x) (j m : ℕ) (hm : j + m ≤ 4) :
    ∀ k, 3 ≤ k + m → ∃ j' ≤ j + m, ∃ hj : j ≤ j', ∀ (b : Bool), ∀ c ∈ Wo R (A j) (univ \ F) (k + 2), dM (Rh b p (T.ac j) c) = 0 →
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
    refine ⟨j, le_rfl, le_rfl, fun b c hc hd => ?_⟩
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
    obtain ⟨j1, hb, hj, h1⟩ := ih (by omega) (k + 1) (by omega)
    refine ⟨j1 + 1, by omega, hj.trans (Nat.le_succ _), fun b c hc hd => ?_⟩
    obtain ⟨c', hc', e⟩ := Rh_core b (T.ac j) (T.op' j) hF' (O := univ) (by simp) (Wo_d hc) (by rw [Rh_d]; exact hd)
    obtain ⟨u, hu⟩ := h1 (!b) c' hc' (by rw [← e, d_d])
    obtain ⟨w, hw⟩ := T.box j1 (by omega) (x := rsM (T.anti hj) c - Rh (!b) p (T.ac j1) u) (by rw [d_sub, ← rs_d, e, hu, sub_self])
    refine ⟨w, ?_⟩
    rw [← Rh_d, hw, ← Rh_rs b (T.ac j1), Rh_sub, Rh_c b _ (T.op' j1), sub_zero, ← Rh_rs b (T.ac j), rs_rs]

theorem Tw4.desc0 [hpp : Fact p.Prime] (T : Tw4 p g A) (hR : (p : R) = 0) (hFc : IsClosed F) (hF : ∀ x ∈ A 0, x ∈ F ↔ g x = x) :
    ∃ j' ≤ 4, ∀ (b : Bool), ∀ c ∈ Wo R (A 0) (univ \ F) 1, dM (Rh b p (T.ac 0) c) = 0 →
      rsM (T.anti (Nat.zero_le j')) (Rh b p (T.ac 0) c) = 0 := by
  obtain ⟨j1, hb, hj, h1⟩ := T.desc (R := R) hFc hF 0 3 (by omega) 0 (by omega)
  refine ⟨j1 + 1, by omega, fun b c hc hd => ?_⟩
  obtain ⟨c', hc', e⟩ := Rh_core b (T.ac 0) (T.op' 0) hF (O := univ) (by simp) (Wo_d hc) (by rw [Rh_d]; exact hd)
  obtain ⟨u, hu⟩ := h1 (!b) c' hc' (by rw [← e, d_d])
  obtain ⟨r, hr⟩ := T.box0 j1 (by omega) (x := rsM (T.anti hj) c - Rh (!b) p (T.ac j1) u) (by rw [d_sub, ← rs_d, e, hu, sub_self])
  have h2 := Rh_cst hR b (T.ac (j1 + 1)) r
  rw [← hr, ← Rh_rs b (T.ac j1), Rh_sub, Rh_c b _ (T.op' j1), sub_zero, ← Rh_rs b (T.ac 0), rs_rs] at h2
  exact h2

/-- a fixed point -/
theorem Tw4.fixed [hpp : Fact p.Prime] (T : Tw4 p g A) (hne : ∀ j, (A j).Nonempty) : ∃ x ∈ A 0, g x = x := by
  by_contra hc
  push Not at hc
  have hF : ∀ x ∈ A 0, x ∈ (∅ : Set E3) ↔ g x = x := fun x hx => by simp [hc x hx]
  obtain ⟨j, _, hj⟩ := T.desc0 (R := ZMod p) (by simp) isClosed_empty hF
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

end J1

section Local
variable {p : ℕ} {g : E3 → E3} {F : Filter E3}

def Boxed (F : Filter E3) : Prop :=
  ∀ V ∈ F, ∃ U ∈ F, ∀ K ⊆ U, IsCompact K → K.Nonempty →
    ∃ a b : E3, a ≤ b ∧ K ⊆ Icc a b ∧ Icc a b ⊆ V

theorem thicken (hp : 0 < p) (ht : Tendsto g F F)
    (hc : ∃ W ∈ F, ContinuousOn g W) (ho : ∀ᶠ x in F, g^[p] x = x)
    (V : Set E3) (hV : V ∈ F) :
    ∃ U ∈ F, ∀ K ⊆ U, IsCompact K → ∃ A, K ⊆ A ∧ Ac A g ∧ A ⊆ V := by
  obtain ⟨W, hW, hw⟩ := hc
  let B := (V ∩ W) ∩ {x | g^[p] x = x}
  have hB : B ∈ F := inter_mem (inter_mem hV hW) ho
  let U := {x | ∀ i ∈ Finset.range p, g^[i] x ∈ B}
  have hU : U ∈ F := by
    apply (Finset.range p).eventually_all.2
    exact fun i _ ↦ (ht.iterate i) hB
  have key : U ⊆ B := fun x hx ↦ hx 0 (Finset.mem_range.2 hp)
  have gm : MapsTo g U U := by
    intro x hx i hi
    rw [← Function.iterate_succ_apply]
    rcases lt_or_eq_of_le (show i.succ ≤ p from Finset.mem_range.1 hi) with l | e
    rotate_left
    · rw [e, (key hx).2]; exact key hx
    · exact hx _ (Finset.mem_range.2 l)
  have gc : ContinuousOn g U := hw.mono fun x hx ↦ (key hx).1.2
  refine ⟨U, hU, fun K hK hk ↦ ⟨⋃ i ∈ Finset.range p, g^[i] '' K, ?_, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · exact fun x hx ↦ mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hp, x, hx, rfl⟩
  · exact (Finset.range p).isCompact_biUnion fun i _ ↦ hk.image_of_continuousOn
      ((gc.iterate gm i).mono hK)
  · intro x hx
    obtain ⟨i, hi, y, hy, rfl⟩ := mem_iUnion₂.1 hx
    rw [← Function.iterate_succ_apply' g]
    rcases lt_or_eq_of_le (show i.succ ≤ p from Finset.mem_range.1 hi) with l | e
    rotate_left
    · rw [e, (key (hK hy)).2]
      exact mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hp, y, hy, rfl⟩
    · exact mem_iUnion₂.2 ⟨_, Finset.mem_range.2 l, y, hy, rfl⟩
  · apply gc.mono
    intro x hx
    obtain ⟨i, _, y, hy, rfl⟩ := mem_iUnion₂.1 hx
    exact gm.iterate i (hK hy)
  · intro x hx
    obtain ⟨i, hi, y, hy, rfl⟩ := mem_iUnion₂.1 hx
    exact (hK hy i hi).1.1

theorem towerFix [F.NeBot] (hB : Boxed F) (hp : p.Prime) (ht : Tendsto g F F)
    (hc : ∃ W ∈ F, ContinuousOn g W) (ho : ∀ᶠ x in F, g^[p] x = x) :
    ∃ᶠ x in F, g x = x := by
  have : Fact p.Prime := ⟨hp⟩
  have main : ∀ (n : ℕ) V, V ∈ F → ∃ A : ℕ → Set E3, A 0 ⊆ V ∧
      (∀ j, Ac (A j) g) ∧ (∀ j, (A j).Nonempty) ∧ Antitone A ∧
      ∀ j, j < n → ∃ a b, a ≤ b ∧ A (j + 1) ⊆ Icc a b ∧ Icc a b ⊆ A j := by
    intro n
    induction n with
    | zero =>
      intro V hV
      obtain ⟨U, hU, h⟩ := thicken hp.pos ht hc ho V hV
      obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hU
      obtain ⟨A, hA, ha, hv⟩ := h {x} (singleton_subset_iff.2 hx) isCompact_singleton
      exact ⟨fun _ ↦ A, hv, fun _ ↦ ha, fun _ ↦ ⟨x, hA rfl⟩, antitone_const,
        fun _ hj ↦ by omega⟩
    | succ n ih =>
      intro V hV
      obtain ⟨U, hU, h⟩ := thicken hp.pos ht hc ho V hV
      obtain ⟨T, hT, hb⟩ := hB U hU
      obtain ⟨A, hA, ha, hn, hm, hb'⟩ := ih T hT
      obtain ⟨a, b, le, h1, h2⟩ := hb _ hA (ha 0).cpt (hn 0)
      obtain ⟨C, hC, hcc, hcv⟩ := h _ h2 isCompact_Icc
      refine ⟨fun j ↦ Nat.casesOn j C A, hcv, ?_, ?_, antitone_nat_of_succ_le ?_, ?_⟩
      · rintro (_ | j)
        · exact hcc
        · exact ha j
      · rintro (_ | j)
        · exact (hn 0).mono (h1.trans hC)
        · exact hn j
      · rintro (_ | j)
        · exact h1.trans hC
        · exact hm (Nat.le_succ j)
      · rintro (_ | j) hj
        · exact ⟨a, b, le, h1, hC⟩
        · exact hb' j (by omega)
  intro h
  obtain ⟨A, hA, ha, hn, hm, hb⟩ := main 4 _ (inter_mem ho h)
  have T : Tw4 p g A := ⟨ha, fun x hx ↦ (hA hx).1, hm, hb⟩
  obtain ⟨x, hx, e⟩ := T.fixed hn
  exact (hA hx).2 e

end Local
end SL

open Set Metric Topology Filter

namespace SL
section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {F : Filter X} {G : Filter Y} {f : X → Y} {r : Y → X}

def Smith (F : Filter X) : Prop :=
  ∀ (g : X → X) (p : ℕ), p.Prime → Tendsto g F F → (∃ W ∈ F, ContinuousOn g W) →
    (∀ᶠ x in F, g^[p] x = x) → ∃ᶠ x in F, g x = x

theorem Smith.push (hs : Smith F) (ht : Tendsto f F G) (hr : Tendsto r G F)
    (hc : ∃ U ∈ F, ContinuousOn f U) (hd : ∃ V ∈ G, ContinuousOn r V)
    (hl : ∀ᶠ x in F, r (f x) = x) (hi : ∀ᶠ y in G, f (r y) = y) : Smith G := by
  rintro g p hp hg ⟨W, hw, hgc⟩ ho hne
  obtain ⟨U, hu, hfc⟩ := hc
  obtain ⟨V, hv, hrc⟩ := hd
  let k := r ∘ g ∘ f
  have hk : Tendsto k F F := hr.comp (hg.comp ht)
  have ck : ∃ T ∈ F, ContinuousOn k T := by
    refine ⟨U ∩ f ⁻¹' W ∩ (g ∘ f) ⁻¹' V,
      inter_mem (inter_mem hu (ht hw)) ((hg.comp ht) hv), ?_⟩
    exact hrc.comp (hgc.comp (hfc.mono fun _ h ↦ h.1.1) (fun _ h ↦ h.1.2)) (fun _ h ↦ h.2)
  have it : ∀ n : ℕ, ∀ᶠ x in F, k^[n] x = r (g^[n] (f x)) := by
    intro n
    induction n with
    | zero => exact hl.mono fun _ h ↦ h.symm
    | succ n ih =>
      filter_upwards [ih, ((hg.iterate n).comp ht).eventually hi] with x e d
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
      simp only [k, Function.comp_apply]
      exact congrArg (r ∘ g) d
  have ek : ∀ᶠ x in F, k^[p] x = x := by
    filter_upwards [it p, ht.eventually ho, hl] with x e d b
    rw [e, d, b]
  apply hs k p hp hk ck ek
  filter_upwards [ht.eventually hne, (hg.comp ht).eventually hi] with x a b e
  exact a (b.symm.trans (congrArg f e))

def ConnBasis (F : Filter X) : Prop :=
  ∀ V ∈ F, ∃ U ∈ F, U ⊆ V ∧ IsPreconnected U

theorem ConnBasis.push (h : ConnBasis F) (ht : Tendsto f F G) (hr : Tendsto r G F)
    (hc : ∃ U ∈ F, ContinuousOn f U) (hi : ∀ᶠ y in G, f (r y) = y) : ConnBasis G := by
  intro V hv
  obtain ⟨U, hu, hfc⟩ := hc
  obtain ⟨W, hw, hs, hp⟩ := h _ (inter_mem hu (ht hv))
  refine ⟨f '' W, ?_, image_subset_iff.2 fun x hx ↦ (hs hx).2,
    hp.image _ (hfc.mono fun _ h ↦ (hs h).1)⟩
  filter_upwards [hr hw, hi] with y hy e using ⟨r y, hy, e⟩

end

def ins2 (x : E2) : E3 := ![x 0, x 1, 0]
def drop2 (x : E3) : E2 := ![x 0, x 1]

theorem drop_ins (x : E2) : drop2 (ins2 x) = x := by
  ext i; fin_cases i <;> rfl

theorem ins_drop {x : E3} (h : x 2 = 0) : ins2 (drop2 x) = x := by
  ext i; fin_cases i
  · rfl
  · rfl
  · exact h.symm

theorem box_ins {x : E2} : Boxed (map ins2 (𝓝[ball 0 1] x)) := by
  intro V hV
  obtain ⟨W, hw, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (show ins2 ⁻¹' V ∈ 𝓝[ball 0 1] x from hV)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hw
  refine ⟨ins2 '' (ball x r ∩ ball 0 1), ?_, ?_⟩
  · exact image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)) self_mem_nhdsWithin)
  intro K hK hk hn
  choose a ha hm using fun i : Fin 3 ↦ hk.exists_isMinOn hn (continuous_apply i).continuousOn
  choose b hb' hM using fun i : Fin 3 ↦ hk.exists_isMaxOn hn (continuous_apply i).continuousOn
  let l : E3 := fun i ↦ a i i
  let u : E3 := fun i ↦ b i i
  refine ⟨l, u, fun i ↦ hm i (hb' i), fun y hy ↦ ⟨fun i ↦ hm i hy, fun i ↦ hM i hy⟩, ?_⟩
  have z0 : ∀ y ∈ K, y 2 = 0 := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := hK hy
    rfl
  intro y hy
  have e : y 2 = 0 := le_antisymm ((hy.2 2).trans_eq (z0 (b 2) (hb' 2)))
    ((z0 (a 2) (ha 2)).symm.trans_le (hy.1 2))
  have key : ∀ (c : E2) (s : ℝ), 0 < s → (∀ z ∈ K, drop2 z ∈ ball c s) →
      drop2 y ∈ ball c s := by
    intro c s hs h
    rw [mem_ball, dist_pi_lt_iff hs]
    intro i
    let j : Fin 3 := i.castSucc
    have je : ∀ v : E3, drop2 v i = v j := by intro v; fin_cases i <;> rfl
    have le : drop2 (a j) i ≤ drop2 y i ∧ drop2 y i ≤ drop2 (b j) i := by
      rw [je, je, je]
      exact ⟨hy.1 j, hy.2 j⟩
    have h1 := (dist_pi_lt_iff hs).1 (mem_ball.1 (h _ (ha j))) i
    have h2 := (dist_pi_lt_iff hs).1 (mem_ball.1 (h _ (hb' j))) i
    rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
    constructor <;> linarith [le.1, le.2]
  have key' : ∀ z ∈ K, drop2 z ∈ ball x r ∩ ball 0 1 := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := hK hz
    rwa [drop_ins]
  have h : ins2 (drop2 y) ∈ V := hsub ⟨hb (key _ _ hr fun _ h ↦ (key' _ h).1),
    key _ _ one_pos fun _ h ↦ (key' _ h).2⟩
  rwa [ins_drop e] at h

theorem square_smith {x : E2} (hx : x ∈ closedBall (0 : E2) 1) :
    Smith (𝓝[ball 0 1] x) := by
  let F := 𝓝[ball 0 1] x
  have : F.NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rwa [closure_ball (0 : E2) (by norm_num : (1 : ℝ) ≠ 0)])
  have h : Smith (map ins2 F) := fun _ _ hp ht hc ho ↦ towerFix box_ins hp ht hc ho
  have hf : Tendsto ins2 F (map ins2 F) := tendsto_map
  have hd : Tendsto drop2 (map ins2 F) F := by
    rw [tendsto_map'_iff]
    simp only [Function.comp_def, drop_ins]
    exact tendsto_id
  apply h.push hd hf
  · refine ⟨univ, univ_mem, Continuous.continuousOn ?_⟩
    exact continuous_pi fun i ↦ by fin_cases i <;> exact continuous_apply _
  · refine ⟨univ, univ_mem, Continuous.continuousOn ?_⟩
    exact continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_apply _
      · exact continuous_apply _
      · exact continuous_const
  · rw [eventually_map]
    exact Eventually.of_forall fun y ↦ by rw [drop_ins]
  · exact Eventually.of_forall drop_ins

theorem square_conn {x : E2} : ConnBasis (𝓝[ball 0 1] x) := by
  intro V hV
  obtain ⟨U, hu, hv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨ball x r ∩ ball 0 1, inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)) self_mem_nhdsWithin,
    (inter_subset_inter_left _ hb).trans hv, ?_⟩
  exact ((convex_ball x r).inter (convex_ball 0 1)).isPreconnected

section
variable {X Y : Type*} [TopologicalSpace X] [T2Space X]
  {F : Filter X} {q : X → Y} {g : X → X} {U : Set X}

theorem ConnBasis.all (c : ConnBasis F) {P : X → Prop}
    (h : ∀ᶠ x in F, ∀ᶠ y in 𝓝 x, P x ↔ P y) (hf : ∃ᶠ x in F, P x) : ∀ᶠ x in F, P x := by
  obtain ⟨V, hV, h1, h2⟩ := c _ h
  obtain ⟨x, hx, he⟩ := (hf.and_eventually (eventually_mem_set.mpr hV)).exists
  filter_upwards [hV] with y hy
  exact (show P x ↔ P y from h2.induction₂ (fun x y ↦ P x ↔ P y)
    (fun z hz ↦ (h1 hz : ∀ᶠ t in 𝓝 z, P z ↔ P t).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ a b ↦ a.trans b) (fun _ _ _ _ a ↦ a.symm) he hy).mp hx

theorem Smith.noPeriod (s : Smith F) (c : ConnBasis F) (ht : Tendsto g F F)
    (hu : U ∈ F) (op : IsOpen U) (hc : ContinuousOn g U) (hm : MapsTo g U U)
    (eq : EqOn (q ∘ g) q U) (hi : ∀ᶠ x in F, ∃ V ∈ 𝓝 x, InjOn q V)
    (n : ℕ) (hn : 0 < n) (hp : ∀ᶠ x in F, g^[n] x = x) :
    ∀ᶠ x in F, g x = x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · simpa [h] using hp
    let p := n.minFac
    let d := n / p
    have pr : p.Prime := Nat.minFac_prime h
    have de : d * p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
    have dt : d < n := Nat.div_lt_self hn pr.one_lt
    have dp : 0 < d := Nat.pos_of_ne_zero fun e ↦ by rw [e, zero_mul] at de; omega
    have dc := hc.iterate hm d
    have ep : ∀ᶠ x in F, (g^[d])^[p] x = x := by rwa [← Function.iterate_mul, de]
    apply ih d dt dp
    apply c.all _ (s _ _ pr (ht.iterate d) ⟨U, hu, dc⟩ ep)
    have dq : ∀ k : ℕ, ∀ z ∈ U, q (g^[k] z) = q z := by
      intro k
      induction k with
      | zero => exact fun _ _ ↦ rfl
      | succ k hk =>
        intro z hz
        rw [Function.iterate_succ_apply, hk _ (hm hz)]
        exact eq hz
    filter_upwards [hu, hi] with x hx hxi
    have cx := dc.continuousAt (op.mem_nhds hx)
    by_cases ex : g^[d] x = x
    · obtain ⟨V, hv, inj⟩ := hxi
      filter_upwards [op.mem_nhds hx, hv, cx (ex.symm ▸ hv : V ∈ 𝓝 (g^[d] x))] with y hy hyv hy'
      exact iff_of_true ex (inj hy' hyv (dq d y hy))
    · obtain ⟨A, B, ha, hb, ax, bx, hd⟩ := t2_separation ex
      filter_upwards [cx (ha.mem_nhds ax), hb.mem_nhds bx] with y ay by'
      exact iff_of_false ex fun e ↦ disjoint_left.1 hd ay (e.symm ▸ by')

end
end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {q : E2 → X} {S B : Set X}
  {U D : Set E2} {G : Set (E2 → E2)} {g : E2 → E2}

structure Page (q : E2 → X) (S : Set X) (U : Set E2) (G : Set (E2 → E2)) : Prop where
  cl : IsClosed S
  mem : q 0 ∈ S
  op : IsOpen U
  z : 0 ∈ U
  cont : ContinuousOn q U
  cen : ∀ z ∈ U, q z = q 0 → z = 0
  fib : ∀ y, (U ∩ q ⁻¹' {y}).Finite
  free : ∀ V ⊆ U \ q ⁻¹' S, IsOpen V → IsOpen (q '' V)
  fin : G.Finite
  good : ∀ g ∈ G, ContinuousOn g U ∧ MapsTo g U U ∧ EqOn (q ∘ g) q U ∧
    ∃ n : ℕ, 0 < n ∧ EqOn g^[n] id U ∧ ∀ z ∈ U, q z ∉ S → g z ≠ z
  rel : ∀ y ∈ U, ∀ z ∈ U, y ≠ z → q y ∉ S → q y = q z → ∃ g ∈ G, g y = z

variable (P : Page q S U G)
include P

theorem Page.extend (h : S ⊆ B) (hb : IsClosed B) : Page q B U G := by
  refine ⟨hb, h P.mem, P.op, P.z, P.cont, P.cen, P.fib, ?_, P.fin, ?_, ?_⟩
  · intro V hv
    exact P.free V (fun z hz ↦ ⟨(hv hz).1, fun he ↦ (hv hz).2 (h he)⟩)
  · intro g hg
    obtain ⟨a,b,c,n,d,e,f⟩ := P.good g hg
    exact ⟨a,b,c,n,d,e,fun z hz ht ↦ f z hz (fun he ↦ ht (h he))⟩
  · exact fun y hy z hz hn ht ↦ P.rel y hy z hz hn fun he ↦ ht (h he)

theorem Page.loc {a : E2} (ha : a ∈ U) (h : q a ∉ S) :
    ∃ V ∈ 𝓝 a, InjOn q V := by
  have hu := P.op.mem_nhds ha
  have he : ∀ᶠ yz in 𝓝 (a,a), ∀ g ∈ G, g yz.1 ≠ yz.2 := by
    refine (eventually_all_finite P.fin).2 fun g hg ↦ ?_
    obtain ⟨c,-,-,n,-,-,f⟩ := P.good g hg
    obtain ⟨A,B,ao,bo,ax,bx,hdis⟩ := t2_separation (f a ha h)
    have hc : ContinuousAt (g ∘ Prod.fst) (a,a) := (c.continuousAt hu).comp continuousAt_fst
    filter_upwards [hc (ao.mem_nhds ax), (continuousAt_snd (p := (a,a))) (bo.mem_nhds bx)]
      with yz h1 h2 he
    exact disjoint_left.mp hdis (show g yz.1 ∈ A from h1) (he.symm ▸ h2)
  rw [nhds_prod_eq] at he
  obtain ⟨V,hv,W,hw,hvw⟩ := mem_prod_iff.mp he
  refine ⟨U ∩ V ∩ W ∩ q ⁻¹' Sᶜ, inter_mem (inter_mem (inter_mem hu hv) hw)
    (P.cont.continuousAt hu (P.cl.isOpen_compl.mem_nhds h)), ?_⟩
  rintro y ⟨⟨⟨hy,vy⟩,-⟩,sy⟩ z ⟨⟨⟨hz,-⟩,wz⟩,-⟩ e
  by_contra hn
  obtain ⟨g,hg,h1⟩ := P.rel y hy z hz hn sy e
  exact hvw (a := (y,z)) ⟨vy,wz⟩ g hg h1

theorem Page.ct (hg : g ∈ G) : Tendsto g (𝓝 0) (𝓝 0) := by
  obtain ⟨c,m,e,-⟩ := P.good g hg
  have h := c.continuousAt (P.op.mem_nhds P.z)
  change Tendsto g (𝓝 0) (𝓝 (g 0)) at h
  rwa [P.cen _ (m P.z) (e P.z)] at h

theorem Page.outside (hg : g ∈ G) (hd : IsOpen D)
    (hfr : ∀ᶠ z in 𝓝 0, z ∈ frontier D → q z ∈ S)
    (ho : ∀ᶠ z in 𝓝[D] 0, q z ∉ S)
    (sm : Smith (𝓝[D] 0)) (co : ConnBasis (𝓝[D] 0)) :
    ∀ᶠ z in 𝓝[D] 0, g z ∉ D := by
  obtain ⟨c,m,e,n,hn,hi,hf⟩ := P.good g hg
  have hu : U ∈ 𝓝[D] 0 := mem_nhdsWithin_of_mem_nhds (P.op.mem_nhds P.z)
  by_contra h
  have h1 : ∃ᶠ z in 𝓝[D] 0, g z ∈ D := h
  have ht : Tendsto g (𝓝[D] 0) (𝓝[D] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(P.ct hg).mono_left nhdsWithin_le_nhds, co.all ?_ h1⟩
    filter_upwards [hu, ho, ((P.ct hg).eventually hfr).filter_mono nhdsWithin_le_nhds]
      with z hz hzs hzb
    have hc := c.continuousAt (P.op.mem_nhds hz)
    by_cases hx : g z ∈ D
    · filter_upwards [hc (hd.mem_nhds hx)] with y hy
      exact iff_of_true hx hy
    · have hcl : g z ∉ closure D := fun hy ↦
        hzs ((show q (g z) = q z from e hz) ▸ hzb ⟨hy, fun ht ↦ hx (interior_subset ht)⟩)
      filter_upwards [hc (isClosed_closure.isOpen_compl.mem_nhds hcl)] with y hy
      exact iff_of_false hx (fun h ↦ hy (subset_closure h))
  have hh := sm.noPeriod co ht hu P.op c m e
    ((eventually_mem_set.mpr hu).and ho |>.mono fun _ h ↦ P.loc h.1 h.2)
    n hn ((eventually_mem_set.mpr hu).mono fun _ hz ↦ hi hz)
  obtain ⟨z, hz, hs, he⟩ := ((h1.and_eventually (eventually_mem_set.mpr hu)).and_eventually
    (ho.and hh)).exists
  exact hf z hz.2 hs he

theorem Page.sector (hd : IsOpen D)
    (hfr : ∀ᶠ z in 𝓝 0, z ∈ frontier D → q z ∈ S)
    (ho : ∀ᶠ z in 𝓝[D] 0, q z ∉ S)
    (sm : Smith (𝓝[D] 0)) (co : ConnBasis (𝓝[D] 0)) :
    ∃ V ∈ 𝓝 0, InjOn q (V ∩ D) := by
  have he := (eventually_all_finite P.fin).2 fun g hg ↦ P.outside hg hd hfr ho sm co
  obtain ⟨V,hv,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ho.and he)
  refine ⟨U ∩ V, inter_mem (P.op.mem_nhds P.z) hv, ?_⟩
  rintro y ⟨⟨hy,vy⟩,dy⟩ z ⟨⟨hz,-⟩,dz⟩ e
  by_contra hn
  obtain ⟨g,hg,hg'⟩ := P.rel y hy z hz hn (h (a := y) ⟨vy,dy⟩).1 e
  exact (h (a := y) ⟨vy,dy⟩).2 g hg (hg'.symm ▸ dz)

omit P
theorem nearProj {Y : Type*} [MetricSpace Y] {X : Type*} [TopologicalSpace X] {A : Set X} {p : X → Y}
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

abbrev Disk := closedBall (0 : E2) 1
abbrev Core := ball (0 : E2) 1
abbrev Rim := sphere (0 : E2) 1

structure Tile (f : E2 → X) : Prop where
  cont : ContinuousOn f Disk
  fib : ∀ y, (Disk ∩ f ⁻¹' {y}).Finite
  inj : InjOn f Core
  op : ∀ V ⊆ Core, IsOpen V → IsOpen (f '' V)

theorem Tile.inv {f : E2 → X} (A : Tile f) :
    ∃ r : X → E2, ContinuousOn r (f '' Core) ∧ MapsTo r (f '' Core) Core ∧
      LeftInvOn r f Core ∧ RightInvOn r f (f '' Core) := by
  let r := Function.invFunOn f Core
  have h : LeftInvOn r f Core := A.inj.leftInvOn_invFunOn
  refine ⟨r, ?_, ?_, h, ?_⟩
  · rw [continuousOn_open_iff (A.op Core Subset.rfl isOpen_ball)]
    intro s hs
    convert A.op (Core ∩ s) inter_subset_left (isOpen_ball.inter hs) using 1
    ext y
    by_cases hy : y ∈ f '' Core
    · obtain ⟨z,hz,rfl⟩ := hy
      simp only [mem_inter_iff, mem_preimage, h hz, and_congr_right_iff]
      exact ⟨fun e ↦ ⟨z,⟨hz,e.2⟩,rfl⟩, fun ⟨t,ht,e⟩ ↦
        ⟨mem_image_of_mem _ hz,A.inj ht.1 hz e ▸ ht.2⟩⟩
    · exact iff_of_false (fun h ↦ hy h.1) (fun h ↦ hy (image_mono inter_subset_left h))
  · rintro _ ⟨z,hz,rfl⟩
    rwa [h hz]
  · rintro _ ⟨z,hz,rfl⟩
    rw [h hz]

structure Wedge (q : E2 → X) (S : Set X) (f : E2 → E2)  : Prop extends Tile f where
  vertex : ∃ v ∈ Rim, f v = 0 ∧ ∀ z ∈ Disk, f z = 0 → z = v
  rim : ∀ᶠ z in 𝓝 0, z ∈ f '' Rim → q z ∈ S
  off : ∀ᶠ z in 𝓝 0, z ∈ f '' Core → q z ∉ S

theorem Wedge.localInj {f : E2 → E2} (A : Wedge q S f) (P : Page q S U G) :
    ∃ V ∈ 𝓝 0, InjOn q (V ∩ f '' Core) := by
  obtain ⟨v,hv,e,uq⟩ := A.vertex
  have hvd := sphere_subset_closedBall hv
  obtain ⟨r,hc,hm,hl,hr⟩ := A.toTile.inv
  have op := A.op Core Subset.rfl isOpen_ball
  have ht : Tendsto f (𝓝[Core] v) (𝓝[f '' Core] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← e]
      exact (A.cont v hvd).mono ball_subset_closedBall
    · filter_upwards [self_mem_nhdsWithin] with x hx using mem_image_of_mem _ hx
  have rt : Tendsto r (𝓝[f '' Core] 0) (𝓝[Core] v) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · intro V hV
      have h := nearProj (isCompact_closedBall _ _) A.cont
        (fun z hz he ↦ uq z hz (he.trans e)) (eventually_mem_set.mpr hV)
      rw [e] at h
      change r ⁻¹' V ∈ 𝓝[f '' Core] 0
      filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds]
        with x hx hh using hh _ (ball_subset_closedBall (hm hx)) (hr hx)
    · filter_upwards [self_mem_nhdsWithin] with y hy using hm hy
  have c : ∃ W ∈ 𝓝[Core] v, ContinuousOn f W :=
    ⟨Core, self_mem_nhdsWithin, A.cont.mono ball_subset_closedBall⟩
  have i : ∀ᶠ y in 𝓝[f '' Core] 0, f (r y) = y := by
    filter_upwards [self_mem_nhdsWithin] with y hy using hr hy
  refine P.sector op ?_ ?_ ((square_smith hvd).push ht rt c
    ⟨_, self_mem_nhdsWithin, hc⟩ ?_ i) (square_conn.push ht rt c i)
  · filter_upwards [A.rim] with y h hy
    have cl := ((isCompact_closedBall _ _).image_of_continuousOn A.cont).isClosed
    obtain ⟨z,hz,rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) cl hy.1
    have hn : z ∉ Core := fun hh ↦ hy.2 (op.interior_eq.symm ▸ mem_image_of_mem _ hh)
    exact h ⟨z, mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz) (not_lt.mp hn)),rfl⟩
  · filter_upwards [self_mem_nhdsWithin, A.off.filter_mono nhdsWithin_le_nhds]
      with y hy hh using hh hy
  · filter_upwards [self_mem_nhdsWithin] with z hz using hl hz

end SL

open Set Metric Topology Filter

namespace SL
theorem sqD {y : E2} : y ∈ Disk ↔ ∀ i, -1 ≤ y i ∧ y i ≤ 1 := by
  simp only [Disk, mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1),
    Real.dist_eq, Pi.zero_apply, sub_zero, abs_le]

theorem sqC {y : E2} : y ∈ Core ↔ ∀ i, -1 < y i ∧ y i < 1 := by
  simp only [Core, mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1),
    Real.dist_eq, Pi.zero_apply, sub_zero, abs_lt]

theorem sqR {y : E2} : y ∈ Rim ↔ y ∈ Disk ∧ y ∉ Core := by
  simp only [Rim, Disk, Core, mem_sphere, mem_closedBall, mem_ball, not_lt, le_antisymm_iff]

structure Clip (v : E2) (W : Set E2) (h : E2 ≃ₜ E2) : Prop where
  fix : h v = v
  small : MapsTo h Disk W
  cl : MapsTo h Disk Disk
  op : MapsTo h Core Core
  rev : ∀ᶠ z in 𝓝 v, (z ∈ Disk → h.symm z ∈ Disk) ∧ (z ∈ Core → h.symm z ∈ Core)

theorem clip {v : E2} (hv : v ∈ Disk) {W : Set E2} (hw : W ∈ 𝓝 v) :
    ∃ h : E2 ≃ₜ E2, Clip v W h := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hw
  obtain ⟨d,hd,hds⟩ := exists_between (lt_min one_pos (show (0:ℝ) < r / 2 by positivity))
  have d1 := (lt_min_iff.mp hds).1
  let h := (Homeomorph.smulOfNeZero d hd.ne' : E2 ≃ₜ E2).trans
    (Homeomorph.addRight ((1-d) • v))
  have he : ∀ y, h y = d • y + (1-d) • v := fun _ ↦ rfl
  have fix : h v = v := by rw [he, ← add_smul, add_sub_cancel, one_smul]
  have val : ∀ y i, h y i = d * y i + (1-d) * v i := fun _ _ ↦ rfl
  have hv' := sqD.mp hv
  refine ⟨h,fix,?_,?_,?_,?_⟩
  · intro y hy
    apply hb
    have e : h y - v = d • (y - v) := by rw [he, sub_smul, one_smul, smul_sub]; abel
    rw [mem_ball, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hd.le]
    have le : ‖y - v‖ ≤ 2 := by
      have h1 := mem_closedBall.mp hy
      have h2 := mem_closedBall.mp hv
      rw [dist_zero_right] at h1 h2
      exact (norm_sub_le _ _).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left le hd.le).trans_lt (by linarith [(lt_min_iff.mp hds).2])
  · intro y hy
    refine sqD.mpr fun i ↦ ?_
    rw [val]
    obtain ⟨h1,h2⟩ := sqD.mp hy i
    obtain ⟨h3,h4⟩ := hv' i
    constructor <;> nlinarith
  · intro y hy
    refine sqC.mpr fun i ↦ ?_
    rw [val]
    obtain ⟨h1,h2⟩ := sqC.mp hy i
    obtain ⟨h3,h4⟩ := hv' i
    constructor <;> nlinarith
  have ev : ∀ᶠ z in 𝓝 v, ∀ i, (v i = -1 ∨ -1 < h.symm z i) ∧
      (v i = 1 ∨ h.symm z i < 1) := by
    refine eventually_all.mpr fun i ↦ ?_
    have hc := ((continuous_apply i).comp h.symm.continuous).continuousAt (x := v)
    have e : h.symm v = v := h.symm_apply_eq.mpr fix.symm
    change Tendsto (fun z ↦ h.symm z i) (𝓝 v) (𝓝 (h.symm v i)) at hc
    rw [e] at hc
    apply Eventually.and
    · rcases (hv' i).1.eq_or_lt with eq|lt
      · exact Eventually.of_forall fun _ ↦ Or.inl eq.symm
      · exact (hc.eventually (lt_mem_nhds lt)).mono fun _ hh ↦ Or.inr hh
    · rcases (hv' i).2.eq_or_lt with eq|lt
      · exact Eventually.of_forall fun _ ↦ Or.inl eq
      · exact (hc.eventually (gt_mem_nhds lt)).mono fun _ hh ↦ Or.inr hh
  filter_upwards [ev] with z hz
  have ez : ∀ i, z i = d * h.symm z i + (1-d) * v i := by
    intro i
    rw [← val, h.apply_symm_apply]
  constructor
  · intro hy
    refine sqD.mpr fun i ↦ ?_
    obtain ⟨h1,h2⟩ := sqD.mp hy i
    constructor
    · rcases (hz i).1 with h3|h3
      · nlinarith [ez i]
      · exact h3.le
    · rcases (hz i).2 with h3|h3
      · nlinarith [ez i]
      · exact h3.le
  · intro hy
    refine sqC.mpr fun i ↦ ?_
    obtain ⟨h1,h2⟩ := sqC.mp hy i
    constructor
    · rcases (hz i).1 with h3|h3
      · nlinarith [ez i]
      · exact h3
    · rcases (hz i).2 with h3|h3
      · nlinarith [ez i]
      · exact h3

variable {X : Type} [MetricSpace X] {q : E2 → X} {S : Set X} {U : Set E2}
  {G : Set (E2 → E2)} {f : E2 → E2} {v : E2} {W : Set E2} {h : E2 ≃ₜ E2}

theorem Tile.clip (A : Tile f) (C : Clip v W h) : Tile (f ∘ h) := by
  refine ⟨A.cont.comp h.continuous.continuousOn C.cl, ?_,
    A.inj.comp h.injective.injOn C.op, ?_⟩
  · intro y
    refine ((A.fib y).preimage h.injective.injOn).subset ?_
    exact fun z hz ↦ ⟨C.cl hz.1, hz.2⟩
  · intro V hv vo
    rw [image_comp]
    exact A.op _ (image_subset_iff.mpr (C.op.mono_left hv)) (h.isOpenMap _ vo)

def Patch (S : Set X) (x : X) (f : E2 → X) : Prop :=
  ContinuousOn f Disk ∧ (∀ y, (Disk ∩ f ⁻¹' {y}).Finite) ∧
    (∀ z ∈ Core, f z ∈ S → z = 0) ∧
    (∀ᶠ y in 𝓝 x, y ∈ f '' Rim → y ∈ S) ∧
    ∀ V ⊆ Core, IsOpen V → IsOpen (f '' V \ S) ∧ InjOn f (V \ f ⁻¹' S)

theorem Page.make (P : Page q S U G) (A : Tile f) (m : MapsTo f Disk U)
    (off : ∀ z ∈ Core, q (f z) ∈ S → z = 0)
    (inj : InjOn q (f '' Core \ q ⁻¹' S))
    (rim : ∀ᶠ y in 𝓝 (q 0), y ∈ (q ∘ f) '' Rim → y ∈ S) :
    Patch S (q 0) (q ∘ f) := by
  refine ⟨P.cont.comp A.cont m, ?_, off, rim, ?_⟩
  · intro y
    refine ((P.fib y).biUnion fun z _ ↦ A.fib z).subset ?_
    rintro z ⟨hz, he⟩
    exact mem_biUnion ⟨m hz,he⟩ ⟨hz,rfl⟩
  intro V hv vo
  constructor
  · have e : (q ∘ f) '' V \ S = q '' (f '' V \ q ⁻¹' S) := by
      rw [image_comp]
      ext z
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hs⟩
        exact ⟨y,⟨hy,hs⟩,rfl⟩
      · rintro ⟨y, ⟨hy,hs⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hy,hs⟩
    rw [e]
    have su : f '' V ⊆ U := image_subset_iff.mpr (m.mono_left (hv.trans ball_subset_closedBall))
    apply P.free _ (sdiff_subset_sdiff_left su)
    refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
    exact inter_mem ((A.op _ hv vo).mem_nhds hy.1)
      (P.cont.continuousAt (P.op.mem_nhds (su hy.1)) (P.cl.isOpen_compl.mem_nhds hy.2))
  · rintro y ⟨hy,sy⟩ z ⟨hz,sz⟩ e
    exact A.inj (hv hy) (hv hz) (inj ⟨mem_image_of_mem _ (hv hy),sy⟩
      ⟨mem_image_of_mem _ (hv hz),sz⟩ e)

theorem Wedge.patch (P : Page q S U G) (A : Wedge q S f) :
    ∃ k, Patch S (q 0) k ∧ ∀ᶠ z in 𝓝 0, z ∈ f '' Core → q z ∈ k '' Core := by
  obtain ⟨v,hv,e,uq⟩ := A.vertex
  have vd := sphere_subset_closedBall hv
  obtain ⟨V,hv',hi⟩ := A.localInj P
  have nb : ∀ᶠ z in 𝓝 v, z ∈ Disk → f z ∈ U ∧ f z ∈ V ∧
      (f z ∈ f '' Core → q (f z) ∉ S) := by
    have ht : Tendsto f (𝓝[Disk] v) (𝓝 0) := e ▸ A.cont v vd
    exact eventually_nhdsWithin_iff.mp
      ((ht.eventually (eventually_mem_set.mpr (P.op.mem_nhds P.z))).and
        ((ht.eventually (eventually_mem_set.mpr hv')).and (ht.eventually A.off)))
  obtain ⟨h,C⟩ := clip vd nb
  have m : MapsTo (f ∘ h) Disk U := fun _ hz ↦ (C.small hz (C.cl hz)).1
  have vv : MapsTo (f ∘ h) Disk V := fun _ hz ↦ (C.small hz (C.cl hz)).2.1
  have A' := A.toTile.clip C
  have h0 : (f ∘ h) v = 0 := by simp [C.fix,e]
  have hv0 : ∀ z ∈ Disk, (q ∘ (f ∘ h)) z = (q ∘ (f ∘ h)) v → z = v := by
    intro z hz he
    change q (f (h z)) = q ((f ∘ h) v) at he
    rw [h0] at he
    exact h.injective ((uq _ (C.cl hz) (P.cen _ (m hz) he)).trans C.fix.symm)
  refine ⟨q ∘ (f ∘ h), P.make A' m ?_ ?_ ?_, ?_⟩
  · intro z hz hs
    have d := ball_subset_closedBall hz
    exact ((C.small d (C.cl d)).2.2 (mem_image_of_mem _ (C.op hz)) hs).elim
  · refine hi.mono ?_
    rintro _ ⟨⟨z,hz,rfl⟩,-⟩
    exact ⟨vv (ball_subset_closedBall hz),mem_image_of_mem _ (C.op hz)⟩
  · have hu : Tendsto h (𝓝 v) (𝓝 v) := by
      simpa [C.fix] using h.continuous.continuousAt (x := v) |>.tendsto
    have he : ∀ᶠ z in 𝓝 v, z ∈ Rim → q (f (h z)) ∈ S := by
      have ht : Tendsto (f ∘ h) (𝓝[Disk] v) (𝓝 0) := h0 ▸ A'.cont v vd
      filter_upwards [hu.eventually C.rev, eventually_nhdsWithin_iff.mp (ht.eventually A.rim)]
        with z hr hq hz
      have d := sphere_subset_closedBall hz
      exact hq d ⟨h z,sqR.mpr ⟨C.cl d,fun hc ↦ (sqR.mp hz).2
        (by simpa using hr.2 hc)⟩,rfl⟩
    have hne := nearProj (isCompact_closedBall _ _) (P.cont.comp A'.cont m) hv0 he
    rw [Function.comp_apply, h0] at hne
    filter_upwards [hne] with y hy
    rintro ⟨z,hz,rfl⟩
    exact hy z (sphere_subset_closedBall hz) rfl hz
  · have hne := nearProj (isCompact_closedBall _ _) A.cont
      (fun z hz he ↦ uq z hz (he.trans e)) C.rev
    rw [e] at hne
    filter_upwards [hne] with y hy
    rintro ⟨z,hz,rfl⟩
    exact ⟨h.symm z,(hy _ (ball_subset_closedBall hz) rfl).2 hz,by simp⟩

end SL

open Set Metric Topology Filter

namespace SL

section Chords

variable {X : Type*} [MetricSpace X] {V A : Set X} {x y : X}

theorem Arc.first (h : Arc A x y) (ho : IsOpen V) (hx : x ∈ V) (hy : y ∉ V) :
    ∃ B ⊆ A, (∀ᶠ z in 𝓝 x, z ∈ A → z ∈ B) ∧
      ∃ q ∈ frontier V, Arc B x q ∧ B \ {q} ⊆ V := by
  obtain ⟨γ,a,b,hab,h1,h2,rfl,rfl,rfl⟩ := h
  have hT : IsCompact (Icc a b ∩ γ ⁻¹' Vᶜ) :=
    isCompact_Icc.of_isClosed_subset
      (h1.preimage_isClosed_of_isClosed isClosed_Icc ho.isClosed_compl) inter_subset_left
  obtain ⟨r,⟨hr,hr'⟩,h3⟩ := hT.exists_isLeast ⟨b,⟨hab.le,le_rfl⟩,hy⟩
  have h4 : a < r := lt_of_le_of_ne hr.1 (by rintro rfl; exact hr' hx)
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hc := sub_arc h1 h2 le_rfl h4 hr.2
  have hs : γ '' Icc a r \ {γ r} ⊆ V := by
    rintro _ ⟨⟨s,hs,rfl⟩,hn⟩
    by_contra h
    exact hn (congrArg γ (le_antisymm hs.2 (h3 ⟨⟨hs.1,hs.2.trans hr.2⟩,h⟩)))
  refine ⟨_,image_mono (Icc_subset_Icc_right hr.2),?_,γ r,⟨?_,?_⟩,hc,hs⟩
  · have hc' := (isCompact_Icc.image_of_continuousOn (h1.mono
      (Icc_subset_Icc_left hr.1 : Icc r b ⊆ Icc a b))).isClosed
    have hn : γ a ∉ γ '' Icc r b := by
      rintro ⟨s,hs,e⟩
      exact h4.not_ge ((h2 ⟨hr.1.trans hs.1,hs.2⟩ ha e) ▸ hs.1)
    filter_upwards [hc'.isOpen_compl.mem_nhds hn] with z hz
    rintro ⟨s,hs,rfl⟩
    exact ⟨s,⟨hs.1,le_of_not_ge fun h ↦ hz ⟨s,⟨h,hs.2⟩,rfl⟩⟩,rfl⟩
  · exact closure_mono ((sdiff_subset_sdiff_right (singleton_subset_iff.mpr
      (show γ r ∈ ({γ a,γ r} : Set X) by simp))).trans hs) (hc.int.2.2 hc.r)
  · rw [ho.interior_eq]; exact hr'

end Chords

section Wedges
variable {r R : ℝ} {T A B J E U U' : Set E2} {w p q : E2} {θ : E2 → E2 → E2 → Z2}
  {K : Set (Set E2)}

def Spoke (r : ℝ) (E : Set E2) : Prop :=
  ∃ p ∈ sphere (0 : E2) r, Arc E 0 p ∧ E \ {p} ⊆ ball 0 r

def Sector (w : E2) (r : ℝ) (T J : Set E2) : Prop :=
  JC J ∧ 0 ∈ J ∧ J ⊆ sphere 0 r ∪ T ∧ Inn w J ⊆ ball 0 r \ T

def SplitFan (w : E2) (r : ℝ) (T : Set E2) : Prop :=
  ∃ L : Set (Set E2), L.Finite ∧ (∀ J ∈ L, Sector w r T J) ∧
    ∀ z ∈ ball 0 r \ T, ∃ J ∈ L, z ∈ Inn w J

theorem Sector.small (s : Sector w r T J) (P : Pl θ (ball 0 R) U' w)
    (hr : r < R) (hT : T ⊆ closedBall 0 r) : cI w J ⊆ ball 0 R := by
  exact (union_subset ((s.2.2.2.trans sdiff_subset).trans ball_subset_closedBall)
    (s.2.2.1.trans (union_subset sphere_subset_closedBall hT))).trans (closedBall_subset_ball hr)

theorem Spoke.sub (h : Spoke r E) : E ⊆ closedBall 0 r := by
  obtain ⟨p,hp,_,hs⟩ := h
  intro z hz
  by_cases e : z = p
  · exact e.symm ▸ sphere_subset_closedBall hp
  exact ball_subset_closedBall (hs ⟨hz,e⟩)

theorem pairSector (P : Pl θ (ball 0 R) U' w) (hr : 0 < r) (hrR : r < R)
    (a : Spoke r A) (b : Spoke r B) (hd : A ∩ B ⊆ {0}) :
    SplitFan w r (A ∪ B) := by
  obtain ⟨p,hp,hA,sa⟩ := a
  obtain ⟨q,hq,hB,sb⟩ := b
  have hAB := hA.symm.trans hB (Subset.antisymm hd (singleton_subset_iff.mpr ⟨hA.l,hB.l⟩))
  obtain ⟨i,c⟩ := sqI P hr hrR
  have hu : cI w (sphere 0 r) ⊆ ball 0 R := c ▸ closedBall_subset_ball hrR
  obtain ⟨F,H,h⟩ := Cr.ct (w := w) ⟨_,_,sqJ hr⟩ hAB hp hq (by
    rw [i]
    rintro z (hz|hz)
    · by_cases e : z = p
      · exact Or.inr (Or.inl e)
      exact Or.inl (sa ⟨hz,e⟩)
    · by_cases e : z = q
      · exact Or.inr (Or.inr e)
      exact Or.inl (sb ⟨hz,e⟩))
  have key : ∀ D D', Ct w (sphere 0 r) D D' (A ∪ B) p q →
      Sector w r (A ∪ B) (D ∪ (A ∪ B)) := fun D D' d ↦
    ⟨d.j1,Or.inr (Or.inl hA.l),union_subset_union_left _ d.aJ,by
      have v := d.inn P hu; rw [i] at v; exact v⟩
  refine ⟨{F ∪ (A ∪ B), H ∪ (A ∪ B)},by simp,?_,?_⟩
  · rintro _ (rfl|rfl)
    exacts [key _ _ h,key _ _ h.symm]
  · intro z hz
    rw [← i] at hz
    rcases (h.spl P hu).2 hz with hz|hz
    · exact ⟨_,by simp,hz⟩
    · exact ⟨_,by simp,hz⟩

theorem Sector.add (P : Pl θ (ball 0 R) U' w) (hr : r < R)
    (s : Sector w r T J) (hT : T ⊆ closedBall 0 r) (a : Spoke r E) (hd : E ∩ T ⊆ {0}) :
    ∃ L : Set (Set E2), L.Finite ∧ (∀ D ∈ L, Sector w r (T ∪ E) D) ∧
      ∀ z ∈ Inn w J \ E, ∃ D ∈ L, z ∈ Inn w D := by
  obtain ⟨p,hp,hE,he⟩ := a
  have hu := s.small P hr hT
  have hc := (P.cIc s.1.cpt (subset_union_right.trans hu)).isClosed
  have h0 : E \ {0,p} ⊆ Inn w J ∪ (cI w J)ᶜ := by
    rintro z ⟨hz,hn⟩
    by_cases hi : z ∈ Inn w J
    · exact Or.inl hi
    refine Or.inr fun h ↦ ?_
    rcases s.2.2.1 (h.resolve_left hi) with h'|h'
    · exact (mem_ball.mp (he ⟨hz,fun e ↦ hn (Or.inr e)⟩)).ne (mem_sphere.mp h')
    exact hn (Or.inl (hd ⟨hz,h'⟩))
  rcases hE.int.1.subset_or_subset (P.innO s.1.cpt) hc.isOpen_compl
      (disjoint_compl_right_iff_subset.2 subset_union_left) h0 with hh|hh
  · have su : E ⊆ cI w J :=
      hE.int.2.2.trans (closure_minimal (hh.trans subset_union_left) hc)
    have pj := (su hE.r).resolve_left fun h ↦ (mem_ball.mp (s.2.2.2 h).1).ne hp
    obtain ⟨F,H,h⟩ := Cr.ct (w := w) s.1 hE s.2.1 pj (by
      intro z hz
      by_cases e : z ∈ ({0,p} : Set E2)
      · exact Or.inr e
      exact Or.inl (hh ⟨hz,e⟩))
    have key : ∀ D D', Ct w J D D' E 0 p → Sector w r (T ∪ E) (D ∪ E) := by
      intro D D' d
      refine ⟨d.j1,Or.inr hE.l,?_,?_⟩
      · rw [← union_assoc]
        exact union_subset_union_left _ (d.aJ.trans s.2.2.1)
      · intro z hz
        obtain ⟨hi,hn⟩ := d.inn P hu hz
        exact ⟨(s.2.2.2 hi).1,fun h ↦ h.elim (s.2.2.2 hi).2 hn⟩
    refine ⟨{F ∪ E,H ∪ E},by simp,?_,?_⟩
    · rintro _ (rfl|rfl)
      exacts [key _ _ h,key _ _ h.symm]
    · intro z hz
      rcases (h.spl P hu).2 hz with hz|hz
      · exact ⟨_,by simp,hz⟩
      · exact ⟨_,by simp,hz⟩
  · refine ⟨{J},finite_singleton _,?_,fun z hz ↦ ⟨J,rfl,hz.1⟩⟩
    rintro _ rfl
    refine ⟨s.1,s.2.1,s.2.2.1.trans (union_subset_union_right _ subset_union_left),?_⟩
    intro z hz
    refine ⟨(s.2.2.2 hz).1,fun h ↦ ?_⟩
    rcases h with h|h
    · exact (s.2.2.2 hz).2 h
    refine hh ⟨h,?_⟩ (Or.inl hz)
    rintro (rfl|rfl)
    · exact hz.1 s.2.1
    · exact (mem_ball.mp (s.2.2.2 hz).1).ne hp

theorem SplitFan.more (P : Pl θ (ball 0 R) U' w) (hr : r < R)
    (hT : T ⊆ closedBall 0 r) (s : SplitFan w r T)
    (hk : K.Finite) (hK : ∀ E ∈ K, Spoke r E ∧ E ∩ T ⊆ {0})
    (hd : ∀ E ∈ K, ∀ F ∈ K, E ≠ F → E ∩ F ⊆ {0}) : SplitFan w r (T ∪ ⋃₀ K) := by
  classical
  induction K, hk using Set.Finite.induction_on with
  | empty => simpa
  | @insert E K hn hk ih =>
    have em := mem_insert E K
    have hk' := fun F (hf : F ∈ K) ↦ hK F (mem_insert_of_mem E hf)
    obtain ⟨L,hl,hj,hcov⟩ := ih hk' fun A ha B hb ↦
      hd A (mem_insert_of_mem _ ha) B (mem_insert_of_mem _ hb)
    have he : E ∩ (T ∪ ⋃₀ K) ⊆ {0} := by
      rintro z ⟨hz,h|⟨F,hf,h⟩⟩
      · exact (hK E em).2 ⟨hz,h⟩
      exact hd E em F (mem_insert_of_mem _ hf) (by rintro rfl; contradiction) ⟨hz,h⟩
    have hs := union_subset hT (sUnion_subset fun F hf ↦ (hk' F hf).1.sub)
    have h := fun J : L ↦ (hj J J.2).add P hr hs (hK E em).1 he
    choose D d1 d2 d3 using h
    have : Finite L := hl
    rw [sUnion_insert, union_comm E, ← union_assoc]
    refine ⟨⋃ J, D J,finite_iUnion d1,?_,?_⟩
    · intro F hf
      obtain ⟨J,hJ⟩ := mem_iUnion.mp hf
      exact d2 J _ hJ
    · intro z hz
      obtain ⟨J,hJ,hi⟩ := hcov z ⟨hz.1,fun h ↦ hz.2 (Or.inl h)⟩
      obtain ⟨F,hF,hf⟩ := d3 ⟨J,hJ⟩ z ⟨hi,fun h ↦ hz.2 (Or.inr h)⟩
      exact ⟨F,mem_iUnion.mpr ⟨_,hF⟩,hf⟩

theorem splitSpokes (P : Pl θ (ball 0 R) U' w) (hr : 0 < r) (hR : r < R)
    (hk : K.Finite) (hK : ∀ E ∈ K, Spoke r E)
    (hd : ∀ E ∈ K, ∀ F ∈ K, E ≠ F → E ∩ F ⊆ {0})
    (ha : A ∈ K) (hb : B ∈ K) (hn : A ≠ B) : SplitFan w r (⋃₀ K) := by
  have s := pairSector P hr hR (hK A ha) (hK B hb) (hd A ha B hb hn)
  have e : ⋃₀ K = (A ∪ B) ∪ ⋃₀ (K \ {A,B}) := by
    ext z
    constructor
    · rintro ⟨E,he,hz⟩
      by_cases h : E ∈ ({A,B} : Set (Set E2))
      · rcases h with rfl|rfl
        exacts [Or.inl (Or.inl hz),Or.inl (Or.inr hz)]
      exact Or.inr ⟨E,⟨he,h⟩,hz⟩
    · rintro ((hz|hz)|⟨E,he,hz⟩)
      exacts [⟨A,ha,hz⟩,⟨B,hb,hz⟩,⟨E,he.1,hz⟩]
  rw [e]
  refine s.more P hR (union_subset (hK A ha).sub (hK B hb).sub)
    (hk.subset sdiff_subset) ?_ (fun E he F hf ↦ hd E he.1 F hf.1)
  intro E he
  refine ⟨hK E he.1,?_⟩
  rintro z ⟨hz,h|h⟩
  · exact hd E he.1 A ha (fun e ↦ he.2 (Or.inl e)) ⟨hz,h⟩
  exact hd E he.1 B hb (fun e ↦ he.2 (Or.inr e)) ⟨hz,h⟩

end Wedges
end SL

open Set Metric Topology Filter

namespace SL
section Flat
variable {θ : E2 → E2 → E2 → Z2} {V V' J : Set E2} {w : E2}

structure Flat : Prop where
  pl : ∀ {R : ℝ}, 0 < R → ∃ (θ : E2 → E2 → E2 → Z2) (s : ℝ) (w : E2),
    R < s ∧ Pl θ (ball 0 R) (ball 0 s) w

theorem flatOf (h :
(  let D := Fin 2 → ℝ
  let F := ZMod 2
  let A := fun (p q : D) (K : Set D) ↦ ∃ f : ℝ → D, ∃ a b, a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a = p ∧ f b = q ∧ f '' Icc a b = K
  let C := fun (K : Set D) a b ↦ b ∈ connectedComponentIn Kᶜ a
  ∀ r : ℝ, 0 < r → ∃ (t : D → D → D → F) (s : ℝ) (w : D), r < s ∧ w ∉ ball 0 s ∧ t w = 0 ∧
    ∀ K ⊆ ball 0 r, IsCompact K →
    (∀ z, z ∉ ball 0 s → C K z w) ∧
    (∀ a, a ∉ K → ∃ e > 0, ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, dist x y < e → dist y z < e → dist x z < e → t a x y + t a y z + t a x z = 0) ∧
    (∀ a b, a ∉ K → b ∉ K → (C K a b ↔ ∃ u : D → F, ∃ e > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < e → t a x y + t b x y = u x + u y)) ∧
    (∀ p q I J, A p q I → A p q J → I ∩ J = {p,q} → K = I ∪ J → ∃ a b, a ∉ K ∧ b ∉ K ∧ ¬ C K a b))) : Flat := by
  constructor
  intro R hR
  obtain ⟨t,s,w,hs,hw,hz,hh⟩ := h R hR
  refine ⟨t,s,w,hs,isOpen_ball,isOpen_ball,ball_subset_ball hs.le,
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall),hw,hz,?_,?_,?_,?_⟩
  · exact fun K hc hu z h ↦ con_iff.mpr ((hh K hu hc).1 z h)
  · exact fun K hc hu ↦ (hh K hu hc).2.1
  · exact fun K hc hu a b ha hb ↦ con_iff.trans ((hh K hu hc).2.2.1 a b ha hb)
  · intro K hj hu
    have hc := hj.cpt
    obtain ⟨p,q,I,J,i,j,e,u⟩ := hj
    obtain ⟨a,b,ha,hb,hn⟩ := (hh K hu hc).2.2.2 p q I J i j e u
    exact ⟨a,b,ha,hb,mt con_iff.mp hn⟩

theorem Flat.jsq (F : Flat) (P : Pl θ V V' w) (hJ : JC J) (hU : cI w J ⊆ V) {h : E2 → E2} (hb : Bd (sphere (0 : E2) 1) J h) :
    ∃ φ : E2 → E2, Bd (closedBall 0 1) (cI w J) φ ∧ EqOn φ h (sphere 0 1) ∧ φ '' ball 0 1 = Inn w J := by
  obtain ⟨θ', R', w', -, Q⟩ := F.pl (R := 2) two_pos
  obtain ⟨e1, e2⟩ := sqI Q one_pos one_lt_two
  obtain ⟨φ, h1, h2⟩ := homeoT Q P ⟨_, _, sqJ one_pos⟩ hb (by rw [e2]; exact closedBall_subset_ball one_lt_two) hU
  rw [e2] at h1
  refine ⟨φ, h1, h2, ?_⟩
  have h3 : φ '' sphere 0 1 = J := by rw [← hb.2.2]; exact image_congr h2
  have h4 : ball (0 : E2) 1 = closedBall 0 1 \ sphere 0 1 := closedBall_sdiff_sphere.symm
  rw [h4, h1.2.1.image_sdiff_subset sphere_subset_closedBall, h1.2.2, h3]
  ext z; exact ⟨fun hz => hz.1.resolve_right hz.2, fun hz => ⟨Or.inl hz, hz.1⟩⟩

theorem tileOfBd {X : Type} [MetricSpace X] {f : E2 → X} {A : Set X}
    (h : Bd Disk A f) (ho : IsOpen (f '' Core)) : Tile f := by
  refine ⟨h.1,?_,h.2.1.mono ball_subset_closedBall,?_⟩
  · intro y
    exact Set.Subsingleton.finite fun a ha b hb ↦ h.2.1 ha.1 hb.1
      ((show f a = y from ha.2).trans (show f b = y from hb.2).symm)
  · intro W hs hw
    have e : f '' W = f '' Core \ f '' (Disk \ W) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        refine ⟨mem_image_of_mem _ (hs hz),?_⟩
        rintro ⟨x,hx,he⟩
        exact hx.2 (h.2.1 hx.1 (ball_subset_closedBall (hs hz)) he ▸ hz)
      · rintro ⟨⟨z,hz,rfl⟩,he⟩
        exact ⟨z,by_contra fun h ↦ he ⟨z,⟨ball_subset_closedBall hz,h⟩,rfl⟩,rfl⟩
    rw [e]
    exact ho.sdiff (((isCompact_closedBall _ _).diff hw).image_of_continuousOn
      (h.1.mono sdiff_subset)).isClosed

theorem Flat.fill (F : Flat) (P : Pl θ V V' w) (hJ : JC J) (hs : cI w J ⊆ V) :
    ∃ f : E2 → E2, Bd Disk (cI w J) f ∧ Tile f ∧ f '' Rim = J ∧ f '' Core = Inn w J := by
  obtain ⟨h,hb⟩ := jcBd hJ
  obtain ⟨f,hf,e,i⟩ := F.jsq P hJ hs hb
  exact ⟨f,hf,tileOfBd hf (by rw [i]; exact P.innO hJ.cpt),e.image_eq.trans hb.2.2,i⟩
end Flat

variable {X : Type} [MetricSpace X] {q : E2 → X} {S : Set X}
  {U T A B : Set E2} {G : Set (E2 → E2)} {K : Set (Set E2)}

def Atlas (q : E2 → X) (S : Set X) : Prop :=
  ∃ L : Set (E2 → X), L.Finite ∧ (∀ f ∈ L, Patch S (q 0) f) ∧
    ∀ᶠ z in 𝓝 0, q z ∉ S → ∃ f ∈ L, q z ∈ f '' Core

def Rays (K : Set (Set E2)) : Prop :=
  K.Finite ∧ (∀ A ∈ K, ∃ e, Arc A 0 e) ∧
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → A ∩ B ⊆ {0})

theorem Rays.trim (R : Rays K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ D : K → Set E2,
      (∀ A, D A ⊆ A ∧ Spoke r (D A)) ∧ Function.Injective D ∧
      (∀ᶠ z in 𝓝 0, z ∈ ⋃₀ K ↔ z ∈ ⋃₀ range D) ∧
      (∀ E ∈ range D, ∀ F ∈ range D, E ≠ F → E ∩ F ⊆ {0}) := by
  classical
  have : Finite K := R.1
  choose e he using fun A : K ↦ R.2.1 A A.2
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ A : K, e A ∉ ball (0 : E2) r := by
    refine eventually_all.mpr fun A ↦ ?_
    have hd := dist_pos.mpr (he A).ne.symm
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r h
      using fun h' ↦ (mem_ball.mp h').not_ge (le_of_lt h)
  have hb : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 ∧ ∀ A : K, e A ∉ ball (0 : E2) r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (one_pos : (0:ℝ) < 1)),hr] with r h0 h1 h2 using ⟨h0,h1,h2⟩
  obtain ⟨r,h0,h1,h2⟩ := hb.exists
  have h : ∀ A : K, ∃ D ⊆ A.val, (∀ᶠ z in 𝓝 0, z ∈ A.val → z ∈ D) ∧ Spoke r D := by
    intro A
    have t := (he A).first isOpen_ball (mem_ball_self h0) (h2 A)
    rwa [frontier_ball _ (ne_of_gt h0)] at t
  choose D hd hg hs using h
  have heq : Function.Injective D := by
    intro A B h
    by_contra hn
    obtain ⟨x,hx,hx',_⟩ := hs A
    exact hx'.ne.symm (R.2.2 A A.2 B B.2 (mt Subtype.ext hn)
      ⟨hd A hx'.r,hd B (h ▸ hx'.r)⟩)
  refine ⟨r,h0,h1,D,fun A ↦ ⟨hd A,hs A⟩,heq,?_,?_⟩
  · filter_upwards [eventually_all.mpr hg] with z hz
    constructor
    · rintro ⟨A,hA,hz'⟩
      exact ⟨_,mem_range_self (⟨A,hA⟩ : K),hz _ hz'⟩
    · rintro ⟨_,⟨A,rfl⟩,hz'⟩
      exact ⟨_,A.2,hd A hz'⟩
  · rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩ hn
    exact (inter_subset_inter (hd A) (hd B)).trans
      (R.2.2 _ A.2 _ B.2 (fun h ↦ hn (congrArg D (Subtype.ext h))))

theorem Rays.sectors (R : Rays K) (F : Flat) (a : A ∈ K) (b : B ∈ K) (n : A ≠ B) :
    ∃ (w : E2) (r : ℝ) (T : Set E2), 0 < r ∧ SplitFan w r T ∧
      (∀ᶠ z in 𝓝 0, z ∈ ⋃₀ K ↔ z ∈ T) ∧
      ∀ J, Sector w r T J → ∃ f : E2 → E2, Bd Disk (cI w J) f ∧ Tile f ∧
        f '' Rim = J ∧ f '' Core = Inn w J := by
  have : Finite K := R.1
  obtain ⟨θ,s,w,_,P⟩ := F.pl one_pos
  obtain ⟨r,h0,h1,D,hd,hi,hg,hs⟩ := R.trim
  have sp := forall_mem_range.mpr fun A ↦ (hd A).2
  have su := sUnion_subset fun E hE ↦ (sp E hE).sub
  refine ⟨w,r,_,h0,splitSpokes P h0 h1 (finite_range D) sp hs
    (mem_range_self (⟨A,a⟩ : K)) (mem_range_self (⟨B,b⟩ : K))
    (fun h ↦ n (congrArg Subtype.val (hi h))),hg,?_⟩
  exact fun J hj ↦ F.fill P hj.1 (hj.small P h1 su)

theorem Page.multiple (P : Page q S U G) (F : Flat) (R : Rays K)
    (h : ∀ᶠ z in 𝓝 0, q z ∈ S ↔ z = 0 ∨ z ∈ ⋃₀ K)
    (a : A ∈ K) (b : B ∈ K) (n : A ≠ B) : Atlas q S := by
  classical
  obtain ⟨w,r,T,h0,⟨L,hl,hj,hc⟩,ht,hf⟩ := R.sectors F a b n
  have ev : ∀ᶠ z in 𝓝 0, q z ∈ S ↔ z ∈ T := by
    filter_upwards [h,ht] with z hz hz'
    rw [hz,← hz']
    exact or_iff_right_of_imp fun e ↦ e.symm ▸
      (show (0 : E2) ∈ ⋃₀ K from ⟨_,a,(R.2.1 A a).choose_spec.l⟩)
  have key : ∀ J : L, ∃ k, Patch S (q 0) k ∧
      ∀ᶠ z in 𝓝 0, z ∈ Inn w J → q z ∈ k '' Core := by
    intro J
    have s := hj J J.2
    obtain ⟨f,hb,hf',hr,hi⟩ := hf _ s
    have hg : Wedge q S f := by
      refine ⟨hf',?_,?_,?_⟩
      · obtain ⟨v,hv,e⟩ := hr.symm ▸ s.2.1
        exact ⟨v,hv,e,fun z hz h ↦ hb.2.1 hz (sphere_subset_closedBall hv) (h.trans e.symm)⟩
      · rw [hr]
        filter_upwards [ev,ball_mem_nhds (0 : E2) h0] with z hz hz' h
        exact hz.mpr ((s.2.2.1 h).resolve_left (mem_ball.mp hz').ne)
      · rw [hi]
        filter_upwards [ev] with z hz h using mt hz.mp (s.2.2.2 h).2
    rw [← hi]
    exact hg.patch P
  choose k hk he using key
  have : Finite L := hl
  refine ⟨range k,finite_range k,forall_mem_range.mpr hk,?_⟩
  filter_upwards [ev,ball_mem_nhds (0 : E2) h0,eventually_all.mpr he] with z hz hz' hn h
  obtain ⟨J,hJ,hzJ⟩ := hc z ⟨hz',mt hz.mpr h⟩
  exact ⟨_,mem_range_self (⟨J,hJ⟩ : L),hn _ hzJ⟩

end SL

open Set Metric Topology Filter

namespace SL

section Weld
variable {X : Type} [MetricSpace X] {A B E V V' : Set E2}
  {w a b : E2} {θ : E2 → E2 → E2 → Z2} {f g : E2 → X}
  {p q : X} {L C C' T T' : Set X}

def Wing (C T L : Set X) (p q : X) : Prop :=
  ∃ (θ : E2 → E2 → E2 → Z2) (V V' : Set E2) (w : E2) (A E : Set E2) (a b : E2)
    (f : E2 → X), Pl θ V V' w ∧ cI w (A ∪ E) ⊆ V ∧ Arc A a b ∧ Arc E a b ∧
    A ∩ E = {a,b} ∧ Bd (cI w (A ∪ E)) C f ∧ f '' A = T ∧ f '' E = L ∧
    f a = p ∧ f b = q

theorem Wing.arc (t : Wing C T L p q) : Arc L p q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,e,_,bf,_,rfl,rfl,rfl⟩ := t
  exact e.img (bf.1.mono (subset_union_right.trans subset_union_right))
    (bf.2.1.mono (subset_union_right.trans subset_union_right))

theorem Wing.fit (t : Wing C T L p q) (P : Pl θ V V' w)
    (s : cI w (A ∪ E) ⊆ V) (hA : Arc A a b) (hE : Arc E a b) (h : A ∩ E = {a,b})
    (d : Bd E L g) (ga : g a = p) (gb : g b = q) :
    ∃ f : E2 → X, Bd (cI w (A ∪ E)) C f ∧ f '' A = T ∧ EqOn f g E := by
  obtain ⟨θ',W,W',u,I,D,x,y,k,Q,v,hi,hd,he,bk,rfl,rfl,rfl,rfl⟩ := t
  have ds : D ⊆ cI u (I ∪ D) := subset_union_right.trans subset_union_right
  let i := Function.invFunOn k D
  have il : LeftInvOn i k D := (bk.2.1.mono ds).leftInvOn_invFunOn
  have im : MapsTo g E (k '' D) := fun z hz ↦ d.2.2.subset (mem_image_of_mem _ hz)
  have ii : InjOn i (k '' D) := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨z',hz',rfl⟩ e
    rw [il hz, il hz'] at e
    rw [e]
  have ie : (i ∘ g) '' E = D := by
    rw [image_comp,d.2.2,← image_comp]
    exact (image_congr (show EqOn (i ∘ k) id D from il)).trans (image_id _)
  obtain ⟨r,br,er,ir⟩ := bdext hE hA (by rwa [inter_comm]) hi
    (by rw [inter_comm,he]) ((compact_inv hd.cpt (bk.1.mono ds) (g := i)
      (fun _ h ↦ il h)).comp d.1 im) (ii.comp d.2.1 im) ie
    (by rw [Function.comp_apply,ga,il hd.l]) (by rw [Function.comp_apply,gb,il hd.r])
  rw [union_comm E,union_comm D] at br
  obtain ⟨m,bm,em⟩ := homeoT P Q ⟨_,_,_,_,hA,hE,h,rfl⟩ br s v
  have ms : MapsTo m (cI w (A ∪ E)) (cI u (I ∪ D)) := image_subset_iff.mp bm.2.2.subset
  refine ⟨k ∘ m,⟨bk.1.comp bm.1 ms,bk.2.1.comp bm.2.1 ms,
    by rw [image_comp,bm.2.2,bk.2.2]⟩,?_,?_⟩
  · rw [image_comp,image_congr (show EqOn m r A from fun z hz ↦ em z (Or.inl hz)),ir]
  · intro z hz
    rw [Function.comp_apply,em z (Or.inr hz),er hz,Function.comp_apply]
    obtain ⟨y,hy,e⟩ := im hz
    rw [← e,il hy]

theorem splitCore (P : Pl θ (ball 0 2) V' w) :
    ∃ A B E a b, Ct w Rim A B E a b := by
  let E : Set E2 := {z | z 0 = 0 ∧ z 1 ∈ Icc (-1 : ℝ) 1}
  have he : Arc E ![0,-1] ![0,1] := av one_pos 0
  have mi : ∀ z ∈ E, z ∈ Core ∨ z ∈ ({![0,-1],![0,1]} : Set E2) := by
    rintro z ⟨hz,h1,h2⟩
    rcases h1.eq_or_lt with e|e
    · right; left; ext i; fin_cases i <;> simp [hz,e.symm]
    rcases h2.eq_or_lt with t|t
    · right; right; rw [mem_singleton_iff]; ext i; fin_cases i <;> simp [hz,t]
    left
    rw [mem_ball_zero_iff,pi_norm_lt_iff one_pos]
    intro i
    fin_cases i
    · simp [hz]
    · exact abs_lt.mpr ⟨e,t⟩
  have ends : ∀ z ∈ E, ‖z 1‖ = 1 → z ∈ Rim := by
    intro z hz h
    refine sqR.mpr ⟨?_,fun e ↦ (mem_ball_zero_iff.mp e).not_ge (h ▸ norm_le_pi_norm z 1)⟩
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg one_pos.le]
    intro i
    fin_cases i
    · simp [hz.1]
    · exact h.le
  obtain ⟨A,B,hA,hB,eq,j⟩ := (show JC Rim from ⟨_,_,sqJ one_pos⟩).two
    (ends _ he.l (by simp)) (ends _ he.r (by simp)) he.ne
  refine ⟨A,B,E,_,_,hA,hB,he,eq,j,?_⟩
  rw [show Inn w Rim = Core from (sqI P one_pos one_lt_two).1]
  exact mi

structure Weld (C T L : Set X) (f : E2 → X) : Prop where
  cont : ContinuousOn f Disk
  fib : ∀ y, (Disk ∩ f ⁻¹' {y}).Finite
  full : f '' Disk = C
  rim : f '' Rim = T
  uq : ∀ x ∈ Disk, ∀ y ∈ Disk, f x = f y → (f x ∈ L ∨ f x ∉ T) → x = y
  core : f '' Core = C \ T

theorem Flat.weld (F : Flat) (t : Wing C T L p q) (t' : Wing C' T' L p q)
    (meet : C ∩ C' ⊆ L ∪ (T ∩ T')) :
    ∃ f, Weld (C ∪ C') (T ∪ T') L f := by
  classical
  obtain ⟨θ,s,w,_,P⟩ := F.pl two_pos
  obtain ⟨A,B,E,a,b,h⟩ := splitCore P
  have e : cI w Rim = Disk := (sqI P one_pos one_lt_two).2
  have v : cI w Rim ⊆ ball 0 2 := e ▸ closedBall_subset_ball one_lt_two
  let I := cI w (A ∪ E)
  let J := cI w (B ∪ E)
  have is : I ⊆ ball 0 2 := (h.cI1 P v).trans v
  have js : J ⊆ ball 0 2 := (h.symm.cI1 P v).trans v
  have ic := (P.cIc h.j1.cpt (subset_union_right.trans is)).isClosed
  have jc := (P.cIc h.symm.j1.cpt (subset_union_right.trans js)).isClosed
  have un : Disk = I ∪ J := e.symm.trans (Subset.antisymm (h.cIu P v)
    (union_subset (h.cI1 P v) (h.symm.cI1 P v)))
  obtain ⟨g,gg,gi,ge,ga,gb⟩ := h.e.homeo t.arc
  have d : Bd E L g := ⟨gg,gi,ge⟩
  obtain ⟨u,bu,ua,ug⟩ := t.fit P is h.a h.e h.ae d ga gb
  obtain ⟨r,br,rb,rg⟩ := t'.fit P js h.b h.e h.symm.ae d ga gb
  let f := I.piecewise u r
  have l : EqOn f u I := piecewise_eqOn _ _ _
  have k : EqOn f r J := by
    intro z hz
    by_cases hi : z ∈ I
    · have m := h.cIi P v ⟨hi,hz⟩
      exact (l hi).trans ((ug m).trans (rg m).symm)
    exact piecewise_eq_of_notMem _ _ _ hi
  have li : Bd I C f := bu.congr l
  have ri : Bd J C' f := br.congr k
  have ei : E ⊆ I := subset_union_right.trans subset_union_right
  have ej : E ⊆ J := subset_union_right.trans subset_union_right
  have fe : f '' E = L := (l.mono ei).image_eq.trans (ug.image_eq.trans ge)
  have im : f '' Disk = C ∪ C' := by rw [un,image_union,li.2.2,ri.2.2]
  have fa : f '' A = T := (l.mono (subset_union_left.trans subset_union_right)).image_eq.trans ua
  have fb : f '' B = T' := (k.mono (subset_union_left.trans subset_union_right)).image_eq.trans rb
  have fr : f '' Rim = T ∪ T' := by rw [h.j,image_union,fa,fb]
  have key : ∀ x ∈ I, ∀ y ∈ J, f x = f y → x = y ∨ (x ∈ Rim ∧ y ∈ Rim ∧ f x ∉ L) := by
    intro x hx y hy xy
    by_cases hl : f x ∈ L
    · obtain ⟨z,hz,hz'⟩ := fe.symm ▸ hl
      exact Or.inl ((li.2.1 hx (ei hz) hz'.symm).trans (ri.2.1 (ej hz) hy (hz'.trans xy)))
    have m := (meet ⟨image_subset_iff.mp li.2.2.subset hx,xy.symm ▸
      image_subset_iff.mp ri.2.2.subset hy⟩).resolve_left hl
    obtain ⟨z,hz,zx⟩ := fa.symm ▸ m.1
    obtain ⟨z',hz',zy⟩ := fb.symm ▸ m.2
    exact Or.inr ⟨li.2.1 (Or.inr (Or.inl hz)) hx zx ▸ h.aJ hz,
      ri.2.1 (Or.inr (Or.inl hz')) hy (zy.trans xy) ▸ h.symm.aJ hz',hl⟩
  have uq : ∀ x ∈ Disk, ∀ y ∈ Disk, f x = f y → x = y ∨ (x ∈ Rim ∧ y ∈ Rim ∧ f x ∉ L) := by
    rw [un]
    rintro x (hx|hx) y (hy|hy) e'
    · exact Or.inl (li.2.1 hx hy e')
    · exact key _ hx _ hy e'
    · exact (key _ hy _ hx e'.symm).imp Eq.symm fun t ↦ ⟨t.2.1,t.1,e'.symm ▸ t.2.2⟩
    · exact Or.inl (ri.2.1 hx hy e')
  refine ⟨f,?_,?_,im,fr,?_,?_⟩
  · rw [un]
    exact li.1.union_of_isClosed ri.1 ic jc
  · intro y
    rw [un,union_inter_distrib_right]
    exact Set.Finite.union (Set.Subsingleton.finite fun a ha b hb ↦ li.2.1 ha.1 hb.1
      ((show f a = y from ha.2).trans (show f b = y from hb.2).symm))
      (Set.Subsingleton.finite fun a ha b hb ↦ ri.2.1 ha.1 hb.1
      ((show f a = y from ha.2).trans (show f b = y from hb.2).symm))
  · intro x hx y hy xy l
    exact (uq x hx y hy xy).resolve_right fun t ↦ l.elim t.2.2
      fun hn ↦ hn (fr ▸ mem_image_of_mem _ t.1)
  · rw [← im,← fr]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨mem_image_of_mem _ (ball_subset_closedBall hz),?_⟩
      rintro ⟨u,hu,eq⟩
      have eq' := (uq z (ball_subset_closedBall hz) u (sphere_subset_closedBall hu)
        eq.symm).resolve_right fun t ↦ (sqR.mp t.1).2 hz
      exact (sqR.mp hu).2 (eq' ▸ hz)
    · rintro ⟨⟨z,hz,rfl⟩,hn⟩
      exact ⟨z,by_contra fun h' ↦ hn ⟨z,sqR.mpr ⟨hz,h'⟩,rfl⟩,rfl⟩

end Weld
end SL

open Set Metric Topology Filter

namespace SL

section Slit
variable {J A B E E1 L V U U1 : Set E2} {p q x y a b w : E2} {θ : E2 → E2 → E2 → Z2}

theorem Pl.extendSlit (P : Pl θ U U1 w) (hJ : JC J) (hU : J ⊆ U) (hI : Inn w J ⊆ U)
    (hy : y ∈ Inn w J) (ha : a ∈ J) (hb : b ∈ J) (hab : a ≠ b)
    (e1 : Arc E1 a y) (e2 : E1 ⊆ Inn w J ∪ {a,y}) :
    ∃ L, Arc L y b ∧ E1 ∩ L = {y} ∧ E1 ∪ L ⊆ Inn w J ∪ {a,b} := by
  have hcl : ∀ x ∈ J, x ∈ closure (Inn w J) := fun x hx => Metric.mem_closure_iff.2 fun ε he => by
    obtain ⟨z, hz, hz'⟩ := (P.jacc hJ hU hx he).1
    exact ⟨z, hz, by rw [dist_comm]; exact hz'⟩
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
  have hbE : b ∉ E1 := fun h => hab (e3 ▸ (⟨hb, h⟩ : b ∈ J ∩ E1) : b ∈ ({a} : Set E2)).symm
  have hbV : b ∈ closure (Inn w J \ E1) := by
    rw [sdiff_eq, inter_comm]
    exact e1.cpt.isClosed.isOpen_compl.inter_closure ⟨hbE, hcl b hb⟩
  have hLy : ∀ ε > 0, ∃ L, IsCompact L ∧ IsPreconnected L ∧ L ⊆ J ∪ E1 ∧ y ∉ L ∧ (J ∪ E1) \ L ⊆ ball y ε ∧ ∀ z ∈ Inn w J \ E1, Con L z y := by
    intro ε he
    obtain ⟨m, m1, m2, M1, M2, m3, m4, m5, m6, m7⟩ := e1.symm.near he
    have m8 : M2 ⊆ E1 := m5 ▸ subset_union_right
    have m9 : y ∉ M2 := fun h => m1 (m6 ▸ (⟨m3.l, h⟩ : y ∈ M1 ∩ M2) : y ∈ ({m} : Set E2)).symm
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
  refine ⟨E2, f1, f3, ?_⟩
  rintro z (hz | hz)
  · rcases e2 hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [mem_singleton_iff] at h; subst h; exact Or.inl hy
  · rcases f2 hz with h | h | h
    · exact Or.inl h.1
    · rw [h]; exact Or.inl hy
    · exact Or.inr (Or.inr h)

theorem Weld.tile {X : Type} [MetricSpace X] {C T L : Set X} {f : E2 → X}
    (W : Weld C T L f) (o : IsOpen (C \ T)) : Tile f := by
  have u : ∀ x ∈ Core, ∀ y ∈ Disk, f x = f y → x = y := by
    intro x hx y hy h
    exact W.uq x (ball_subset_closedBall hx) y hy h
      (Or.inr (W.core.subset (mem_image_of_mem _ hx)).2)
  refine ⟨W.cont,W.fib,fun _ hx _ hy ↦ u _ hx _ (ball_subset_closedBall hy),?_⟩
  intro V hs hv
  have e : f '' V = (C \ T) \ f '' (Disk \ V) := by
    rw [← W.core]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨mem_image_of_mem _ (hs hx),?_⟩
      rintro ⟨y,hy,he⟩
      exact hy.2 (u _ (hs hx) _ hy.1 he.symm ▸ hx)
    · rintro ⟨⟨x,hx,rfl⟩,hn⟩
      exact ⟨x,by_contra fun h ↦ hn ⟨x,⟨ball_subset_closedBall hx,h⟩,rfl⟩,rfl⟩
  rw [e]
  exact o.sdiff (((isCompact_closedBall _ _).diff hv).image_of_continuousOn
    (W.cont.mono sdiff_subset)).isClosed

set_option maxHeartbeats 800000 in
theorem Flat.slit (F : Flat) (P : Pl θ U U1 w) (j : JC J) (s : cI w J ⊆ U)
    (ha : a ∈ J) (hy : y ∈ Inn w J) (e : Arc E a y) (m : E ⊆ Inn w J ∪ {a,y}) :
    ∃ (f : E2 → E2), Tile f ∧ f '' Disk = cI w J ∧ f '' Rim = J ∪ E ∧
      f '' Core = Inn w J \ E ∧ ∃ v ∈ Rim, f v = y ∧ ∀ z ∈ Disk, f z = y → z = v := by
  obtain ⟨b,H,_,hh,_,_,hj⟩ := j.ex ha
  have hb : b ∈ J := hj ▸ Or.inl hh.r
  obtain ⟨L,l,el,su⟩ := P.extendSlit j (subset_union_right.trans s)
    (subset_union_left.trans s) hy ha hb hh.ne e m
  obtain ⟨A,B,d⟩ := Cr.ct j (e.trans l el) ha hb su
  have key : ∀ A B, Ct w J A B (E ∪ L) a b →
      Wing (cI w (A ∪ (E ∪ L))) (A ∪ E) L y b := by
    intro A B h
    have notb : b ∉ E := fun hb' ↦ l.ne.symm (el ▸ (⟨hb',l.r⟩ : b ∈ E ∩ L) :
      b ∈ ({y} : Set E2))
    have nota : a ∉ L := fun ha' ↦ e.ne (el ▸ (⟨e.l,ha'⟩ : a ∈ E ∩ L) :
      a ∈ ({y} : Set E2))
    have ae : E ∩ A = {a} := by
      refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr ⟨e.l,h.a.l⟩)
      have z' : z ∈ A ∩ (E ∪ L) := ⟨hz.2,Or.inl hz.1⟩
      rw [h.ae] at z'
      exact z'.resolve_right fun he ↦ notb (he ▸ hz.1)
    have al : (E ∪ A) ∩ L = {y,b} := by
      refine Subset.antisymm (fun z hz ↦ ?_) ?_
      · rcases hz with ⟨he|he,hl⟩
        · exact Or.inl (el ▸ (⟨he,hl⟩ : z ∈ E ∩ L) : z ∈ ({y} : Set E2))
        have z' : z ∈ A ∩ (E ∪ L) := ⟨he,Or.inr hl⟩
        rw [h.ae] at z'
        exact Or.inr (z'.resolve_left fun t ↦ nota (t ▸ hl))
      · rintro z (rfl|rfl)
        exacts [⟨Or.inl e.r,l.l⟩,⟨Or.inr h.a.r,l.r⟩]
    rw [← union_assoc,union_comm A E]
    refine ⟨θ,U,U1,w,E ∪ A,L,y,b,id,P,?_,e.symm.trans h.a ae,l,al,
      ⟨continuousOn_id,injOn_id _,image_id _⟩,?_,image_id _,rfl,rfl⟩
    · rw [union_comm E A,union_assoc]; exact (h.cI1 P s).trans s
    · rw [image_id,union_comm]
  obtain ⟨f,u⟩ := F.weld (key _ _ d) (key _ _ d.symm)
    ((d.cIi P s).trans (by rintro z (hz|hz); exacts [Or.inr ⟨Or.inr hz,Or.inr hz⟩,Or.inl hz]))
  rw [← show cI w J = _ from Subset.antisymm (d.cIu P s)
    (union_subset (d.cI1 P s) (d.symm.cI1 P s)),
    show (A ∪ E) ∪ (B ∪ E) = J ∪ E by rw [d.j,union_assoc,union_left_comm E B,union_self,union_assoc]] at u
  have h : cI w J \ (J ∪ E) = Inn w J \ E := by
    ext z
    exact ⟨fun t ↦ ⟨t.1.resolve_right (fun h ↦ t.2 (Or.inl h)),fun h ↦ t.2 (Or.inr h)⟩,
      fun t ↦ ⟨Or.inl t.1,fun h ↦ (h.elim t.1.1 t.2)⟩⟩
  obtain ⟨v,hv,ev⟩ := u.rim.symm.subset (Or.inr e.r)
  refine ⟨f,u.tile (h.symm ▸ (P.innO j.cpt).sdiff e.cpt.isClosed),u.full,u.rim,
    u.core.trans h,v,hv,ev,?_⟩
  intro z hz he
  exact u.uq _ hz _ (sphere_subset_closedBall hv) (he.trans ev.symm) (Or.inl (he.symm ▸ l.l))

end Slit
section One
variable {X : Type} [MetricSpace X] {q : E2 → X} {A U : Set E2}
  {G : Set (E2 → E2)} {S : Set X} {a : E2}

theorem singleWedge (F : Flat) (e : Arc A 0 a)
    (h : ∀ᶠ z in 𝓝 0, q z ∈ S ↔ z ∈ A) :
    ∃ f, Wedge q S f ∧ ∀ᶠ z in 𝓝 0, q z ∉ S → z ∈ f '' Core := by
  let r := min 1 (dist a 0)
  have hr : 0 < r := lt_min one_pos (dist_pos.mpr e.ne.symm)
  obtain ⟨E,se,he,b,hb,hE,m⟩ := e.first isOpen_ball (mem_ball_self hr)
    (fun h ↦ (mem_ball.mp h).not_ge (min_le_right _ _))
  rw [frontier_ball _ hr.ne'] at hb
  obtain ⟨θ,s,w,_,P⟩ := F.pl two_pos
  have t : r < 2 := lt_of_le_of_lt (min_le_left _ _) one_lt_two
  obtain ⟨i,j⟩ := sqI P hr t
  obtain ⟨f,d,_,k,l,v,hv,ev,u⟩ := F.slit P ⟨_,_,sqJ hr⟩
    (by rw [j]; exact closedBall_subset_ball t) hb
    (by rw [i]; exact mem_ball_self hr) hE.symm (by
      rw [i]; intro z hz
      by_cases ez : z = b
      · exact Or.inr (Or.inl ez)
      exact Or.inl (m ⟨hz,ez⟩))
  rw [i] at l
  refine ⟨f,⟨d,⟨v,hv,ev,u⟩,?_,?_⟩,?_⟩
  · rw [k]
    filter_upwards [h,ball_mem_nhds (0:E2) hr] with z hz hz' h'
    exact hz.mpr (se (h'.resolve_left (mem_ball.mp hz').ne))
  · rw [l]
    filter_upwards [h,he] with z hz he' h' using fun a ↦ h'.2 (he' (hz.mp a))
  · rw [l]
    filter_upwards [h,ball_mem_nhds (0:E2) hr] with z hz hz' hn
    exact ⟨hz',fun t ↦ hn (hz.mpr (se t))⟩

theorem Page.single (P : Page q S U G) (F : Flat) (e : Arc A 0 a)
    (h : ∀ᶠ z in 𝓝 0, q z ∈ S ↔ z ∈ A) : Atlas q S := by
  obtain ⟨f,w,hf⟩ := singleWedge F e h
  obtain ⟨k,hk,hs⟩ := w.patch P
  refine ⟨{k},finite_singleton _,by simpa using hk,?_⟩
  filter_upwards [hf,hs] with z hz hz' hn using ⟨k,rfl,hz' (hz hn)⟩

end One
end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {q : E2 → X} {U K : Set E2}
  {G : Set (E2 → E2)} {S A : Set X} {p : X}
variable (P : Page q S U G)
include P

theorem Page.cover (ck : IsCompact K) (ku : K ⊆ U)
    (h : ∀ z ∈ K, q z ∈ A → z ∈ interior K ∧ q z ∉ S) :
    IsCoveringMapOn (K.domRestrict q) A := by
  let := isCompact_iff_compactSpace.mp ck
  refine IsCoveringMapOn.of_isLocalHomeomorphOn (continuousOn_iff_continuous_domRestrict.mp
    (P.cont.mono ku)) ((isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr ?_)
  intro z hz
  obtain ⟨zi,zs⟩ := h z z.2 hz
  obtain ⟨V,hv,iv⟩ := P.loc (ku z.2) zs
  let W := interior V ∩ interior K ∩ q ⁻¹' Sᶜ
  have sw : interior V ∩ interior K ⊆ U := fun _ hw ↦ ku (interior_subset hw.2)
  have ow : IsOpen W := (P.cont.mono sw).isOpen_inter_preimage
    (isOpen_interior.inter isOpen_interior) P.cl.isOpen_compl
  have zw : z.val ∈ W := ⟨⟨mem_interior_iff_mem_nhds.mpr hv,zi⟩,zs⟩
  have wk : W ⊆ K := fun _ hw ↦ interior_subset hw.1.2
  let T := (Subtype.val : K → E2) ⁻¹' W
  have ot : IsOpen T := ow.preimage continuous_subtype_val
  refine ⟨T,ot.mem_nhds zw,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨(continuousOn_iff_continuous_domRestrict.mp (P.cont.mono ku)).comp continuous_subtype_val,
      fun a b e ↦ Subtype.ext (Subtype.ext (iv (interior_subset a.2.1.1)
        (interior_subset b.2.1.1) e)),?_⟩⟩
  intro B hb
  let C := (Subtype.val : K → E2) '' ((Subtype.val : T → K) '' B)
  have sc : C ⊆ W := by rintro _ ⟨_,⟨b,_,rfl⟩,rfl⟩; exact b.2
  have oc : IsOpen C := by
    obtain ⟨D,od,ed⟩ := isOpen_induced_iff.mp (ot.isOpenMap_subtype_val B hb)
    have e : C = W ∩ D := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨sc ⟨y,hy,rfl⟩,show y ∈ Subtype.val ⁻¹' D by rwa [ed]⟩
      · rintro ⟨hx,hx'⟩
        exact ⟨⟨x,wk hx⟩,by rw [← ed]; exact hx',rfl⟩
    exact e ▸ ow.inter od
  change IsOpen ((q ∘ Subtype.val ∘ Subtype.val) '' B)
  rw [image_comp, image_comp]
  exact P.free C (fun z hz ↦ ⟨ku (wk (sc hz)),(sc hz).2⟩) oc

theorem Page.arcLift (ck : IsCompact K) (ku : K ⊆ U) (kz : (0:E2) ∈ K)
    (e : Arc A (q 0) p) (hp : p ∈ q '' K)
    (h : ∀ z ∈ K, q z ∈ A → q z ≠ q 0 → z ∈ interior K ∧ q z ∉ S) :
    ∃ E ⊆ K, ∃ a, Arc E 0 a ∧ InjOn q E ∧ q '' E = A := by
  classical
  have cv := P.cover (A := A \ {q 0}) ck ku fun z hz h' ↦ h z hz h'.1 h'.2
  obtain ⟨γ,a,b,lt,cγ,iγ,g0,g1,ge⟩ := e
  let I := Ioc a b
  have ib : b ∈ I := ⟨lt,le_rfl⟩
  have sb : I ⊆ Icc a b := Ioc_subset_Icc_self
  have cI : Convex ℝ I := convex_Ioc _ _
  let := cI.contractibleSpace ⟨_,ib⟩
  let := cI.locallyPathConnectedSpace
  let f : C(I,X) := ⟨I.domRestrict γ,continuousOn_iff_continuous_domRestrict.mp (cγ.mono sb)⟩
  obtain ⟨v,hv,ev⟩ := hp
  have hh : K.domRestrict q ⟨v,hv⟩ = f ⟨b,ib⟩ := ev.trans g1.symm
  have hf : ∀ t, f t ∈ A \ {q 0} := by
    intro t
    refine ⟨ge ▸ mem_image_of_mem γ (sb t.2),fun h' ↦ t.2.1.ne' ?_⟩
    exact iγ (sb t.2) (left_mem_Icc.mpr lt.le) ((show γ t = q 0 from h').trans g0.symm)
  obtain ⟨F,⟨_,he⟩,_⟩ := cv.existsUnique_continuousMap_lifts f hh hf
  let l := fun t ↦ if ht : t ∈ I then (F ⟨t,ht⟩).val else (0:E2)
  have el : ∀ t ∈ Icc a b, l t ∈ K ∧ q (l t) = γ t := by
    intro t ht
    by_cases h' : t ∈ I
    · simp only [l,dif_pos h']
      exact ⟨(F _).2,congrFun he ⟨t,h'⟩⟩
    have te : t = a := ht.1.eq_or_lt.elim Eq.symm (fun h'' ↦ (h' ⟨h'',ht.2⟩).elim)
    simp only [l,dif_neg h']
    rw [te]
    exact ⟨kz,g0.symm⟩
  have l0 : l a = 0 := by simp [l,I]
  have cl : ContinuousOn l (Icc a b) := by
    intro t ht
    by_cases ta : t = a
    · subst t
      rw [ContinuousWithinAt,l0]
      intro V hv
      have he' := nearProj (p := q) (x := 0) ck (P.cont.mono ku)
        (fun z hz ↦ P.cen z (ku hz)) (eventually_mem_set.mpr hv)
      rw [← g0] at he'
      change ∀ᶠ u in 𝓝[Icc a b] a, l u ∈ V
      filter_upwards [(cγ a ht) he',self_mem_nhdsWithin] with u hu hu'
      exact hu _ (el u hu').1 (el u hu').2
    · have c : ContinuousOn l I := by
        rw [continuousOn_iff_continuous_domRestrict]
        have e' : I.domRestrict l = Subtype.val ∘ F := by
          funext t
          exact dif_pos t.2
        rw [e']
        exact continuous_subtype_val.comp F.continuous
      have at' := lt_of_le_of_ne ht.1 (Ne.symm ta)
      apply (c t ⟨at',ht.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds at')]
        with u hu hu' using ⟨hu',hu.2⟩
  have ij : InjOn l (Icc a b) := fun u hu t ht e ↦
    iγ hu ht ((el u hu).2.symm.trans ((congrArg q e).trans (el t ht).2))
  refine ⟨l '' Icc a b,image_subset_iff.mpr (fun u hu ↦ (el u hu).1),
    l b,⟨l,a,b,lt,cl,ij,l0,rfl,rfl⟩,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨t,ht,rfl⟩ e
    exact congrArg l (iγ hu ht ((el u hu).2.symm.trans (e.trans (el t ht).2)))
  · rw [← image_comp,← ge]
    exact image_congr (fun t ht ↦ (el t ht).2)

theorem Page.ray (hs : ∀ᶠ z in 𝓝 0, q z ∈ S → z = 0) :
    ∃ E ⊆ U, ∃ a, Arc E 0 a ∧ InjOn q E ∧ ∀ z ∈ E, q z ∈ S → z = 0 := by
  obtain ⟨r,hr,kr⟩ := Metric.mem_nhds_iff.1 (inter_mem (P.op.mem_nhds P.z) hs)
  let K := closedBall (0:E2) (r/2)
  have hk : K ∈ 𝓝 (0:E2) := closedBall_mem_nhds _ (by positivity)
  have ck : IsCompact K := isCompact_closedBall _ _
  have inK : K ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  have ku : K ⊆ U := fun z hz ↦ (kr (inK hz)).1
  have h := nearProj ck (P.cont.mono ku) (x := 0) (fun z hz ↦ P.cen z (ku hz))
    (eventually_mem_set.mpr (show interior K ∈ 𝓝 (0:E2) from interior_mem_nhds.mpr hk))
  obtain ⟨d,hd,dk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hk ((P.cont.continuousAt (P.op.mem_nhds P.z)) h))
  let D := closedBall (0:E2) d
  have dz : (0:E2) ∈ D := mem_closedBall_self hd.le
  have sc : D ⊆ K := fun _ hz ↦ (dk hz).1
  have cd : ContinuousOn q D := P.cont.mono (sc.trans ku)
  have hD : IsPathConnected (q '' D) :=
    ((convex_closedBall (0:E2) d).isPathConnected ⟨0,dz⟩).image' cd
  obtain ⟨t,ht,hn⟩ := ((eventually_mem_set.mpr
    (show D ∈ 𝓝[≠] (0:E2) from mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hd))).and
      self_mem_nhdsWithin).exists
  have ne : q 0 ≠ q t := fun e ↦ hn (P.cen _ (ku (sc ht)) e.symm)
  have j := hD.joinedIn _ (mem_image_of_mem q dz) _ (mem_image_of_mem q ht)
  let : CompactSpace (q '' D) := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall _ _).image_of_continuousOn cd)
  obtain ⟨B,hb⟩ := arcT j.joined_subtype (fun e ↦ ne (congrArg Subtype.val e))
  have e : Arc (Subtype.val '' B) (q 0) (q t) :=
    hb.img continuous_subtype_val.continuousOn Subtype.val_injective.injOn
  obtain ⟨E,se,a,ha,ia,_⟩ := P.arcLift ck ku (mem_of_mem_nhds hk) e
    (mem_image_of_mem q (sc ht)) (by
      rintro z hz ⟨y,_,hy⟩ hne
      obtain ⟨v,hv,ev⟩ := y.2
      exact ⟨(dk hv).2 _ hz (hy.symm.trans ev.symm),
        fun hzs ↦ hne (congrArg q ((kr (inK hz)).2 hzs))⟩)
  exact ⟨E,se.trans ku,a,ha,ia,fun z hz ↦ (kr (inK (se hz))).2⟩

theorem Page.distinct {E F : Set E2} {a b : E2}
    (ea : Arc E 0 a) (eb : Arc F 0 b) (eu : E ⊆ U) (fu : F ⊆ U)
    (ei : InjOn q E) (fi : InjOn q F) (eq : q '' E = q '' F)
    (reg : ∀ z ∈ E, q z ∈ S → z = 0) (ne : E ≠ F) : E ∩ F ⊆ {0} := by
  intro z hz
  by_contra hn
  have pc : IsPreconnected (E \ {0}) := ea.int.1.subset_closure
    (fun _ h ↦ ⟨h.1,fun h0 ↦ h.2 (Or.inl h0)⟩) (sdiff_subset.trans ea.int.2.2)
  have sub : E ⊆ F := by
    intro w hw
    by_cases we : w = 0
    · exact we.symm ▸ eb.l
    have ho : IsOpen {v | ∃ V, IsOpen V ∧ v ∈ V ∧ E ∩ V ⊆ F} := by
      rw [isOpen_iff_forall_mem_open]
      rintro v ⟨V,ov,hv,sv⟩
      exact ⟨V,fun u hu ↦ ⟨V,ov,hu,sv⟩,ov,hv⟩
    have cov : E \ {0} ⊆ {v | ∃ V, IsOpen V ∧ v ∈ V ∧ E ∩ V ⊆ F} ∪ Fᶜ := by
      rintro u ⟨hu,hu0⟩
      by_cases huf : u ∈ F
      · obtain ⟨V,hv,iv⟩ := P.loc (eu hu) (fun e ↦ hu0 (reg u hu e))
        have hc := (eb.cpt.diff isOpen_interior).image_of_continuousOn
          (P.cont.mono (show F \ interior V ⊆ U from sdiff_subset.trans fu))
        have no : q u ∉ q '' (F \ interior V) := by
          rintro ⟨v,hv',ev⟩
          exact hv'.2 ((fi hv'.1 huf ev).symm ▸ mem_interior_iff_mem_nhds.mpr hv)
        refine Or.inl ⟨interior V ∩ (U ∩ q ⁻¹' (q '' (F \ interior V))ᶜ),
          isOpen_interior.inter (P.cont.isOpen_inter_preimage P.op hc.isClosed.isOpen_compl),
          ⟨mem_interior_iff_mem_nhds.mpr hv,eu hu,no⟩,?_⟩
        rintro x ⟨hx,h1,_,h2⟩
        obtain ⟨v,hv',ev⟩ := eq ▸ mem_image_of_mem q hx
        have vi : v ∈ interior V := by_contra fun hv0 ↦ h2 ⟨v,⟨hv',hv0⟩,ev⟩
        exact iv (interior_subset vi) (interior_subset h1) ev ▸ hv'
      exact Or.inr huf
    have hl := (cov ⟨hz.1,hn⟩).resolve_right (fun h ↦ h hz.2)
    by_contra h
    obtain ⟨u,⟨hu,_⟩,⟨V,_,uv,sv⟩,nu⟩ :=
      pc _ _ ho eb.cpt.isClosed.isOpen_compl cov ⟨z,⟨hz.1,hn⟩,hl⟩ ⟨w,⟨hw,we⟩,h⟩
    exact nu (sv ⟨hu,uv⟩)
  apply ne
  refine Subset.antisymm sub fun w hw ↦ ?_
  obtain ⟨v,hv,ev⟩ := eq.symm ▸ mem_image_of_mem q hw
  exact fi (sub hv) hw ev ▸ hv

end SL

open Set Metric Topology Filter

namespace SL

theorem Flat.punct (F : Flat) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball (0:E2) r \ {0}) := by
  obtain ⟨θ,s,w,_,P⟩ := F.pl one_pos
  have c : IsPreconnected ({0}ᶜ : Set E2) := by
    refine isPreconnected_of_forall_pair fun a ha b hb ↦ ?_
    have e := con_iff.mp (P.single (mem_ball_self one_pos) ha hb)
    exact ⟨connectedComponentIn {0}ᶜ a, connectedComponentIn_subset _ _,
      mem_connectedComponentIn ha,e,isPreconnected_connectedComponentIn⟩
  let f := OpenPartialHomeomorph.univBall (0:E2) r
  have eq : f '' {0}ᶜ = ball 0 r \ {0} := by
    have e : f.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
    have z : f 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
    have t : ∀ x, x ∈ f.source := by simp [f]
    rw [← e]
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨f.map_source (t x),fun he ↦ hx (f.injOn (t x) (t 0) (Eq.trans he z.symm))⟩
    · rintro y ⟨hy,hn⟩
      refine ⟨f.symm y,fun h ↦ hn ?_,f.right_inv hy⟩
      exact (f.right_inv hy).symm.trans ((congrArg f h).trans z)
  rw [← eq]
  exact c.image _ (OpenPartialHomeomorph.continuous_univBall _ _).continuousOn

variable {K : Set (Set E2)} {A B : Set E2}

theorem Rays.gap (R : Rays K) (F : Flat) (a : A ∈ K) (b : B ∈ K) (n : A ≠ B) :
    ∃ᶠ z in 𝓝 0, z ∉ ⋃₀ K := by
  classical
  intro hn
  simp only [not_not] at hn
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hn
  let T := ⋃₀ (K \ {A})
  have ct : IsClosed T := ((R.1.subset (sdiff_subset (s := K) (t := {A}))).isCompact_sUnion
    fun D hd ↦ (R.2.1 D hd.1).choose_spec.cpt).isClosed
  have ca := (R.2.1 A a).choose_spec.cpt.isClosed
  have d : ∀ z, z ≠ 0 → z ∈ A → z ∉ T := by
    rintro z ne az ⟨D,hd,dz⟩
    exact ne (R.2.2 D hd.1 A a hd.2 ⟨dz,az⟩)
  have ex : ∀ C ∈ K, ∃ z ∈ ball (0:E2) r \ {0}, z ∈ C := by
    intro C hc
    obtain ⟨z,ne,_,L,M,l,m,e,_,u⟩ := (R.2.1 C hc).choose_spec.near hr
    exact ⟨z,⟨u l.r,ne⟩,e ▸ Or.inl l.r⟩
  obtain ⟨x,hx,ax⟩ := ex A a
  obtain ⟨y,hy,by'⟩ := ex B b
  have ty : y ∈ T := ⟨_,⟨b,n.symm⟩,by'⟩
  have cov : ball (0:E2) r \ {0} ⊆ Tᶜ ∪ Aᶜ := fun z hz ↦
    or_iff_not_imp_right.mpr fun t ↦ d z hz.2 (not_not.mp t)
  obtain ⟨z,hz,nt,na⟩ := F.punct hr _ _ ct.isOpen_compl ca.isOpen_compl cov
    ⟨x,hx,d x hx.2 ax⟩ ⟨y,hy,fun ay ↦ d y hy.2 ay ty⟩
  obtain ⟨D,hd,dz⟩ := h hz.1
  exact nt ⟨D,⟨hd,fun e ↦ na ((show D = A from e) ▸ dz)⟩,dz⟩

variable {X : Type} [MetricSpace X] {q : E2 → X} {S : Set X} {G : Set (E2 → E2)}
  {U E : Set E2} {a : E2}

def LiftFan (q : E2 → X) (U : Set E2) (T : Set X) (K : Set (Set E2)) : Prop :=
  Rays K ∧ (∀ A ∈ K, A ⊆ U ∧ InjOn q A ∧ q '' A = T) ∧
    ∀ z ∈ U, q z ∈ T ↔ z ∈ ⋃₀ K

theorem Page.lifts (P : Page q S U G) (e : Arc E 0 a) (eu : E ⊆ U)
    (i : InjOn q E) (r : ∀ z ∈ E, q z ∈ S → z = 0) :
    ∃ K, E ∈ K ∧ LiftFan q U (q '' E) K := by
  let K := insert E ((fun g ↦ g '' E) '' G)
  have key : ∀ A ∈ K, (∃ b, Arc A 0 b) ∧ A ⊆ U ∧ InjOn q A ∧ q '' A = q '' E := by
    rintro A (rfl|⟨g,hg,rfl⟩)
    · exact ⟨⟨_,e⟩,eu,i,rfl⟩
    obtain ⟨c,m,h,-⟩ := P.good g hg
    have he : EqOn (q ∘ g) q E := h.mono eu
    have gi : InjOn g E := fun x hx y hy eq ↦ i hx hy
      ((he hx).symm.trans ((congrArg q eq).trans (he hy)))
    have z : g 0 = 0 := P.cen _ (m P.z) (h P.z)
    refine ⟨⟨g a,z ▸ e.img (c.mono eu) gi⟩,image_subset_iff.mpr (m.mono_left eu),?_,
      (image_comp _ _ _).symm.trans he.image_eq⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    exact congrArg g (i hx hy ((he hx).symm.trans (eq.trans (he hy))))
  refine ⟨K,mem_insert _ _,⟨(P.fin.image _).insert _,fun A h ↦ (key A h).1,?_⟩,
    fun A h ↦ (key A h).2,?_⟩
  · intro A ha B hb
    obtain ⟨⟨_,aa⟩,au,ai,ae⟩ := key A ha
    obtain ⟨⟨_,ba⟩,bu,bi,be⟩ := key B hb
    apply P.distinct aa ba au bu ai bi (ae.trans be.symm)
    intro z hz h
    obtain ⟨w,hw,ew⟩ := ae.subset (mem_image_of_mem q hz)
    exact P.cen z (au hz) (ew.symm.trans (congrArg q (r w hw (ew.symm ▸ h))))
  · intro z hz
    constructor
    · rintro ⟨w,hw,ew⟩
      by_cases eq : w = z
      · exact ⟨E,mem_insert _ _,eq ▸ hw⟩
      obtain ⟨g,hg,eg⟩ := P.rel w (eu hw) z hz eq
        (fun h ↦ eq ((r w hw h).trans (P.cen z hz
          (ew.symm.trans (congrArg q (r w hw h)))).symm)) ew
      exact ⟨_,Or.inr ⟨g,hg,rfl⟩,w,hw,eg⟩
    · rintro ⟨D,hd,dz⟩
      exact (key D hd).2.2.2.subset (mem_image_of_mem q dz)

theorem Page.simple (P : Page q S U G) (hs : ∀ᶠ z in 𝓝 0, q z ∈ S → z = 0)
    {V : Set E2} (hv : V ∈ 𝓝 0) (iv : InjOn q V) : Atlas q S := by
  obtain ⟨h,C⟩ := clip (mem_closedBall_self (zero_le_one : (0:ℝ) ≤ 1))
    (inter_mem (P.op.mem_nhds P.z) (inter_mem hv hs))
  have m : MapsTo h Disk U := fun _ hz ↦ (C.small hz).1
  have t : Tile (⇑h) := tileOfBd ⟨h.continuous.continuousOn,h.injective.injOn,rfl⟩
    (h.isOpenMap _ isOpen_ball)
  have rr : q 0 ∉ (q ∘ h) '' Rim := by
    rintro ⟨z,hz,e⟩
    have eq := h.injective ((P.cen _ (m (sphere_subset_closedBall hz)) e).trans C.fix.symm)
    exact (sqR.mp hz).2 (eq.symm ▸ mem_ball_self one_pos)
  have p : Patch S (q 0) (q ∘ h) := by
    refine P.make t m (fun z hz e ↦ h.injective
      (((C.small (ball_subset_closedBall hz)).2.2 e).trans C.fix.symm)) (iv.mono ?_) ?_
    · rintro _ ⟨⟨z,hz,rfl⟩,_⟩
      exact (C.small (ball_subset_closedBall hz)).2.1
    have k := (isCompact_sphere (0:E2) 1).image_of_continuousOn
      ((P.cont.comp t.cont m).mono sphere_subset_closedBall)
    filter_upwards [k.isClosed.isOpen_compl.mem_nhds rr] with y hy e using (hy e).elim
  refine ⟨{q ∘ h},finite_singleton _,by simpa using p,?_⟩
  filter_upwards [h.isOpenMap _ isOpen_ball |>.mem_nhds
    (show (0:E2) ∈ h '' Core from ⟨0,mem_ball_self one_pos,C.fix⟩)] with z hz _
  exact ⟨_,rfl,by rw [image_comp]; exact mem_image_of_mem _ hz⟩

theorem Page.oneLift (P : Page q S U G) (F : Flat) (hs : ∀ᶠ z in 𝓝 0, q z ∈ S → z = 0)
    (e : Arc E 0 a) (eu : E ⊆ U) (ei : InjOn q E) (h : ∀ z ∈ U, q z ∈ q '' E ↔ z ∈ E) :
    Atlas q S := by
  let T := S ∪ q '' E
  have ct := P.cl.union (e.cpt.image_of_continuousOn
    (P.cont.mono eu)).isClosed
  have ev : ∀ᶠ z in 𝓝 0, q z ∈ T ↔ z ∈ E := by
    filter_upwards [P.op.mem_nhds P.z,hs] with z hz r
    exact ⟨fun a ↦ a.elim (fun s ↦ (r s).symm ▸ e.l) (h z hz).mp,
      fun a ↦ Or.inr ((h z hz).mpr a)⟩
  obtain ⟨f,w,he⟩ := singleWedge F e ev
  obtain ⟨V,hv,iv⟩ := w.localInj (P.extend subset_union_left ct)
  apply P.simple hs (inter_mem hv (inter_mem ev he))
  intro x hx y hy eq
  by_cases h' : q x ∈ T
  · exact ei (hx.2.1.mp h') (hy.2.1.mp (eq ▸ h')) eq
  exact iv ⟨hx.1,hx.2.2 h'⟩ ⟨hy.1,hy.2.2 (eq ▸ h')⟩ eq


structure Fold (q : E2 → X) (S T : Set X) (U : Set E2) (f : E2 → E2) (v : E2) : Prop where
  mem : v ∈ Rim
  zero : f v = 0
  maps : MapsTo f Disk U
  cont : ContinuousOn f Disk
  inj : InjOn f Disk
  off : ∀ z ∈ Disk, q (f z) ∈ S → z = v
  side : ∀ᶠ z in 𝓝 v, z ∈ Rim → q (f z) ∈ T
  inside : ∀ z ∈ Core, q (f z) ∉ T
  embed : InjOn (q ∘ f) Core

theorem Page.fold (P : Page q S U G) (F : Flat) (hs : ∀ᶠ z in 𝓝 0, q z ∈ S → z = 0)
    {T : Set X} (ct : IsClosed T) (mt : q 0 ∈ T) (L : LiftFan q U T K)
    (ha : A ∈ K) (hb : B ∈ K) (n : A ≠ B) : ∃ f v, Fold q S T U f v := by
  obtain ⟨w,r,D,h0,⟨M,_,hj,hc⟩,ht,hf⟩ := L.1.sectors F ha hb n
  have ev : ∀ᶠ z in 𝓝 0, q z ∈ S ∪ T ↔ z ∈ D := by
    filter_upwards [P.op.mem_nhds P.z,ht,hs] with z hz he hr
    rw [← he,← L.2.2 z hz]
    exact or_iff_right_of_imp fun h ↦ (hr h).symm ▸ mt
  obtain ⟨t,nt,bt,et⟩ := ((L.1.gap F ha hb n).and_eventually
    ((eventually_mem_set.mpr (ball_mem_nhds (0:E2) h0)).and ht)).exists
  obtain ⟨J,hJ,_⟩ := hc t ⟨bt,fun h ↦ nt (et.mpr h)⟩
  have s := hj J hJ
  obtain ⟨f,bf,tf,ri,ci⟩ := hf _ s
  obtain ⟨v,hv,e⟩ := ri.symm.subset s.2.1
  have d := sphere_subset_closedBall hv
  have u : ∀ z ∈ Disk, f z = 0 → z = v :=
    fun z hz he ↦ bf.2.1 hz d (he.trans e.symm)
  have wg : Wedge q (S ∪ T) f := by
    refine ⟨tf,⟨v,hv,e,u⟩,?_,?_⟩
    · rw [ri]
      filter_upwards [ev,ball_mem_nhds (0:E2) h0] with z hz hb' h
      exact hz.mpr ((s.2.2.1 h).resolve_left (mem_ball.mp hb').ne)
    · rw [ci]
      filter_upwards [ev] with z hz h using fun a ↦ (s.2.2.2 h).2 (hz.mp a)
  obtain ⟨V,hV,i⟩ := wg.localInj (P.extend subset_union_left (P.cl.union ct))
  have td : Tendsto f (𝓝[Disk] v) (𝓝 0) := e ▸ bf.1 v d
  have mem : ∀ᶠ z in 𝓝 v, z ∈ Disk → f z ∈ U ∧ f z ∈ V ∧
      (q (f z) ∈ S → f z = 0) ∧ (f z ∈ f '' Core → q (f z) ∉ S ∪ T) ∧
      (f z ∈ f '' Rim → q (f z) ∈ S ∪ T) :=
    eventually_nhdsWithin_iff.mp (td.eventually ((eventually_mem_set.mpr
      (P.op.mem_nhds P.z)).and ((eventually_mem_set.mpr hV).and (hs.and (wg.off.and wg.rim)))))
  obtain ⟨k,C⟩ := clip d mem
  have fk : InjOn (f ∘ k) Disk := bf.2.1.comp k.injective.injOn C.cl
  have ke : (f ∘ k) v = 0 := by simp [C.fix,e]
  refine ⟨f ∘ k,v,hv,ke,fun z hz ↦ (C.small hz (C.cl hz)).1,
    bf.1.comp k.continuous.continuousOn C.cl,fk,?_,?_,?_,?_⟩
  · exact fun z hz h ↦ fk hz d (((C.small hz (C.cl hz)).2.2.1 h).trans ke.symm)
  · have tk : Tendsto k (𝓝 v) (𝓝 v) := by
      simpa [C.fix] using k.continuous.continuousAt (x := v) |>.tendsto
    filter_upwards [tk.eventually C.rev] with z hr hz
    have hd := sphere_subset_closedBall hz
    have t := C.small hd (C.cl hd)
    exact (t.2.2.2.2 ⟨k z,sqR.mpr ⟨C.cl hd,fun h ↦ (sqR.mp hz).2
      (by simpa using hr.2 h)⟩,rfl⟩).elim (fun h ↦ show q (f (k z)) ∈ T from (t.2.2.1 h).symm ▸ mt) id
  · intro z hz h
    have hd := ball_subset_closedBall hz
    exact (C.small hd (C.cl hd)).2.2.2.1 (mem_image_of_mem _ (C.op hz)) (Or.inr h)
  · have h : MapsTo (f ∘ k) Core (V ∩ f '' Core) := fun z hz ↦
      ⟨(C.small (ball_subset_closedBall hz) (C.cl (ball_subset_closedBall hz))).2.1,
        mem_image_of_mem _ (C.op hz)⟩
    exact i.comp (fk.mono ball_subset_closedBall) h

end SL

open Set Metric Topology Filter

namespace SL
section Segments
variable {X : Type} [MetricSpace X] {D A B : Set X} {p q r : X}

theorem Arc.through (e : Arc D p q) (c : IsPreconnected A) (s : A ⊆ D)
    (hp : p ∈ A) (hq : q ∈ A) : D ⊆ A := by
  obtain ⟨γ,a,b,h,cg,ig,rfl,rfl,rfl⟩ := e
  let i := Function.invFunOn γ (Icc a b)
  have l : LeftInvOn i γ (Icc a b) := ig.leftInvOn_invFunOn
  have ci := c.image i ((compact_inv isCompact_Icc cg (fun _ h ↦ l h)).mono s)
  have ma : a ∈ i '' A := ⟨_,hp,l ⟨le_rfl,h.le⟩⟩
  have mb : b ∈ i '' A := ⟨_,hq,l ⟨h.le,le_rfl⟩⟩
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨x,hx,rfl⟩ := ci.ordConnected.out ma mb ht
  obtain ⟨z,hz,rfl⟩ := s hx
  rwa [l hz]

theorem Arc.initial (e : Arc D p q) (h : Arc A p r) (s : A ⊆ D)
    (hb : IsPreconnected B) (sb : B ⊆ D) (hp : p ∈ B) (hr : r ∈ B) : A ⊆ B := by
  obtain ⟨γ,a,b,t,cg,ig,rfl,rfl,rfl⟩ := e
  obtain ⟨u,hu,rfl⟩ := s h.r
  have l : a < u := lt_of_le_of_ne hu.1 (fun k ↦ h.ne (congrArg γ k))
  have d := sub_arc cg ig le_rfl l hu.2
  let i := Function.invFunOn γ (Icc a b)
  have li : LeftInvOn i γ (Icc a b) := ig.leftInvOn_invFunOn
  have k : ContinuousOn i (γ '' Icc a b) := compact_inv isCompact_Icc cg (fun _ h ↦ li h)
  have inc : ∀ V ⊆ γ '' Icc a b, IsPreconnected V → γ a ∈ V → γ u ∈ V →
      γ '' Icc a u ⊆ V := by
    intro V vs vc va vu
    have vi := vc.image i (k.mono vs)
    have ma : a ∈ i '' V := ⟨_,va,li ⟨le_rfl,t.le⟩⟩
    have mu : u ∈ i '' V := ⟨_,vu,li hu⟩
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := vi.ordConnected.out ma mu hz
    obtain ⟨z,hz2,rfl⟩ := vs hx
    rwa [li hz2]
  exact (h.through d.con (inc _ s h.con h.l h.r) d.l d.r).trans (inc _ sb hb hp hr)

theorem Arc.common (e : Arc D p q) (c : IsPreconnected A) (s : A ⊆ D)
    (h : p ∈ A) (a : ∃ x ∈ A, x ≠ p) (d : IsPreconnected B) (t : B ⊆ D)
    (k : p ∈ B) (b : ∃ x ∈ B, x ≠ p) : ∃ x ∈ A ∩ B, x ≠ p := by
  obtain ⟨v,hv,nv⟩ := a
  obtain ⟨u,hu,nu⟩ := b
  have e' := e
  obtain ⟨γ,l,r,tr,cg,ig,rfl,rfl,rfl⟩ := e
  obtain ⟨v,hv',rfl⟩ := s hv
  obtain ⟨u,hu',rfl⟩ := t hu
  rcases le_total v u with m|m
  · have f := sub_arc cg ig le_rfl
      (lt_of_le_of_ne hu'.1 (fun e ↦ nu (congrArg γ e.symm))) hu'.2
    exact ⟨_,⟨hv,e'.initial f (image_mono (Icc_subset_Icc_right hu'.2)) d t k hu
      ⟨v,⟨hv'.1,m⟩,rfl⟩⟩,nv⟩
  · have f := sub_arc cg ig le_rfl
      (lt_of_le_of_ne hv'.1 (fun e ↦ nv (congrArg γ e.symm))) hv'.2
    exact ⟨_,⟨e'.initial f (image_mono (Icc_subset_Icc_right hv'.2)) c s h hv
      ⟨u,⟨hu'.1,m⟩,rfl⟩,hu⟩,nu⟩

end Segments
variable {X : Type} [MetricSpace X] {q : E2 → X} {S T : Set X} {U A B : Set E2}
  {G : Set (E2 → E2)} {v a b : E2} {K : Set (Set E2)} {f : E2 → E2}

theorem Fold.edge (H : Fold q S T U f v) (L : LiftFan q U T K)
    (e : Arc A v a) (sa : A ⊆ Rim) (st : MapsTo (q ∘ f) A T) :
    InjOn (q ∘ f) A := by
  have m := sa.trans sphere_subset_closedBall
  have c := e.int.1.subset_closure
    (show A \ {v,a} ⊆ A \ {v} from fun _ h ↦ ⟨h.1,fun h0 ↦ h.2 (Or.inl h0)⟩)
    (sdiff_subset.trans e.int.2.2)
  have all : ∀ z ∈ A, f z ∈ ⋃₀ K := fun _ h ↦
    (L.2.2 _ (H.maps (m h))).mp (st h)
  obtain ⟨D,hd,da⟩ := all _ e.r
  let C := ⋃₀ (K \ {D})
  have cc : IsClosed C := ((L.1.1.subset (sdiff_subset (s := K) (t := {D}))).isCompact_sUnion
    fun B hb ↦ (L.1.2.1 B hb.1).choose_spec.cpt).isClosed
  have cd := (L.1.2.1 D hd).choose_spec.cpt.isClosed
  have ne : ∀ z ∈ A \ {v}, f z ∈ D → f z ∉ C := by
    rintro z hz zd ⟨B,hb,bz⟩
    exact hz.2 (H.inj (m hz.1) (sphere_subset_closedBall H.mem)
      ((show f z = 0 from L.1.2.2 B hb.1 D hd hb.2 ⟨bz,zd⟩).trans H.zero.symm))
  have sub : MapsTo f A D := by
    intro z hz
    by_cases eq : z = v
    · rw [eq,H.zero]; exact (L.1.2.1 D hd).choose_spec.l
    have u : f '' (A \ {v}) ⊆ Cᶜ ∪ Dᶜ := by
      rintro _ ⟨x,hx,rfl⟩
      exact or_iff_not_imp_right.mpr fun t ↦ ne x hx (not_not.mp t)
    by_contra h
    obtain ⟨_,⟨x,hx,rfl⟩,nc,nd⟩ := c.image f (H.cont.mono (sdiff_subset.trans m))
      _ _ cc.isOpen_compl cd.isOpen_compl u
      ⟨_,⟨a,⟨e.r,e.ne.symm⟩,rfl⟩,ne _ ⟨e.r,e.ne.symm⟩ da⟩ ⟨_,⟨z,⟨hz,eq⟩,rfl⟩,h⟩
    obtain ⟨B,hb,xb⟩ := all x hx.1
    exact nc ⟨B,⟨hb,fun t ↦ nd ((show B = D from t) ▸ xb)⟩,xb⟩
  exact (L.2.1 D hd).2.1.comp (H.inj.mono m) sub

theorem Fold.pair (P : Page q S U G) (H : Fold q S T U f v) (L : LiftFan q U T K)
    {t : X} (ht : Arc T (q 0) t) :
    ∃ A B D a b, Arc A v a ∧ Arc B v b ∧ A ∩ B = {v} ∧ Arc D a b ∧
      (A ∪ B) ∩ D = {a,b} ∧ Rim = (A ∪ B) ∪ D ∧ InjOn (q ∘ f) A ∧
      InjOn (q ∘ f) B ∧ MapsTo (q ∘ f) (A ∪ B) T ∧
      (q ∘ f) '' A = (q ∘ f) '' B ∧ (q ∘ f) a = (q ∘ f) b := by
  let k := q ∘ f
  have ck : ContinuousOn k Rim := (P.cont.comp H.cont H.maps).mono sphere_subset_closedBall
  have t' : Arc T (k v) t := by simpa [k,H.zero] using ht
  obtain ⟨r,hr,u⟩ := Metric.mem_nhds_iff.mp H.side
  obtain ⟨y,E,F,e,g,ef,j⟩ := (show JC Rim from ⟨_,_,sqJ one_pos⟩).ex H.mem
  have cut : ∀ E, Arc E v y → E ⊆ Rim → ∃ M ⊆ E, v ∈ M ∧ y ∉ M ∧
      (∃ x, Arc M v x) ∧ MapsTo k M T ∧ InjOn k M := by
    intro D d s
    obtain ⟨x,_,n,M,N,h,i,e',mn,o⟩ := d.near hr
    have sub : M ⊆ D := e' ▸ subset_union_left
    have m : MapsTo k M T := fun z hz ↦ u (o hz) (s (sub hz))
    exact ⟨M,sub,h.l,fun a ↦ n (mn ▸ (⟨a,i.r⟩ : y ∈ M ∩ N) :
      y ∈ ({x} : Set E2)).symm,⟨x,h⟩,m,H.edge L h (sub.trans s) m⟩
  have se : E ⊆ Rim := j ▸ subset_union_left
  have sf : F ⊆ Rim := j ▸ subset_union_right
  obtain ⟨M,me,vm,ym,⟨m,hm⟩,mt,im⟩ := cut E e se
  obtain ⟨N,nf,vn,yn,⟨n,hn⟩,nt,iN⟩ := cut F g sf
  have am := hm.img (ck.mono (me.trans se)) im
  have an := hn.img (ck.mono (nf.trans sf)) iN
  obtain ⟨_,⟨⟨a,ma,rfl⟩,b,nb,eq⟩,ne⟩ := t'.common am.con (image_subset_iff.mpr mt)
    am.l ⟨_,am.r,am.ne.symm⟩ an.con (image_subset_iff.mpr nt) an.l ⟨_,an.r,an.ne.symm⟩
  have av : a ≠ v := fun r ↦ ne (congrArg k r)
  have bv : b ≠ v := fun r ↦ ne (eq.symm.trans (congrArg k r))
  obtain ⟨A,C,aa,cc,ac,iac⟩ := e.split (me ma) av (fun r ↦ ym (r ▸ ma))
  obtain ⟨B,D,bb,dd,bd,ibd⟩ := g.split (nf nb) bv (fun r ↦ yn (r ▸ nb))
  have ae : A ⊆ E := ac ▸ subset_union_left
  have bf : B ⊆ F := bd ▸ subset_union_left
  have sa := e.initial aa ae hm.con me vm ma
  have sb := g.initial bb bf hn.con nf vn nb
  have ab : A ∩ B = {v} := by
    refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr ⟨aa.l,bb.l⟩)
    exact (show z ∈ ({v,y} : Set E2) from ef ▸ ⟨ae hz.1,bf hz.2⟩).resolve_right
      fun hy ↦ ym (hy ▸ sa hz.1)
  have ce : C ⊆ E := ac ▸ subset_union_right
  have df : D ⊆ F := bd ▸ subset_union_right
  have vc : v ∉ C := fun h ↦ aa.ne (iac ▸ (⟨aa.l,h⟩ : v ∈ A ∩ C) : v ∈ ({a} : Set E2))
  have vd : v ∉ D := fun h ↦ bb.ne (ibd ▸ (⟨bb.l,h⟩ : v ∈ B ∩ D) : v ∈ ({b} : Set E2))
  have cd : C ∩ D = {y} := by
    refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr ⟨cc.r,dd.r⟩)
    exact (show z ∈ ({v,y} : Set E2) from ef ▸ ⟨ce hz.1,df hz.2⟩).resolve_left
      fun hv ↦ vc (hv ▸ hz.1)
  have ia := im.mono sa
  have ib := iN.mono sb
  have ta := mt.mono_left sa
  have tb := nt.mono_left sb
  refine ⟨A,B,C ∪ D,a,b,aa,bb,ab,cc.trans dd.symm cd,?_,?_,ia,ib,
    fun z hz ↦ hz.elim (fun h ↦ ta h) (fun h ↦ tb h),?_,eq.symm⟩
  · refine Subset.antisymm ?_ ?_
    · rintro z ⟨ha|hb,hc|hd⟩
      · exact Or.inl (show z ∈ ({a} : Set E2) from iac ▸ ⟨ha,hc⟩)
      · rcases (show z ∈ ({v,y} : Set E2) from ef ▸ ⟨ae ha,df hd⟩) with r|r
        · exact (vd (r ▸ hd)).elim
        · exact (ym (r ▸ sa ha)).elim
      · rcases (show z ∈ ({v,y} : Set E2) from ef ▸ ⟨ce hc,bf hb⟩) with r|r
        · exact (vc (r ▸ hc)).elim
        · exact (yn (r ▸ sb hb)).elim
      · exact Or.inr (show z ∈ ({b} : Set E2) from ibd ▸ ⟨hb,hd⟩)
    · rintro z (rfl|rfl)
      exacts [⟨Or.inl aa.r,Or.inl cc.l⟩,⟨Or.inr bb.r,Or.inr dd.l⟩]
  · rw [j,← ac,← bd]; exact union_union_union_comm _ _ _ _
  · have ra := aa.img (ck.mono (ae.trans se)) ia
    have rb := bb.img (ck.mono (bf.trans sf)) ib
    have sb' := image_subset_iff.mpr tb
    have sa' := image_subset_iff.mpr ta
    exact Subset.antisymm (t'.initial ra sa' rb.con sb' rb.l (eq ▸ rb.r))
      (t'.initial rb sb' ra.con sa' ra.l (eq.symm ▸ ra.r))

end SL

open Set Metric Topology Filter

namespace SL

variable {X : Type} [MetricSpace X] {q k : E2 → X} {S T : Set X} {f : E2 → E2}
  {U V V' A B C D J L : Set E2} {G : Set (E2 → E2)} {a b p v w : E2}
  {θ : E2 → E2 → E2 → Z2}

theorem arcEnds (av : Arc A v a) (bv : Arc B v b) (ab : A ∩ B = {v})
    (ca : Arc C a p) (db : Arc D b p) (cd : C ∩ D = {p})
    (eq : (A ∪ B) ∩ (C ∪ D) = {a,b}) :
    A ∩ C = {a} ∧ (A ∪ C) ∩ (B ∪ D) = {v,p} ∧ v ≠ p := by
  have na : a ∉ B := fun h ↦ av.ne.symm (ab ▸ (⟨av.r,h⟩ : a ∈ A ∩ B) :
    a ∈ ({v} : Set E2))
  have nb : b ∉ A := fun h ↦ bv.ne.symm (ab ▸ (⟨h,bv.r⟩ : b ∈ A ∩ B) :
    b ∈ ({v} : Set E2))
  have nc : b ∉ C := fun h ↦ db.ne (cd ▸ (⟨h,db.l⟩ : b ∈ C ∩ D) :
    b ∈ ({p} : Set E2))
  have nd : a ∉ D := fun h ↦ ca.ne (cd ▸ (⟨ca.l,h⟩ : a ∈ C ∩ D) :
    a ∈ ({p} : Set E2))
  have hh : ∀ z ∈ A ∪ B, z ∈ C ∪ D → z ∈ ({a,b} : Set E2) :=
    fun z hz ht ↦ eq ▸ (⟨hz,ht⟩ : z ∈ (A ∪ B) ∩ (C ∪ D))
  refine ⟨Subset.antisymm (fun z hz ↦ (hh z (Or.inl hz.1) (Or.inl hz.2)).resolve_right
    fun h ↦ nb (h ▸ hz.1)) (singleton_subset_iff.mpr ⟨av.r,ca.l⟩),?_,?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro z ⟨ha|hc,hb|hd⟩
      · exact Or.inl (show z ∈ ({v} : Set E2) from ab ▸ ⟨ha,hb⟩)
      · rcases hh z (Or.inl ha) (Or.inr hd) with t|t
        exacts [(nd (t ▸ hd)).elim,(nb (t ▸ ha)).elim]
      · rcases hh z (Or.inr hb) (Or.inl hc) with t|t
        exacts [(na (t ▸ hb)).elim,(nc (t ▸ hc)).elim]
      · exact Or.inr (show z ∈ ({p} : Set E2) from cd ▸ ⟨hc,hd⟩)
    · rintro z (rfl|rfl)
      exacts [⟨Or.inl av.l,Or.inl bv.l⟩,⟨Or.inr ca.r,Or.inr db.r⟩]
  · intro e
    exact (hh v (Or.inl av.l) (Or.inl (e.symm ▸ ca.r))).elim av.ne bv.ne

theorem splitWing (P : Pl θ V V' w) (s : cI w J ⊆ V)
    (h : Ct w J (A ∪ C) D L v p) (av : Arc A v a) (ca : Arc C a p)
    (ac : A ∩ C = {a}) (ck : ContinuousOn k (cI w (A ∪ C ∪ L)))
    (ik : InjOn k (cI w (A ∪ C ∪ L))) :
    Wing (k '' cI w (A ∪ C ∪ L)) (k '' C) (k '' (A ∪ L)) (k a) (k p) := by
  have pa : p ∉ A := fun t ↦ ca.ne.symm (ac ▸ (⟨t,ca.r⟩ : p ∈ A ∩ C) :
    p ∈ ({a} : Set E2))
  have vc : v ∉ C := fun t ↦ av.ne (ac ▸ (⟨av.l,t⟩ : v ∈ A ∩ C) :
    v ∈ ({a} : Set E2))
  have al : A ∩ L = {v} := Subset.antisymm (fun z hz ↦
    (show z ∈ ({v,p} : Set E2) from h.ae ▸ ⟨Or.inl hz.1,hz.2⟩).resolve_right
      fun e ↦ pa (e ▸ hz.1)) (singleton_subset_iff.mpr ⟨av.l,h.e.l⟩)
  have cl : C ∩ (A ∪ L) = {a,p} := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hc,ha|hl⟩
      · exact Or.inl (show z ∈ ({a} : Set E2) from ac ▸ ⟨ha,hc⟩)
      · exact Or.inr ((show z ∈ ({v,p} : Set E2) from h.ae ▸ ⟨Or.inr hc,hl⟩).resolve_left
          fun e ↦ vc (e ▸ hc))
    · rintro z (rfl|rfl)
      exacts [⟨ca.l,Or.inl av.r⟩,⟨ca.r,Or.inr h.e.r⟩]
  refine ⟨θ,V,V',w,C,A ∪ L,a,p,k,P,?_,ca,av.symm.trans h.e al,cl,?_,rfl,rfl,rfl,rfl⟩
  · rw [← union_assoc,union_comm C A]; exact (h.cI1 P s).trans s
  · rw [← union_assoc,union_comm C A]; exact ⟨ck,ik,rfl⟩

set_option maxHeartbeats 1000000 in
theorem Fold.close (P : Page q S U G) (H : Fold q S T U f v) (F : Flat)
    {K : Set (Set E2)} (L : LiftFan q U T K) {t : X} (ht : Arc T (q 0) t) :
    ∃ g : E2 → X, ContinuousOn g Disk ∧ InjOn g Core ∧ g '' Disk ⊆ q '' (f '' Disk) ∧
      q 0 ∈ g '' Core ∧ ∀ z ∈ Disk, g z ∈ S → g z = q 0 := by
  let k := q ∘ f
  have ck : ContinuousOn k Disk := P.cont.comp H.cont H.maps
  obtain ⟨A,B,R,a,b,av,bv,ab,r,ar,eq,ai,bi,mt,im,ke⟩ := H.pair P L ht
  obtain ⟨θ,s,w,_,d⟩ := F.pl two_pos
  have j : JC Rim := ⟨_,_,sqJ one_pos⟩
  have iu : Inn w Rim = Core := (sqI d one_pos one_lt_two).1
  have cu : cI w Rim = Disk := (sqI d one_pos one_lt_two).2
  have su : cI w Rim ⊆ ball 0 2 := cu ▸ closedBall_subset_ball one_lt_two
  obtain ⟨E,e,es⟩ := d.cc1 j (subset_union_right.trans su)
    (show a ∈ Rim from eq ▸ Or.inr r.l) (show b ∈ Rim from eq ▸ Or.inr r.r) r.ne
  have cut : Ct w Rim (A ∪ B) R E a b := ⟨av.symm.trans bv ab,r,e,ar,eq,es⟩
  let J := A ∪ B ∪ E
  have js : cI w J ⊆ ball 0 2 := (cut.cI1 d su).trans su
  have jd : cI w J ⊆ Disk := cu ▸ cut.cI1 d su
  have ji : Inn w J ⊆ Core := iu ▸ (cut.inn d su).trans sdiff_subset
  obtain ⟨p,pa,pb,C,D,ca,dd,ce,cd,_⟩ := e.near one_pos
  have ae := cut.ae
  rw [← ce] at ae
  obtain ⟨ac,mid,vp⟩ := arcEnds av bv ab ca dd.symm cd ae
  have bd := (arcEnds bv av (by rw [inter_comm,ab]) dd.symm ca (by rw [inter_comm,cd])
    (by rw [union_comm B,union_comm D,ae,pair_comm])).1
  have je : J = A ∪ C ∪ (B ∪ D) := by
    dsimp [J]; rw [← ce]; exact union_union_union_comm _ _ _ _
  have cc : C ⊆ Core ∪ {a} := by
    intro z hz
    have sub : z ∈ E := ce ▸ Or.inl hz
    exact (es sub).imp (fun m ↦ iu ▸ m) fun m ↦ m.resolve_right fun h ↦
      pb (cd ▸ (⟨h ▸ hz,dd.r⟩ : b ∈ C ∩ D) : b ∈ ({p} : Set E2)).symm
  have dc : D ⊆ Core ∪ {b} := by
    intro z hz
    have sub : z ∈ E := ce ▸ Or.inr hz
    exact (es sub).imp (fun m ↦ iu ▸ m) fun m ↦ m.resolve_left fun h ↦
      pa (cd ▸ (⟨ca.l,h ▸ hz⟩ : a ∈ C ∩ D) : a ∈ ({p} : Set E2)).symm
  obtain ⟨Y,y,ys⟩ := d.cc1 cut.j1 (subset_union_right.trans js)
    (show v ∈ J from Or.inl (Or.inl av.l)) (show p ∈ J from je ▸ Or.inl (Or.inr ca.r)) vp
  have c : Ct w J (A ∪ C) (B ∪ D) Y v p :=
    ⟨av.trans ca ac,bv.trans dd.symm bd,y,mid,je,ys⟩
  let M := cI w (A ∪ C ∪ Y)
  let N := cI w (B ∪ D ∪ Y)
  have sides : ∀ A C D a, Ct w J (A ∪ C) D Y v p → Arc A v a → Arc C a p →
      C ⊆ Core ∪ {a} → cI w (A ∪ C ∪ Y) ⊆ Core ∪ A := by
    intro I Z R u h t' z sc x hx
    rcases hx with hi|((hi|hz)|hy)
    · exact Or.inl (ji (h.inn d js hi).1)
    · exact Or.inr hi
    · exact (sc hz).imp_right (fun e ↦ (show x = u from e).symm ▸ t'.r)
    · rcases ys hy with hi|e'|e'
      · exact Or.inl (ji hi)
      · exact Or.inr (e'.symm ▸ t'.l)
      · exact (sc (e'.symm ▸ z.r)).imp_right (fun e ↦ (show x = u from e).symm ▸ t'.r)
  have ma : M ⊆ Core ∪ A := sides _ _ _ _ c av ca cc
  have nb : N ⊆ Core ∪ B := sides _ _ _ _ c.symm bv dd.symm dc
  have md : M ⊆ Disk := (c.cI1 d js).trans jd
  have nd : N ⊆ Disk := (c.symm.cI1 d js).trans jd
  have off : ∀ z ∈ Core, ∀ u ∈ A ∪ B, k z ≠ k u := fun z hz u hu h ↦
    H.inside z hz (h.symm ▸ mt hu : k z ∈ T)
  have inj : ∀ I ⊆ A ∪ B, InjOn k I → InjOn k (Core ∪ I) := by
    intro I si hi x hx z hz he
    rcases hx with hx|hx <;> rcases hz with hz|hz
    exacts [H.embed hx hz he,(off x hx z (si hz) he).elim,(off z hz x (si hx) he.symm).elim,
      hi hx hz he]
  have ua := (inj A subset_union_left ai).mono ma
  have ub := (inj B subset_union_right bi).mono nb
  have m := splitWing d js c av ca ac (ck.mono md) ua
  have n := splitWing d js c.symm bv dd.symm bd (ck.mono nd) ub
  change k '' A = k '' B at im
  change k a = k b at ke
  rw [image_union,← im,← ke,← image_union] at n
  have meet : k '' M ∩ k '' N ⊆ k '' (A ∪ Y) := by
    rintro _ ⟨⟨x,hx,rfl⟩,u,hu,e'⟩
    rcases ma hx with h|h
    · have u' : u ∈ Core := (nb hu).resolve_right fun h' ↦ off _ h _ (Or.inr h') e'.symm
      exact mem_image_of_mem k (Or.inr (c.cIi d js ⟨hx,H.embed u' h e' ▸ hu⟩))
    exact mem_image_of_mem k (Or.inl h)
  obtain ⟨g,hg⟩ := F.weld m n (meet.trans subset_union_left)
  have full : g '' Disk = k '' M ∪ k '' N := hg.full
  have rim : g '' Rim = k '' C ∪ k '' D := hg.rim
  have sub : g '' Disk ⊆ k '' Disk := by
    rw [full]; exact union_subset (image_mono md) (image_mono nd)
  have val : k v = q 0 := by simp [k,H.zero]
  have no : q 0 ∉ k '' E := by
    rintro ⟨x,hx,e'⟩
    have e'' := H.off x (jd (Or.inr (Or.inr hx))) (e'.symm ▸ P.mem : k x ∈ S)
    have h : v ∈ (A ∪ B) ∩ E := ⟨Or.inl av.l,e'' ▸ hx⟩
    rw [cut.ae] at h
    exact h.elim av.ne bv.ne
  refine ⟨g,hg.cont,?_,by rw [← image_comp]; exact sub,?_,?_⟩
  · exact fun x hx z hz he ↦ hg.uq x (ball_subset_closedBall hx) z
      (ball_subset_closedBall hz) he (Or.inr (hg.core.subset (mem_image_of_mem _ hx)).2)
  · rw [hg.core]
    refine ⟨Or.inl ⟨v,Or.inr (Or.inl (Or.inl av.l)),val⟩,?_⟩
    rw [← image_union,ce]
    exact no
  · intro z hz h
    obtain ⟨u,hu,eu⟩ := sub (mem_image_of_mem g hz)
    exact eu.symm.trans ((congrArg k (H.off u hu (eu.symm ▸ h : k u ∈ S))).trans val)

end SL

open Set Metric Topology Filter

namespace SL
theorem cocHom {K : Set E2} (ck : IsCompact K) {t : E2 → E2 → Z2} (ht : Coc K t)
    (H : ℝ × E2 → E2) (c : ContinuousOn H (Icc 0 1 ×ˢ K))
    (m : MapsTo H (Icc 0 1 ×ˢ K) K)
    (z : ∀ x ∈ K, ∀ y ∈ K, H (0,x) = H (0,y))
    (o : ∀ x ∈ K, H (1,x) = x) : Cob K t := by
  obtain ⟨ε,he,h⟩ := ht
  obtain ⟨d,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod ck).uniformContinuousOn_of_continuous c) ε he
  have e : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, dist a b < d →
      ∀ x ∈ K, ∀ y ∈ K, dist x y < d → dist (H (a,x)) (H (b,y)) < ε := by
    intro a ha b hb hab x hx y hy hxy
    exact hh (x := (a,x)) ⟨ha,hx⟩ (y := (b,y)) ⟨hb,hy⟩
      (by rw [Prod.dist_eq]; exact max_lt hab hxy)
  let R := fun s ↦ Cob K (fun x y ↦ t (H (s,x)) (H (s,y)))
  have r0 : R 0 := by
    refine ⟨fun _ ↦ 0, d,hd,fun x hx y hy _ ↦ ?_⟩
    have k := m (show ((0:ℝ),x) ∈ Icc 0 1 ×ˢ K from ⟨left_mem_Icc.mpr zero_le_one,hx⟩)
    have a := h _ k _ k _ k (by simpa) (by simpa) (by simpa)
    dsimp only
    rw [← z x hx y hy]
    grind
  have r1 : R 1 := by
    apply real_ind (P := R) zero_le_one _ r0
    intro s hs
    refine ⟨d/3,by positivity,?_⟩
    rintro a ha b hb h1 h2 h3 ⟨u,δ,hδ,hu⟩
    have ab : dist a b < d := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
    refine ⟨fun x ↦ u x + t (H (a,x)) (H (b,x)),min δ d,lt_min hδ hd,?_⟩
    intro x hx y hy he'
    obtain ⟨hxy,hxy'⟩ := lt_min_iff.mp he'
    have xa := m (show (a,x) ∈ Icc 0 1 ×ˢ K from ⟨ha,hx⟩)
    have ya := m (show (a,y) ∈ Icc 0 1 ×ˢ K from ⟨ha,hy⟩)
    have xb := m (show (b,x) ∈ Icc 0 1 ×ˢ K from ⟨hb,hx⟩)
    have yb := m (show (b,y) ∈ Icc 0 1 ×ˢ K from ⟨hb,hy⟩)
    have l := h _ xa _ ya _ yb (e a ha a ha (by simpa) x hx y hy hxy')
      (e a ha b hb ab y hy y hy (by simpa)) (e a ha b hb ab x hx y hy hxy')
    have r := h _ xa _ xb _ yb (e a ha b hb ab x hx x hx (by simpa))
      (e b hb b hb (by simpa) x hx y hy hxy') (e a ha b hb ab x hx y hy hxy')
    have h4 := hu x hx y hy hxy
    grind
  obtain ⟨u,δ,hδ,h1⟩ := r1
  refine ⟨u,δ,hδ,fun x hx y hy hxy ↦ ?_⟩
  simpa only [o x hx,o y hy] using h1 x hx y hy hxy

theorem diskCob {f : E2 → E2} (c : ContinuousOn f Disk) (i : InjOn f Disk)
    {t : E2 → E2 → Z2} (ht : Coc (f '' Disk) t) : Cob (f '' Disk) t := by
  let r := Function.invFunOn f Disk
  have hr : LeftInvOn r f Disk := i.leftInvOn_invFunOn
  have cr : ContinuousOn r (f '' Disk) := compact_inv (isCompact_closedBall _ _) c
    (fun _ hx ↦ hr hx)
  let k : ℝ × E2 → E2 := fun z ↦ z.1 • r z.2
  have ck : ContinuousOn k (Icc 0 1 ×ˢ (f '' Disk)) :=
    continuousOn_fst.smul (cr.comp continuousOn_snd (fun _ hz ↦ hz.2))
  have mk : MapsTo k (Icc 0 1 ×ˢ (f '' Disk)) Disk := by
    rintro ⟨s,y⟩ ⟨hs,x,hx,rfl⟩
    change s • r (f x) ∈ Disk
    rw [hr hx,Disk,mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hs.1]
    have le := mem_closedBall.mp hx
    rw [dist_zero_right] at le
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans le
  refine cocHom ((isCompact_closedBall _ _).image_of_continuousOn c) ht (f ∘ k)
    (c.comp ck mk) (fun _ hz ↦ mem_image_of_mem _ (mk hz)) ?_ ?_
  · simp [k]
  · rintro _ ⟨x,hx,rfl⟩
    simp [k,hr hx]

theorem Flat.openDisk (F : Flat) {f : E2 → E2} (c : ContinuousOn f Disk) (i : InjOn f Disk) :
    IsOpen (f '' Core) := by
  have ck := (isCompact_closedBall _ _).image_of_continuousOn c
  obtain ⟨r,hr⟩ := ck.isBounded.subset_ball 0
  obtain ⟨θ,s,w,-,P⟩ := F.pl (show 0 < max r 1 from zero_lt_one.trans_le (le_max_right _ _))
  have hu := hr.trans (ball_subset_ball (le_max_left r 1))
  have rj : JC (f '' Rim) := Bd.jc (show JC Rim from ⟨_,_,sqJ one_pos⟩)
    ⟨c.mono sphere_subset_closedBall,i.mono sphere_subset_closedBall,rfl⟩
  have sj : f '' Rim ⊆ f '' Disk := image_mono sphere_subset_closedBall
  have in1 : Inn w (f '' Rim) ⊆ f '' Core := by
    intro z hz
    have h : z ∈ f '' Disk := by
      by_contra hn
      exact hz.2 (((P.sepw ck hu hn).mpr (diskCob c i (P.coc _ ck hu z hn))).mono sj)
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨x,by_contra fun e ↦ hz.1 ⟨x,sqR.mpr ⟨hx,e⟩,rfl⟩,rfl⟩
  obtain ⟨a,ha⟩ := P.jne rj (sj.trans hu)
  have pc := (convex_ball (0:E2) 1).isPreconnected.image f (c.mono ball_subset_closedBall)
  have dis : Disjoint (f '' Core) (f '' Rim) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact (sqR.mp hy).2 (i (sphere_subset_closedBall hy) (ball_subset_closedBall hx) e ▸ hx)
  have h2 : f '' Core ⊆ Inn w (f '' Rim) := fun z hz ↦
    Pl.inn_of_con ha ⟨_,pc,dis,in1 ha,hz⟩
  rw [h2.antisymm in1]
  exact P.innO rj.cpt

theorem tiny {x : E2} {V : Set E2} (hv : V ∈ 𝓝 x) :
    ∃ h : E2 ≃ₜ E2, h 0 = x ∧ MapsTo h Disk V := by
  obtain ⟨h,H⟩ := clip (mem_closedBall_self zero_le_one)
    ((Homeomorph.addRight x).continuous.continuousAt (x := 0)
      (show V ∈ 𝓝 (0 + x) by simpa))
  exact ⟨h.trans (Homeomorph.addRight x),by change h 0 + x = x; rw [H.fix,zero_add],H.small⟩

theorem Flat.openInj (F : Flat) {V : Set E2} (hv : IsOpen V) {f : E2 → E2}
    (c : ContinuousOn f V) (i : InjOn f V) : IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨h,he,hm⟩ := tiny (hv.mem_nhds hx)
  have op := F.openDisk (c.comp h.continuous.continuousOn hm)
    (i.comp h.injective.injOn hm)
  exact mem_of_superset (op.mem_nhds ⟨0,mem_ball_self one_pos,congrArg f he⟩)
    (image_subset_iff.mpr fun _ hz ↦ mem_image_of_mem _ (hm (ball_subset_closedBall hz)))

variable {X : Type} [MetricSpace X] {q g : E2 → X} {S : Set X} {U V : Set E2}
  {G : Set (E2 → E2)}

theorem Page.regOpen (P : Page q S U G) (F : Flat)
    (ov : IsOpen V) (cg : ContinuousOn g V) (ig : InjOn g V)
    (m : g '' V ⊆ q '' U) : IsOpen (g '' V \ S) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
  obtain ⟨z,hz,he⟩ := m (mem_image_of_mem g hx)
  have n : q z ∉ S := he.symm ▸ hn
  obtain ⟨W,hw,iw⟩ := P.loc hz n
  let A := (interior W ∩ U) ∩ q ⁻¹' Sᶜ
  have oa : IsOpen A := (P.cont.mono inter_subset_right).isOpen_inter_preimage
    (isOpen_interior.inter P.op) P.cl.isOpen_compl
  have za : z ∈ A := ⟨⟨mem_interior_iff_mem_nhds.mpr hw,hz⟩,n⟩
  have sa : A ⊆ U \ q ⁻¹' S := fun _ h ↦ ⟨h.1.2,h.2⟩
  have ia : InjOn q A := iw.mono fun _ h ↦ interior_subset h.1.1
  have op := P.free A sa oa
  let r := Function.invFunOn q A
  have l : LeftInvOn r q A := ia.leftInvOn_invFunOn
  have cr : ContinuousOn r (q '' A) := by
    rw [continuousOn_open_iff op]
    intro D hd
    have e : q '' A ∩ r ⁻¹' D = q '' (A ∩ D) := by
      ext y
      constructor
      · rintro ⟨⟨a,ha,rfl⟩,hh⟩
        exact ⟨a,⟨ha,l ha ▸ (show r (q a) ∈ D from hh)⟩,rfl⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨mem_image_of_mem _ ha.1,show r (q a) ∈ D by rw [l ha.1]; exact ha.2⟩
    rw [e]
    exact P.free _ (inter_subset_left.trans sa) (oa.inter hd)
  let B := V ∩ g ⁻¹' (q '' A)
  have xb : x ∈ B := ⟨hx,z,za,he⟩
  have ob : IsOpen B := cg.isOpen_inter_preimage ov op
  have key : ∀ a ∈ B, r (g a) ∈ A ∧ q (r (g a)) = g a := by
    intro a ha
    obtain ⟨b,hb,eb⟩ := ha.2
    rw [← eb,l hb]; exact ⟨hb,rfl⟩
  have io : InjOn (r ∘ g) B := fun a ha b hb e ↦ ig ha.1 hb.1
    ((key a ha).2.symm.trans ((congrArg q e).trans (key b hb).2))
  have oo := F.openInj ob (cr.comp (cg.mono inter_subset_left) (fun _ h ↦ h.2)) io
  have oo' := P.free ((r ∘ g) '' B) (image_subset_iff.mpr fun a ha ↦ sa (key a ha).1) oo
  refine mem_of_superset (oo'.mem_nhds ⟨_,mem_image_of_mem (r ∘ g) xb,(key x xb).2⟩) ?_
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
  exact ⟨⟨a,ha.1,(key a ha).2.symm⟩,(key a ha).1.2⟩

theorem Page.recenter (P : Page q S U G) (F : Flat)
    (cg : ContinuousOn g Disk) (ig : InjOn g Core)
    (m : g '' Disk ⊆ q '' U) (x : q 0 ∈ g '' Core)
    (n : ∀ z ∈ Disk, g z ∈ S → g z = q 0) :
    ∃ k, Patch S (q 0) k ∧ k 0 = q 0 ∧ k '' Disk ⊆ g '' Disk := by
  obtain ⟨v,hv,ev⟩ := x
  obtain ⟨h,he,hm⟩ := tiny (isOpen_ball.mem_nhds hv)
  have i : InjOn (g ∘ h) Disk := ig.comp h.injective.injOn hm
  have c := cg.comp h.continuous.continuousOn (hm.mono_right ball_subset_closedBall)
  have e : (g ∘ h) 0 = q 0 := (congrArg g he).trans ev
  have d : (0:E2) ∈ Disk := mem_closedBall_self zero_le_one
  have mk : (g ∘ h) '' Disk ⊆ q '' U := image_subset_iff.mpr fun z hz ↦
    m (mem_image_of_mem _ (ball_subset_closedBall (hm hz)))
  refine ⟨_,⟨c,?_,?_,?_,?_⟩,e,image_subset_iff.mpr
    fun z hz ↦ mem_image_of_mem g (ball_subset_closedBall (hm hz))⟩
  · intro y
    exact Set.Subsingleton.finite fun a ha b hb ↦ i ha.1 hb.1
      ((show g (h a) = y from ha.2).trans (show g (h b) = y from hb.2).symm)
  · intro z hz h'
    have hzd := ball_subset_closedBall hz
    exact i hzd d ((n _ (ball_subset_closedBall (hm hzd)) h').trans e.symm)
  · have no : q 0 ∉ (g ∘ h) '' Rim := by
      rintro ⟨z,hz,ez⟩
      exact (sqR.mp hz).2 (i (sphere_subset_closedBall hz) d (ez.trans e.symm) ▸
        (mem_ball_self one_pos : (0:E2) ∈ Core))
    have k := (isCompact_sphere (0:E2) 1).image_of_continuousOn
      (c.mono sphere_subset_closedBall)
    filter_upwards [k.isClosed.isOpen_compl.mem_nhds no] with y hy h' using (hy h').elim
  · intro D ds od
    have s := ds.trans ball_subset_closedBall
    exact ⟨P.regOpen F od (c.mono s) (i.mono s) ((image_mono s).trans mk),
      i.mono (sdiff_subset.trans s)⟩

end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {q k : E2 → X} {S : Set X}
  {U V : Set E2} {G : Set (E2 → E2)}

theorem Page.touch (P : Page q S U G) (hk : Patch S (q 0) k) (ek : k 0 = q 0)
    (cv : IsCompact V) (sv : V ⊆ U) (mk : k '' Disk ⊆ q '' V)
    {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ ball (0:E2) r \ {0}, q z ∈ k '' Core \ S := by
  have pe := nearProj (x := (0:E2)) cv (P.cont.mono sv) (fun z hz ↦ P.cen z (sv hz))
    (eventually_mem_set.mpr (ball_mem_nhds 0 hr))
  have tk : Tendsto k (𝓝[≠] 0) (𝓝 (q 0)) := by
    rw [← ek]
    exact (hk.1.continuousAt (closedBall_mem_nhds _ one_pos)).tendsto.mono_left
      nhdsWithin_le_nhds
  have mc : Core ∈ 𝓝[≠] (0:E2) := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos)
  obtain ⟨a,ha,na,ea⟩ := ((eventually_mem_set.mpr mc).and
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (tk.eventually pe))).exists
  have n : k a ∉ S := fun h ↦ na (hk.2.2.1 _ ha h)
  obtain ⟨z,hz,e⟩ := mk (mem_image_of_mem k (ball_subset_closedBall ha))
  refine ⟨z,⟨ea z hz e,?_⟩,?_⟩
  · intro h
    exact n (e ▸ (show q z ∈ S from (show z = 0 from h).symm ▸ P.mem))
  · rw [e]
    exact ⟨mem_image_of_mem k ha,n⟩

theorem Page.fillPunct (P : Page q S U G) (F : Flat)
    (hs : ∀ᶠ z in 𝓝 0, q z ∈ S → z = 0)
    (hk : Patch S (q 0) k) (ek : k 0 = q 0)
    (cv : IsCompact V) (sv : V ⊆ U) (mk : k '' Disk ⊆ q '' V) :
    ∀ᶠ z in 𝓝 0, q z ∉ S → q z ∈ k '' Core := by
  have t := (P.cont.continuousAt (P.op.mem_nhds P.z)).tendsto
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (P.op.mem_nhds P.z) (inter_mem hs (t.eventually hk.2.2.2.1)))
  let A := U ∩ q ⁻¹' (k '' Core \ S)
  let B := U ∩ q ⁻¹' (k '' Disk)ᶜ
  have oa : IsOpen A := P.cont.isOpen_inter_preimage P.op
    (hk.2.2.2.2 Core Subset.rfl isOpen_ball).1
  have ob : IsOpen B := P.cont.isOpen_inter_preimage P.op
    ((isCompact_closedBall _ _).image_of_continuousOn hk.1).isClosed.isOpen_compl
  have cov : ball (0:E2) r \ {0} ⊆ A ∪ B := by
    rintro z ⟨hz,nz⟩
    obtain ⟨u,h,h'⟩ := s hz
    have ns : q z ∉ S := fun a ↦ nz (h a)
    by_cases he : q z ∈ k '' Disk
    · obtain ⟨b,hb,e⟩ := he
      refine Or.inl ⟨u,⟨b,?_,e⟩,ns⟩
      exact by_contra fun n ↦ ns (h' ⟨b,sqR.mpr ⟨hb,n⟩,e⟩)
    exact Or.inr ⟨u,he⟩
  obtain ⟨x,hx,ex⟩ := P.touch hk ek cv sv mk hr
  filter_upwards [ball_mem_nhds (0:E2) hr] with z hz h
  have z' : z ∈ ball (0:E2) r \ {0} := ⟨hz,fun e ↦
    h ((show z = 0 from e).symm ▸ P.mem)⟩
  rcases cov z' with a|b
  · exact a.2.1
  obtain ⟨y,_,ay,by'⟩ := F.punct hr A B oa ob cov ⟨x,hx,(s hx.1).1,ex⟩ ⟨z,z',b⟩
  exact (by'.2 (image_mono ball_subset_closedBall ay.2.1)).elim

theorem Page.isolated (P : Page q S U G) (F : Flat)
    (hs : ∀ᶠ z in 𝓝 0, q z ∈ S → z = 0) : Atlas q S := by
  obtain ⟨E,eu,a,e,ei,r⟩ := P.ray hs
  obtain ⟨K,m,L⟩ := P.lifts e eu ei r
  by_cases h : ∃ A ∈ K, E ≠ A
  · obtain ⟨A,ma,n⟩ := h
    have ht := e.img (P.cont.mono eu) ei
    obtain ⟨f,v,H⟩ := P.fold F hs ht.cpt.isClosed ht.l L m ma n
    obtain ⟨g,c,i,s,x,u⟩ := H.close P F L ht
    have su : f '' Disk ⊆ U := image_subset_iff.mpr H.maps
    obtain ⟨k,hk,ek,mk⟩ := P.recenter F c i (s.trans (image_mono su)) x u
    have cv := (isCompact_closedBall _ _).image_of_continuousOn H.cont
    refine ⟨{k},finite_singleton _,by simpa using hk,?_⟩
    filter_upwards [P.fillPunct F hs hk ek cv su (mk.trans s)] with z hz a
    exact ⟨_,rfl,hz a⟩
  apply P.oneLift F hs e eu ei
  intro z hz
  rw [L.2.2 z hz]
  constructor
  · rintro ⟨A,ha,az⟩
    exact (show E = A from by_contra fun n ↦ h ⟨A,ha,n⟩).symm ▸ az
  · exact fun ez ↦ ⟨E,m,ez⟩

theorem Page.atlas (P : Page q S U G) (F : Flat)
    {K : Set (Set E2)} (R : Rays K)
    (h : ∀ᶠ z in 𝓝 0, q z ∈ S ↔ z = 0 ∨ z ∈ ⋃₀ K) : Atlas q S := by
  rcases K.eq_empty_or_nonempty with e|⟨A,ha⟩
  · apply P.isolated F
    simpa [e] using h.mono fun z hz ↦ hz.mp
  by_cases n : ∃ B ∈ K, A ≠ B
  · obtain ⟨B,hb,ne⟩ := n
    exact P.multiple F R h ha hb ne
  obtain ⟨a,aa⟩ := R.2.1 A ha
  apply P.single F aa
  filter_upwards [h] with z hz
  rw [hz]
  constructor
  · rintro (rfl|⟨B,hb,bz⟩)
    · exact aa.l
    exact (show A = B from by_contra fun ne ↦ n ⟨B,hb,ne⟩).symm ▸ bz
  · exact fun az ↦ Or.inr ⟨A,ha,az⟩

theorem flatAtlas (F : Flat) :
  let D := Fin 2 → ℝ
  let T := fun (S : Set D) (x : D) ↦
    ∃ L : Set (Set D), L.Finite ∧ (∀ A ∈ L, ∃ f : ℝ → D, ∃ a b, a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ f a = x ∧ f '' Icc a b = A) ∧
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → A ∩ B ⊆ {x}) ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ y = x ∨ y ∈ ⋃₀ L
  ∀ (X : Type) [MetricSpace X] (S : Set X) (x : X) (q : D → X), IsClosed S → x ∈ S →
  (∃ U, IsOpen U ∧ 0 ∈ U ∧ ContinuousOn q U ∧ q 0 = x ∧ (∀ z ∈ U, q z = x → z = 0) ∧
    (∀ y, (U ∩ q ⁻¹' {y}).Finite) ∧ T (q ⁻¹' S) 0 ∧
    (∀ V ⊆ U \ q ⁻¹' S, IsOpen V → IsOpen (q '' V)) ∧
    ∃ G : Set (D → D), G.Finite ∧
      (∀ g ∈ G, ContinuousOn g U ∧ MapsTo g U U ∧ EqOn (q ∘ g) q U ∧ ∃ n : ℕ, 0 < n ∧ EqOn g^[n] id U ∧ ∀ z ∈ U, q z ∉ S → g z ≠ z) ∧
      ∀ y ∈ U, ∀ z ∈ U, y ≠ z → q y ∉ S → q y = q z → ∃ g ∈ G, g y = z) →
  let P := fun (f : D → X) ↦ ContinuousOn f (closedBall 0 1) ∧
    (∀ y, (closedBall 0 1 ∩ f ⁻¹' {y}).Finite) ∧ (∀ z ∈ ball 0 1, f z ∈ S → z = 0) ∧
    (∀ᶠ y in 𝓝 x, y ∈ f '' sphere 0 1 → y ∈ S) ∧
    ∀ V ⊆ ball 0 1, IsOpen V → IsOpen (f '' V \ S) ∧ InjOn f (V \ f ⁻¹' S)
  ∃ L : Set (D → X), L.Finite ∧ (∀ f ∈ L, P f) ∧ ∀ᶠ z in 𝓝 0, q z ∉ S → ∃ f ∈ L, q z ∈ f '' ball 0 1 := by
  intro D T X inst S x q cl hx h
  obtain ⟨U,op,z,c,rfl,cen,fib,⟨K,fin,a,d,e⟩,fr,G,gf,good,rel⟩ := h
  have P : Page q S U G := ⟨cl,hx,op,z,c,cen,fib,fr,gf,good,rel⟩
  apply P.atlas F (K := K) _ e
  refine ⟨fin,?_,d⟩
  intro A ha
  obtain ⟨f,u,v,lt,hc,i,hf,im⟩ := a A ha
  exact ⟨f v,f,u,v,lt,hc,i,hf,rfl,im⟩

end SL

open Set Metric Topology Filter SL

theorem OMA.solution : OMA.R_mo_420360_R1.H3 := by
  intro h
  exact flatAtlas (flatOf h)

