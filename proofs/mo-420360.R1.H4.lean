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
variable {X : Type} [MetricSpace X] {q : E2 → X} {S B : Set X}
  {U D : Set E2} {G : Set (E2 → E2)} {g : E2 → E2}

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

end One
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

end Segments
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

theorem tiny {x : E2} {V : Set E2} (hv : V ∈ 𝓝 x) :
    ∃ h : E2 ≃ₜ E2, h 0 = x ∧ MapsTo h Disk V := by
  obtain ⟨h,H⟩ := clip (mem_closedBall_self zero_le_one)
    ((Homeomorph.addRight x).continuous.continuousAt (x := 0)
      (show V ∈ 𝓝 (0 + x) by simpa))
  exact ⟨h.trans (Homeomorph.addRight x),by change h 0 + x = x; rw [H.fix,zero_add],H.small⟩

end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {A B D K L W : Set X} {x p q : X}

def Spikes (x : X) (R : Set (Set X)) : Prop :=
  R.Finite ∧ (∀ A ∈ R, ∃ y, Arc A x y) ∧
    ∀ A ∈ R, ∀ B ∈ R, A ≠ B → A ∩ B ⊆ {x}

def Hub (K : Set X) (x : X) : Prop :=
  ∃ R, Spikes x R ∧ ∀ᶠ y in 𝓝 x, y ∈ K ↔ y = x ∨ y ∈ ⋃₀ R

structure Net (K : Set X) : Prop where
  closed : IsClosed K
  hub : ∀ x ∈ K, Hub K x

theorem Arc.snip (h : Arc A x p) (hw : W ∈ 𝓝 x) :
    ∃ B ⊆ A, B ⊆ W ∧ (∃ y, Arc B x y) ∧ ∀ᶠ z in 𝓝 x, z ∈ A → z ∈ B := by
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp hw
  obtain ⟨y,_,_,B,C,b,c,u,i,m⟩ := h.near hr
  refine ⟨B, u ▸ subset_union_left, m.trans s, ⟨y,b⟩, ?_⟩
  have hn : x ∉ C := fun h ↦ b.ne (i ▸ (⟨b.l,h⟩ : x ∈ B ∩ C) : x ∈ ({y} : Set X))
  filter_upwards [c.cpt.isClosed.isOpen_compl.mem_nhds hn] with z hz ht
  exact (u.symm.subset ht).resolve_right hz

theorem Hub.cut (h : Hub K x) (hw : W ∈ 𝓝 x) :
    ∃ R, Spikes x R ∧ ⋃₀ R ⊆ K ∩ W ∧ ∀ᶠ y in 𝓝 x, y ∈ K → y = x ∨ y ∈ ⋃₀ R := by
  classical
  obtain ⟨T,⟨ft,at',dt⟩,et⟩ := h
  have : Finite T := ft
  have H : ∀ A : T, ∃ B ⊆ (A : Set X), B ⊆ K ∩ W ∧ (∃ y, Arc B x y) ∧
      ∀ᶠ z in 𝓝 x, z ∈ (A : Set X) → z ∈ B := by
    intro A
    obtain ⟨B,s,m,a,u⟩ := (at' _ A.2).choose_spec.snip (inter_mem hw et)
    exact ⟨B,s,fun z hz ↦ ⟨(m hz).2.mpr (Or.inr ⟨_,A.2,s hz⟩),(m hz).1⟩,a,u⟩
  choose f s m a u using H
  refine ⟨range f, ⟨finite_range f, forall_mem_range.mpr a, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact (inter_subset_inter (s i) (s j)).trans
      (dt _ i.2 _ j.2 (fun e ↦ h (congrArg f (Subtype.ext e))))
  · exact sUnion_subset fun _ h ↦ by obtain ⟨i,rfl⟩ := h; exact m i
  filter_upwards [et,eventually_all.mpr u] with y ey hy h
  refine (ey.mp h).imp_right ?_
  rintro ⟨A,ha,ya⟩
  exact ⟨_,mem_range_self (⟨A,ha⟩ : T),hy _ ya⟩

theorem Hub.change (h : Hub K x) (e : ∀ᶠ y in 𝓝 x, y ∈ L ↔ y ∈ K) : Hub L x := by
  obtain ⟨R,a,b⟩ := h
  exact ⟨R,a,(e.and b).mono fun _ z ↦ z.1.trans z.2⟩

theorem hub_single (x : X) : Hub {x} x :=
  ⟨∅, ⟨finite_empty,by simp,by simp⟩, by simp⟩

theorem Arc.hub (e : Arc A p q) (h : x ∈ A) : Hub A x := by
  by_cases l : x = p
  · subst x
    refine ⟨{A},⟨finite_singleton _,by simpa using (show ∃ y, Arc A p y from ⟨q,e⟩),
      by simp⟩,Eventually.of_forall fun z ↦ ?_⟩
    rw [sUnion_singleton]
    exact ⟨Or.inr,fun u ↦ u.elim (fun t ↦ t ▸ e.l) id⟩
  by_cases r : x = q
  · subst x
    refine ⟨{A},⟨finite_singleton _,by simpa using (show ∃ y, Arc A q y from ⟨p,e.symm⟩),
      by simp⟩,Eventually.of_forall fun z ↦ ?_⟩
    rw [sUnion_singleton]
    exact ⟨Or.inr,fun u ↦ u.elim (fun t ↦ t ▸ e.r) id⟩
  obtain ⟨B,C,b,c,u,i⟩ := e.split h l r
  refine ⟨{B,C},⟨(finite_singleton _).insert _,?_,?_⟩,Eventually.of_forall fun z ↦ ?_⟩
  · rintro _ (rfl|rfl)
    exacts [⟨p,b.symm⟩,⟨q,c⟩]
  · rintro _ (rfl|rfl) _ (rfl|rfl) h <;> first | contradiction | exact i.subset |
      exact (inter_comm _ _).subset.trans i.subset
  · rw [sUnion_insert,sUnion_singleton,u]
    exact ⟨Or.inr,fun t ↦ t.elim (fun t ↦ t ▸ h) id⟩

theorem Hub.merge (h : Hub K x) (g : Hub L x) (i : K ∩ L ⊆ {x}) : Hub (K ∪ L) x := by
  obtain ⟨R,r,s,e⟩ := h.cut univ_mem
  obtain ⟨T,t,m,d⟩ := g.cut univ_mem
  have h1 := s.trans inter_subset_left
  have h2 := m.trans inter_subset_left
  refine ⟨R ∪ T, ⟨r.1.union t.1, ?_, ?_⟩, ?_⟩
  · rintro A (a|a)
    exacts [r.2.1 _ a,t.2.1 _ a]
  · rintro A (a|a) B (b|b) n
    · exact r.2.2 _ a _ b n
    · exact fun _ u ↦ i ⟨h1 ⟨_,a,u.1⟩,h2 ⟨_,b,u.2⟩⟩
    · exact fun _ u ↦ i ⟨h1 ⟨_,b,u.2⟩,h2 ⟨_,a,u.1⟩⟩
    · exact t.2.2 _ a _ b n
  filter_upwards [e,d] with y ey dy
  rw [sUnion_union]
  have hx : x ∈ K := by
    obtain ⟨R,r,s⟩ := h
    exact s.self_of_nhds.mpr (Or.inl rfl)
  exact ⟨fun u ↦ u.elim (fun l ↦ (ey l).imp_right Or.inl)
    (fun l ↦ (dy l).imp_right Or.inr),fun u ↦ u.elim
      (fun l ↦ Or.inl (l ▸ hx)) (fun z ↦ z.imp (@h1 _) (@h2 _))⟩

theorem Net.join (h : Net K) (g : Net L) (i : (K ∩ L).Finite) : Net (K ∪ L) := by
  refine ⟨h.closed.union g.closed,fun x hx ↦ ?_⟩
  by_cases xk : x ∈ K
  · by_cases xl : x ∈ L
    · let W := ((K ∩ L) \ {x})ᶜ
      have hw : W ∈ 𝓝 x := (i.diff (t := {x})).isClosed.isOpen_compl.mem_nhds
        (fun u ↦ u.2 rfl)
      have hl : Hub (L ∩ W) x := (g.hub x xl).change (by
        filter_upwards [hw] with y hy using and_iff_left hy)
      apply ((h.hub x xk).merge hl (fun y u ↦ by_contra fun n ↦ u.2.2 ⟨⟨u.1,u.2.1⟩,n⟩)).change
      filter_upwards [hw] with y hy
      simp [hy]
    apply (h.hub x xk).change
    filter_upwards [g.closed.isOpen_compl.mem_nhds xl] with y hy using or_iff_left hy
  apply (g.hub x (hx.resolve_left xk)).change
  filter_upwards [h.closed.isOpen_compl.mem_nhds xk] with y hy using or_iff_right hy

theorem Arc.net (h : Arc A x p) : Net A := ⟨h.cpt.isClosed,fun _ m ↦ h.hub m⟩

theorem Net.ins (h : Net K) (x : X) : Net (insert x K) := by
  rw [← singleton_union]
  exact (show Net {x} from ⟨isClosed_singleton, by rintro y rfl; exact hub_single y⟩).join h
    ((finite_singleton _).subset inter_subset_left)

variable {R : Set (Set X)}

theorem Arc.punc (h : Arc A x p) : IsPreconnected (A \ {x}) :=
  h.int.1.subset_closure (fun _ s ↦ ⟨s.1,fun e ↦ s.2 (Or.inl e)⟩)
    (sdiff_subset.trans h.int.2.2)

theorem Spikes.rest (h : Spikes x R) (A : Set X) : IsClosed (⋃₀ (R \ {A})) :=
  ((h.1.subset (sdiff_subset (s := R) (t := {A}))).isCompact_sUnion
    fun _ hB ↦ (h.2.1 _ hB.1).choose_spec.cpt).isClosed

theorem Spikes.branch (h : Spikes x R) (e : Arc B x q) (s : B ⊆ insert x (⋃₀ R)) :
    ∃ A ∈ R, B ⊆ A := by
  obtain ⟨A,ha,qa⟩ := (s e.r).resolve_left e.ne.symm
  let T := ⋃₀ (R \ {A})
  have a := (h.2.1 _ ha).choose_spec
  have off : ∀ z ∈ B \ {x}, z ∈ A → z ∉ T := by
    rintro z hz za ⟨D,hd,zd⟩
    exact hz.2 (h.2.2 _ hd.1 _ ha hd.2 ⟨zd,za⟩)
  refine ⟨A,ha,fun z hz ↦ ?_⟩
  by_contra n
  have ne : z ≠ x := fun u ↦ n (u ▸ a.l)
  obtain ⟨y,hy,nt,na⟩ := e.punc Tᶜ Aᶜ (h.rest A).isOpen_compl a.cpt.isClosed.isOpen_compl
    (fun y hy ↦ or_iff_not_imp_right.mpr fun u ↦ off y hy (not_not.mp u))
    ⟨q,⟨e.r,e.ne.symm⟩,off _ ⟨e.r,e.ne.symm⟩ qa⟩ ⟨z,⟨hz,ne⟩,n⟩
  obtain ⟨D,hd,yd⟩ := (s hy.1).resolve_left hy.2
  exact nt ⟨D,⟨hd,fun u ↦ na ((show D = A from u) ▸ yd)⟩,yd⟩

theorem Arc.startsOn (a : Arc A x p) (b : Arc B x q) (s : B ⊆ A) :
    ∀ᶠ z in 𝓝 x, z ∈ A → z ∈ B := by
  have h : {q}ᶜ ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds b.ne
  obtain ⟨D,m,w,⟨y,d⟩,u⟩ := a.snip h
  have h' : y ∈ B := by
    by_contra he
    have : q ∈ D := by
      have a' := a
      obtain ⟨γ,r,k,l,cg,ig,rfl,rfl,rfl⟩ := a
      obtain ⟨v,hv,ev⟩ := m d.r
      obtain ⟨u,hu,eu⟩ := s b.r
      rcases le_total u v with o|o
      · have j := sub_arc cg ig le_rfl (lt_of_le_of_ne hv.1
          (fun h ↦ d.ne ((congrArg γ h).trans ev))) hv.2
        exact a'.initial j (image_mono (Icc_subset_Icc_right hv.2)) d.con m d.l
          (ev.symm ▸ d.r) ⟨_,⟨hu.1,o⟩,eu⟩
      have j := sub_arc cg ig le_rfl (lt_of_le_of_ne hu.1
          (fun h ↦ b.ne ((congrArg γ h).trans eu))) hu.2
      exact (he (a'.initial j (image_mono (Icc_subset_Icc_right hu.2)) b.con s b.l
        (eu.symm ▸ b.r) ⟨_,⟨hv.1,o⟩,ev⟩)).elim
    exact w this rfl
  exact u.mono fun _ t ht ↦ a.initial d m b.con s b.l h' (t ht)

theorem Spikes.subnet (h : Spikes x R) (e : ∀ᶠ y in 𝓝 x, y ∈ K → y = x ∨ y ∈ ⋃₀ R)
    (g : Net L) (s : L ⊆ K) (m : A ∈ R) :
    (∀ᶠ z in 𝓝 x, z ∈ A → z ∈ L) ∨ (∀ᶠ z in 𝓝 x, z ∈ A → z ∈ L → z = x) := by
  by_cases xl : x ∈ L
  · obtain ⟨T,t,st,u⟩ := (g.hub _ xl).cut e
    by_cases d : ∃ B ∈ T, B ⊆ A
    · obtain ⟨B,hb,b⟩ := d
      exact Or.inl (((h.2.1 _ m).choose_spec.startsOn (t.2.1 _ hb).choose_spec b).mono
        fun _ v hv ↦ (st ⟨B,hb,v hv⟩).1)
    right
    filter_upwards [u] with z uz hz zl
    rcases uz zl with a|⟨B,hb,zb⟩
    · exact a
    obtain ⟨C,c,r⟩ := h.branch (t.2.1 _ hb).choose_spec fun y hy ↦
      (st ⟨B,hb,hy⟩).2 (s (st ⟨B,hb,hy⟩).1)
    exact h.2.2 _ c _ m (fun a ↦ d ⟨B,hb,a ▸ r⟩) ⟨r zb,hz⟩
  right
  filter_upwards [g.closed.isOpen_compl.mem_nhds xl] with z hz _ z' using (hz z').elim

end SL

open Set Metric Topology Filter

namespace SL

variable {X : Type} [MetricSpace X] {B K A D : Set X} {x p q : X}

theorem JC.net (h : JC D) : Net D := by
  obtain ⟨p,q,A,B,a,b,i,rfl⟩ := h
  exact a.net.join b.net (i.symm ▸ (finite_singleton q).insert p)

theorem Net.aug {ι : Type} {I : Set ι} (n : Net K) (hi : I.Finite) {T : ι → Set X}
    (h : ∀ i ∈ I, Net (T i)) (k : ∀ i ∈ I, (K ∩ T i).Finite)
    (d : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (T i ∩ T j).Finite) : Net (K ∪ ⋃ i ∈ I, T i) := by
  classical
  induction I, hi using Set.Finite.induction_on with
  | empty => simpa
  | @insert a I ha hi ih =>
    rw [biUnion_insert,union_left_comm,← union_assoc,union_comm _ K]
    have s := subset_insert a I
    have m := mem_insert a I
    rw [union_right_comm]
    refine (ih (fun i u ↦ h i (s u)) (fun i u ↦ k i (s u))
      (fun i u j v ↦ d i (s u) j (s v))).join (h a m) ?_
    rw [union_inter_distrib_right,iUnion₂_inter]
    exact (k a m).union (hi.biUnion fun i u ↦ d i (s u) a m (by rintro rfl; contradiction))

theorem Arc.transfer {Y : Type} [MetricSpace Y] {Z : Set Y} {f : Y → X} {z : Y}
    (a : Arc A (f z) p) (cz : IsCompact Z) (mz : z ∈ Z) (cf : ContinuousOn f Z)
    (i : InjOn f (Z ∩ f ⁻¹' A)) (m : A ⊆ f '' Z) :
    ∃ y, Arc (Z ∩ f ⁻¹' A) z y ∧ f y = p := by
  have : Nonempty Y := ⟨z⟩
  let T := Z ∩ f ⁻¹' A
  let g := Function.invFunOn f T
  have h : LeftInvOn g f T := i.leftInvOn_invFunOn
  have ct : IsCompact T := cz.of_isClosed_subset
    (cf.preimage_isClosed_of_isClosed cz.isClosed a.cpt.isClosed) inter_subset_left
  have e : f '' T = A := by
    refine Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hx.2) fun x hx ↦ ?_
    obtain ⟨y,hy,rfl⟩ := m hx
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  have cg := compact_inv ct (cf.mono inter_subset_left) (fun _ u ↦ h u)
  have ig : RightInvOn g f (f '' T) := by rintro _ ⟨x,hx,rfl⟩; rw [h hx]
  have im : g '' (f '' T) = T := by
    rw [← image_comp, h.eqOn.image_eq, image_id]
  rw [e] at cg ig im
  have l := a.img cg ig.injOn
  rw [im,h ⟨mz,a.l⟩] at l
  exact ⟨_,l,ig a.r⟩

structure Sheet (f : E2 → X) (B : Set X) : Prop where
  cont : ContinuousOn f Disk
  fib : ∀ y, (Disk ∩ f ⁻¹' {y}).Finite
  rare : (Core ∩ f ⁻¹' B).Finite
  op : ∀ V ⊆ Core, IsOpen V → IsOpen (f '' V \ B)
  inj : InjOn f (Core \ f ⁻¹' B)

variable {z : E2} {f : E2 → X} {W : Set E2}

theorem sheet_of_patch (h : Patch B x f) : Sheet f B :=
  ⟨h.1,h.2.1,(finite_singleton 0).subset (fun _ u ↦ h.2.2.1 _ u.1 u.2),
    fun _ s o ↦ (h.2.2.2.2 _ s o).1,(h.2.2.2.2 Core Subset.rfl isOpen_ball).2⟩

theorem Sheet.zone (h : Sheet f B) (m : z ∈ Disk)
    (r : ∀ᶠ y in 𝓝 z, y ∈ Rim → f y ∈ B) :
    ∃ V : Set E2, IsOpen V ∧ z ∈ V ∧
    (∀ y ∈ Disk ∩ closure V, f y = f z → y = z) ∧
    (∀ y ∈ Disk ∩ closure V, y ∉ Core → f y ∈ B) ∧
    ∀ y ∈ Core ∩ closure V, f y ∈ B → y = z := by
  have hv := (((h.fib (f z)).union h.rare).diff (t := {z})).isClosed.isOpen_compl.mem_nhds
    (show z ∉ ((Disk ∩ f ⁻¹' {f z}) ∪ (Core ∩ f ⁻¹' B)) \ {z} from fun u ↦ u.2 rfl)
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (inter_mem hv r)
  let V := ball z (δ/2)
  have o : IsOpen V := isOpen_ball
  have v : z ∈ V := mem_ball_self (by positivity)
  have s := (show closure V ⊆ _ from closure_ball_subset_closedBall.trans
    (closedBall_subset_ball (half_lt_self hδ))).trans hh
  refine ⟨V,o,v,fun y hy e ↦ ?_,fun y hy n ↦ (s hy.2).2 (sqR.mpr ⟨hy.1,n⟩),
    fun y hy b ↦ ?_⟩
  · exact by_contra (fun n ↦ (s hy.2).1 ⟨Or.inl ⟨hy.1,e⟩,n⟩)
  · exact by_contra (fun n ↦ (s hy.2).1 ⟨Or.inr ⟨hy.1,b⟩,n⟩)

theorem Sheet.liftHub (h : Sheet f B) (m : z ∈ Disk)
    (r : ∀ᶠ y in 𝓝 z, y ∈ Rim → f y ∈ B) (a : Arc A (f z) p)
    (alt : (∀ᶠ y in 𝓝 (f z), y ∈ A → y ∈ B) ∨
      (∀ᶠ y in 𝓝 (f z), y ∈ A → y ∈ B → y = f z)) :
    ∃ T : Set E2, Net T ∧ T ⊆ Disk ∩ f ⁻¹' A ∧ T \ {z} ⊆ Core ∧
      (∀ y ∈ T, f y = f z → y = z) ∧
      ∀ᶠ y in 𝓝 z, y ∈ Core → f y ∈ A → y ∈ T := by
  obtain ⟨V,o,v,uq,edge,rare⟩ := h.zone m r
  have trivialLift : (∀ᶠ y in 𝓝 z, y ∈ Core → f y ∈ A → y = z) →
      ∃ T : Set E2, Net T ∧ T ⊆ Disk ∩ f ⁻¹' A ∧ T \ {z} ⊆ Core ∧
        (∀ y ∈ T, f y = f z → y = z) ∧
        ∀ᶠ y in 𝓝 z, y ∈ Core → f y ∈ A → y ∈ T :=
    fun u ↦ ⟨{z},⟨isClosed_singleton,by rintro y rfl; exact hub_single y⟩,
      singleton_subset_iff.mpr ⟨m,a.l⟩,by simp,fun _ h _ ↦ h,u⟩
  have t := h.cont z m
  rcases alt with d|d
  · apply trivialLift
    filter_upwards [o.mem_nhds v,eventually_nhdsWithin_iff.mp (t.eventually d)]
      with y yv yh yc ya using rare y ⟨yc,subset_closure yv⟩ (yh (ball_subset_closedBall yc) ya)
  let Z := Disk ∩ closure V
  have cz : IsCompact Z := (isCompact_closedBall _ _).inter_right isClosed_closure
  have cf : ContinuousOn f Z := h.cont.mono inter_subset_left
  have mz : z ∈ Z := ⟨m,subset_closure v⟩
  obtain ⟨D,s,w,⟨q,b⟩,e⟩ := a.snip (inter_mem d
    (nearProj cz cf uq (eventually_mem_set.mpr (o.mem_nhds v))))
  have nb : ∀ y ∈ D \ {f z}, y ∉ B := fun _ u bh ↦ u.2 ((w u.1).1 (s u.1) bh)
  have ty : ∀ᶠ y in 𝓝 z, y ∈ Core → f y ∈ A → y ∈ Z ∩ f ⁻¹' D := by
    filter_upwards [o.mem_nhds v,eventually_nhdsWithin_iff.mp (t.eventually e)]
      with y yv yh yc ya
    exact ⟨⟨ball_subset_closedBall yc,subset_closure yv⟩,yh (ball_subset_closedBall yc) ya⟩
  have reg : ∀ y ∈ Z ∩ f ⁻¹' D, f y ≠ f z → y ∈ Core \ f ⁻¹' B := by
    intro y hy n
    have n' := nb _ ⟨hy.2,n⟩
    exact ⟨by_contra (fun u ↦ n' (edge y hy.1 u)),n'⟩
  by_cases ex : ∃ x ∈ D \ {f z}, x ∈ f '' Z
  · have sub : D ⊆ f '' Z := by
      let L := f '' (V ∩ Core) \ B
      have l : IsOpen L := h.op _ inter_subset_right (o.inter isOpen_ball)
      have ls : L ⊆ f '' Z := fun _ u ↦ image_mono (show V ∩ Core ⊆ Z from fun y a ↦
        ⟨ball_subset_closedBall a.2,subset_closure a.1⟩) u.1
      have map : ∀ x ∈ D \ {f z}, x ∈ f '' Z → x ∈ L := by
        rintro _ dx ⟨y,yz,rfl⟩
        exact ⟨⟨y,⟨(w dx.1).2 y yz rfl,(reg _ ⟨yz,dx.1⟩ dx.2).1⟩,rfl⟩,nb _ dx⟩
      obtain ⟨x,hx,lx⟩ := ex
      intro y hy
      by_contra n
      have yn : y ≠ f z := by rintro rfl; exact n (mem_image_of_mem _ mz)
      obtain ⟨u,_,hu,nu⟩ := b.punc L (f '' Z)ᶜ l
        (cz.image_of_continuousOn cf).isClosed.isOpen_compl
        (fun _ h ↦ or_iff_not_imp_right.mpr (fun u ↦ map _ h (not_not.mp u)))
        ⟨x,hx,map x hx lx⟩ ⟨y,⟨hy,yn⟩,n⟩
      exact nu (ls hu)
    have i : InjOn f (Z ∩ f ⁻¹' D) := by
      intro x hx y hy e
      by_cases n : f x = f z
      · exact (uq x hx.1 n).trans (uq y hy.1 (e.symm.trans n)).symm
      exact h.inj (reg _ hx n) (reg _ hy fun u ↦ n (e.trans u)) e
    obtain ⟨u,u',_⟩ := b.transfer cz mz cf i sub
    exact ⟨_,u'.net,fun _ u ↦ ⟨u.1.1,s u.2⟩,
      fun y u ↦ (reg y u.1 fun e ↦ u.2 (uq _ u.1.1 e)).1,fun _ u ↦ uq _ u.1,ty⟩
  apply trivialLift
  filter_upwards [ty] with y hy yc ya
  obtain ⟨yz,yd⟩ := hy yc ya
  exact uq y yz (by_contra fun n ↦ ex ⟨_,⟨yd,n⟩,mem_image_of_mem _ yz⟩)

theorem Sheet.pull (h : Sheet f B) (m : z ∈ Disk)
    (r : ∀ᶠ y in 𝓝 z, y ∈ Rim → f y ∈ B)
    (k : Net K) (b : Net B) (s : B ⊆ K) (a : f z ∈ K) :
    Hub (Disk ∩ f ⁻¹' K) z := by
  classical
  obtain ⟨R,d,mR,e⟩ := (k.hub _ a).cut univ_mem
  have : Finite R := d.1
  choose T nt st ct ut et using fun i : R ↦
    h.liftHub m r (d.2.1 _ i.2).choose_spec (d.subnet e b s i.2)
  have J := (show JC Rim from ⟨_,_,sqJ one_pos⟩).net.ins z
  have L := J.aug (finite_univ (α := R)) (T := T) (fun i _ ↦ nt i)
    (fun i _ ↦ (finite_singleton z).subset fun y u ↦ by_contra fun n ↦
      (sqR.mp (u.1.resolve_left n)).2 (ct i ⟨u.2,n⟩))
    (fun i _ j _ n ↦ (finite_singleton z).subset fun y u ↦
      ut i y u.1 (d.2.2 _ i.2 _ j.2 (fun e ↦ n (Subtype.ext e))
        ⟨(st i u.1).2,(st j u.2).2⟩))
  apply (L.hub z (Or.inl (Or.inl rfl))).change
  have t := eventually_nhdsWithin_iff.mp ((h.cont z m).eventually e)
  obtain ⟨V,o,v,uq,-⟩ := h.zone m r
  filter_upwards [t,r,eventually_all.mpr et,o.mem_nhds v] with y hy ry ey yv
  constructor
  · rintro ⟨yd,yk⟩
    by_cases yc : y ∈ Core
    · rcases hy yd yk with l|⟨A,ha,ya⟩
      · exact Or.inl (Or.inl (uq y ⟨yd,subset_closure yv⟩ l))
      exact Or.inr (mem_iUnion₂.mpr ⟨⟨A,ha⟩,mem_univ _,ey _ yc ya⟩)
    exact Or.inl (Or.inr (sqR.mpr ⟨yd,yc⟩))
  · rintro ((rfl|hr)|hl)
    · exact ⟨m,a⟩
    · exact ⟨sphere_subset_closedBall hr,s (ry hr)⟩
    obtain ⟨i,_,yi⟩ := mem_iUnion₂.mp hl
    exact ⟨(st i yi).1,(mR ⟨_,i.2,(st i yi).2⟩).1⟩

end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {A B K L W : Set X} {x p q : X}

structure Lump (K : Set X) : Prop where
  c : IsCompact K
  u : ULC K

theorem Lump.pt (x : X) : Lump {x} := by
  refine ⟨isCompact_singleton,fun η h ↦ ⟨1,one_pos,?_⟩⟩
  rintro a (rfl : a = x) b (rfl : b = a) _
  exact ⟨_,le_rfl,isPreconnected_singleton,rfl,rfl,singleton_subset_iff.mpr
    (mem_ball_self h)⟩

theorem Arc.lump (a : Arc A p q) : Lump A := ⟨a.cpt,a.ulc⟩

theorem Lump.union (a : Lump A) (b : Lump B) : Lump (A ∪ B) :=
  ⟨a.c.union b.c,a.u.union b.u a.c b.c⟩

theorem Lump.add (k : Lump K) {G : Set (Set X)} (fg : G.Finite) (h : ∀ A ∈ G, Lump A) :
    Lump (K ∪ ⋃₀ G) := by
  induction G, fg using Set.Finite.induction_on with
  | empty => simpa using k
  | @insert a G _ _ ih =>
    rw [sUnion_insert,union_left_comm]
    exact (h _ (mem_insert _ _)).union (ih fun _ b ↦ h _ (mem_insert_of_mem _ b))

theorem lumpCover (hc : IsCompact K) (hw : IsOpen W) (hs : K ⊆ W)
    (ht : K ⊆ L) (h : ∀ z ∈ K, Hub L z) :
    ∃ M, Lump M ∧ K ⊆ M ∧ M ⊆ L ∩ W := by
  refine hc.induction_on (p := fun K ↦ ∃ M, Lump M ∧ K ⊆ M ∧ M ⊆ L ∩ W)
    ⟨∅,⟨isCompact_empty,fun _ _ ↦ ⟨1,one_pos,by simp⟩⟩,le_rfl,empty_subset _⟩
    (fun _ _ s ⟨M,m,t,u⟩ ↦ ⟨M,m,s.trans t,u⟩)
    (fun _ _ ⟨M,m,t,u⟩ ⟨N,n,r,v⟩ ↦
      ⟨_,m.union n,union_subset_union t r,union_subset u v⟩) ?_
  intro z hz
  obtain ⟨R,d,s,e⟩ := (h z hz).cut (hw.mem_nhds (hs hz))
  exact ⟨{z} ∪ ⋃₀ R,mem_nhdsWithin_iff_eventually.mpr
    (e.mono fun _ i a ↦ i (ht a)),_,
    (Lump.pt z).add d.1 (fun A ha ↦ (d.2.1 A ha).choose_spec.lump),le_rfl,
    union_subset (singleton_subset_iff.mpr ⟨ht hz,hs hz⟩) s⟩

theorem Lump.lc (k : Lump K) : LocallyConnectedSpace K := by
  rw [locallyConnectedSpace_iff_connectedComponentIn_open]
  intro V o y my
  · apply isOpen_iff_mem_nhds.mpr
    intro z mz
    have zv := connectedComponentIn_subset V y mz
    obtain ⟨e,he,s⟩ := Metric.isOpen_iff.mp o z zv
    obtain ⟨d,hd,h⟩ := k.u e he
    rw [connectedComponentIn_eq mz]
    apply Metric.mem_nhds_iff.mpr
    refine ⟨d,hd,?_⟩
    intro t mt
    obtain ⟨D,u,c,a,b,r⟩ := h z z.2 t t.2 (by rw [dist_comm]; exact mt)
    have co : IsPreconnected (Subtype.val ⁻¹' D : Set K) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      rwa [image_preimage_eq_inter_range,Subtype.range_val, inter_eq_left.mpr u]
    exact co.subset_connectedComponentIn a (fun _ hy ↦ s (r hy)) b

theorem Lump.jc [PolishSpace X] {t : X → X → Z2} (k : Lump K) (h : Coc K t)
    (s : ∀ J ⊆ K, JC J → Cob J t) : Cob K t := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp k.c
  have := k.lc
  refine jcl h s le_rfl fun η hη ↦ ?_
  obtain ⟨δ,hd,m⟩ := uarc (isCompact_univ (X := K)) isOpen_univ le_rfl hη
  refine ⟨δ,hd,fun x hx y hy ne d ↦ ?_⟩
  obtain ⟨A,a,_,b⟩ := m ⟨x,hx⟩ (mem_univ _) ⟨y,hy⟩ (fun e ↦ ne (congrArg Subtype.val e)) d
  exact ⟨_,a.img continuous_subtype_val.continuousOn Subtype.val_injective.injOn,
    image_subset_iff.mpr (fun z _ ↦ z.2),image_subset_iff.mpr (fun _ e ↦ b e)⟩

structure Gaps (K A : Set X) (G : Set (Set X)) : Prop where
  fin : G.Finite
  edge : ∀ E ∈ G, ∃ p ∈ K, ∃ q ∈ K, Arc E p q ∧ E ⊆ A ∧ E ∩ K = {p,q}
  dis : ∀ E ∈ G, ∀ F ∈ G, E ≠ F → Disjoint (E \ K) (F \ K)

variable {G D : Set (Set X)}

theorem Gaps.sub (g : Gaps K A G) : ⋃₀ G ⊆ A :=
  sUnion_subset fun E e ↦ by obtain ⟨_,_,_,_,_,s,_⟩ := g.edge E e; exact s

theorem Gaps.join (a : Gaps K A G) (b : Gaps K B D) (e : A ∩ B ⊆ K) :
    Gaps K (A ∪ B) (G ∪ D) := by
  refine ⟨a.fin.union b.fin,?_,?_⟩
  · rintro E (m | m)
    · obtain ⟨_,p,_,q,h,s,i⟩ := a.edge _ m
      exact ⟨_,p,_,q,h,s.trans subset_union_left,i⟩
    obtain ⟨_,p,_,q,h,s,i⟩ := b.edge _ m
    exact ⟨_,p,_,q,h,s.trans subset_union_right,i⟩
  rintro E (m | m) F (n | n) d
  · exact a.dis E m F n d
  · exact disjoint_left.mpr fun z u v ↦ u.2 (e ⟨a.sub ⟨E,m,u.1⟩,b.sub ⟨F,n,v.1⟩⟩)
  · exact disjoint_left.mpr fun z u v ↦ u.2 (e ⟨a.sub ⟨F,n,v.1⟩,b.sub ⟨E,m,u.1⟩⟩)
  · exact b.dis E m F n d

theorem Gaps.lump (g : Gaps K A G) (k : Lump K) : Lump (K ∪ ⋃₀ G) := by
  refine k.add g.fin fun E e ↦ ?_
  obtain ⟨_,_,_,_,a,-⟩ := g.edge E e
  exact a.lump

section
variable {U V : Set E2} {θ : E2 → E2 → E2 → Z2} {w : E2}
  {K A B W : Set E2} {p q : E2} {ε : ℝ}

theorem Pl.gaps (P : Pl θ U V w) (k : Lump K) (a : Arc A p q)
    (x : p ∈ K) (y : q ∈ K) (s : A ⊆ U) (he : 0 < ε)
    (sep : A ⊆ K ∨ ∀ z ∈ W, ∀ u ∈ A, ε ≤ dist u z) :
    ∃ G, Gaps K A G ∧ ∀ z ∈ W, ∀ u v, Wit (K ∪ ⋃₀ G) (θ z) u → Wit A (θ z) v →
      u p + v p = u q + v q := by
  rcases sep with m|m
  · exact ⟨∅,⟨finite_empty,by simp,by simp⟩,fun _ _ _ _ b c ↦
      (b.mono (m.trans subset_union_left)).const c a.con a.l a.r⟩
  obtain ⟨d,hd,n⟩ := P.smallU a.cpt s he
  obtain ⟨δ,hδ,r⟩ := k.u d hd
  obtain ⟨l,g,j,h⟩ := gapE a k.c.isClosed x y (lt_min hd hδ)
  refine ⟨{E | E ∈ l},⟨List.finite_toSet l,g,fun E e F f n ↦ (j E e F f).resolve_left n⟩,
    fun z hz u v b c ↦ ?_⟩
  symm
  refine h _ u v d (b.mono (union_subset_union_right _ fun _ ⟨E,e,i⟩ ↦ ⟨E,e,i⟩))
    c (min_le_left _ _) ?_ (fun x hx y hy l ↦ r x hx y hy (lt_of_lt_of_le l (min_le_right _ _)))
    _ ⟨a.r,y⟩
  intro t ht
  obtain ⟨l,o,f⟩ := n _ ht
  have ct := f _ (m _ hz _ ht)
  exact (P.sepw o l ct.off.1).mp ct

theorem Pl.fence (P : Pl θ U V w) (k : Lump K) (ku : K ⊆ U)
    (a : Arc A p q) (b : Arc B p q) (i : A ∩ B = {p,q})
    (x : p ∈ K) (y : q ∈ K) (s : A ∪ B ⊆ U) (he : 0 < ε)
    (sa : A ⊆ K ∨ ∀ z ∈ W, ∀ u ∈ A, ε ≤ dist u z)
    (sb : B ⊆ K ∨ ∀ z ∈ W, ∀ u ∈ B, ε ≤ dist u z) :
    ∃ G, Gaps K (A ∪ B) G ∧ ∀ z ∈ W, z ∈ Inn w (A ∪ B) → z ∉ K ∪ ⋃₀ G →
      ∃ J ⊆ K ∪ ⋃₀ G, JC J ∧ z ∈ Inn w J := by
  obtain ⟨D,d,fd⟩ := P.gaps k a x y (subset_union_left.trans s) he sa
  obtain ⟨E,e,fe⟩ := P.gaps k b x y (subset_union_right.trans s) he sb
  have g := d.join e (by rw [i]; exact insert_subset x (singleton_subset_iff.mpr y))
  refine ⟨_,g,fun z hz h n ↦ ?_⟩
  have l := g.lump k
  have o := P.coc _ l.c (union_subset ku (g.sub.trans s)) z n
  by_contra! bad
  obtain ⟨u,m⟩ := l.jc o fun J t j ↦ (P.sepw j.cpt
    (t.trans (union_subset ku (g.sub.trans s))) (mt (fun a ↦ t a) n)).mp
      (by_contra fun r ↦ bad J t j ⟨mt (fun a ↦ t a) n,r⟩)
  have t := P.coc _ (a.cpt.union b.cpt) s z h.1
  obtain ⟨v,av⟩ := a.cob (t.mono subset_union_left)
  obtain ⟨v',bv⟩ := b.cob (t.mono subset_union_right)
  have ad := fd z hz u v (m.mono (union_subset_union_right _ (sUnion_mono subset_union_left))) av
  have be := fe z hz u v' (m.mono (union_subset_union_right _ (sUnion_mono subset_union_right))) bv
  exact h.2 ((P.sepw (a.cpt.union b.cpt) s h.1).mpr ((jcob a b i t av bv).mpr (by grind)))

end
end SL

open Set Metric Topology Filter

namespace SL

variable {v p q : E2} {A B V W K U U' J : Set E2} {w : E2}
  {θ : E2 → E2 → E2 → Z2}

theorem JC.sides (j : JC J) (hV : V ∈ 𝓝 v) :
    ∃ p q A B, Arc A p q ∧ Arc B p q ∧ A ∩ B = {p,q} ∧ J = A ∪ B ∧
      (v ∉ A ∨ A ⊆ V) ∧ v ∉ B := by
  by_cases n : v ∈ J
  · obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨y,E,F,e,f,i,d⟩ := j.ex n
    obtain ⟨a,av,ay,M,C,m,c,mc,mi,ms⟩ := e.near hr
    obtain ⟨b,bv,by',N,D,k,l,nd,ni,ns⟩ := f.near hr
    have me : M ⊆ E := mc ▸ subset_union_left
    have nf : N ⊆ F := nd ▸ subset_union_left
    have ce : C ⊆ E := mc ▸ subset_union_right
    have df : D ⊆ F := nd ▸ subset_union_right
    have ym : y ∉ M := fun u ↦ ay (show y ∈ ({a} : Set E2) from mi ▸ ⟨u,c.r⟩).symm
    have yn : y ∉ N := fun u ↦ by' (show y ∈ ({b} : Set E2) from ni ▸ ⟨u,l.r⟩).symm
    have vc : v ∉ C := fun u ↦ av (show v ∈ ({a} : Set E2) from mi ▸ ⟨m.l,u⟩).symm
    have vd : v ∉ D := fun u ↦ bv (show v ∈ ({b} : Set E2) from ni ▸ ⟨k.l,u⟩).symm
    have mn : M ∩ N = {v} := by
      refine Subset.antisymm (fun z h ↦ ?_) (singleton_subset_iff.mpr ⟨m.l,k.l⟩)
      exact (show z ∈ ({v,y} : Set E2) from i ▸ ⟨me h.1,nf h.2⟩).resolve_right
        fun r ↦ ym (r ▸ h.1)
    have cd : C ∩ D = {y} := by
      refine Subset.antisymm (fun z h ↦ ?_) (singleton_subset_iff.mpr ⟨c.r,l.r⟩)
      exact (show z ∈ ({v,y} : Set E2) from i ▸ ⟨ce h.1,df h.2⟩).resolve_left
        fun r ↦ vc (r ▸ h.1)
    refine ⟨a,b,_,_,m.symm.trans k mn,c.trans l.symm cd,?_,?_,
      Or.inr ((union_subset ms ns).trans s),fun h ↦ h.elim vc vd⟩
    · refine Subset.antisymm ?_ ?_
      · rintro z ⟨hm|hn,hc|hd⟩
        · exact Or.inl (show z ∈ ({a} : Set E2) from mi ▸ ⟨hm,hc⟩)
        · rcases (show z ∈ ({v,y} : Set E2) from i ▸ ⟨me hm,df hd⟩) with t|t
          · exact (vd (t ▸ hd)).elim
          · exact (ym (t ▸ hm)).elim
        · rcases (show z ∈ ({v,y} : Set E2) from i ▸ ⟨ce hc,nf hn⟩) with t|t
          · exact (vc (t ▸ hc)).elim
          · exact (yn (t ▸ hn)).elim
        · exact Or.inr (show z ∈ ({b} : Set E2) from ni ▸ ⟨hn,hd⟩)
      · rintro z (rfl|rfl)
        exacts [⟨Or.inl m.r,Or.inl c.l⟩,⟨Or.inr k.r,Or.inr l.l⟩]
    · rw [d,← mc,← nd]; exact union_union_union_comm _ _ _ _
  obtain ⟨p,q,A,B,a,b,i,rfl⟩ := j
  exact ⟨p,q,A,B,a,b,i,rfl,Or.inl (fun m ↦ n (Or.inl m)),fun m ↦ n (Or.inr m)⟩

theorem Pl.inside (P : Pl θ U U' w) {h : E2 ≃ₜ E2}
    (u : h '' Disk ⊆ U) (s : J ⊆ h '' Disk) : cI w J ⊆ h '' Disk := by
  refine union_subset (fun z hz ↦ by_contra fun n ↦ hz.2 (Con.mono ?_ s)) s
  have c := (isCompact_closedBall (0:E2) 1).image h.continuous
  exact (P.sepw c u n).mpr (diskCob h.continuous.continuousOn h.injective.injOn
    (P.coc _ c u z n))

theorem Pl.diskIn (P : Pl θ U U' w) {h : E2 ≃ₜ E2}
    (u : h '' Disk ⊆ U) : h '' Core ⊆ Inn w (h '' Rim) := by
  have sj : h '' Rim ⊆ h '' Disk := image_mono sphere_subset_closedBall
  have j : JC (h '' Rim) := Bd.jc (show JC Rim from ⟨_,_,sqJ one_pos⟩)
    ⟨h.continuous.continuousOn,h.injective.injOn,rfl⟩
  obtain ⟨a,ha⟩ := P.jne j (sj.trans u)
  have ma : a ∈ h '' Core := by
    obtain ⟨x,hx,rfl⟩ := P.inside u sj (Or.inl ha)
    exact ⟨x,by_contra fun n ↦ ha.1 ⟨x,sqR.mpr ⟨hx,n⟩,rfl⟩,rfl⟩
  have pc := (convex_ball (0:E2) 1).isPreconnected.image h h.continuous.continuousOn
  have dis : Disjoint (h '' Core) (h '' Rim) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact (sqR.mp hy).2 (h.injective e ▸ hx)
  exact fun z hz ↦ Pl.inn_of_con ha ⟨_,pc,dis,ma,hz⟩

theorem farArc (a : Arc A p q) (n : v ∉ A) :
    ∃ d > 0, ∀ z ∈ ball v d, ∀ u ∈ A, d ≤ dist u z := by
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp (a.cpt.isClosed.isOpen_compl.mem_nhds n)
  refine ⟨r/2,half_pos hr,fun z hz u hu ↦ le_of_not_gt fun e ↦ ?_⟩
  exact s (show u ∈ ball v r from (dist_triangle u z v).trans_lt
    (by have := mem_ball.mp hz; linarith)) hu

theorem sidesFar (j : JC J) (n : V ∈ 𝓝 v) :
    ∃ p q A B d, Arc A p q ∧ Arc B p q ∧ A ∩ B = {p,q} ∧ J = A ∪ B ∧ 0 < d ∧
      (A ⊆ V ∨ ∀ z ∈ ball v d, ∀ u ∈ A, d ≤ dist u z) ∧
      ∀ z ∈ ball v d, ∀ u ∈ B, d ≤ dist u z := by
  obtain ⟨p,q,A,B,a,b,i,e,h,k⟩ := j.sides n
  obtain ⟨d,hd,m⟩ := farArc b k
  rcases h with t|t
  · obtain ⟨r,hr,l⟩ := farArc a t
    exact ⟨p,q,A,B,min r d,a,b,i,e,lt_min hr hd,Or.inr (fun z hz x hx ↦
      (min_le_left _ _).trans (l z (ball_subset_ball (min_le_left _ _) hz) x hx)),
      fun z hz x hx ↦ (min_le_right _ _).trans (m z (ball_subset_ball (min_le_right _ _) hz) x hx)⟩
  exact ⟨p,q,A,B,d,a,b,i,e,hd,Or.inl t,m⟩

def Ringed (K W : Set E2) (z : E2) : Prop :=
  ∃ g : E2 → E2, Tile g ∧ g '' Disk ⊆ Disk ∩ W ∧ g '' Core ⊆ Core ∧
    g '' Rim ⊆ K ∧ z ∈ g '' Core

theorem Flat.barrier (F : Flat) (m : v ∈ Disk) (o : IsOpen W) (n : v ∈ W) :
    ∃ p ∈ Disk ∩ W, ∃ q ∈ Disk ∩ W, ∃ V ∈ 𝓝 v,
      ∀ K : Set E2, IsClosed K → K ⊆ Disk → p ∈ K → q ∈ K → Rim ∩ W ⊆ K →
      (∀ z ∈ K ∩ W, Hub K z) → ∃ G, Gaps K (Disk ∩ W) G ∧
        ∀ z ∈ V ∩ Core, z ∉ K ∪ ⋃₀ G → Ringed (K ∪ ⋃₀ G) W z := by
  obtain ⟨t,tv,tw⟩ := tiny (o.mem_nhds n)
  have tn : t '' Core ∈ 𝓝 v :=
    (t.isOpenMap _ isOpen_ball).mem_nhds ⟨0,mem_ball_self one_pos,tv⟩
  obtain ⟨h,c⟩ := clip m tn
  obtain ⟨r,rs⟩ := ((isCompact_closedBall (0:E2) 1).union
    ((isCompact_closedBall (0:E2) 1).image t.continuous)).isBounded.subset_ball 0
  obtain ⟨θ,s,w,-,P⟩ := F.pl (show 0 < max r 1 from one_pos.trans_le (le_max_right _ _))
  have u := rs.trans (ball_subset_ball (le_max_left r 1))
  have du : Disk ⊆ ball 0 (max r 1) := subset_union_left.trans u
  have tu : t '' Disk ⊆ ball 0 (max r 1) := subset_union_right.trans u
  have ds : h '' Rim ⊆ Disk ∩ t '' Core := image_subset_iff.mpr fun _ x ↦
    ⟨c.cl (sphere_subset_closedBall x),c.small (sphere_subset_closedBall x)⟩
  have dw : Disk ∩ t '' Core ⊆ Disk ∩ W := inter_subset_inter_right _
    ((image_mono ball_subset_closedBall).trans (image_subset_iff.mpr tw))
  have j : JC (h '' Rim) := Bd.jc (show JC Rim from ⟨_,_,sqJ one_pos⟩)
    ⟨h.continuous.continuousOn,h.injective.injOn,rfl⟩
  obtain ⟨p,q,A,B,d,a,b,i,e,hd,sa,sb⟩ := sidesFar j c.rev
  rw [e] at ds
  have mp := ds (Or.inl a.l)
  have mq := ds (Or.inl a.r)
  refine ⟨p,dw mp,q,dw mq,ball v d ∩ {z | (z ∈ Disk → h.symm z ∈ Disk) ∧ (z ∈ Core → h.symm z ∈ Core)},inter_mem (ball_mem_nhds _ hd) c.rev,
    fun K k kd x y kr hk ↦ ?_⟩
  have ck : IsCompact ((A ∪ B) ∩ K) := (a.cpt.union b.cpt).inter_right k
  obtain ⟨M,l,ms,sm⟩ := lumpCover ck (t.isOpenMap _ isOpen_ball)
    (inter_subset_left.trans (ds.trans inter_subset_right)) inter_subset_right
    (fun z hz ↦ hk z ⟨hz.2,(dw (ds hz.1)).2⟩)
  have md : M ⊆ Disk := by
    exact sm.trans (inter_subset_left.trans kd)
  have sa' : A ⊆ M ∨ ∀ z ∈ ball v d, ∀ u ∈ A, d ≤ dist u z := by
    refine sa.imp_left fun r z hz ↦ ms ⟨Or.inl hz,kr ⟨sqR.mpr ⟨(ds (Or.inl hz)).1,?_⟩,
      (dw (ds (Or.inl hz))).2⟩⟩
    intro zc
    obtain ⟨y,hy,ey⟩ := (show z ∈ h '' Rim by rw [e]; exact Or.inl hz)
    have cy := (r hz).2 zc
    rw [← ey,h.symm_apply_apply] at cy
    exact (sqR.mp hy).2 cy
  obtain ⟨G,g,r⟩ := P.fence l (md.trans du) a b i (ms ⟨Or.inl a.l,x⟩) (ms ⟨Or.inl a.r,y⟩)
    (ds.trans (inter_subset_left.trans du)) hd sa' (Or.inr sb)
  have mk : M ⊆ K := sm.trans inter_subset_left
  have ge : ∀ E ∈ G, E ∩ K = E ∩ M := by
    intro E hE
    exact Subset.antisymm (fun z h ↦ ⟨h.1,ms ⟨g.sub ⟨E,hE,h.1⟩,h.2⟩⟩)
      (inter_subset_inter_right _ mk)
  refine ⟨G,⟨g.fin,?_,fun E he D hd ne ↦ (g.dis E he D hd ne).mono
    (fun z hz ↦ show z ∈ _ \ M from ⟨hz.1,fun i ↦ hz.2 (mk i)⟩) (fun z hz ↦ show z ∈ _ \ M from ⟨hz.1,fun i ↦ hz.2 (mk i)⟩)⟩,?_⟩
  · intro E he
    obtain ⟨u,mu,y,my,h,s,i⟩ := g.edge E he
    exact ⟨u,mk mu,y,mk my,h,s.trans (ds.trans dw),(ge _ he).trans i⟩
  rintro z ⟨⟨zd,zr⟩,zc⟩ zn
  have zi : z ∈ Inn w (A ∪ B) := by
    rw [← e]
    exact P.diskIn ((image_subset_iff.mpr c.cl).trans du)
      ⟨_,zr.2 zc,h.apply_symm_apply z⟩
  obtain ⟨J,sj,j,hz⟩ := r z zd zi (fun l ↦ zn (union_subset_union_left _ mk l))
  have jd := P.inside (h := Homeomorph.refl E2)
    (by simpa using du) (J := J) (by simpa using sj.trans (union_subset md (g.sub.trans
      (ds.trans inter_subset_left))))
  change cI w J ⊆ id '' Disk at jd
  rw [image_id] at jd
  have jt := P.inside tu (sj.trans (union_subset (sm.trans inter_subset_right)
    (g.sub.trans (ds.trans inter_subset_right)) |>.trans (image_mono ball_subset_closedBall)))
  obtain ⟨f,bf,h,fr,fc⟩ := F.fill P j (jd.trans du)
  have cc : Inn w J ⊆ Core := by
    have t := interior_maximal (subset_union_left.trans jd) (P.innO j.cpt)
    rwa [interior_closedBall _ one_ne_zero] at t
  refine ⟨f,h,?_,fc.symm ▸ cc,fr.symm ▸ sj.trans (union_subset_union_left _ mk),fc.symm ▸ hz⟩
  rw [bf.2.2]
  exact subset_inter jd (jt.trans (image_subset_iff.mpr tw))

section
variable {X : Type} [MetricSpace X] {f : E2 → X} {L : Set X} {G : Set (Set E2)}

theorem Arc.loop (a : Arc A p q) (c : ContinuousOn f A) (i : InjOn f (A \ f ⁻¹' L))
    (s : A ∩ f ⁻¹' L = {p,q}) : Net (f '' A) := by
  obtain ⟨x,xp,xq,C,D,b,d,e,u,-⟩ := a.near one_pos
  have ca : C ⊆ A := e ▸ subset_union_left
  have da : D ⊆ A := e ▸ subset_union_right
  have bc : ∀ y ∈ C, f y ∈ L → y = p := by
    intro y hy m
    exact (show y ∈ ({p,q} : Set E2) from s ▸ ⟨ca hy,m⟩).resolve_right
      fun r ↦ xq (show q ∈ ({x} : Set E2) from u ▸ ⟨r ▸ hy,d.r⟩).symm
  have bd : ∀ y ∈ D, f y ∈ L → y = q := by
    intro y hy m
    exact (show y ∈ ({p,q} : Set E2) from s ▸ ⟨da hy,m⟩).resolve_left
      fun r ↦ xp (show p ∈ ({x} : Set E2) from u ▸ ⟨b.l,r ▸ hy⟩).symm
  have ci : InjOn f C := by
    intro y hy z hz r
    by_cases h : f y ∈ L
    · exact (bc _ hy h).trans (bc _ hz (r ▸ h)).symm
    exact i ⟨ca hy,h⟩ ⟨ca hz,fun t ↦ h (r.symm ▸ t)⟩ r
  have di : InjOn f D := by
    intro y hy z hz r
    by_cases h : f y ∈ L
    · exact (bd _ hy h).trans (bd _ hz (r ▸ h)).symm
    exact i ⟨da hy,h⟩ ⟨da hz,fun t ↦ h (r.symm ▸ t)⟩ r
  rw [← e,image_union]
  refine (b.img (c.mono ca) ci).net.join (d.img (c.mono da) di).net
    (((finite_singleton (f p)).insert (f x)).subset ?_)
  rintro _ ⟨⟨y,hy,rfl⟩,z,hz,r⟩
  by_cases h : f y ∈ L
  · exact Or.inr (congrArg f (bc _ hy h))
  have l := i ⟨da hz,fun t ↦ h (r ▸ t)⟩ ⟨ca hy,h⟩ r
  exact Or.inl (congrArg f (show y ∈ ({x} : Set E2) from u ▸ ⟨hy,l ▸ hz⟩))

theorem Gaps.project (g : Gaps (Disk ∩ f ⁻¹' L) A G) (n : Net L)
    (c : ContinuousOn f Disk) (i : InjOn f (A \ f ⁻¹' L)) (s : A ⊆ Disk) :
    Net (L ∪ f '' ⋃₀ G) := by
  rw [sUnion_eq_biUnion,image_iUnion₂]
  apply n.aug g.fin
  · intro E h
    obtain ⟨x,_,y,_,a,t,e⟩ := g.edge _ h
    exact a.loop (L := L) (c.mono (t.trans s)) (i.mono (fun z hz ↦ show z ∈ A \ f ⁻¹' L from ⟨t hz.1,hz.2⟩))
      (by rwa [← inter_assoc,inter_eq_left.mpr (t.trans s)] at e)
  · intro E h
    obtain ⟨x,_,y,_,a,t,e⟩ := g.edge _ h
    refine (((finite_singleton y).insert x).image f).subset ?_
    rintro _ ⟨m,z,hz,rfl⟩
    exact ⟨z,e ▸ (⟨hz,t.trans s hz,m⟩ : z ∈ E ∩ (Disk ∩ f ⁻¹' L)),rfl⟩
  intro E h D d ne
  obtain ⟨x,_,y,_,a,t,e⟩ := g.edge _ h
  refine (((finite_singleton y).insert x).image f).subset ?_
  rintro _ ⟨⟨z,hz,rfl⟩,u,hu,r⟩
  by_cases m : f z ∈ L
  · exact ⟨z,e ▸ (⟨hz,t.trans s hz,m⟩ : z ∈ E ∩ (Disk ∩ f ⁻¹' L)),rfl⟩
  have l := i ⟨g.sub ⟨D,d,hu⟩,fun a ↦ m (r ▸ a)⟩ ⟨t hz,m⟩ r
  exact (disjoint_left.mp (g.dis E h D d ne)
    ⟨hz,fun a ↦ m a.2⟩ ⟨l ▸ hu,fun a ↦ m a.2⟩).elim

end
end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {B S K O L T : Set X} {x y : X}

def Covered (L : Set X) (y : X) : Prop :=
  ∃ f : E2 → X, ∃ B ⊆ L, Net B ∧ Sheet f B ∧ f '' Rim ⊆ L ∧ y ∈ f '' Core

theorem Covered.mono (h : Covered K y) (s : K ⊆ L) : Covered L y := by
  obtain ⟨f,B,b,n,d,r,c⟩ := h
  exact ⟨f,B,b.trans s,n,d,r.trans s,c⟩

def Improve (S O T : Set X) : Prop :=
  ∀ K : Set X, Net K → S ⊆ K → ∃ L, Net L ∧ K ⊆ L ∧ L ⊆ K ∪ O ∧
    ∀ y ∈ T, y ∈ L ∨ Covered L y

theorem Improve.empty : Improve S O ∅ :=
  fun K k _ ↦ ⟨K,k,Subset.rfl,subset_union_left,by simp⟩

theorem Improve.sub (h : Improve S O K) (s : T ⊆ K) : Improve S O T := by
  intro M m b
  obtain ⟨L,n,i,r,c⟩ := h M m b
  exact ⟨L,n,i,r,fun y a ↦ c y (s a)⟩

theorem Improve.union (h : Improve S O K) (g : Improve S O T) : Improve S O (K ∪ T) := by
  intro M m b
  obtain ⟨L,n,i,r,c⟩ := h M m b
  obtain ⟨N,p,j,t,d⟩ := g L n (b.trans i)
  refine ⟨N,p,i.trans j,t.trans (union_subset r subset_union_right),?_⟩
  rintro y (a|a)
  · exact (c _ a).imp (fun u ↦ j u) (fun u ↦ u.mono j)
  · exact d _ a

theorem Improve.finite {ι : Type} {I : Set ι} (e : I.Finite) {V : ι → Set X}
    (h : ∀ i ∈ I, Improve S O (V i)) : Improve S O (⋃ i ∈ I, V i) := by
  classical
  induction I, e using Set.Finite.induction_on with
  | empty => simpa using (empty (S := S) (O := O))
  | @insert a I ha hi ih =>
    rw [biUnion_insert]
    exact (h _ (mem_insert _ _)).union (ih fun i u ↦ h i (mem_insert_of_mem _ u))

variable {f : E2 → X} {v : E2}

theorem Sheet.comp (h : Sheet f B) {g : E2 → E2} (a : Tile g)
    (s : g '' Disk ⊆ Disk) (t : g '' Core ⊆ Core) : Sheet (f ∘ g) B := by
  refine ⟨h.cont.comp a.cont (image_subset_iff.mp s),?_,?_,?_,?_⟩
  · intro z
    refine ((h.fib z).biUnion fun y _ ↦ a.fib y).subset ?_
    rintro u ⟨hu,e⟩
    exact mem_biUnion ⟨s (mem_image_of_mem _ hu),e⟩ ⟨hu,rfl⟩
  · refine (h.rare.biUnion fun y _ ↦ a.fib y).subset ?_
    rintro u ⟨hu,e⟩
    exact mem_biUnion ⟨t (mem_image_of_mem _ hu),e⟩ ⟨ball_subset_closedBall hu,rfl⟩
  · intro V u o
    rw [image_comp]
    exact h.op _ ((image_mono u).trans t) (a.op V u o)
  · intro u m w n e
    exact a.inj m.1 n.1 (h.inj ⟨t (mem_image_of_mem _ m.1),m.2⟩
      ⟨t (mem_image_of_mem _ n.1),n.2⟩ e)

theorem Sheet.point (F : Flat) (h : Sheet f B) (b : Net B) (m : v ∈ Disk)
    (o : O ∈ 𝓝 (f v)) (r : ∀ᶠ z in 𝓝 v, z ∈ Rim → f z ∈ B) :
    ∃ V ∈ 𝓝 v, Improve B O (f '' (V ∩ Core)) := by
  have j := eventually_nhdsWithin_iff.mp ((h.cont v m).eventually
    (eventually_mem_set.mpr o))
  obtain ⟨W,s,w,a⟩ := _root_.mem_nhds_iff.mp (inter_mem j r)
  obtain ⟨p,mp,q,mq,V,d,t⟩ := F.barrier m w a
  refine ⟨V,d,?_⟩
  intro K k u
  let L := insert (f p) (insert (f q) K)
  have n : Net L := (k.ins _).ins _
  have kl : K ⊆ L := (subset_insert _ _).trans (subset_insert _ _)
  have bl := u.trans kl
  have lo : L ⊆ K ∪ O := insert_subset (Or.inr ((s mp.2).1 mp.1))
    (insert_subset (Or.inr ((s mq.2).1 mq.1)) subset_union_left)
  have l : IsClosed (Disk ∩ f ⁻¹' L) :=
    h.cont.preimage_isClosed_of_isClosed isClosed_closedBall n.closed
  have rw' : Rim ∩ W ⊆ Disk ∩ f ⁻¹' L :=
    fun _ z ↦ ⟨sphere_subset_closedBall z.1,bl ((s z.2).2 z.1)⟩
  obtain ⟨G,e,c⟩ := t _ l inter_subset_left ⟨mp.1,mem_insert _ _⟩
    ⟨mq.1,mem_insert_of_mem _ (mem_insert _ _)⟩ rw'
    (fun z hz ↦ h.pull hz.1.1 (by
      filter_upwards [w.mem_nhds hz.2] with u hu
      exact (s hu).2) n b bl hz.1.2)
  have i : (Disk ∩ W) \ f ⁻¹' L ⊆ Core \ f ⁻¹' B := by
    rintro z ⟨⟨m,w⟩,l⟩
    exact ⟨by_contra fun d ↦ l (rw' ⟨sqR.mpr ⟨m,d⟩,w⟩).2,fun y ↦ l (bl y)⟩
  refine ⟨_,e.project n h.cont (h.inj.mono i) inter_subset_left,
    kl.trans subset_union_left,union_subset lo ?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact Or.inr ((s (e.sub hz).2).1 (e.sub hz).1)
  rintro _ ⟨z,hz,rfl⟩
  by_cases a : z ∈ (Disk ∩ f ⁻¹' L) ∪ ⋃₀ G
  · exact Or.inl (a.imp (fun l ↦ l.2) (fun d ↦ mem_image_of_mem _ d))
  obtain ⟨g,ag,sg,tg,r,zg⟩ := c _ hz a
  refine Or.inr ⟨f ∘ g,B,bl.trans subset_union_left,b,
    h.comp ag (sg.trans inter_subset_left) tg,?_,?_⟩
  · rw [image_comp]
    rintro _ ⟨y,m,rfl⟩
    exact (r m).imp (fun l ↦ l.2) (fun d ↦ mem_image_of_mem _ d)
  rw [image_comp]
  exact mem_image_of_mem _ zg

theorem Patch.improve (F : Flat) (h : Patch B x f) (b : Net B) (o : O ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, Improve B O (V ∩ f '' Core) := by
  classical
  let Z := Disk ∩ f ⁻¹' {x}
  have i : Z.Finite := h.2.1 x
  have j (v : Z) : ∃ V ∈ 𝓝 v.val, Improve B O (f '' (V ∩ Core)) := by
    have e : f v.val = x := v.property.2
    refine (sheet_of_patch h).point F b v.property.1 (e ▸ o) ?_
    have t : Tendsto f (𝓝[Disk] v.val) (𝓝 x) := e ▸ h.1 v.val v.property.1
    filter_upwards [eventually_nhdsWithin_iff.mp (t.eventually h.2.2.2.1)] with z a m
    exact a (sphere_subset_closedBall m) (mem_image_of_mem _ m)
  choose W u a using j
  have : Finite Z := i
  let D := ⋃ v : Z, interior (W v)
  have d : IsOpen D := isOpen_iUnion fun _ ↦ isOpen_interior
  have c := ((isCompact_closedBall (0:E2) 1).diff d).image_of_continuousOn
    (h.1.mono sdiff_subset)
  have n : x ∉ f '' (Disk \ D) := by
    rintro ⟨z,⟨m,r⟩,e⟩
    exact r (mem_iUnion.mpr ⟨⟨z,m,e⟩,mem_interior_iff_mem_nhds.mpr (u ⟨z,m,e⟩)⟩)
  refine ⟨_,c.isClosed.isOpen_compl.mem_nhds n,
    (Improve.finite (finite_univ (α := Z)) (V := fun v ↦ f '' (W v ∩ Core))
      (fun v _ ↦ a v)).sub ?_⟩
  rintro _ ⟨k,z,m,rfl⟩
  have p : z ∈ D := by_contra fun g ↦ k ⟨z,⟨ball_subset_closedBall m,g⟩,rfl⟩
  obtain ⟨v,s⟩ := mem_iUnion.mp p
  exact mem_biUnion (mem_univ v) ⟨z,⟨interior_subset s,m⟩,rfl⟩

def Book (S : Set X) (x : X) : Prop :=
  ∃ L : Set (E2 → X), L.Finite ∧ (∀ f ∈ L, Patch (insert x S) x f) ∧
    insert x S ∪ (⋃ f ∈ L, f '' Core) ∈ 𝓝 x

theorem Book.improve (F : Flat) (h : Book S x) (n : Net S) (o : O ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, Improve S O V := by
  classical
  obtain ⟨L,l,e,c⟩ := h
  have i : Finite L := l
  choose W u a using fun f : L ↦ (e _ f.2).improve F (n.ins x) o
  have d : (⋂ f : L, W f) ∈ 𝓝 x := iInter_mem.mpr u
  refine ⟨_,inter_mem c d,?_⟩
  intro K k s
  have p := Improve.finite (finite_univ (α := L)) (V := fun f ↦ W f ∩ f.val '' Core)
    (fun f _ ↦ a f)
  obtain ⟨M,m,t,r,b⟩ := p _ (k.ins x) (insert_subset_insert s)
  refine ⟨M,m,(subset_insert _ _).trans t,
    r.trans (union_subset (insert_subset (Or.inr (mem_of_mem_nhds o)) subset_union_left)
      subset_union_right),?_⟩
  rintro y ⟨h,j⟩
  rcases h with g|g
  · exact Or.inl (t (insert_subset_insert s g))
  obtain ⟨f,i,yf⟩ := mem_iUnion₂.mp g
  exact b y (mem_biUnion (mem_univ (⟨f,i⟩ : L)) ⟨mem_iInter.mp j _,yf⟩)

theorem Book.layer (F : Flat) (h : ∀ x, Book S x) (n : Net S)
    (c : IsCompact T) (o : IsOpen O) (s : T ⊆ O) : Improve S O T := by
  refine c.induction_on (p := Improve S O) Improve.empty
    (fun _ _ t u ↦ u.sub t) (fun _ _ a b ↦ a.union b) ?_
  intro x hx
  obtain ⟨V,v,i⟩ := (h x).improve F n (o.mem_nhds (s hx))
  exact ⟨V,mem_nhdsWithin_of_mem_nhds v,i⟩

theorem Book.lc (h : ∀ x, Book S x) (n : Net S) : LocallyCompactSpace X := by
  have : WeaklyLocallyCompactSpace X := by
    constructor
    intro x
    obtain ⟨L,l,a,d⟩ := h x
    obtain ⟨R,b,t,u⟩ := ((n.ins x).hub _ (mem_insert x S)).cut univ_mem
    have m := (Lump.pt x).add b.1 (fun A i ↦ (b.2.1 _ i).choose_spec.lump)
    have k : IsCompact (⋃ f ∈ L, f '' Disk) :=
      l.isCompact_biUnion fun f g ↦
        (isCompact_closedBall _ _).image_of_continuousOn (a _ g).1
    refine ⟨_,m.c.union k,?_⟩
    filter_upwards [d,u] with y hy e
    rcases hy with hy|hy
    · exact Or.inl (e hy)
    obtain ⟨f,i,z,s,rfl⟩ := mem_iUnion₂.mp hy
    exact Or.inr (mem_biUnion i (mem_image_of_mem _ (ball_subset_closedBall s)))
  infer_instance

end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {B S K O L T : Set X} {x y : X}

theorem netLocal (h : ∀ x : X, ∃ L, Net L ∧ ∀ᶠ y in 𝓝 x, y ∈ K ↔ y ∈ L) :
    Net K := by
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨L,n,e⟩ := h x
    filter_upwards [e,n.closed.isOpen_compl.mem_nhds (mt e.self_of_nhds.mpr hx)]
      with y ey m using mt ey.mp m
  intro x hx
  obtain ⟨L,n,e⟩ := h x
  exact (n.hub _ (e.self_of_nhds.mp hx)).change e

theorem layers (X : Type) [MetricSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] :
    ∃ T O : ℕ → Set X, (∀ n, IsCompact (T n) ∧ IsOpen (O n) ∧ T n ⊆ O n) ∧
      (∀ x : X, ∃ n, x ∈ T n) ∧ ∀ x : X, ∃ N : ℕ,
        ∀ᶠ y in 𝓝 x, ∀ n ≥ N, y ∉ O n := by
  let C := CompactExhaustion.choice X
  let D := C.shiftr.shiftr
  let T (n : ℕ) := D (n+2) \ interior (D (n+1))
  refine ⟨T,fun n ↦ (D n)ᶜ,fun n ↦ ⟨(D.isCompact _).diff isOpen_interior,
    (D.isCompact _).isClosed.isOpen_compl,fun _ s m ↦ s.2 (D.subset_interior_succ n m)⟩,
    fun x ↦ ⟨C.find x,C.mem_find x,fun h ↦ ?_⟩,fun x ↦ ?_⟩
  · have u := D.mem_iff_find_le.mp (interior_subset h)
    simp [D] at u
  obtain ⟨n,h⟩ := D.exists_mem_nhds x
  exact ⟨n,Eventually.mono (eventually_mem_set.mpr h)
    fun y hy i hi s ↦ s (D.subset hi hy)⟩

theorem Book.global [SecondCountableTopology X] (F : Flat) (h : ∀ x, Book S x)
    (n : Net S) : ∃ K, Net K ∧ S ⊆ K ∧ ∀ y ∉ K, Covered K y := by
  classical
  have := Book.lc h n
  obtain ⟨T,O,l,r,v⟩ := layers X
  let A := {K : Set X // Net K ∧ S ⊆ K}
  have e : ∀ (i : ℕ) (K : A), ∃ L : A, K.val ⊆ L.val ∧ L.val ⊆ K.val ∪ O i ∧
      ∀ y ∈ T i, y ∈ L.val ∨ Covered L.val y := by
    intro i K
    obtain ⟨L,d,b,s,t⟩ := Book.layer F h n (l i).1 (l i).2.1 (l i).2.2
      _ K.2.1 K.2.2
    exact ⟨⟨L,d,K.2.2.trans b⟩,b,s,t⟩
  choose f g u w using e
  let p : ℕ → A := Nat.rec ⟨S,n,Subset.rfl⟩ f
  let k (i : ℕ) := (p i).val
  have m : Monotone k := monotone_nat_of_le_succ fun i ↦ g i (p i)
  have sub (i : ℕ) : k i ⊆ ⋃ j, k j := subset_iUnion k i
  refine ⟨⋃ i, k i,netLocal ?_,(p 0).2.2.trans (sub 0),?_⟩
  · intro x
    obtain ⟨N,t⟩ := v x
    refine ⟨k N,(p N).2.1,?_⟩
    filter_upwards [t] with y ty
    refine ⟨fun hy ↦ ?_,fun a ↦ sub N a⟩
    obtain ⟨i,b⟩ := mem_iUnion.mp hy
    induction i with
    | zero => exact m (Nat.zero_le _) b
    | succ i ih =>
      rcases lt_or_ge i N with a|a
      · exact m a b
      exact ih ((u i (p i) b).resolve_right (ty _ a))
  intro y hy
  obtain ⟨i,hi⟩ := r y
  exact ((w i (p i) y hi).resolve_left fun a ↦ hy (sub (i+1) a)).mono (sub (i+1))

def Sparse (V : Set X) : Prop := ∀ x, ∃ U ∈ 𝓝 x, (V ∩ U).Finite

theorem Sparse.fin (h : Sparse K) (c : IsCompact T) : (K ∩ T).Finite := by
  refine c.induction_on (p := fun V ↦ (K ∩ V).Finite) (by simp)
    (fun _ _ s u ↦ u.subset (inter_subset_inter_right _ s))
    (fun A B a b ↦ by rw [inter_union_distrib_left]; exact a.union b) ?_
  intro x _
  obtain ⟨U,m,u⟩ := h x
  exact ⟨U,mem_nhdsWithin_of_mem_nhds m,u⟩

theorem Sparse.iso (h : Sparse K) (x : X) : ∀ᶠ y in 𝓝 x, y ∈ K → y = x := by
  obtain ⟨U,m,u⟩ := h x
  filter_upwards [m,(u.diff (t := {x})).isClosed.isOpen_compl.mem_nhds
    (show x ∉ ((K ∩ U) \ {x}) from fun e ↦ e.2 rfl)] with y hy d a
  exact by_contra fun n ↦ d ⟨⟨a,hy⟩,n⟩

theorem Sparse.closed (h : Sparse K) : IsClosed K := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [h.iso x] with y e u using hx (e u ▸ u)

def Rail (K A : Set X) (x y : X) : Prop :=
  Arc A x y ∧ A ⊆ K ∧ ∀ z ∈ A \ {x,y}, ∀ᶠ w in 𝓝 z, w ∈ K → w ∈ A

def Posts (K V : Set X) (z : X) : Prop :=
  z ∈ V ∨ ∃ A x y, Rail K A x y ∧ x ∈ V ∧ y ∈ V ∧ z ∈ A \ {x,y}

theorem Posts.mono (h : Posts K T x) (s : T ⊆ O) : Posts K O x := by
  rcases h with m|⟨A,a,b,r,l,t,u⟩
  · exact Or.inl (s m)
  exact Or.inr ⟨A,a,b,r,s l,s t,u⟩

theorem Hub.posts (h : Hub K x) (m : x ∈ K) (o : O ∈ 𝓝 x) :
    ∃ V ⊆ K ∩ O, V.Finite ∧ ∀ᶠ z in 𝓝 x, z ∈ K → Posts K V z := by
  classical
  obtain ⟨R,d,s,e⟩ := h.cut o
  have : Finite R := d.1
  obtain ⟨r,hr,w⟩ := Metric.mem_nhds_iff.mp (show {z | z ∈ K → z = x ∨ z ∈ ⋃₀ R} ∈ 𝓝 x from e)
  have i : ∀ A : R, ∃ y ∈ K ∩ O, ∃ D, Rail K D x y ∧
      ∀ᶠ z in 𝓝 x, z ∈ A.val → z ∈ D := by
    intro A
    obtain ⟨p,a⟩ := d.2.1 _ A.2
    obtain ⟨y,ny,_,D,C,b,c,u,t,l⟩ := a.near hr
    have sd : D ⊆ A.val := u ▸ subset_union_left
    have sub : D ⊆ K ∩ O := fun z hz ↦ s ⟨_,A.2,sd hz⟩
    have nc : x ∉ C := fun h ↦ b.ne (t.subset ⟨b.l,h⟩)
    refine ⟨y,sub b.r,D,⟨b,sub.trans inter_subset_left,?_⟩,?_⟩
    · rintro z ⟨m,n⟩
      have rest : z ∉ ⋃₀ (R \ {A.val}) := by
        rintro ⟨E,he,ze⟩
        exact n (Or.inl (d.2.2 _ he.1 _ A.2 he.2 ⟨ze,sd m⟩))
      have zc : z ∉ C := fun a ↦ n (Or.inr (t.subset ⟨m,a⟩))
      filter_upwards [isOpen_ball.mem_nhds (l m),(d.rest A).isOpen_compl.mem_nhds rest,
        c.cpt.isClosed.isOpen_compl.mem_nhds zc] with v hv r' vc vk
      rcases w hv vk with g|⟨E,he,ve⟩
      · exact g.symm ▸ b.l
      have : E = A.val := by_contra fun h ↦ r' ⟨_,⟨he,h⟩,ve⟩
      exact (u.symm.subset (this ▸ ve)).resolve_right vc
    filter_upwards [c.cpt.isClosed.isOpen_compl.mem_nhds nc] with z hz a
    exact (u.symm.subset a).resolve_right hz
  choose y l D a t using i
  refine ⟨insert x (range y),insert_subset ⟨m,mem_of_mem_nhds o⟩ (range_subset_iff.mpr l),
    (finite_range y).insert x,?_⟩
  filter_upwards [e,eventually_all.mpr t] with z hz u zk
  rcases hz zk with rfl|⟨E,he,ze⟩
  · exact Or.inl (mem_insert _ _)
  let i : R := ⟨E,he⟩
  have yi := mem_insert_of_mem x (mem_range_self i (f := y))
  by_cases zy : z = y i
  · exact Or.inl (zy.symm ▸ yi)
  by_cases zx : z = x
  · exact Or.inl (mem_insert_iff.mpr (Or.inl zx))
  exact Or.inr ⟨_,_,_,a i,mem_insert _ _,yi,u i ze,by simp [zx,zy]⟩

theorem Net.posts [SecondCountableTopology X] [LocallyCompactSpace X] (h : Net K) :
    ∃ V ⊆ K, Sparse V ∧ ∀ x ∈ K, Posts K V x := by
  classical
  obtain ⟨T,O,l,r,v⟩ := layers X
  have p (i : ℕ) : ∃ V ⊆ K ∩ O i, V.Finite ∧ ∀ x ∈ T i ∩ K, Posts K V x := by
    refine ((l i).1.inter_right h.closed).induction_on
      (p := fun A ↦ ∃ V ⊆ K ∩ O i, V.Finite ∧ ∀ x ∈ A, Posts K V x)
      ⟨∅,empty_subset _,finite_empty,by simp⟩
      (fun _ _ s ⟨V,a,b,c⟩ ↦ ⟨V,a,b,fun x m ↦ c x (s m)⟩) ?_ ?_
    · rintro A D ⟨V,a,b,c⟩ ⟨W,u,t,d⟩
      exact ⟨_,union_subset a u,b.union t,fun x m ↦ m.elim
        (fun z ↦ (c x z).mono subset_union_left) (fun z ↦ (d x z).mono subset_union_right)⟩
    intro x hx
    obtain ⟨V,a,b,c⟩ := (h.hub _ hx.2).posts hx.2 ((l i).2.1.mem_nhds ((l i).2.2 hx.1))
    exact ⟨_,inter_mem (mem_nhdsWithin_of_mem_nhds c) self_mem_nhdsWithin,
      V,a,b,fun y m ↦ m.1 m.2.2⟩
  choose V s f c using p
  refine ⟨⋃ i, V i,iUnion_subset fun i ↦ (s i).trans inter_subset_left,?_,?_⟩
  · intro x
    obtain ⟨N,t⟩ := v x
    refine ⟨_,t,((finite_Iio N).biUnion fun i _ ↦ f i).subset ?_⟩
    rintro y ⟨m,e⟩
    obtain ⟨i,u⟩ := mem_iUnion.mp m
    exact mem_biUnion (lt_of_not_ge fun l ↦ e i l (s i u).2) u
  intro x hx
  obtain ⟨i,m⟩ := r x
  exact (c i x ⟨m,hx⟩).mono (subset_iUnion V i)

end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {A S C D V K : Set X} {x y z : X}

def Regions (S : Set X) : Set (Set X) :=
  {C | ∃ x ∈ S, connectedComponentIn S x = C}

theorem region (m : x ∈ S) : connectedComponentIn S x ∈ Regions S := ⟨x,m,rfl⟩

theorem Regions.sub (c : C ∈ Regions S) : C ⊆ S := by
  obtain ⟨x,_,rfl⟩ := c
  exact connectedComponentIn_subset _ _

theorem Regions.pt (c : C ∈ Regions S) : C.Nonempty := by
  obtain ⟨x,m,rfl⟩ := c
  exact ⟨x,mem_connectedComponentIn m⟩

theorem Regions.pre (c : C ∈ Regions S) : IsPreconnected C := by
  obtain ⟨x,_,rfl⟩ := c
  exact isPreconnected_connectedComponentIn

theorem Regions.eq (c : C ∈ Regions S) (m : x ∈ C) : C = connectedComponentIn S x := by
  obtain ⟨y,_,rfl⟩ := c
  exact connectedComponentIn_eq m

theorem Regions.disj (c : C ∈ Regions S) (d : D ∈ Regions S) (n : C ≠ D) :
    Disjoint C D :=
  Set.disjoint_left.mpr fun _ u v ↦ n ((Regions.eq c u).trans (Regions.eq d v).symm)

theorem Regions.inc (c : C ∈ Regions S) (d : IsPreconnected D) (s : D ⊆ S)
    (m : x ∈ C) (a : x ∈ D) : D ⊆ C :=
  (Regions.eq c m).symm ▸ d.subset_connectedComponentIn a s

theorem inClosed (c : IsPreconnected C) (m : x ∈ C) (a : x ∈ A) (cl : IsClosed A)
    (op : ∀ y ∈ C ∩ A, ∀ᶠ w in 𝓝 y, w ∈ C → w ∈ A) : C ⊆ A := by
  let U := interior {w | w ∈ C → w ∈ A}
  have h : ∀ y ∈ C, y ∈ A → y ∈ U := fun y u v ↦ mem_interior_iff_mem_nhds.mpr (op y ⟨u,v⟩)
  intro y hy
  by_contra n
  obtain ⟨z,p,u,v⟩ := c U Aᶜ isOpen_interior cl.isOpen_compl
    (fun z hz ↦ or_iff_not_imp_right.mpr fun w ↦ h z hz (not_not.mp w))
    ⟨x,m,h x m a⟩ ⟨y,hy,n⟩
  exact v (interior_subset u p)

def Pave (S : Set X) (x : X) : Prop :=
  ∃ T : Set (Set X), T.Finite ∧ (∀ A ∈ T, A ⊆ S ∧ IsPreconnected A) ∧
    ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ ⋃₀ T

theorem Regions.lf (h : ∀ x, Pave S x) :
    LocallyFinite (fun i : Regions S ↦ i.val) := by
  classical
  intro x
  obtain ⟨T,f,a,e⟩ := h x
  refine ⟨_,e,?_⟩
  let L (A : Set X) := {i : Regions S | (i.val ∩ A).Nonempty}
  have u : ∀ A ∈ T, (L A).Finite := by
    intro A ha
    apply Set.Subsingleton.finite
    rintro i ⟨p,hp,vp⟩ j ⟨q,hq,vq⟩
    have m := Regions.inc i.2 (a A ha).2 (a A ha).1 hp vp vq
    exact Subtype.ext ((Regions.eq i.2 m).trans (Regions.eq j.2 hq).symm)
  apply (f.biUnion u).subset
  rintro i ⟨y,m,l⟩
  obtain ⟨A,b,p⟩ := l (Regions.sub i.2 m)
  exact mem_biUnion b ⟨y,m,p⟩

theorem Net.edgeLF (k : Net K) (v : Sparse V) :
    LocallyFinite (fun c : Regions (K \ V) ↦ c.val) := by
  apply Regions.lf
  intro x
  by_cases m : x ∈ K
  · obtain ⟨T,t,s,e⟩ := (k.hub x m).cut (v.iso x)
    refine ⟨insert ({x} ∩ (K \ V)) ((fun A ↦ A \ {x}) '' T),
      (t.1.image _).insert _,?_,?_⟩
    · rintro _ (rfl|⟨A,a,rfl⟩)
      · exact ⟨inter_subset_right,(show ({x} ∩ (K \ V) : Set X).Subsingleton from fun _ a _ b ↦ Eq.trans a.1 (Eq.symm b.1)).isPreconnected⟩
      refine ⟨?_,(t.2.1 _ a).choose_spec.punc⟩
      rintro z ⟨u,n⟩
      obtain ⟨l,r⟩ := s ⟨_,a,u⟩
      exact ⟨l,fun h ↦ n (r h)⟩
    filter_upwards [e] with y u h
    by_cases n : y = x
    · exact ⟨_,mem_insert _ _,n,h⟩
    obtain ⟨A,a,l⟩ := (u h.1).resolve_left n
    exact ⟨_,mem_insert_of_mem _ (mem_image_of_mem _ a),l,n⟩
  refine ⟨∅,finite_empty,by simp,?_⟩
  filter_upwards [k.closed.isOpen_compl.mem_nhds m] with _ u h using (u h.1).elim

theorem Rail.split (r : Rail K A x y) (l : x ∈ V) (u : y ∈ V)
    (c : IsClosed V) (m : z ∈ A) (n : z ∉ V) :
    ∃ B p q, Rail K B p q ∧ p ∈ V ∧ q ∈ V ∧ z ∈ B ∧ B \ {p,q} ⊆ K \ V := by
  obtain ⟨⟨f,a,b,ab,h,i,rfl,rfl,rfl⟩,s,w⟩ := r
  obtain ⟨t,tb,rfl⟩ := m
  have a1 : a ∈ Icc a b := ⟨le_rfl,ab.le⟩
  have b1 : b ∈ Icc a b := ⟨ab.le,le_rfl⟩
  have t1 : IsCompact (Icc a b ∩ f ⁻¹' V) := isCompact_Icc.of_isClosed_subset
    (h.preimage_isClosed_of_isClosed isClosed_Icc c) inter_subset_left
  obtain ⟨p,⟨⟨pa,pv⟩,pt⟩,gp⟩ := (t1.inter_right isClosed_Iic).exists_isGreatest
    (show ((Icc a b ∩ f ⁻¹' V) ∩ Iic t).Nonempty from ⟨a,⟨a1,l⟩,tb.1⟩)
  obtain ⟨q,⟨⟨qb,qv⟩,tq⟩,gq⟩ := (t1.inter_right isClosed_Ici).exists_isLeast
    (show ((Icc a b ∩ f ⁻¹' V) ∩ Ici t).Nonempty from ⟨b,⟨b1,u⟩,tb.2⟩)
  change p ≤ t at pt
  change t ≤ q at tq
  have pq : p < q := (lt_of_le_of_ne pt (by rintro rfl; exact n pv)).trans_le tq
  have ss := (image_mono (f := f) (Icc_subset_Icc pa.1 qb.2)).trans s
  refine ⟨_,_,_,⟨sub_arc h i pa.1 pq qb.2,ss,?_⟩,pv,qv,⟨t,⟨pt,tq⟩,rfl⟩,?_⟩
  · rintro _ ⟨⟨z,hz,rfl⟩,ne⟩
    have zp : p < z := lt_of_le_of_ne hz.1 (by rintro rfl; exact ne (Or.inl rfl))
    have zq : z < q := lt_of_le_of_ne hz.2 (by rintro rfl; exact ne (Or.inr rfl))
    have za := pa.1.trans_lt zp
    have zb := zq.trans_le qb.2
    have zz : z ∈ Icc a b := ⟨za.le,zb.le⟩
    have l1 := (isCompact_Icc.image_of_continuousOn
      (h.mono (Icc_subset_Icc (le_refl a) pa.2))).isClosed
    have l2 := (isCompact_Icc.image_of_continuousOn
      (h.mono (Icc_subset_Icc qb.1 (le_refl b)))).isClosed
    have n1 : f z ∉ f '' Icc a p := by
      rintro ⟨j,hj,e⟩
      exact zp.not_ge ((i (Icc_subset_Icc le_rfl pa.2 hj) zz e) ▸ hj.2)
    have n2 : f z ∉ f '' Icc q b := by
      rintro ⟨j,hj,e⟩
      exact zq.not_ge ((i (Icc_subset_Icc qb.1 le_rfl hj) zz e) ▸ hj.1)
    have nz : f z ∉ ({f a,f b} : Set X) := by
      rintro (e|e)
      exacts [za.ne' (i zz a1 e),zb.ne (i zz b1 e)]
    filter_upwards [w _ ⟨⟨_,zz,rfl⟩,nz⟩,l1.isOpen_compl.mem_nhds n1,
      l2.isOpen_compl.mem_nhds n2] with y hy d e m
    obtain ⟨j,hj,rfl⟩ := hy m
    exact ⟨j,⟨le_of_not_ge fun u ↦ d ⟨j,⟨hj.1,u⟩,rfl⟩,
      le_of_not_ge fun u ↦ e ⟨j,⟨u,hj.2⟩,rfl⟩⟩,rfl⟩
  rintro _ ⟨⟨z,hz,rfl⟩,ne⟩
  refine ⟨ss ⟨_,hz,rfl⟩,fun a ↦ ?_⟩
  have zz := Icc_subset_Icc pa.1 qb.2 hz
  rcases le_total z t with o|o
  · exact ne (Or.inl (congrArg f (le_antisymm (gp ⟨⟨zz,a⟩,o⟩) hz.1)))
  exact ne (Or.inr (congrArg f (le_antisymm hz.2 (gq ⟨⟨zz,a⟩,o⟩))))

theorem edges (p : ∀ z ∈ K, Posts K V z) (v : Sparse V)
    (c : C ∈ Regions (K \ V)) : ∃ A x y, Arc A x y ∧ x ∈ V ∧ y ∈ V ∧ C = A \ {x,y} := by
  obtain ⟨z,m⟩ := Regions.pt c
  obtain ⟨l,n⟩ := Regions.sub c m
  obtain ⟨A,x,y,r,a,b,d⟩ := (p z l).resolve_left n
  obtain ⟨B,t,u,h,e,g,j,s⟩ := r.split a b v.closed d.1 n
  have o (w) (hw : w ∈ C) : w ∉ ({t,u} : Set X) := by
    rintro (rfl|rfl)
    exacts [(Regions.sub c hw).2 e,(Regions.sub c hw).2 g]
  refine ⟨_,_,_,h.1,e,g,Subset.antisymm ?_
    (Regions.inc c h.1.int.1 s m ⟨j,o z m⟩)⟩
  have b := inClosed (Regions.pre c) m j h.1.cpt.isClosed fun y hy ↦
    (h.2.2 _ ⟨hy.2,o y hy.1⟩).mono fun _ a d ↦ a (Regions.sub c d).1
  exact fun y hy ↦ ⟨b hy,o y hy⟩

end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {S K B : Set X} {x : X}
  {M W : Set E2} {f : E2 → X} {v : E2}

theorem Wedge.small {g : E2 → E2} (a : Wedge id M g) (h : W ∈ 𝓝 (0:E2)) :
    ∃ U ⊆ W \ M, IsPreconnected U ∧ ∀ᶠ y in 𝓝 (0:E2), y ∈ g '' Core → y ∈ U := by
  obtain ⟨z,m,e,u⟩ := a.vertex
  have t : Tendsto g (𝓝[Disk] z) (𝓝 0) := e ▸ a.cont z (sphere_subset_closedBall m)
  obtain ⟨r,p,s⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (t.eventually (show ∀ᶠ y in 𝓝 0, y ∈ W ∧ (y ∈ g '' Core → y ∉ M) from
      (eventually_mem_set.mpr h).and a.off)))
  refine ⟨g '' (Core ∩ ball z r),?_,?_,?_⟩
  · rintro _ ⟨w,⟨hw,b⟩,rfl⟩
    have k := s b (ball_subset_closedBall hw)
    exact ⟨k.1,k.2 (mem_image_of_mem _ hw)⟩
  · exact ((convex_ball (0:E2) 1).inter (convex_ball z r)).isPreconnected.image _
      (a.cont.mono (inter_subset_left.trans ball_subset_closedBall))
  have d := nearProj (isCompact_closedBall _ _) a.cont
    (fun w hw h ↦ u w hw (h.trans e)) (eventually_mem_set.mpr (ball_mem_nhds z p))
  rw [e] at d
  filter_upwards [d] with y hy
  rintro ⟨w,hw,rfl⟩
  exact ⟨w,⟨hw,hy w (ball_subset_closedBall hw) rfl⟩,rfl⟩

theorem Hub.planar (a : Hub M 0) (F : Flat) (h : W ∈ 𝓝 (0:E2)) : Pave (W \ M) 0 := by
  classical
  obtain ⟨K,k,u⟩ := a
  by_cases n : K.Nonempty
  · obtain ⟨A,ha⟩ := n
    have ev : ∀ᶠ y in 𝓝 0, y ∈ M ↔ y ∈ ⋃₀ K := by
      filter_upwards [u] with y e
      rw [e]
      exact or_iff_right_of_imp fun e ↦ e.symm ▸
        (show (0:E2) ∈ ⋃₀ K from ⟨A,ha,(k.2.1 _ ha).choose_spec.l⟩)
    by_cases l : ∃ B ∈ K, A ≠ B
    · obtain ⟨B,hb,n⟩ := l
      obtain ⟨w,r,T,h0,⟨L,hl,hj,hc⟩,ht,hf⟩ := Rays.sectors k F ha hb n
      have e := ev.mp (ht.mono fun z hz p ↦ p.trans hz)
      have j (J : L) : ∃ U ⊆ W \ M, IsPreconnected U ∧
          ∀ᶠ z in 𝓝 0, z ∈ Inn w J → z ∈ U := by
        have s := hj J J.2
        obtain ⟨g,b,t,m,i⟩ := hf _ s
        have a : Wedge id M g := by
          refine ⟨t,?_,?_,?_⟩
          · obtain ⟨v,hv,vz⟩ := m.symm.subset s.2.1
            exact ⟨v,hv,vz,fun z hz h ↦ b.2.1 hz (sphere_subset_closedBall hv)
              (h.trans vz.symm)⟩
          · rw [m]
            filter_upwards [e,ball_mem_nhds (0:E2) h0] with z hz b u
            exact hz.mpr ((s.2.2.1 u).resolve_left (mem_ball.mp b).ne)
          rw [i]
          filter_upwards [e] with z hz u using mt hz.mp (s.2.2.2 u).2
        rw [← i]; exact a.small h
      have : Finite L := hl
      choose d p c g using j
      refine ⟨range d,finite_range _,forall_mem_range.mpr fun i ↦ ⟨p i,c i⟩,?_⟩
      filter_upwards [e,ball_mem_nhds (0:E2) h0,eventually_all.mpr g] with z m b v w
      obtain ⟨J,i,s⟩ := hc z ⟨b,mt m.mpr w.2⟩
      exact ⟨_,mem_range_self (⟨J,i⟩ : L),v _ s⟩
    have t : ⋃₀ K = A := by
      refine Subset.antisymm (sUnion_subset fun B i ↦ ?_) (subset_sUnion_of_mem ha)
      exact (show A = B from by_contra fun n ↦ l ⟨B,i,n⟩).symm.subset
    rw [t] at ev
    obtain ⟨g,a,d⟩ := singleWedge (q := id) (S := M) F (k.2.1 A ha).choose_spec ev
    obtain ⟨U,p,c,m⟩ := a.small h
    refine ⟨{U},finite_singleton _,by simpa using And.intro p c,?_⟩
    filter_upwards [d,m] with y u i j using ⟨U,rfl,i (u j.2)⟩
  obtain ⟨r,p,s⟩ := Metric.mem_nhds_iff.mp (inter_mem h u)
  have d : ball (0:E2) r \ {0} ⊆ W \ M := by
    intro y hy
    exact ⟨(s hy.1).1,fun m ↦ by
      obtain ⟨A,i,_⟩ := (((s hy.1).2).mp m).resolve_left hy.2
      exact n ⟨A,i⟩⟩
  refine ⟨{ball 0 r \ {0}},finite_singleton _,by simpa using And.intro d (F.punct p),?_⟩
  filter_upwards [u,ball_mem_nhds (0:E2) p] with y e b i
  exact ⟨_,rfl,b,fun l ↦ i.2 (e.mpr (Or.inl l))⟩

theorem Hub.plane (a : Hub M v) (F : Flat) : Pave Mᶜ v := by
  let g := Homeomorph.addRight (-v)
  have gv : g v = 0 := add_neg_cancel v
  have gm {y : E2} {A : Set E2} : y ∈ g '' A ↔ g.symm y ∈ A := by
    refine ⟨?_,fun m ↦ ⟨_,m,g.apply_symm_apply _⟩⟩
    rintro ⟨z,m,rfl⟩
    rwa [g.symm_apply_apply]
  have h : Hub (g '' M) 0 := by
    obtain ⟨R,d,u⟩ := a
    refine ⟨(fun A ↦ g '' A) '' R,⟨d.1.image _,?_,?_⟩,?_⟩
    · rintro _ ⟨A,i,rfl⟩
      exact ⟨_,gv ▸ (d.2.1 _ i).choose_spec.img g.continuous.continuousOn
        g.injective.injOn⟩
    · rintro _ ⟨A,i,rfl⟩ _ ⟨B,j,rfl⟩ n _ ⟨⟨x,m,rfl⟩,y,l,e⟩
      have p : x = v := d.2.2 _ i _ j (fun s ↦ n (s ▸ rfl)) ⟨m,g.injective e ▸ l⟩
      exact p.symm ▸ gv
    rw [← gv]
    have t := g.symm.continuous.tendsto (g v)
    rw [g.symm_apply_apply] at t
    filter_upwards [t.eventually u] with y e
    rw [gm,e,← g.symm_apply_eq]
    refine or_congr_right ⟨?_,?_⟩
    · rintro ⟨A,i,m⟩; exact ⟨_,mem_image_of_mem _ i,gm.mpr m⟩
    · rintro ⟨_,⟨A,i,rfl⟩,m⟩; exact ⟨A,i,gm.mp m⟩
  obtain ⟨R,d,c,u⟩ := h.planar F univ_mem
  refine ⟨(fun A ↦ g.symm '' A) '' R,d.image _,?_,?_⟩
  · rintro _ ⟨A,i,rfl⟩
    exact ⟨by
      rintro _ ⟨y,m,rfl⟩
      exact mt gm.mpr ((c _ i).1 m).2,
      (c _ i).2.image _ g.symm.continuous.continuousOn⟩
  rw [← gv] at u
  filter_upwards [(g.continuous.tendsto v).eventually u] with y e m
  obtain ⟨A,i,l⟩ := e ⟨mem_univ _,fun n ↦ m (by simpa using gm.mp n)⟩
  exact ⟨_,mem_image_of_mem _ i,_,l,g.symm_apply_apply _⟩

theorem Patch.pave (p : Patch B x f) (F : Flat) (b : Net B) (k : Net K) (s : B ⊆ K)
    (a : x ∈ K) : ∃ R : Set (Set X), R.Finite ∧ (∀ A ∈ R, A ⊆ Kᶜ ∧ IsPreconnected A) ∧
      ∀ᶠ y in 𝓝 x, y ∈ f '' Core → y ∉ K → y ∈ ⋃₀ R := by
  classical
  let Z := Disk ∩ f ⁻¹' {x}
  have : Finite Z := p.2.1 x
  let M := Disk ∩ f ⁻¹' K
  have j (z : Z) : ∃ T : Set (Set E2), T.Finite ∧
      (∀ A ∈ T, A ⊆ Core \ M ∧ IsPreconnected A) ∧
      ∀ᶠ y in 𝓝 z.val, y ∈ Core → f y ∉ K → y ∈ ⋃₀ T := by
    have eq : f z.val = x := z.property.2
    have t : Tendsto f (𝓝[Disk] z.val) (𝓝 x) := eq ▸ p.1 z.val z.property.1
    have r : ∀ᶠ y in 𝓝 z.val, y ∈ Rim → f y ∈ B := by
      filter_upwards [eventually_nhdsWithin_iff.mp (t.eventually p.2.2.2.1)] with y e h
      exact e (sphere_subset_closedBall h) (mem_image_of_mem _ h)
    have u := (sheet_of_patch p).pull z.property.1 r k b s (eq.symm ▸ a)
    have m : Hub (M ∪ Rim) z.val := by
      apply u.change
      filter_upwards [r] with y hy
      exact or_iff_left_of_imp (fun h ↦ ⟨sphere_subset_closedBall h,s (hy h)⟩)
    obtain ⟨R,d,e,w⟩ := m.plane F
    refine ⟨{A ∈ R | (A ∩ Core).Nonempty},d.sep _,?_,?_⟩
    · rintro A ⟨i,v,hv,cv⟩
      have h := e A i
      have z : A ⊆ Disk := by
        apply inClosed h.2 hv (ball_subset_closedBall cv) isClosed_closedBall
        intro y l
        have yc : y ∈ Core := by_contra fun n ↦ h.1 l.1 (Or.inr (sqR.mpr ⟨l.2,n⟩))
        filter_upwards [isOpen_ball.mem_nhds yc] with _ i _ using ball_subset_closedBall i
      exact ⟨fun y hy ↦ ⟨by_contra fun n ↦ h.1 hy (Or.inr (sqR.mpr ⟨z hy,n⟩)),
        fun l ↦ h.1 hy (Or.inl l)⟩,h.2⟩
    filter_upwards [w] with y e m n
    obtain ⟨A,i,h⟩ := e (fun a ↦ a.elim (fun l ↦ n l.2) (fun l ↦ (sqR.mp l).2 m))
    exact ⟨A,⟨i,y,h,m⟩,h⟩
  choose T d e w using j
  let D := ⋃ z : Z, interior {y | y ∈ Core → f y ∉ K → y ∈ ⋃₀ T z}
  have c := ((isCompact_closedBall (0:E2) 1).diff
    (show IsOpen D from isOpen_iUnion fun _ ↦ isOpen_interior)).image_of_continuousOn
      (p.1.mono sdiff_subset)
  have n : x ∉ f '' (Disk \ D) := by
    rintro ⟨z,⟨m,r⟩,e⟩
    exact r (mem_iUnion.mpr ⟨⟨z,m,e⟩,mem_interior_iff_mem_nhds.mpr (w ⟨z,m,e⟩)⟩)
  refine ⟨(fun A ↦ f '' A) '' (⋃ z, T z),(finite_iUnion d).image _,?_,?_⟩
  · rintro _ ⟨A,i,rfl⟩
    obtain ⟨z,t⟩ := mem_iUnion.mp i
    obtain ⟨u,v⟩ := e z _ t
    exact ⟨by
      rintro _ ⟨y,i,rfl⟩
      exact fun h ↦ (u i).2 ⟨ball_subset_closedBall (u i).1,h⟩,
      v.image _ (p.1.mono (u.trans (sdiff_subset.trans ball_subset_closedBall)))⟩
  filter_upwards [c.isClosed.isOpen_compl.mem_nhds n] with y h
  rintro ⟨z,m,rfl⟩ u
  have t : z ∈ D := by_contra fun g ↦ h ⟨z,⟨ball_subset_closedBall m,g⟩,rfl⟩
  obtain ⟨v,i⟩ := mem_iUnion.mp t
  obtain ⟨A,l,h⟩ := interior_subset i m u
  exact ⟨_,mem_image_of_mem _ (mem_iUnion.mpr ⟨v,l⟩),mem_image_of_mem _ h⟩

theorem Book.faceLF (F : Flat) (b : ∀ x, Book S x) (n : Net S) (k : Net K) (s : S ⊆ K) :
    LocallyFinite (fun c : Regions Kᶜ ↦ c.val) := by
  classical
  apply Regions.lf
  intro x
  obtain ⟨L,l,e,c⟩ := b x
  have : Finite L := l
  choose R d a w using fun f : L ↦
    (e _ f.property).pave F (n.ins x) (k.ins x) (insert_subset_insert s) (mem_insert _ _)
  refine ⟨insert ({x} ∩ Kᶜ) (⋃ i, R i),(finite_iUnion d).insert _,?_,?_⟩
  · rintro _ (rfl|i)
    · exact ⟨inter_subset_right,(show ({x} ∩ Kᶜ : Set X).Subsingleton from fun _ p _ q ↦
        Eq.trans p.1 (Eq.symm q.1)).isPreconnected⟩
    obtain ⟨i,t⟩ := mem_iUnion.mp i
    exact ⟨(a i _ t).1.trans (compl_subset_compl.mpr (subset_insert _ _)),(a i _ t).2⟩
  filter_upwards [c,eventually_all.mpr w] with y h u m
  by_cases z : y = x
  · exact ⟨_,mem_insert _ _,z,m⟩
  obtain ⟨f,i,j⟩ := mem_iUnion₂.mp (h.resolve_left fun l ↦ m (s (l.resolve_left z)))
  obtain ⟨A,l,v⟩ := u ⟨f,i⟩ j (fun h ↦ m (h.resolve_left z))
  exact ⟨_,mem_insert_of_mem _ (mem_iUnion.mpr ⟨⟨f,i⟩,l⟩),v⟩

end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {B K L A : Set X} {x : X}
  {R : Set (Set X)} {f : E2 → X}

theorem Spikes.select (d : Spikes x R) (s : L ⊆ K) (m : x ∈ L)
    (e : ∀ᶠ y in 𝓝 x, y ∈ K → y = x ∨ y ∈ ⋃₀ R)
    (t : ∀ A ∈ R, (∀ᶠ z in 𝓝 x, z ∈ A → z ∈ L) ∨
      (∀ᶠ z in 𝓝 x, z ∈ A → z ∈ L → z = x)) : Hub L x := by
  classical
  let T := {A ∈ R | ∀ᶠ z in 𝓝 x, z ∈ A → z ∈ L}
  have : Finite R := d.1
  have h : ∀ i : R, ∀ᶠ z in 𝓝 x, z ∈ i.val → z ≠ x → (z ∈ L ↔ i.val ∈ T) := by
    intro i
    by_cases u : i.val ∈ T
    · filter_upwards [u.2] with z a b _ using iff_of_true (a b) u
    filter_upwards [(t _ i.2).resolve_left fun v ↦ u ⟨i.2,v⟩] with z a b n
    exact iff_of_false (fun l ↦ n (a b l)) u
  refine ⟨T,⟨d.1.subset (sep_subset _ _),fun _ a ↦ d.2.1 _ a.1,
    fun _ a _ b ↦ d.2.2 _ a.1 _ b.1⟩,?_⟩
  filter_upwards [e,eventually_all.mpr h] with y a b
  by_cases n : y = x
  · subst y; exact iff_of_true m (Or.inl rfl)
  constructor
  · intro l
    obtain ⟨A,u,v⟩ := (a (s l)).resolve_left n
    exact Or.inr ⟨A,(b ⟨A,u⟩ v n).mp l,v⟩
  intro l
  obtain ⟨A,u,v⟩ := l.resolve_left n
  exact (b ⟨A,u.1⟩ v n).mpr u

theorem Spikes.path (d : Spikes x R) (a : A ∈ R)
    (s : L ⊆ insert x (⋃₀ R)) (m : x ∈ L) (h : IsPreconnected L)
    (g : IsPreconnected (L \ {x})) {y} (b : y ∈ L) (c : y ∈ A) (n : y ≠ x) :
    ∀ᶠ z in 𝓝 x, z ∈ A → z ∈ L := by
  obtain ⟨q,e⟩ := d.2.1 _ a
  have t : L \ {x} ⊆ A := by
    refine inClosed g ⟨b,n⟩ c e.cpt.isClosed ?_
    intro w hw
    have u : w ∉ ⋃₀ (R \ {A}) := by
      rintro ⟨D,l,p⟩
      exact hw.1.2 (d.2.2 _ l.1 _ a l.2 ⟨p,hw.2⟩)
    filter_upwards [(d.rest A).isOpen_compl.mem_nhds u] with v r p
    obtain ⟨D,k,l⟩ := (s p.1).resolve_left p.2
    exact (show D = A from by_contra fun ne ↦ r ⟨D,⟨k,ne⟩,l⟩) ▸ l
  have i : L ⊆ A := fun z hz ↦ by
    by_cases l : z = x
    · exact l ▸ e.l
    exact t ⟨hz,l⟩
  by_cases u : y = q
  · exact Eventually.of_forall fun z hz ↦ e.through h i m (u ▸ b) hz
  obtain ⟨D,E,r,_,l,_⟩ := e.split c n u
  have w : D ⊆ A := l ▸ subset_union_left
  exact (e.startsOn r w).mono fun _ r' a' ↦ e.initial r w h i m b (r' a')

theorem Sheet.rimRule (h : Sheet f B) (d : Spikes x R)
    (e : ∀ᶠ y in 𝓝 x, y ∈ K → y = x ∨ y ∈ ⋃₀ R)
    (r : f '' Rim ⊆ K) (a : A ∈ R) :
    (∀ᶠ z in 𝓝 x, z ∈ A → z ∈ f '' Rim) ∨
    (∀ᶠ z in 𝓝 x, z ∈ A → z ∈ f '' Rim → z = x) := by
  classical
  by_cases m : ∀ᶠ z in 𝓝 x, z ∈ A → z ∈ f '' Rim
  · exact Or.inl m
  right
  let Q := {z ∈ Rim | f z ∈ A ∧ f z ≠ x}
  have u : ∀ z ∈ Rim, f z = x → z ∉ closure Q := by
    intro z hz ez
    have c := eventually_nhdsWithin_iff.mp ((h.cont z (sphere_subset_closedBall hz)).eventually
      (show ∀ᶠ y in 𝓝 (f z), y ∈ K → y = x ∨ y ∈ ⋃₀ R from ez.symm ▸ e))
    have v := ((h.fib x).diff (t := {z})).isClosed.isOpen_compl.mem_nhds
      (show z ∉ (Disk ∩ f ⁻¹' {x}) \ {z} from fun w ↦ w.2 rfl)
    obtain ⟨D,g,s,j⟩ := ((show JC Rim from ⟨_,_,sqJ one_pos⟩).net.hub z hz).cut (inter_mem c v)
    intro zq
    obtain ⟨y,yj,yq⟩ := mem_closure_iff_nhds.mp zq _ j
    have yn : y ≠ z := by rintro rfl; exact yq.2.2 ez
    obtain ⟨T,t,p⟩ := (yj yq.1).resolve_left yn
    obtain ⟨q,b⟩ := g.2.1 _ t
    have l : T ⊆ Rim := fun _ u ↦ (s ⟨_,t,u⟩).1
    have ft := h.cont.mono (l.trans sphere_subset_closedBall)
    have li : f '' T ⊆ insert x (⋃₀ R) := by
      rintro _ ⟨w,hw,rfl⟩
      exact (s ⟨_,t,hw⟩).2.1 (sphere_subset_closedBall (l hw)) (r (mem_image_of_mem _ (l hw)))
    have ie : f '' T \ {x} = f '' (T \ {z}) := by
      ext w
      constructor
      · rintro ⟨⟨u,hu,rfl⟩,n⟩
        exact ⟨u,⟨hu,by rintro rfl; exact n ez⟩,rfl⟩
      rintro ⟨u,hu,rfl⟩
      exact ⟨mem_image_of_mem _ hu.1,fun j ↦ (s ⟨_,t,hu.1⟩).2.2
        ⟨⟨sphere_subset_closedBall (l hu.1),j⟩,hu.2⟩⟩
    have pi : IsPreconnected (f '' T \ {x}) := ie.symm ▸ b.punc.image f (ft.mono sdiff_subset)
    have u := d.path a li ⟨z,b.l,ez⟩ (b.con.image f ft) pi (mem_image_of_mem _ p)
      yq.2.1 yq.2.2
    exact m (u.mono fun _ j k ↦ image_mono l (j k))
  have cl : closure Q ⊆ Rim := closure_minimal (fun _ h ↦ h.1) isClosed_sphere
  have co := ((isCompact_sphere _ _).of_isClosed_subset isClosed_closure cl).image_of_continuousOn
    (h.cont.mono (cl.trans sphere_subset_closedBall))
  have nx : x ∉ f '' closure Q := by rintro ⟨z,hz,ez⟩; exact u z (cl hz) ez hz
  filter_upwards [co.isClosed.isOpen_compl.mem_nhds nx] with y g j l
  obtain ⟨z,hz,rfl⟩ := l
  exact by_contra fun n ↦ g (mem_image_of_mem f (subset_closure (show z ∈ Q from ⟨hz,j,n⟩)))

theorem Sheet.rimDisj (h : Sheet f B) {z} (m : z ∈ Core) (a : f z ∈ f '' Rim) :
    f z ∈ B := by
  by_contra n
  obtain ⟨y,u,eq⟩ := a
  have ne : z ≠ y := fun t ↦ (sqR.mp u).2 (t ▸ m)
  obtain ⟨V,W,v,w,b,c,d⟩ := t2_separation ne
  have l := h.op (V ∩ Core) inter_subset_right (v.inter isOpen_ball)
  have p : f y ∈ f '' (V ∩ Core) \ B := eq.symm ▸ ⟨⟨z,⟨b,m⟩,rfl⟩,n⟩
  have e := eventually_nhdsWithin_iff.mp ((h.cont y (sphere_subset_closedBall u)).eventually
    (eventually_mem_set.mpr (l.mem_nhds p)))
  have t : y ∈ closure Core := by
    rw [show closure Core = Disk from closure_ball (0 : E2) (by norm_num : (1 : ℝ) ≠ 0)]
    exact sphere_subset_closedBall u
  obtain ⟨j,a,hj⟩ := mem_closure_iff_nhds.mp t _ (inter_mem e (w.mem_nhds c))
  obtain ⟨⟨k,hk,fk⟩,g⟩ := a.1 (ball_subset_closedBall hj)
  have i := h.inj ⟨hk.2,fun l ↦ g (fk ▸ (show f k ∈ B from l))⟩ ⟨hj,g⟩ fk
  exact Set.disjoint_left.mp d (i ▸ hk.1) a.2

theorem Sheet.enlarge (h : Sheet f B) (b : Net B) (k : Net K) (s : B ⊆ K)
    (r : f '' Rim ⊆ K) : Net (B ∪ f '' Rim) ∧ Sheet f (B ∪ f '' Rim) := by
  have c := b.closed.union ((isCompact_sphere _ _).image_of_continuousOn
    (h.cont.mono sphere_subset_closedBall)).isClosed
  refine ⟨⟨c,?_⟩,h.cont,h.fib,h.rare.subset ?_,?_,h.inj.mono ?_⟩
  · intro x hx
    have i := union_subset s r
    obtain ⟨R,d,_,e⟩ := (k.hub _ (i hx)).cut univ_mem
    apply d.select i hx e
    intro A ha
    rcases d.subnet e b s ha with l|l
    · exact Or.inl (l.mono fun _ v a ↦ Or.inl (v a))
    rcases h.rimRule d e r ha with m|m
    · exact Or.inl (m.mono fun _ v a ↦ Or.inr (v a))
    exact Or.inr ((l.and m).mono fun _ v a u ↦ u.elim (v.1 a) (v.2 a))
  · exact fun _ u ↦ ⟨u.1,u.2.elim id (h.rimDisj u.1)⟩
  · intro V l o
    rw [← sdiff_sdiff]
    exact (h.op _ l o).sdiff ((isCompact_sphere _ _).image_of_continuousOn
      (h.cont.mono sphere_subset_closedBall)).isClosed
  exact fun _ u ↦ ⟨u.1,fun v ↦ u.2 (Or.inl v)⟩

theorem Sheet.fullNet (h : Sheet f B) (b : Net B) (k : Net K) (s : B ⊆ K)
    (r : f '' Rim ⊆ K) : Net (Disk ∩ f ⁻¹' K) := by
  obtain ⟨n,t⟩ := h.enlarge b k s r
  exact ⟨h.cont.preimage_isClosed_of_isClosed isClosed_closedBall k.closed,
    fun z u ↦ t.pull u.1 (Eventually.of_forall fun y v ↦ Or.inr (mem_image_of_mem _ v))
      k n (union_subset s r) u.2⟩

theorem Regions.fin {D : Set X} (c : IsCompact D) (s : K ⊆ D)
    (h : LocallyFinite (fun i : Regions K ↦ i.val)) : (Regions K).Finite := by
  refine ((h.finite_nonempty_inter_compact c).image Subtype.val).subset ?_
  intro C hc
  obtain ⟨x,a⟩ := Regions.pt hc
  exact ⟨⟨C,hc⟩,⟨x,a,s (Regions.sub hc a)⟩,rfl⟩

theorem Net.fin (h : Net K) (c : IsCompact K) : (Regions K).Finite := by
  have e : Sparse (∅ : Set X) := fun _ ↦ ⟨univ,univ_mem,by simp⟩
  exact Regions.fin c Subset.rfl (by have u := h.edgeLF e; rw [sdiff_empty] at u; exact u)

theorem Regions.closed (h : A ∈ Regions K) (c : IsClosed K) : IsClosed A := by
  obtain ⟨x,m⟩ := Regions.pt h
  exact isClosed_of_closure_subset (Regions.inc h (Regions.pre h).closure
    (closure_minimal (Regions.sub h) c) m (subset_closure m))

theorem Net.rest (h : Net K) (c : IsCompact K) (a : A ∈ Regions K) :
    IsClosed (K \ A) := by
  have e : K \ A = ⋃₀ (Regions K \ {A}) := by
    ext y
    constructor
    · rintro ⟨yk,yn⟩
      exact ⟨_,⟨region yk,fun eq ↦ yn ((show connectedComponentIn K y = A from eq) ▸
        mem_connectedComponentIn yk)⟩,mem_connectedComponentIn yk⟩
    rintro ⟨D,d,t⟩
    exact ⟨Regions.sub d.1 t,Set.disjoint_left.mp (Regions.disj d.1 a d.2) t⟩
  rw [e]
  exact (((h.fin c).diff (t := {A})).isCompact_sUnion fun _ u ↦
    c.of_isClosed_subset (Regions.closed u.1 h.closed) (Regions.sub u.1)).isClosed

end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {K A D E : Set X} {p q : X}

theorem Regions.dec (k : (Regions K).Finite) (a : A ∈ Regions K)
    (e : IsPreconnected E) (u : p ∈ A) (v : p ∈ E) (w : q ∈ K \ A) (l : q ∈ E) :
    (Regions (K ∪ E)).ncard < (Regions K).ncard := by
  classical
  have m : ∀ C ∈ Regions (K ∪ E), ∃ z ∈ C, z ∈ K \ A := by
    intro C c
    obtain ⟨z,t⟩ := Regions.pt c
    by_cases h : z ∈ K \ A
    · exact ⟨z,t,h⟩
    have n : p ∈ C := by
      rcases Regions.sub c t with g|g
      · have b : z ∈ A := by_contra fun f ↦ h ⟨g,f⟩
        exact Regions.inc c (Regions.pre a) ((Regions.sub a).trans subset_union_left) t b u
      exact Regions.inc c e subset_union_right t g v
    exact ⟨q,Regions.inc c e subset_union_right n v l,w⟩
  have : Nonempty X := ⟨p⟩
  choose! z h s using m
  have b : Regions K \ {A} ⊂ Regions K := ⟨sdiff_subset,fun t ↦ (t a).2 rfl⟩
  refine lt_of_le_of_lt (ncard_le_ncard_of_injOn
    (fun C ↦ connectedComponentIn K (z C)) ?_ ?_ (k.diff (t := {A}))) (ncard_lt_ncard b k)
  · intro C c
    refine ⟨region (s C c).1,fun t ↦ (s C c).2 ?_⟩
    rw [← show connectedComponentIn K (z C) = A from t]
    exact mem_connectedComponentIn (s C c).1
  intro C c D d g
  have t := Regions.inc c (Regions.pre (region (s C c).1))
    ((Regions.sub (region (s C c).1)).trans subset_union_left)
    (h C c) (mem_connectedComponentIn (s C c).1)
  have i : z D ∈ C := t (by rw [show connectedComponentIn K (z C) =
    connectedComponentIn K (z D) from g]; exact mem_connectedComponentIn (s D d).1)
  exact (Regions.eq c i).trans (Regions.eq d (h D d)).symm

theorem lineArc {x y : E2} (a : x ∈ Disk) (b : y ∈ Disk) (n : x ≠ y) :
    ∃ T ⊆ Disk, Arc T x y := by
  let f := (AffineMap.lineMap x y : ℝ → E2)
  refine ⟨f '' Icc 0 1,image_subset_iff.mpr (fun _ h ↦
    (convex_closedBall (0 : E2) 1).lineMap_mem a b h),f,0,1,one_pos,?_,
      (AffineMap.lineMap_injective ℝ n).injOn,by simp [f],by simp [f],rfl⟩
  exact (show Continuous f by change Continuous (fun t : ℝ ↦ t • (y - x) + x); fun_prop).continuousOn

theorem Net.bridge {M : Set E2} (n : Net M) (s : M ⊆ Disk) (m : M.Nonempty)
    (c : ¬ IsPreconnected M) :
    ∃ T ⊆ Disk, ∃ x y, Arc T x y ∧ T ∩ M = {x,y} ∧
      (Regions (M ∪ T)).ncard < (Regions M).ncard := by
  obtain ⟨p,hp⟩ := m
  let A := connectedComponentIn M p
  have a : A ∈ Regions M := region hp
  have cp : IsCompact M := (isCompact_closedBall _ _).of_isClosed_subset n.closed s
  have u : p ∈ A := mem_connectedComponentIn hp
  have e : ¬ M ⊆ A := fun h ↦ c ((Subset.antisymm h (Regions.sub a)).symm ▸ Regions.pre a)
  obtain ⟨q,hq,qn⟩ := not_subset.mp e
  obtain ⟨L,t,l⟩ := lineArc (s hp) (s hq) (by rintro rfl; contradiction)
  obtain ⟨H,h,-,y,d,r,j⟩ := l.first (n.rest cp a).isOpen_compl
    (show p ∉ M \ A from fun w ↦ w.2 u) (fun w ↦ w ⟨hq,qn⟩)
  have v : y ∈ M \ A := by rw [frontier_compl] at d; exact (n.rest cp a).frontier_subset d
  have w := Regions.closed a n.closed
  obtain ⟨T,i,-,x,b,o,z⟩ := r.symm.first w.isOpen_compl v.2 (fun g ↦ g u)
  have g : x ∈ A := by rw [frontier_compl] at b; exact w.frontier_subset b
  refine ⟨T,i.trans (h.trans t),x,y,o.symm,?_,Regions.dec (n.fin cp) a
    o.con g o.r v o.l⟩
  ext r
  constructor
  · rintro ⟨f,m⟩
    exact or_iff_not_imp_left.mpr fun k ↦ by_contra fun b ↦
      j ⟨i f,b⟩ ⟨m,z ⟨f,k⟩⟩
  rintro (rfl|rfl)
  exacts [⟨o.r,Regions.sub a g⟩,⟨o.l,v.1⟩]

variable {B : Set X} {f : E2 → X}

theorem Sheet.off (h : Sheet f B) (s : B ⊆ K) (r : f '' Rim ⊆ K) :
    Disk \ f ⁻¹' K ⊆ Core \ f ⁻¹' B := by
  rintro z ⟨a,b⟩
  exact ⟨by_contra fun t ↦ b (r (mem_image_of_mem _ (sqR.mpr ⟨a,t⟩))),fun p ↦ b (s p)⟩

theorem Sheet.bridge (h : Sheet f B) (k : Net K) (s : B ⊆ K) (r : f '' Rim ⊆ K)
    {T : Set E2} {x y} (d : T ⊆ Disk) (a : Arc T x y)
    (e : T ∩ (Disk ∩ f ⁻¹' K) = {x,y}) :
    Net (K ∪ f '' T) ∧ Disk ∩ f ⁻¹' (K ∪ f '' T) = (Disk ∩ f ⁻¹' K) ∪ T := by
  rw [← inter_assoc,inter_eq_left.mpr d] at e
  have i := h.inj.mono (h.off s r)
  have j := a.loop (h.cont.mono d) (i.mono (sdiff_subset_sdiff d Subset.rfl)) e
  constructor
  · refine k.join j ((((finite_singleton y).insert x).image f).subset ?_)
    rintro _ ⟨m,z,hz,rfl⟩
    exact ⟨z,e ▸ (show z ∈ T ∩ f ⁻¹' K from ⟨hz,m⟩),rfl⟩
  ext z
  constructor
  · rintro ⟨a,b|⟨u,v,w⟩⟩
    · exact Or.inl ⟨a,b⟩
    by_cases t : f z ∈ K
    · exact Or.inl ⟨a,t⟩
    exact Or.inr (i ⟨d v,fun r ↦ t (w ▸ (show f u ∈ K from r))⟩ ⟨a,t⟩ w ▸ v)
  rintro (⟨a,b⟩|b)
  exacts [⟨a,Or.inl b⟩,⟨d b,Or.inr (mem_image_of_mem _ b)⟩]

theorem Sheet.link (h : Sheet f B) (b : Net B) (k : Net K) (s : B ⊆ K)
    (r : f '' Rim ⊆ K) :
    ∃ L, Net L ∧ K ⊆ L ∧ IsPreconnected (Disk ∩ f ⁻¹' L) := by
  generalize et : (Regions (Disk ∩ f ⁻¹' K)).ncard = t
  induction t using Nat.strong_induction_on generalizing K with
  | h t ih =>
    by_cases m : IsPreconnected (Disk ∩ f ⁻¹' K)
    · exact ⟨K,k,Subset.rfl,m⟩
    have pt : (Disk ∩ f ⁻¹' K).Nonempty := by
      obtain ⟨x,y,j⟩ := (show JC Rim from ⟨_,_,sqJ one_pos⟩)
      have l : x ∈ Rim := j.l
      exact ⟨x,sphere_subset_closedBall l,r (mem_image_of_mem _ l)⟩
    obtain ⟨T,d,x,y,a,e,g⟩ := (h.fullNet b k s r).bridge inter_subset_left pt m
    obtain ⟨k',u⟩ := h.bridge k s r d a e
    obtain ⟨L,n,j,c⟩ := ih _ (et ▸ g) k' (s.trans subset_union_left)
      (r.trans subset_union_left) (by rw [u])
    exact ⟨L,n,subset_union_left.trans j,c⟩

structure Room (K : Set X) (f : E2 → X) : Prop extends Tile f where
  wall : f '' Rim ⊆ K
  clear : f '' Core ⊆ Kᶜ

theorem Tile.sheet (h : Tile f) : Sheet f (∅ : Set X) := by
  refine ⟨h.cont,h.fib,by simp,?_,h.inj.mono sdiff_subset⟩
  exact fun V s o ↦ by simpa using h.op V s o

theorem Sheet.tile (h : Sheet f B) (s : f '' Core ⊆ Bᶜ) : Tile f := by
  refine ⟨h.cont,h.fib,h.inj.mono (show Core ⊆ Core \ f ⁻¹' B from
    fun _ m ↦ ⟨m,s (mem_image_of_mem _ m)⟩),?_⟩
  intro V i o
  have e : f '' V \ B = f '' V :=
    Subset.antisymm sdiff_subset (fun _ m ↦ ⟨m,s (image_mono i m)⟩)
  exact e ▸ h.op V i o

theorem Tile.comp (h : Tile f) {g : E2 → E2} (a : Tile g)
    (s : g '' Disk ⊆ Disk) (t : g '' Core ⊆ Core) : Tile (f ∘ g) :=
  (h.sheet.comp a s t).tile (by simp)

theorem Sheet.project (h : Sheet f B) (s : B ⊆ K) (r : f '' Rim ⊆ K)
    {g : E2 → E2} (c : Room (Disk ∩ f ⁻¹' K) g) (u : g '' Disk ⊆ Disk) :
    Room K (f ∘ g) := by
  have v : g '' Core ⊆ Disk \ f ⁻¹' K := by
    intro z m
    have d := u (image_mono ball_subset_closedBall m)
    exact ⟨d,fun a ↦ c.clear m ⟨d,a⟩⟩
  have t := (v.trans (h.off s r)).trans sdiff_subset
  have d : (f ∘ g) '' Core ⊆ Kᶜ := by
    rintro _ ⟨z,m,rfl⟩
    exact (v (mem_image_of_mem _ m)).2
  refine ⟨(h.comp c.toTile u t).tile (d.trans (compl_subset_compl.mpr s)),?_,d⟩
  rintro _ ⟨z,m,rfl⟩
  exact (c.wall (mem_image_of_mem _ m)).2

theorem Sheet.region (h : Sheet f B) (s : B ⊆ K) (r : f '' Rim ⊆ K)
    (d : D ∈ Regions Kᶜ) (m : p ∈ D) (a : p ∈ f '' Core) : D ⊆ f '' Core := by
  have c := ((isCompact_closedBall _ _).image_of_continuousOn h.cont).isClosed
  have u : D ∩ f '' Disk ⊆ f '' Core \ B := by
    rintro _ ⟨b,z,t,rfl⟩
    have n := Regions.sub d b
    exact ⟨⟨z,by_contra fun i ↦ n (r (mem_image_of_mem _ (sqR.mpr ⟨t,i⟩))),rfl⟩,
      fun l ↦ n (s l)⟩
  have i := inClosed (Regions.pre d) m (image_mono ball_subset_closedBall a) c
    fun y my ↦ (eventually_mem_set.mpr ((h.op Core Subset.rfl isOpen_ball).mem_nhds
      (u my))).mono fun _ t _ ↦ image_mono ball_subset_closedBall t.1
  exact fun _ j ↦ (u ⟨j,i j⟩).1

theorem Room.region (h : Room K f) : f '' Core ∈ Regions Kᶜ := by
  have m : f 0 ∈ f '' Core := mem_image_of_mem _ (mem_ball_self one_pos)
  have u := h.clear m
  have i := ((convex_ball (0 : E2) 1).isPreconnected.image _ (h.cont.mono ball_subset_closedBall))
  exact ⟨_,u,Subset.antisymm (h.toTile.sheet.region (empty_subset _) h.wall (SL.region u)
    (mem_connectedComponentIn u) m) (i.subset_connectedComponentIn m h.clear)⟩

end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {A K : Set X} {p q : X} {f : E2 → X}
  {u v : E2}

theorem Tile.inside (h : Tile f) {z : E2} (d : z ∈ Disk) (a : f z ∈ f '' Core) :
    z ∈ Core := by
  by_contra n
  obtain ⟨y,t,e⟩ := a
  exact h.sheet.rimDisj t ⟨z,sqR.mpr ⟨d,n⟩,e.symm⟩

theorem Tile.endUnique (h : Tile f) (a : Arc A (f u) q)
    (i : A \ {f u,q} ⊆ f '' Core)
    (b : u ∈ closure (Core ∩ f ⁻¹' (A \ {f u,q})))
    (c : v ∈ closure (Core ∩ f ⁻¹' (A \ {f u,q}))) (e : f v = f u) : v = u := by
  have sd := closure_minimal (show Core ∩ f ⁻¹' (A \ {f u,q}) ⊆ Disk from
    inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
  by_contra n
  let T := (Disk ∩ f ⁻¹' {f u}) \ {u}
  have tf : T.Finite := (h.fib _).diff
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp
    (tf.isClosed.isOpen_compl.mem_nhds (show u ∉ T from fun l ↦ l.2 rfl))
  let V := ball u (δ/2)
  have o : IsOpen V := isOpen_ball
  have hv : u ∈ V := mem_ball_self (by positivity)
  have s : closure V ⊆ Tᶜ := closure_ball_subset_closedBall.trans
    ((closedBall_subset_ball (half_lt_self pos)).trans sub)
  let Z := Disk ∩ closure V
  have zc : IsCompact Z := (isCompact_closedBall _ _).inter_right isClosed_closure
  have cf : ContinuousOn f Z := h.cont.mono inter_subset_left
  have uq : ∀ y ∈ Z, f y = f u → y = u :=
    fun y hy r ↦ by_contra fun w ↦ s hy.2 ⟨⟨hy.1,r⟩,w⟩
  have ev := nearProj zc cf uq (eventually_mem_set.mpr (o.mem_nhds hv))
  obtain ⟨D,d,t,⟨p,j⟩,w⟩ := a.snip (inter_mem ev
    (isClosed_singleton.isOpen_compl.mem_nhds (show f u ∉ ({q} : Set X) from a.ne)))
  have inside : D \ {f u} ⊆ A \ {f u,q} :=
    fun y hy ↦ ⟨d hy.1,fun l ↦ (t hy.1).2 (l.resolve_left hy.2)⟩
  have m : ∃ x ∈ D \ {f u}, x ∈ f '' Z := by
    obtain ⟨x,⟨r,y⟩,xv,k⟩ := ((mem_closure_iff_frequently.mp b).and_eventually
      ((eventually_mem_set.mpr (o.mem_nhds hv)).and
        (eventually_nhdsWithin_iff.mp ((h.cont u (sd b)).eventually w)))).exists
    exact ⟨_,⟨k (ball_subset_closedBall r) y.1,fun z ↦ y.2 (Or.inl z)⟩,
      x,⟨ball_subset_closedBall r,subset_closure xv⟩,rfl⟩
  obtain ⟨x,hx,mx⟩ := m
  have l : D \ {f u} ⊆ f '' Z := by
    refine inClosed j.punc hx mx (zc.image_of_continuousOn cf).isClosed ?_
    rintro _ ⟨r,y,hy,rfl⟩
    have o1 := h.op (V ∩ Core) inter_subset_right (o.inter isOpen_ball)
    filter_upwards [o1.mem_nhds (mem_image_of_mem f
      ⟨(t r.1).1 y hy rfl,h.inside hy.1 (i (inside r))⟩)] with z hz _
    exact image_mono (show V ∩ Core ⊆ Z from fun _ v ↦
      ⟨ball_subset_closedBall v.2,subset_closure v.1⟩) hz
  have vm : v ∉ closure V := fun r ↦ n (uq v ⟨sd c,r⟩ e)
  have w' : ∀ᶠ z in 𝓝 (f v), z ∈ A → z ∈ D := e.symm ▸ w
  obtain ⟨x,⟨r,y⟩,xv,k⟩ := ((mem_closure_iff_frequently.mp c).and_eventually
    ((eventually_mem_set.mpr (isClosed_closure.isOpen_compl.mem_nhds vm)).and
      (eventually_nhdsWithin_iff.mp ((h.cont v (sd c)).eventually w')))).exists
  obtain ⟨z,zs,g⟩ := l ⟨k (ball_subset_closedBall r) y.1,fun z ↦ y.2 (Or.inl z)⟩
  exact xv (h.inj (h.inside zs.1 ⟨x,r,g.symm⟩) r g ▸ zs.2)

theorem Tile.lift (h : Tile f) (a : Arc A p q) (i : A \ {p,q} ⊆ f '' Core) :
    ∃ T ⊆ Disk, ∃ x y, Arc T x y ∧ f x = p ∧ f y = q ∧ f '' T = A ∧
      T \ {x,y} ⊆ Core := by
  let T := closure (Core ∩ f ⁻¹' (A \ {p,q}))
  have s : T ⊆ Disk :=
    closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
  have c : IsCompact T := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure s
  have l : ContinuousOn f T := h.cont.mono s
  have d : T ⊆ Disk ∩ f ⁻¹' A := by
    apply closure_minimal _ (h.cont.preimage_isClosed_of_isClosed isClosed_closedBall a.cpt.isClosed)
    exact fun _ t ↦ ⟨ball_subset_closedBall t.1,t.2.1⟩
  have e : f '' T = A := by
    refine Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact (d hx).2)
      (a.int.2.2.trans (closure_minimal ?_ (c.image_of_continuousOn l).isClosed))
    intro z hz
    obtain ⟨x,r,rfl⟩ := i hz
    exact ⟨x,subset_closure ⟨r,hz⟩,rfl⟩
  have j : InjOn f T := by
    intro x hx y hy eq
    by_cases z : f y ∈ ({p,q} : Set X)
    · rcases z with rfl|rfl
      · exact h.endUnique a i hy hx eq
      · rw [pair_comm] at i
        apply h.endUnique a.symm i _ _ eq
        · rwa [pair_comm]
        · rwa [pair_comm]
    have m := i ⟨(d hy).2,z⟩
    exact h.inj (h.inside (s hx) (eq.symm ▸ m)) (h.inside (s hy) m) eq
  obtain ⟨x,b,rfl⟩ := e.symm.subset a.l
  obtain ⟨y,g,rfl⟩ := e.symm.subset a.r
  let r := Function.invFunOn f T
  have r1 : LeftInvOn r f T := j.leftInvOn_invFunOn
  have r2 : RightInvOn r f (f '' T) := by rintro _ ⟨z,m,rfl⟩; rw [r1 m]
  rw [← e] at a
  have t := a.img (compact_inv c l (fun _ hz ↦ r1 hz)) r2.injOn
  rw [← image_comp,r1.eqOn.image_eq,image_id,r1 b,r1 g] at t
  refine ⟨T,s,x,y,t,rfl,rfl,e,?_⟩
  intro z hz
  refine h.inside (s hz.1) (i ⟨(d hz.1).2,?_⟩)
  rintro (n|n)
  exacts [hz.2 (Or.inl (j hz.1 b n)),hz.2 (Or.inr (j hz.1 g n))]

theorem Flat.divide (F : Flat) {T : Set E2} {x y z : E2} (h : Arc T x y)
    (d : T ⊆ Disk) (m : x ∈ Rim) (i : T \ {x,y} ⊆ Core) (n : z ∈ Core \ T) :
    ∃ g : E2 → E2, Tile g ∧ g '' Disk ⊆ Disk ∧ g '' Rim ⊆ Rim ∪ T ∧
      g '' Core ⊆ Core \ T ∧ z ∈ g '' Core := by
  obtain ⟨θ,s,w,_,P⟩ := F.pl two_pos
  obtain ⟨a,b⟩ := sqI P one_pos one_lt_two
  change Inn w Rim = Core at a
  have j : JC Rim := ⟨_,_,sqJ one_pos⟩
  have u : cI w Rim ⊆ ball (0:E2) 2 := b ▸ closedBall_subset_ball one_lt_two
  have r : T ⊆ Inn w Rim ∪ {x,y} := fun t l ↦
    or_iff_not_imp_right.mpr fun k ↦ a.symm ▸ i ⟨l,k⟩
  by_cases e : y ∈ Core
  · obtain ⟨g,t,d',r',i',_⟩ := F.slit P j u m (a.symm ▸ e) h r
    refine ⟨g,t,(d'.trans b).subset,r'.subset,?_,?_⟩
    · rw [i',a]
    · rwa [i',a]
  have y' := sqR.mpr ⟨d h.r,e⟩
  obtain ⟨L,R,c⟩ := Cr.ct j h m y' r
  have step : ∀ A B, Ct w Rim A B T x y → z ∈ Inn w (A ∪ T) →
      ∃ g : E2 → E2, Tile g ∧ g '' Disk ⊆ Disk ∧ g '' Rim ⊆ Rim ∪ T ∧
      g '' Core ⊆ Core \ T ∧ z ∈ g '' Core := by
    intro A B k zk
    obtain ⟨g,bd,t,l,e⟩ := F.fill P k.j1 ((k.cI1 P u).trans u)
    refine ⟨g,t,bd.2.2.subset.trans ((k.cI1 P u).trans b.subset),?_,?_,e.symm ▸ zk⟩
    · rw [l]; exact union_subset_union_left _ k.aJ
    · rw [e,← a]; exact k.inn P u
  rw [← a] at n
  exact ((c.spl P u).2 n).elim (step _ _ c) (step _ _ c.symm)

theorem Room.cut (F : Flat) (h : Room K f) (a : Arc A p q) (m : p ∈ K)
    (s : A \ {p,q} ⊆ Kᶜ) {z : X} (n : z ∈ f '' Core \ A) :
    ∃ g : E2 → X, Room (K ∪ A) g ∧ g '' Disk ⊆ f '' Disk ∧ z ∈ g '' Core := by
  by_cases b : (f '' Core ∩ A).Nonempty
  · obtain ⟨x,u,xA⟩ := b
    have ai : A \ {p,q} ⊆ f '' Core := by
      obtain ⟨y,hy⟩ := (mem_closure_iff_frequently.mp (a.int.2.2 xA)).and_eventually
        (eventually_mem_set.mpr ((h.op _ Subset.rfl isOpen_ball).mem_nhds u)) |>.exists
      exact Regions.inc h.region a.int.1 s hy.2 hy.1
    obtain ⟨T,d,v,w,l,rfl,rfl,e,i⟩ := h.toTile.lift a ai
    have v' := sqR.mpr ⟨d l.l,fun c ↦ h.clear (mem_image_of_mem _ c) m⟩
    obtain ⟨y,yc,rfl⟩ := n.1
    obtain ⟨g,t,k,r,j,y'⟩ := F.divide l d v' i
      (show y ∈ Core \ T from ⟨yc,fun b ↦ n.2 (e ▸ mem_image_of_mem _ b)⟩)
    refine ⟨f ∘ g,⟨h.toTile.comp t k (j.trans sdiff_subset),?_,?_⟩,?_,?_⟩
    · rw [image_comp]
      exact (image_mono r).trans (by rw [image_union,e]; exact union_subset_union_left _ h.wall)
    · rw [image_comp]
      rintro _ ⟨a,m,rfl⟩
      obtain ⟨ac,an⟩ := j m
      rintro (u|u)
      · exact h.clear (mem_image_of_mem _ ac) u
      obtain ⟨b,b',eq⟩ := e.symm.subset u
      exact an (h.inj (h.toTile.inside (d b') ⟨a,ac,eq.symm⟩) ac eq ▸ b')
    · rw [image_comp]; exact image_mono k
    · rw [image_comp]; exact mem_image_of_mem _ y'
  exact ⟨f,⟨h.toTile,h.wall.trans subset_union_left,fun z u ↦
    fun t ↦ b ⟨z,u,t.resolve_left (h.clear u)⟩⟩,Subset.rfl,n.1⟩

end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {K V L C : Set X}

theorem Net.addFin (n : Net K) (f : V.Finite) : Net (K ∪ V) := by
  induction V, f using Set.Finite.induction_on with
  | empty => simpa
  | @insert x t _ _ ih => rw [union_insert]; exact ih.ins _

theorem Net.diffLF (k : Net K) (v : Net V) (s : V ⊆ K) :
    LocallyFinite (fun c : Regions (K \ V) ↦ c.val) := by
  classical
  apply Regions.lf
  intro x
  by_cases m : x ∈ K
  · obtain ⟨T,t,l,e⟩ := (k.hub x m).cut univ_mem
    have : Finite T := t.1
    have u (i : T) : ∃ B ⊆ K \ V, IsPreconnected B ∧
        ∀ᶠ y in 𝓝 x, y ∈ i.val → y ≠ x → y ∉ V → y ∈ B := by
      rcases t.subnet e v s i.2 with h|h
      · exact ⟨∅,empty_subset _,isPreconnected_empty,h.mono fun y a b _ c ↦ (c (a b)).elim⟩
      obtain ⟨B,r,w,⟨p,a⟩,d⟩ := (t.2.1 _ i.2).choose_spec.snip h
      exact ⟨B \ {x},fun _ b ↦ ⟨(l ⟨_,i.2,r b.1⟩).1,fun c ↦ b.2 (w b.1 (r b.1) c)⟩,
        a.punc,d.mono fun y a b c _ ↦ ⟨a b,c⟩⟩
    choose B b d h using u
    refine ⟨insert ({x} ∩ (K \ V)) (range B),(finite_range _).insert _,?_,?_⟩
    · rintro _ (rfl|⟨i,rfl⟩)
      · exact ⟨inter_subset_right,(show ({x} ∩ (K \ V) : Set X).Subsingleton from
          fun _ a _ b ↦ Eq.trans a.1 (Eq.symm b.1)).isPreconnected⟩
      exact ⟨b i,d i⟩
    filter_upwards [e,eventually_all.mpr h] with y a u hy
    by_cases n : y = x
    · exact ⟨_,mem_insert _ _,n,hy⟩
    obtain ⟨A,tA,ya⟩ := (a hy.1).resolve_left n
    exact ⟨_,mem_insert_of_mem _ (mem_range_self _),u ⟨A,tA⟩ ya n hy.2⟩
  refine ⟨∅,finite_empty,by simp,?_⟩
  filter_upwards [k.closed.isOpen_compl.mem_nhds m] with _ u h using (u h.1).elim

theorem edgesClosed (p : ∀ z ∈ K, Posts K V z) (v : IsClosed V)
    (c : C ∈ Regions (K \ V)) : ∃ A x y, Arc A x y ∧ x ∈ V ∧ y ∈ V ∧ C = A \ {x,y} := by
  obtain ⟨z,m⟩ := Regions.pt c
  obtain ⟨l,n⟩ := Regions.sub c m
  obtain ⟨A,x,y,r,a,b,d⟩ := (p z l).resolve_left n
  obtain ⟨B,t,u,h,e,g,j,s⟩ := r.split a b v d.1 n
  have o (w) (hw : w ∈ C) : w ∉ ({t,u} : Set X) := by
    rintro (rfl|rfl)
    exacts [(Regions.sub c hw).2 e,(Regions.sub c hw).2 g]
  refine ⟨_,_,_,h.1,e,g,Subset.antisymm ?_
    (Regions.inc c h.1.int.1 s m ⟨j,o z m⟩)⟩
  have b := inClosed (Regions.pre c) m j h.1.cpt.isClosed fun y hy ↦
    (h.2.2 _ ⟨hy.2,o y hy.1⟩).mono fun _ a d ↦ a (Regions.sub c d).1
  exact fun y hy ↦ ⟨b hy,o y hy⟩


def LeftEdges (K V L : Set X) : Set (Set X) := {D ∈ Regions (K \ V) | Disjoint D L}

theorem pickEdge (m : IsPreconnected K) (u : V ⊆ K)
    (p : ∀ z ∈ K, Posts K V z) (v : IsClosed V) (l : IsClosed L) (s : L ⊆ K)
    (a : L.Nonempty) (c : (V \ L).Finite) (ne : ¬ K ⊆ L)
    (f : (LeftEdges K V L).Finite)
    (h : ∀ D ∈ Regions (K \ V), D ⊆ L ∨ Disjoint D L) :
    ∃ A x y, Arc A x y ∧ x ∈ V ∧ y ∈ V ∧ x ∈ L ∧ A \ {x,y} ∈ LeftEdges K V L := by
  let B := V \ L ∪ ⋃₀ (closure '' LeftEdges K V L)
  have b : IsClosed B := c.isClosed.union
    (by rw [sUnion_image]; exact f.isClosed_biUnion fun _ _ ↦ isClosed_closure)
  have d : K ⊆ L ∪ B := by
    intro z hz
    by_cases n : z ∈ L
    · exact Or.inl n
    right
    by_cases j : z ∈ V
    · exact Or.inl ⟨j,n⟩
    have t : z ∈ K \ V := ⟨hz,j⟩
    have e := mem_connectedComponentIn t
    have w := region t
    exact Or.inr ⟨_,mem_image_of_mem _ (show connectedComponentIn _ z ∈ LeftEdges K V L from
      ⟨w,(h _ w).resolve_left (fun g ↦ n (g e))⟩),subset_closure e⟩
  obtain ⟨z,hz,n⟩ := not_subset.mp ne
  obtain ⟨x,j⟩ := a
  obtain ⟨y,_,i,w⟩ := isPreconnected_closed_iff.mp m L B l b d ⟨x,s j,j⟩
    ⟨z,hz,(d hz).resolve_left n⟩
  obtain ⟨_,⟨D,r,rfl⟩,e⟩ := w.resolve_left (fun g ↦ g.2 i)
  obtain ⟨A,p',q',t,pt,qt,eq⟩ := edgesClosed p v r.1
  have ya := closure_minimal (eq.subset.trans sdiff_subset) t.cpt.isClosed e
  have g : y ∈ ({p',q'} : Set X) := by_contra fun a ↦
    Set.disjoint_left.mp r.2 (eq.symm.subset ⟨ya,a⟩) i
  rcases g with rfl|rfl
  · exact ⟨A,_,_,t,pt,qt,i,eq ▸ r⟩
  exact ⟨A,_,_,t.symm,qt,pt,i,by rw [pair_comm,← eq]; exact r⟩

def Tiled (K : Set E2) : Prop :=
  ∀ z ∈ Disk \ K, ∃ g : E2 → E2, Room K g ∧ g '' Disk ⊆ Disk ∧ z ∈ g '' Core

theorem tiledRim : Tiled Rim := by
  intro z hz
  have t : Tile (id : E2 → E2) :=
    ⟨continuousOn_id,fun x ↦ (finite_singleton x).subset inter_subset_right,
      injOn_id _,fun U _ o ↦ by rwa [image_id]⟩
  refine ⟨id,⟨t,by simp,?_⟩,by simp,?_⟩
  · rw [image_id]; exact fun _ m e ↦ (sqR.mp e).2 m
  rw [image_id]
  exact by_contra fun u ↦ hz.2 (sqR.mpr ⟨hz.1,u⟩)

theorem Tiled.grow {K A : Set E2} {p q : E2} (t : Tiled K) (F : Flat)
    (a : Arc A p q) (m : p ∈ K) (s : A \ {p,q} ⊆ Kᶜ) : Tiled (K ∪ A) := by
  intro z hz
  obtain ⟨f,h,d,e⟩ := t z ⟨hz.1,fun u ↦ hz.2 (Or.inl u)⟩
  obtain ⟨g,b,c,j⟩ := h.cut F a m s ⟨e,fun u ↦ hz.2 (Or.inr u)⟩
  exact ⟨g,b,c.trans d,j⟩

theorem buildRooms {K V : Set E2} (F : Flat) (m : IsPreconnected K) (u : V ⊆ K)
    (p : ∀ z ∈ K, Posts K V z) (v : IsClosed V)
    (n : ℕ) (L : Set E2) (l : IsClosed L) (s : L ⊆ K)
    (a : L.Nonempty) (c : (V \ L).Finite) (t : Tiled L)
    (f : (LeftEdges K V L).Finite) (r : (LeftEdges K V L).ncard ≤ n)
    (h : ∀ D ∈ Regions (K \ V), D ⊆ L ∨ Disjoint D L) : Tiled K := by
  induction n using Nat.strong_induction_on generalizing L with
  | h n ih =>
    by_cases ne : K ⊆ L
    · rwa [Subset.antisymm ne s]
    obtain ⟨A,x,y,b,i,j,k,e⟩ := pickEdge m u p v l s a c ne f h
    have w : LeftEdges K V (L ∪ A) ⊂ LeftEdges K V L := by
      refine ⟨fun D d ↦ ⟨d.1,d.2.mono_right subset_union_left⟩,fun d ↦ ?_⟩
      obtain ⟨z,z'⟩ := b.int.2.1
      exact Set.disjoint_left.mp (d e).2 z' (Or.inr z'.1)
    have q : A ⊆ K := by
      intro z z'
      by_cases n : z ∈ ({x,y} : Set E2)
      · rcases n with rfl|rfl
        exacts [u i,u j]
      exact (Regions.sub e.1 ⟨z',n⟩).1
    refine ih _ ((ncard_lt_ncard w f).trans_le r) _ (l.union b.cpt.isClosed)
      (union_subset s q) (a.mono subset_union_left)
      (c.subset (sdiff_subset_sdiff_right subset_union_left))
      (t.grow F b k (fun _ z ↦ Set.disjoint_left.mp e.2 z)) (f.subset w.1) le_rfl ?_
    intro D d
    by_cases g : D = A \ {x,y}
    · exact Or.inl (g.subset.trans (sdiff_subset.trans subset_union_right))
    rcases h D d with j'|j'
    · exact Or.inl (j'.trans subset_union_left)
    refine Or.inr (Set.disjoint_left.mpr ?_)
    intro z zd h'
    have n : z ∉ ({x,y} : Set E2) := by
      rintro (rfl|rfl)
      exacts [(Regions.sub d zd).2 i,(Regions.sub d zd).2 j]
    exact Set.disjoint_left.mp (Regions.disj d e.1 g) zd
      ⟨h'.resolve_left (Set.disjoint_left.mp j' zd),n⟩

theorem Flat.rooms (F : Flat) {M : Set E2} (m : Net M) (c : IsPreconnected M)
    (s : Rim ⊆ M) (u : M ⊆ Disk) : Tiled M := by
  obtain ⟨V,a,b,d⟩ := m.posts
  have f := (b.fin (isCompact_closedBall (0 : E2) 1)).subset
    (show V ⊆ V ∩ Disk from subset_inter Subset.rfl (a.trans u))
  have j : JC Rim := ⟨_,_,sqJ one_pos⟩
  have n := j.net.addFin f
  have i := union_subset s a
  have g : (LeftEdges M (Rim ∪ V) Rim).Finite :=
    (Regions.fin (isCompact_closedBall _ _) (sdiff_subset.trans u)
      (m.diffLF n i)).subset (fun _ w ↦ w.1)
  refine buildRooms F c i (fun _ v ↦ (d _ v).mono subset_union_right) n.closed _ Rim
    isClosed_sphere s ⟨_,(sqJ one_pos).l⟩ (f.subset fun _ h ↦ h.1.resolve_left h.2)
    tiledRim g le_rfl ?_
  exact fun _ h ↦ Or.inr (Set.disjoint_left.mpr fun _ x r ↦ (Regions.sub h x).2 (Or.inl r))

end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {K D S L N : Set X} {x : X}

theorem Regions.cl (d : D ∈ Regions Kᶜ) : closure D ⊆ K ∪ D := by
  intro y hy
  apply or_iff_not_imp_left.mpr
  intro n
  obtain ⟨x,m⟩ := Regions.pt d
  have p := (Regions.pre d).subset_closure (subset_insert y D) (insert_subset hy subset_closure)
  exact Regions.inc d p (insert_subset n (Regions.sub d)) m (mem_insert_of_mem y m)
    (mem_insert _ _)

theorem Regions.openLF (d : D ∈ Regions Kᶜ) (k : IsClosed K)
    (lf : LocallyFinite fun i : Regions Kᶜ ↦ i.val) : IsOpen D := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro x m
  obtain ⟨U,u,f⟩ := lf x
  let I := {i : Regions Kᶜ | (i.val ∩ U).Nonempty}
  have : Finite I := f
  have v : ∀ i : I, ∀ᶠ y in 𝓝 x, y ∈ i.val.val → y ∈ D := by
    intro i
    by_cases h : i.val.val = D
    · exact Eventually.of_forall fun _ hy ↦ h ▸ hy
    have n : x ∉ closure i.val.val := fun c ↦
      Set.disjoint_left.mp (Regions.disj i.val.property d h)
        ((Regions.cl i.val.property c).resolve_left (Regions.sub d m)) m
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds n] with y a b
      using (a (subset_closure b)).elim
  filter_upwards [u,k.isOpen_compl.mem_nhds (Regions.sub d m),eventually_all.mpr v] with y a b h
  exact h ⟨⟨_,region b⟩,y,mem_connectedComponentIn b,a⟩ (mem_connectedComponentIn b)

theorem Net.twig (l : Net L) (k : Net K) (s : K ⊆ L) (d : D ∈ Regions Kᶜ) (m : x ∈ K) :
    Hub (insert x (D ∩ L)) x := by
  classical
  obtain ⟨T,t,u,e⟩ := (l.hub _ (s m)).cut univ_mem
  have : Finite T := t.1
  have w (i : T) : ∃ A ⊆ i.val, (A = ∅ ∨ ∃ y, Arc A x y) ∧ A ⊆ insert x (D ∩ L) ∧
      ∀ᶠ z in 𝓝 x, z ∈ i.val → z ∈ D → z ∈ A := by
    rcases t.subnet e k s i.2 with b|b
    · exact ⟨∅,empty_subset _,Or.inl rfl,empty_subset _,b.mono fun z a c r ↦
        (Regions.sub d r (a c)).elim⟩
    obtain ⟨A,h,r,⟨y,g⟩,v⟩ := (t.2.1 _ i.2).choose_spec.snip b
    by_cases q : (A ∩ D).Nonempty
    · obtain ⟨z,a,j⟩ := q
      have aj := Regions.inc d g.punc
        (fun _ z' l ↦ z'.2 (r z'.1 (h z'.1) l)) j ⟨a,fun e ↦ Regions.sub d j (e ▸ m)⟩
      exact ⟨A,h,Or.inr ⟨_,g⟩,fun z za ↦ or_iff_not_imp_left.mpr fun n ↦
        ⟨aj ⟨za,n⟩,(u ⟨_,i.2,h za⟩).1⟩,v.mono fun _ a b _ ↦ a b⟩
    exact ⟨∅,empty_subset _,Or.inl rfl,empty_subset _,
      v.mono fun z a c r ↦ (q ⟨z,a c,r⟩).elim⟩
  choose A a g r h using w
  refine ⟨range A \ {∅},⟨(finite_range _).diff,?_,?_⟩,?_⟩
  · rintro _ ⟨⟨i,rfl⟩,v⟩
    exact (g i).resolve_left v
  · rintro _ ⟨⟨i,rfl⟩,_⟩ _ ⟨⟨j,rfl⟩,_⟩ n
    exact (inter_subset_inter (a i) (a j)).trans
      (t.2.2 _ i.2 _ j.2 fun e ↦ n (congrArg A (Subtype.ext e)))
  filter_upwards [eventually_all.mpr h,e] with y b c
  constructor
  · rintro (rfl|⟨v,j⟩)
    · exact Or.inl rfl
    obtain n|⟨C,l,w⟩ := c j
    · exact Or.inl n
    have z := b ⟨C,l⟩ w v
    exact Or.inr ⟨_,⟨mem_range_self _,fun t ↦ Set.notMem_empty _ ((show A ⟨C,l⟩ = ∅ from t) ▸ z)⟩,z⟩
  rintro (rfl|⟨_,⟨⟨i,rfl⟩,_⟩,v⟩)
  exacts [mem_insert _ _,r i v]

theorem Net.attach (l : Net L) (k : Net K) (s : K ⊆ L) (d : D ∈ Regions Kᶜ)
    (o : IsOpen D) (n : Net N) (a : K ⊆ N) (j : Disjoint N D) : Net (N ∪ (D ∩ L)) := by
  constructor
  · apply isClosed_of_closure_subset
    rw [closure_union,n.closed.closure_eq]
    refine union_subset subset_union_left ?_
    intro x hx
    rcases Regions.cl d (closure_mono inter_subset_left hx) with v|v
    · exact Or.inl (a v)
    exact Or.inr ⟨v,closure_minimal inter_subset_right l.closed hx⟩
  intro x hx
  by_cases m : x ∈ K
  · have z : N ∪ D ∩ L = N ∪ insert x (D ∩ L) := by rw [union_insert,insert_eq_of_mem
      (show x ∈ N ∪ D ∩ L from Or.inl (a m))]
    rw [z]
    exact (n.hub x (a m)).merge (l.twig k s d m)
      fun _ b ↦ b.2.resolve_right fun q ↦ Set.disjoint_left.mp j b.1 q.1
  by_cases p : x ∈ D
  · have b := Set.disjoint_right.mp j p
    apply (l.hub _ (hx.resolve_left b).2).change
    filter_upwards [o.mem_nhds p,n.closed.isOpen_compl.mem_nhds b] with y i t
    exact (or_iff_right t).trans (and_iff_right i)
  apply (n.hub _ (hx.resolve_right fun b ↦ p b.1)).change
  have g : x ∉ closure D := fun t ↦ p ((Regions.cl d t).resolve_left m)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds g] with y i
  exact or_iff_left fun b ↦ i (subset_closure b.1)

theorem Net.weave (k : Net K) (lf : LocallyFinite fun i : Regions Kᶜ ↦ i.val)
    (L : Regions Kᶜ → Set X) (l : ∀ i, Net (L i)) (s : ∀ i, K ⊆ L i) :
    Net (K ∪ ⋃ i, i.val ∩ L i) := by
  classical
  have w (I : Set (Regions Kᶜ)) (f : I.Finite) : Net (K ∪ ⋃ i ∈ I, i.val ∩ L i) := by
    induction I,f using Set.Finite.induction_on with
    | empty => simpa
    | @insert i T t _ ih =>
      rw [biUnion_insert,← union_assoc,union_right_comm]
      apply (l i).attach k (s i) i.2 (Regions.openLF i.2 k.closed lf) ih subset_union_left
      apply Set.disjoint_left.mpr
      rintro y (b|b) v
      · exact Regions.sub i.2 v b
      obtain ⟨j,h,d⟩ := mem_iUnion₂.mp b
      exact t ((show j = i from Subtype.ext ((Regions.eq j.2 d.1).trans (Regions.eq i.2 v).symm)) ▸ h)
  apply netLocal
  intro x
  obtain ⟨U,u,f⟩ := lf x
  refine ⟨_,w _ f,?_⟩
  filter_upwards [u] with y m
  exact or_congr Iff.rfl ⟨fun a ↦ by
    obtain ⟨i,b⟩ := mem_iUnion.mp a
    exact mem_biUnion (show (i.val ∩ U).Nonempty from ⟨y,b.1,m⟩) b,
    fun a ↦ by obtain ⟨i,_,b⟩ := mem_iUnion₂.mp a; exact mem_iUnion.mpr ⟨i,b⟩⟩

theorem Tile.whole {f : E2 → X} (h : Tile f) : f '' Disk ⊆ closure (f '' Core) := by
  have e : closure Core = Disk := closure_ball _ (by norm_num)
  have v := h.cont
  rw [← e] at v ⊢
  exact v.image_closure

theorem Net.face (F : Flat) (k : Net K) (w : ∀ y ∉ K, Covered K y) (d : D ∈ Regions Kᶜ) :
    ∃ L, Net L ∧ K ⊆ L ∧ ∀ z ∈ D, z ∉ L → ∃ g, Room L g ∧ z ∈ g '' Core := by
  obtain ⟨x,m⟩ := Regions.pt d
  obtain ⟨f,B,s,b,h,r,a⟩ := w _ (Regions.sub d m)
  obtain ⟨L,l,i,c⟩ := h.link b k s r
  have j := F.rooms (h.fullNet b l (s.trans i) (r.trans i)) c
    (fun z v ↦ ⟨sphere_subset_closedBall v,i (r (mem_image_of_mem _ v))⟩) inter_subset_left
  refine ⟨L,l,i,fun z t n ↦ ?_⟩
  obtain ⟨y,u,rfl⟩ := h.region s r d m a t
  obtain ⟨g,e,v,p,hp,q⟩ := j y ⟨ball_subset_closedBall u,fun o ↦ n o.2⟩
  exact ⟨_,h.project (s.trans i) (r.trans i) e v,p,hp,congrArg f q⟩

theorem Book.graph [SecondCountableTopology X] (F : Flat) (b : ∀ x, Book S x) (n : Net S) :
    ∃ E, Net E ∧ S ⊆ E ∧ ∀ z ∉ E, ∃ g, Room E g ∧ z ∈ g '' Core := by
  classical
  obtain ⟨K,k,s,w⟩ := Book.global F b n
  have lf := Book.faceLF F b n k s
  choose L l t u using fun i : Regions Kᶜ ↦ k.face F w i.property
  let E := K ∪ ⋃ i, i.val ∩ L i
  refine ⟨E,k.weave lf L l t,s.trans subset_union_left,fun z a ↦ ?_⟩
  have m : z ∈ Kᶜ := fun p ↦ a (Or.inl p)
  let i : Regions Kᶜ := ⟨_,region m⟩
  have r : z ∈ i.val := mem_connectedComponentIn m
  obtain ⟨g,h,j⟩ := u i z r (fun p ↦ a (Or.inr (mem_iUnion.mpr ⟨i,r,p⟩)))
  have v := Regions.inc i.2 (Regions.pre h.region) (h.clear.trans
    (compl_subset_compl.mpr (t i))) r j
  refine ⟨g,⟨h.toTile,?_,?_⟩,j⟩
  · intro y hy
    rcases Regions.cl i.2 (closure_mono v (h.whole (image_mono sphere_subset_closedBall hy))) with e|e
    · exact Or.inl e
    exact Or.inr (mem_iUnion.mpr ⟨i,e,h.wall hy⟩)
  intro y hy a
  rcases a with e|e
  · exact Regions.sub i.2 (v hy) e
  obtain ⟨k,o,p⟩ := mem_iUnion.mp e
  have q : k = i := Subtype.ext ((Regions.eq k.2 o).trans (Regions.eq i.2 (v hy)).symm)
  exact h.clear hy (q ▸ p)

end SL

open Set Metric Topology Filter

namespace SL
variable {X : Type} [MetricSpace X] {A B : Set X} {p q : X} {n : ℕ}

def Shell (n : ℕ) (A B : Set X) : Prop :=
  ∃ m : PartialEquiv (Fin n → ℝ) X,
    m.source = ball 0 1 ∧ ContinuousOn m (closedBall 0 1) ∧
    ContinuousOn m.symm m.target ∧ m '' ball 0 1 = A ∧ m '' sphere 0 1 ⊆ B

theorem Shell.give {f : (Fin n → ℝ) → X} {g : X → Fin n → ℝ}
    (c : ContinuousOn f (closedBall 0 1)) (d : ContinuousOn g (f '' ball 0 1))
    (l : LeftInvOn g f (ball 0 1)) (a : f '' ball 0 1 = A)
    (b : f '' sphere 0 1 ⊆ B) : Shell n A B := by
  have i : MapsTo g (f '' ball 0 1) (ball 0 1) := by
    rintro _ ⟨y,t,rfl⟩
    rwa [l t]
  have r : RightInvOn g f (f '' ball 0 1) := by
    rintro _ ⟨y,t,rfl⟩
    rw [l t]
  exact ⟨⟨f,g,ball 0 1,f '' ball 0 1,fun _ m ↦ mem_image_of_mem _ m,i,l,r⟩,
    rfl,c,d,a,b⟩

theorem Shell.embed {f : (Fin n → ℝ) → X} (c : ContinuousOn f (closedBall 0 1))
    (i : InjOn f (closedBall 0 1)) (a : f '' ball 0 1 = A)
    (b : f '' sphere 0 1 ⊆ B) : Shell n A B := by
  let g := Function.invFunOn f (closedBall 0 1)
  have l : LeftInvOn g f (closedBall 0 1) := i.leftInvOn_invFunOn
  exact give c ((compact_inv (isCompact_closedBall _ _) c (fun _ h ↦ l h)).mono
    (image_mono ball_subset_closedBall)) (l.mono ball_subset_closedBall) a b

theorem Shell.vertex (p : X) (B : Set X) : Shell 0 {p} B := by
  apply embed (f := fun _ ↦ p) continuousOn_const
  · exact fun _ _ _ _ _ ↦ Subsingleton.elim _ _
  · exact Subset.antisymm (by rintro _ ⟨y,t,rfl⟩; rfl)
      (singleton_subset_iff.mpr ⟨0,mem_ball_self one_pos,rfl⟩)
  rintro _ ⟨y,t,rfl⟩
  have a : y = 0 := Subsingleton.elim _ _
  exact zero_ne_one ((dist_self _).symm.trans (mem_sphere.mp (a ▸ t))) |>.elim

theorem Shell.arc (h : Arc A p q) (s : p ∈ B) (t : q ∈ B) :
    Shell 1 (A \ {p,q}) B := by
  let e : ℝ → Fin 1 → ℝ := fun r _ ↦ r
  have rep : ∀ z : Fin 1 → ℝ, e (z 0) = z := fun z ↦
    funext fun i ↦ congrArg z (Subsingleton.elim (0 : Fin 1) i)
  have di (a : ℝ) : dist (e a) 0 = |a| := by
    refine le_antisymm ((dist_pi_le_iff (abs_nonneg a)).mpr ?_) ?_
    · intro i
      simp [e,Real.dist_eq]
    simpa [e,Real.dist_eq] using dist_le_pi_dist (e a) (0 : Fin 1 → ℝ) 0
  have j : Arc (closedBall 0 1) (e (-1)) (e 1) := by
    refine ⟨e,-1,1,by norm_num,by unfold e; fun_prop,fun a _ b _ h ↦ congrFun h 0,
      rfl,rfl,?_⟩
    apply Subset.antisymm
    · rintro _ ⟨a,u,rfl⟩
      rwa [mem_closedBall,di,abs_le]
    intro z m
    refine ⟨z 0,?_,rep z⟩
    rw [← rep z,mem_closedBall,di,abs_le] at m
    exact m
  have bd (z : Fin 1 → ℝ) : z ∈ sphere 0 1 ↔ z = e (-1) ∨ z = e 1 := by
    constructor
    · intro a
      rw [← rep z,mem_sphere,di] at a
      rw [← rep z]
      rcases le_total 0 (z 0) with b|b
      · exact Or.inr (congrArg e ((abs_of_nonneg b).symm.trans a))
      exact Or.inl (congrArg e (by linarith [abs_of_nonpos b]))
    rintro (rfl|rfl) <;> rw [mem_sphere,di] <;> norm_num
  obtain ⟨f,c,i,u,l,r⟩ := j.homeo h
  apply embed c i
  · rw [← u,← l,← r]
    ext x
    constructor
    · rintro ⟨z,m,rfl⟩
      have d := ball_subset_closedBall m
      refine ⟨mem_image_of_mem _ d,?_⟩
      rintro (a|a)
      · exact (mem_ball.mp m).ne (mem_sphere.mp ((bd z).mpr (.inl (i d j.l a))))
      exact (mem_ball.mp m).ne (mem_sphere.mp ((bd z).mpr (.inr (i d j.r a))))
    rintro ⟨⟨z,d,rfl⟩,n⟩
    refine ⟨z,lt_of_le_of_ne (mem_closedBall.mp d) ?_,rfl⟩
    intro eq
    rcases (bd z).mp (mem_sphere.mpr eq) with rfl|rfl
    · exact n (.inl rfl)
    exact n (.inr rfl)
  rintro _ ⟨z,m,rfl⟩
  rcases (bd z).mp m with rfl|rfl
  · rwa [l]
  rwa [r]

theorem Room.shell {f : E2 → X} (h : Room A f) (s : A ⊆ B) : Shell 2 (f '' Core) B := by
  obtain ⟨r,c,_,l,_⟩ := h.toTile.inv
  exact Shell.give h.cont c l rfl (h.wall.trans s)

def Below (C : ℕ → Set (Set X)) (n : ℕ) := ⋃ m < n, ⋃₀ C m

theorem cwOf (C : ℕ → Set (Set X)) (lf : ∀ n, LocallyFinite fun i : C n ↦ i.val)
    (eq : ∀ n, ∀ A ∈ C n, ∀ m, ∀ B ∈ C m, ∀ x ∈ A, x ∈ B → n = m ∧ A = B)
    (ex : ∀ x, ∃ n ≤ 2, ∃ A ∈ C n, x ∈ A)
    (sh : ∀ n, ∀ A ∈ C n, Shell n A (Below C n)) :
    Nonempty (CWComplex (univ : Set X)) := by
  classical
  have all (n) (i : C n) := sh n i i.2
  unfold Shell at all
  choose f src c d a b using all
  have sub (n) (i : C n) : i.val ⊆ f n i '' closedBall 0 1 := by
    rw [← a n i]
    exact image_mono ball_subset_closedBall
  refine ⟨{ cell := fun n ↦ C n
            map := f
            source_eq := src
            continuousOn := c
            continuousOn_symm := d
            pairwiseDisjoint' := ?_
            mapsTo' := ?_
            closed' := ?_
            union' := ?_ }⟩
  · rintro ⟨n,i⟩ _ ⟨m,j⟩ _ ne
    change Disjoint (f n i '' ball 0 1) (f m j '' ball 0 1)
    rw [a,a]
    apply Set.disjoint_left.mpr
    intro x u v
    obtain ⟨rfl,g⟩ := eq n _ i.2 m _ j.2 x u v
    exact ne (congrArg (Sigma.mk n) (Subtype.ext g))
  · intro n i
    have u := (isCompact_sphere _ _).image_of_continuousOn
      ((c n i).mono sphere_subset_closedBall)
    let t (m : ℕ) := (lf m).finite_nonempty_inter_compact u
    refine ⟨fun m ↦ (t m).toFinset,?_⟩
    intro z h
    obtain ⟨m,hm⟩ := mem_iUnion.mp (b n i (mem_image_of_mem _ h))
    obtain ⟨l,A,p,mz⟩ := mem_iUnion.mp hm
    let j : C m := ⟨A,p⟩
    have e : j ∈ (t m).toFinset :=
      (t m).mem_toFinset.mpr ⟨_,mz,mem_image_of_mem _ h⟩
    exact mem_iUnion₂.mpr ⟨m,l,mem_iUnion₂.mpr ⟨j,e,sub m j mz⟩⟩
  · intro T _ cl
    let D (n) (i : C n) := T ∩ f n i '' closedBall 0 1
    have co (n : ℕ) : IsClosed (⋃ i, D n i) := by
      refine ((lf n).closure.subset ?_).isClosed_iUnion (cl n)
      intro i
      change D n i ⊆ closure i.val
      rw [← a n i]
      apply inter_subset_right.trans
      have v : ContinuousOn (f n i) (closure (ball 0 1)) := by
        rw [closure_ball _ one_ne_zero]
        exact c n i
      simpa only [closure_ball _ one_ne_zero] using v.image_closure
    have e : T = ⋃ n ∈ Iic 2, ⋃ i, D n i := by
      apply Subset.antisymm
      · intro x u
        obtain ⟨n,l,A,p,m⟩ := ex x
        exact mem_iUnion₂.mpr ⟨n,l,mem_iUnion.mpr ⟨⟨A,p⟩,u,sub n ⟨A,p⟩ m⟩⟩
      exact iUnion₂_subset fun _ _ ↦ iUnion_subset fun _ ↦ inter_subset_left
    rw [e]
    exact (finite_Iic _).isClosed_biUnion fun n _ ↦ co n
  rw [eq_univ_iff_forall]
  intro x
  obtain ⟨n,_,A,p,m⟩ := ex x
  exact mem_iUnion₂.mpr ⟨n,⟨A,p⟩,sub n ⟨A,p⟩ m⟩

def strata (K V : Set X) : ℕ → Set (Set X)
  | 0 => (fun x ↦ {x}) '' V
  | 1 => Regions (K \ V)
  | 2 => Regions Kᶜ
  | _ + 3 => ∅

variable {K V S : Set X}

theorem strata.locate (s : V ⊆ K) {x : X} (i : A ∈ strata K V n) (m : x ∈ A) :
    (x ∈ V ∧ n = 0 ∧ A = {x}) ∨
    (x ∈ K \ V ∧ n = 1 ∧ A = connectedComponentIn (K \ V) x) ∨
    (x ∉ K ∧ n = 2 ∧ A = connectedComponentIn Kᶜ x) := by
  match n with
  | 0 =>
    obtain ⟨p,h,rfl⟩ := i
    obtain rfl : x = p := m
    exact .inl ⟨h,rfl,rfl⟩
  | 1 => exact .inr (.inl ⟨Regions.sub i m,rfl,Regions.eq i m⟩)
  | 2 => exact .inr (.inr ⟨Regions.sub i m,rfl,Regions.eq i m⟩)
  | _ + 3 => exact False.elim i

theorem Book.cw [SecondCountableTopology X] (F : Flat) (b : ∀ x, Book S x) (n : Net S) :
    Nonempty (CWComplex (univ : Set X)) := by
  classical
  have := Book.lc b n
  obtain ⟨K,k,s,r⟩ := Book.graph F b n
  obtain ⟨V,t,v,p⟩ := k.posts
  have base {x} (u : x ∈ V) {j : ℕ} (l : 0 < j) : x ∈ Below (strata K V) j :=
    mem_iUnion₂.mpr ⟨0,l,{x},⟨x,u,rfl⟩,rfl⟩
  refine cwOf (strata K V) ?_ ?_ ?_ ?_
  · intro m
    match m with
    | 0 =>
      intro x
      obtain ⟨U,o,d⟩ := v x
      refine ⟨U,o,?_⟩
      let e : ↥(V ∩ U) → strata K V 0 := fun y ↦
        ⟨{y.val},⟨y.val,y.2.1,rfl⟩⟩
      haveI := d.to_subtype
      apply (finite_range e).subset
      rintro ⟨A,h⟩ ⟨z,u,w⟩
      obtain ⟨y,a,rfl⟩ := h
      obtain rfl : z = y := u
      exact ⟨⟨z,a,w⟩,rfl⟩
    | 1 => exact k.edgeLF v
    | 2 => exact Book.faceLF F b n k s
    | m + 3 =>
      change LocallyFinite (fun i : (∅ : Set (Set X)) ↦ i.val)
      exact locallyFinite_of_finite _
  · intro j A i l B h x m u
    have d := strata.locate t i m
    have e := strata.locate t h u
    have tx : x ∈ V → x ∈ K := fun u ↦ t u
    rcases d with ⟨a,rfl,rfl⟩|⟨⟨a,c⟩,rfl,rfl⟩|⟨a,rfl,rfl⟩ <;>
      rcases e with ⟨b,rfl,rfl⟩|⟨⟨b,d⟩,rfl,rfl⟩|⟨b,rfl,rfl⟩ <;> tauto
  · intro x
    by_cases u : x ∈ V
    · exact ⟨0,by decide,{x},⟨x,u,rfl⟩,rfl⟩
    by_cases h : x ∈ K
    · have m : x ∈ K \ V := ⟨h,u⟩
      exact ⟨1,by decide,_,region m,mem_connectedComponentIn m⟩
    have m : x ∈ Kᶜ := h
    exact ⟨2,le_rfl,_,region m,mem_connectedComponentIn m⟩
  intro j A h
  match j with
  | 0 =>
    obtain ⟨x,_,rfl⟩ := h
    exact Shell.vertex x _
  | 1 =>
    obtain ⟨D,x,y,a,u,w,rfl⟩ := edges p v h
    exact Shell.arc a (base u one_pos) (base w one_pos)
  | 2 =>
    obtain ⟨x,m⟩ := Regions.pt h
    obtain ⟨g,d,u⟩ := r x (Regions.sub h m)
    rw [(Regions.eq h m).trans (Regions.eq d.region u).symm]
    apply d.shell
    intro y hy
    by_cases a : y ∈ V
    · exact base a (by decide)
    have l : y ∈ K \ V := ⟨hy,a⟩
    exact mem_iUnion₂.mpr ⟨1,by decide,_,region l,mem_connectedComponentIn l⟩
  | _ + 3 => exact False.elim h

end SL

open Set Metric Topology Filter SL

theorem OMA.solution : OMA.R_mo_420360_R1.H4 := by
  intro h _ _ X _ _ S cl star book
  apply Book.cw (flatOf h) book
  refine ⟨cl,?_⟩
  intro x m
  obtain ⟨R,f,a,i,t⟩ := star x m
  refine ⟨R,⟨f,?_,i⟩,t⟩
  intro A ha
  obtain ⟨g,u,v,p,c,j,e,r⟩ := a A ha
  exact ⟨g v,g,u,v,p,c,j,e,rfl,r⟩
