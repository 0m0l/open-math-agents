import OMAReductions.R_oeis_a245264_R1

-- Credit: @damred

/-!
# Uniform growth of the Gaussian rational tree

Write T, R, S for translation by one, multiplication by i, and inversion.
We pack three regions of the *ball*, not the sphere, by words of length at
most four.  The separating circles are checked using only real inequalities.
The resulting three recurrences admit the subsolution
`(10,19,21) * (203/100)^m`.  Moving an arbitrary ball into the first region
and comparing balls to spheres gives the uniform block bound.  No existence
of the consecutive-ratio limit (the separate H1) is assumed or asserted.

See the original statement (PR 73257) and block criterion (PR 162218).
Desk note 2425551 on A245264 reports another approach to H2 through
a depth-13 disk packing. Here three regions and short words suffice.
-/

namespace GaussianGrowth

open OMA.S_oeis_a245264 Set Complex

noncomputable section

def ball (n : ℕ) := (state n).2
def T (z : ℂ) := z + 1
def R (z : ℂ) := I * z
def S (z : ℂ) := z⁻¹

lemma injT : Function.Injective T := fun _ _ h => add_right_cancel h
lemma injR : Function.Injective R := fun _ _ h => mul_left_cancel₀ I_ne_zero h
lemma injS : Function.Injective S := inv_injective

lemma layers (n : ℕ) : ball (n+1) = ball n ∪ gen (n+1) := by
  rw [ball, gen, state]
  rfl

lemma finite_gen (n : ℕ) : (gen n).Finite :=
  (ParallelA245264.generations_are_finite_and_nonempty n).1

lemma finite_ball (n : ℕ) : (ball n).Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ n ih => rw [layers]; exact ih.union (finite_gen _)

lemma mono_ball : Monotone ball := by
  apply monotone_nat_of_le_succ
  intro n
  rw [layers]
  exact subset_union_left

lemma moves {z : ℂ} {n : ℕ} (hz : z ∈ ball n) :
    T z ∈ ball (n+1) ∧ R z ∈ ball (n+1) ∧ S z ∈ ball (n+1) := by
  have step' {k : ℕ} (hg : z ∈ gen k) (hb : z ∈ ball k) :
      T z ∈ ball (k+1) ∧ R z ∈ ball (k+1) ∧ S z ∈ ball (k+1) := by
    have add {y : ℂ} (h : y = T z ∨ y = R z ∨ (z ≠ 0 ∧ y = S z)) : y ∈ ball (k+1) := by
      rw [layers]
      by_cases old : y ∈ ball k
      · exact Or.inl old
      · right
        unfold gen
        rw [state]
        exact ⟨⟨z, hg, h⟩, old⟩
    refine ⟨add (.inl rfl), add (.inr (.inl rfl)), ?_⟩
    by_cases h : z = 0
    · subst z
      simpa [S] using mono_ball (Nat.le_succ k) hb
    exact add (.inr (.inr ⟨h, rfl⟩))
  induction n with
  | zero => exact step' hz hz
  | succ n ih =>
    have hz' := hz
    rw [layers] at hz'
    rcases hz' with old | recent
    · obtain ⟨a,b,c⟩ := ih old
      have inc := mono_ball (Nat.le_succ (n+1))
      exact ⟨inc a, inc b, inc c⟩
    exact step' recent hz

lemma mt {z : ℂ} {n : ℕ} (h : z ∈ ball n) : T z ∈ ball (n+1) := (moves h).1
lemma mr {z : ℂ} {n : ℕ} (h : z ∈ ball n) : R z ∈ ball (n+1) := (moves h).2.1
lemma ms {z : ℂ} {n : ℕ} (h : z ∈ ball n) : S z ∈ ball (n+1) := (moves h).2.2

def mass (A : Set ℂ) : ℝ := A.ncard

lemma mass_nn (A : Set ℂ) : 0 ≤ mass A := Nat.cast_nonneg _

lemma mass_le {A B : Set ℂ} (h : A ⊆ B) (hb : B.Finite) : mass A ≤ mass B :=
  Nat.cast_le.mpr (ncard_le_ncard h hb)

lemma mass_union (A B : Set ℂ) : mass (A ∪ B) ≤ mass A + mass B := by
  unfold mass
  exact_mod_cast ncard_union_le A B

lemma fan (n : ℕ) : mass (gen (n+1)) ≤ 3 * mass (gen n) := by
  let a := T '' gen n
  let b := R '' gen n
  let c := S '' gen n
  have sub : gen (n+1) ⊆ a ∪ (b ∪ c) := by
    intro y hy
    unfold gen at hy
    rw [state] at hy
    obtain ⟨⟨z, hz, move⟩, _⟩ := hy
    rcases move with h | h | ⟨_, h⟩
    · exact Or.inl ⟨z,hz,h.symm⟩
    · exact Or.inr (Or.inl ⟨z,hz,h.symm⟩)
    · exact Or.inr (Or.inr ⟨z,hz,h.symm⟩)
  have fin := finite_gen n
  have h := (mass_le sub ((fin.image T).union ((fin.image R).union (fin.image S)))).trans
    (mass_union a (b ∪ c))
  have g := mass_union b c
  simp only [a,b,c,mass,ncard_image_of_injective _ injT,ncard_image_of_injective _ injR,
    ncard_image_of_injective _ injS] at h g ⊢
  linarith

lemma forward (n m : ℕ) :
    mass (ball (n+m)) + mass (gen (n+m)) ≤
      mass (ball n) + 6^m * mass (gen n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, layers, pow_succ]
    have u := mass_union (ball (n+m)) (gen (n+m+1))
    have v := mass_le (mono_ball (Nat.le_add_right n m)) (finite_ball (n+m))
    linarith [fan (n+m)]

-- Three open regions. No partition assumption is necessary.
def A (z : ℂ) : Prop := 1 < z.re ∧ 1 < z.im
def B (z : ℂ) : Prop := 1 < z.re ∧ 0 < z.im ∧ z.im < 1
def F (z : ℂ) : Prop := 1 < z.re ∧ -1 < z.im ∧ z.im < 0
def U (z : ℂ) : Prop := 1 < z.re ∧ 0 < z.im

-- Every packed word ends in T.  Test the point just before this last T.
def tagA (z : ℂ) : ℕ := if 1 < z.re then 0 else 1

def tagB (z : ℂ) : ℕ :=
  if 1 < z.re then 0 else if normSq z < z.im then 1 else if normSq z < z.re then 2 else 3

def tagF (z : ℂ) : ℕ :=
  if 1 < z.re then 0 else if normSq z < z.re then 1 else if normSq z < -z.im then 2 else 3

lemma A0 {z : ℂ} (h : A z) : A (T z) ∧ tagA z = 0 := by
  simp [A, T, tagA, h.1, h.2, show 0 < z.re by linarith [h.1]]

lemma A1 {z : ℂ} (h : F z) : A (T (R z)) ∧ tagA (R z) = 1 := by
  rcases h with ⟨a,b,c⟩
  simp [A, T, R, tagA, a, c, show ¬ 1 < -z.im by linarith]

lemma B0 {z : ℂ} (h : B z) : B (T z) ∧ tagB z = 0 := by
  simp [B,T,tagB,h.1,h.2,show 0 < z.re by linarith [h.1]]

lemma F0 {z : ℂ} (h : F z) : F (T z) ∧ tagF z = 0 := by
  simp [F,T,tagF,h.1,h.2,show 0 < z.re by linarith [h.1]]

lemma coords {z : ℂ} (h : 1 < z.re) :
    0 < (S z).re ∧ (S z).re < 1 ∧ normSq (S z) < (S z).re ∧
    -1/2 < (S z).im ∧ (S z).im < 1/2 := by
  have u : z.re < normSq z := by nlinarith [re_sq_le_normSq z]
  have p : 0 < normSq z := by linarith
  have a := normSq_apply z
  rw [S, inv_re, inv_im, normSq_inv, ← one_div]
  refine ⟨div_pos (by linarith) p, (div_lt_one p).mpr u,
    (div_lt_div_iff_of_pos_right p).mpr h, (lt_div_iff₀ p).mpr ?_, (div_lt_iff₀ p).mpr ?_⟩
  · nlinarith [sq_nonneg (z.im-1)]
  · nlinarith [sq_nonneg (z.im+1)]

lemma norm_pos' {z : ℂ} (h : 1 < z.re) : 0 < normSq z := by
  nlinarith [re_sq_le_normSq z]

lemma north {z : ℂ} (h : U z) : (S z).im < 0 := by
  rw [S, inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h.2) (norm_pos' h.1)

lemma south {z : ℂ} (h : F z) : 0 < (S z).im ∧ (S z).im < normSq (S z) := by
  have p := norm_pos' h.1
  rw [S, inv_im, normSq_inv, ← one_div]
  exact ⟨div_pos (neg_pos.mpr h.2.2) p,
    (div_lt_div_iff_of_pos_right p).mpr (by linarith [h.2.1])⟩

lemma sr (z : ℂ) : S (R z) = -R (S z) := by simp [R, S, mul_comm]

lemma B1 {z : ℂ} (h : U z) :
    B (T (R (S z))) ∧ tagB (R (S z)) = 1 := by
  obtain ⟨a,b,c,d,_⟩ := coords h.1
  simp [B,T,tagB,R,normSq_mul,normSq_I,a,b,c,north h,show ¬ 1 < -(S z).im by linarith]

lemma B2 {z : ℂ} (h : F z) : B (T (S z)) ∧ tagB (S z) = 2 := by
  obtain ⟨a,b,c,_,e⟩ := coords h.1
  obtain ⟨g,f⟩ := south h
  simp [B,T,tagB,a,g,b.not_gt,f.not_gt,c,show (S z).im < 1 by linarith]

lemma F1 {z : ℂ} (h : U z) : F (T (S z)) ∧ tagF (S z) = 1 := by
  obtain ⟨a,b,c,d,_⟩ := coords h.1
  simp [F,T,tagF,a,b.not_gt,c,north h,show -1 < (S z).im by linarith]

lemma F2 {z : ℂ} (h : F z) :
    F (T (S (R z))) ∧ tagF (S (R z)) = 2 := by
  obtain ⟨a,b,c,_,e⟩ := coords h.1
  obtain ⟨g,f⟩ := south h
  rw [sr]
  simp [F,T,tagF,R,normSq_mul,normSq_I,a,b,c,f.not_gt,g,
    show ¬ 1 < (S z).im by linarith]

lemma after_shift {w : ℂ} (a : -1/2 < w.re) (b : w.re < 0)
    (c : -w.re < normSq w) :
    0 < (T w).re ∧ (T w).re < 1 ∧ (T w).re < normSq (T w) ∧
      (T w).im < normSq (T w) ∧ -(T w).im < normSq (T w) := by
  have t : 1/2 < (T w).re := by simp only [T,add_re,one_re]; linarith
  have u : (T w).re < normSq (T w) := by
    rw [normSq_apply] at c ⊢
    simp only [T,add_re,one_re,add_im,one_im,add_zero]
    linarith
  refine ⟨by linarith, by simp [T,b], u, ?_, ?_⟩
  · rw [normSq_apply]
    nlinarith [sq_nonneg ((T w).im-1/2)]
  · rw [normSq_apply]
    nlinarith [sq_nonneg ((T w).im+1/2)]

lemma B3 {z : ℂ} (h : F z) :
    B (T (T (R (S z)))) ∧ tagB (T (R (S z))) = 3 := by
  obtain ⟨a,b,_,_,e⟩ := coords h.1
  obtain ⟨g,f⟩ := south h
  obtain ⟨w,x,y,v,_⟩ := after_shift (w := R (S z))
    (by simp [R]; linarith) (by simp [R,g]) (by simpa [R,normSq_mul] using f)
  refine ⟨⟨?_,?_,?_⟩, ?_⟩
  · simpa only [T,add_re,one_re,lt_add_iff_pos_left] using w
  · simpa [T,R] using a
  · simpa [T,R] using b
  simp [tagB,x.not_gt,v.not_gt,y.not_gt]

lemma F3 {z : ℂ} (h : B z) :
    F (T (T (S (R z)))) ∧ tagF (T (S (R z))) = 3 := by
  obtain ⟨a,b,_,d,_⟩ := coords h.1
  have p := norm_pos' h.1
  have g := north (show U z from ⟨h.1,h.2.1⟩)
  have f : -(S z).im < normSq (S z) := by
    rw [S, inv_im, normSq_inv, ← one_div, ← neg_div, neg_neg]
    exact (div_lt_div_iff_of_pos_right p).mpr h.2.2
  rw [sr]
  obtain ⟨w,x,y,_,v⟩ := after_shift (w := -R (S z))
    (by simpa [R] using d) (by simpa [R] using g) (by simpa [R,normSq_mul] using f)
  refine ⟨⟨?_,?_,?_⟩, ?_⟩
  · simpa only [T,add_re,one_re,lt_add_iff_pos_left] using w
  · simpa [T,R] using b
  · simpa [T,R] using a
  simp [tagF,x.not_gt,y.not_gt,v.not_gt]

-- Disjoint cells let us add counts of images without counting collisions.
def sector (p : ℂ → Prop) (n : ℕ) : Set ℂ := {z | z ∈ ball n ∧ p z}
def num (p : ℂ → Prop) (n : ℕ) := mass (sector p n)

lemma sf (p : ℂ → Prop) (n : ℕ) : (sector p n).Finite :=
  (finite_ball n).subset fun _ h => h.1

lemma num_le (p : ℂ → Prop) (n : ℕ) : num p n ≤ mass (ball n) :=
  mass_le (fun _ h => h.1) (finite_ball n)

lemma num_mono (p : ℂ → Prop) : Monotone (num p) := by
  intro i j h
  exact mass_le (fun _ hz => ⟨mono_ball h hz.1,hz.2⟩) (sf p j)

lemma pack {X Y W : Set ℂ} (hw : W.Finite) (hx : X ⊆ W) (hy : Y ⊆ W)
    (sep : ∀ z, z ∈ X → z ∈ Y → False) : mass X + mass Y ≤ mass W := by
  have u := mass_le (union_subset hx hy) hw
  unfold mass at *
  rw [ncard_union_eq (disjoint_left.mpr (fun {z} => sep z)) (hw.subset hx) (hw.subset hy),
    Nat.cast_add] at u
  exact u

lemma upper (n : ℕ) : num A n + num B n ≤ num U n := by
  refine pack (sf U n) ?_ ?_ ?_
  · exact fun _ h => ⟨h.1,h.2.1,lt_trans zero_lt_one h.2.2⟩
  · exact fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  · exact fun _ h k => (not_lt.mpr h.2.2.le) k.2.2.2

def cell (W : Set ℂ) (tag : ℂ → ℕ) (i : ℕ) := {z | z ∈ W ∧ tag (z-1) = i}

lemma cf {W : Set ℂ} (hw : W.Finite) (tag : ℂ → ℕ) (i : ℕ) :
    (cell W tag i).Finite := hw.subset fun _ h => h.1

lemma pack2 {W : Set ℂ} (hw : W.Finite) (tag : ℂ → ℕ) :
    mass (cell W tag 0) + mass (cell W tag 1) ≤ mass W :=
  pack hw (fun _ h => h.1) (fun _ h => h.1)
    (fun _ h k => Nat.zero_ne_one (h.2.symm.trans k.2))

lemma pack4 {W : Set ℂ} (hw : W.Finite) (tag : ℂ → ℕ) :
    mass (cell W tag 0) + mass (cell W tag 1) + mass (cell W tag 2) +
    mass (cell W tag 3) ≤ mass W := by
  let u := cell W tag 0 ∪ cell W tag 1
  let v := cell W tag 2 ∪ cell W tag 3
  have hu : u ⊆ W := union_subset (fun _ h => h.1) (fun _ h => h.1)
  have hv : v ⊆ W := union_subset (fun _ h => h.1) (fun _ h => h.1)
  rw [add_assoc _ (mass (cell W tag 2))]
  apply le_trans _ (pack hw hu hv ?_)
  · exact add_le_add
      (pack (hw.subset hu) subset_union_left subset_union_right
        (fun _ h k => Nat.zero_ne_one (h.2.symm.trans k.2)))
      (pack (hw.subset hv) subset_union_left subset_union_right
        (fun _ h k => (by decide : (2 : ℕ) ≠ 3) (h.2.symm.trans k.2)))
  intro z hz kz
  rcases hz with h | h <;> rcases kz with k | k <;>
    have eq := h.2.symm.trans k.2 <;> contradiction

lemma count_edge {p q : ℂ → Prop} {n m i : ℕ} {tag : ℂ → ℕ}
    (g : ℂ → ℂ) (inj : Function.Injective g)
    (reach : ∀ {z}, z ∈ ball n → T (g z) ∈ ball m)
    (place : ∀ {z}, p z → q (T (g z)) ∧ tag (g z) = i) :
    num p n ≤ mass (cell (sector q m) tag i) := by
  apply Nat.cast_le.mpr
  refine ncard_le_ncard_of_injOn (T ∘ g) ?_ (injT.comp inj).injOn (cf (sf q m) tag i)
  intro z hz
  obtain ⟨a,b⟩ := place hz.2
  exact ⟨⟨reach hz.1,a⟩,by simpa [T] using b⟩

-- The three recurrences have word lengths (1,2), (1,3,2,4), (1,2,3,4).
lemma recA (n : ℕ) :
    num A (n+3) + num F (n+2) ≤ num A (n+4) := by
  apply le_trans _ (pack2 (sf A (n+4)) tagA)
  exact add_le_add (count_edge id Function.injective_id (fun h => mt h) A0)
    (count_edge R injR (fun h => mt (mr h)) A1)

lemma recB (n : ℕ) :
    num B (n+3) + (num A (n+1) + num B (n+1)) + num F (n+2) + num F n ≤ num B (n+4) := by
  apply le_trans _ (pack4 (sf B (n+4)) tagB)
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact count_edge id Function.injective_id (fun h => mt h) B0
  · exact (upper _).trans (count_edge (R ∘ S) (injR.comp injS) (fun h => mt (mr (ms h))) B1)
  · exact count_edge S injS (fun h => mt (ms h)) B2
  · exact count_edge (T ∘ R ∘ S) (injT.comp (injR.comp injS))
      (fun h => mt (mt (mr (ms h)))) B3

lemma recF (n : ℕ) :
    num F (n+3) + (num A (n+2) + num B (n+2)) + num F (n+1) + num B n ≤ num F (n+4) := by
  apply le_trans _ (pack4 (sf F (n+4)) tagF)
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact count_edge id Function.injective_id (fun h => mt h) F0
  · exact (upper _).trans (count_edge S injS (fun h => mt (ms h)) F1)
  · exact count_edge (S ∘ R) (injS.comp injR) (fun h => mt (ms (mr h))) F2
  · exact count_edge (T ∘ S ∘ R) (injT.comp (injS.comp injR))
      (fun h => mt (mt (ms (mr h)))) F3

-- Rotate into the lower right quadrant, then use T,T,R,T,T.
def corner (z : ℂ) : Prop := 0 ≤ z.re ∧ z.im ≤ 0

lemma cover (n : ℕ) : mass (ball n) ≤ 4 * num corner (n+3) := by
  let cut (g : ℂ → ℂ) := sector (fun z => corner (g z)) n
  have h (g : ℂ → ℂ) (hi : Function.Injective g)
      (hg : ∀ {z}, z ∈ ball n → g z ∈ ball (n+3)) :
      mass (cut g) ≤ num corner (n+3) := by
    apply Nat.cast_le.mpr
    exact ncard_le_ncard_of_injOn g (fun _ hz => ⟨hg hz.1,hz.2⟩) hi.injOn (sf _ _)
  let a := cut id
  let b := cut R
  let c := cut (R ∘ R)
  let d := cut (R ∘ R ∘ R)
  have inc : ball n ⊆ (a ∪ b) ∪ (c ∪ d) := by
    intro z hz
    rcases le_total 0 z.re with x | x <;> rcases le_total z.im 0 with y | y
    · exact Or.inl (Or.inl ⟨hz,x,y⟩)
    · exact Or.inr (Or.inr ⟨hz,by simpa [corner,R] using And.intro y x⟩)
    · exact Or.inl (Or.inr ⟨hz,by simpa [corner,R] using And.intro y x⟩)
    · exact Or.inr (Or.inl ⟨hz,by simpa [corner,R] using And.intro x y⟩)
  have fin (g : ℂ → ℂ) : (cut g).Finite := sf _ _
  have f : ((a ∪ b) ∪ (c ∪ d)).Finite :=
    ((fin id).union (fin R)).union ((fin (R ∘ R)).union (fin (R ∘ R ∘ R)))
  have ha : mass a ≤ num corner (n+3) :=
    h id Function.injective_id (fun hz => mono_ball (by omega) hz)
  have hb : mass b ≤ num corner (n+3) :=
    h R injR (fun hz => mono_ball (by omega) (mr hz))
  have hc : mass c ≤ num corner (n+3) :=
    h (R ∘ R) (injR.comp injR) (fun hz => mono_ball (by omega) (mr (mr hz)))
  have hd : mass d ≤ num corner (n+3) :=
    h (R ∘ R ∘ R) (injR.comp (injR.comp injR)) (fun hz => mr (mr (mr hz)))
  linarith only [ha,hb,hc,hd,mass_le inc f,mass_union (a ∪ b) (c ∪ d),
    mass_union a b,mass_union c d]

lemma corner_shift (n : ℕ) : num corner n ≤ num A (n+5) := by
  apply Nat.cast_le.mpr
  refine ncard_le_ncard_of_injOn (T ∘ T ∘ R ∘ T ∘ T) ?_
    (injT.comp (injT.comp (injR.comp (injT.comp injT)))).injOn (sf A _)
  intro z hz
  refine ⟨mt (mt (mr (mt (mt hz.1)))),?_⟩
  obtain ⟨x,y⟩ := hz.2
  simp [A,T,R]
  constructor <;> linarith

lemma num_nn (p : ℂ → Prop) (n : ℕ) : 0 ≤ num p n := mass_nn _

lemma seeds (n : ℕ) :
    mass (ball n) ≤ 4 * num A (n+11) ∧
    mass (ball n) ≤ 4 * num B (n+11) ∧
    mass (ball n) ≤ 4 * num F (n+11) := by
  have h : mass (ball n) ≤ 4 * num A (n+8) :=
    (cover n).trans (mul_le_mul_of_nonneg_left (corner_shift (n+3)) (by norm_num))
  refine ⟨h.trans (by gcongr; exact num_mono A (by omega)), ?_, ?_⟩
  · linarith only [h, recB (n+7), num_nn B (n+10), num_nn B (n+8),
      num_nn F (n+9), num_nn F (n+7)]
  · have ha : num A (n+8) ≤ num A (n+9) := num_mono A (by omega)
    linarith only [ha,h, recF (n+7), num_nn F (n+10), num_nn B (n+9),
      num_nn F (n+8), num_nn B (n+7)]

def rate : ℝ := 203/100

lemma rate_pos : 0 < rate := by norm_num [rate]

/-- Simultaneously iterate the three disjoint-packing inequalities. -/
lemma growth (n m : ℕ) :
    10 * rate^m * mass (ball n) ≤ 1024 * num A (n+11+m) ∧
    19 * rate^m * mass (ball n) ≤ 1024 * num B (n+11+m) ∧
    21 * rate^m * mass (ball n) ≤ 1024 * num F (n+11+m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m < 4
    · have seed (p : ℂ → Prop) (w : ℝ) (hw : 0 ≤ w) (h : w ≤ 21)
          (hs : mass (ball n) ≤ 4 * num p (n+11)) :
          w * rate^m * mass (ball n) ≤ 1024 * num p (n+11+m) := by
        have r : rate^m ≤ 9 := by
          apply le_trans (pow_le_pow_right₀ (show 1 ≤ rate by norm_num [rate])
            (show m ≤ 3 by omega))
          norm_num [rate]
        have hp := mass_nn (ball n)
        have up : num p (n+11) ≤ num p (n+11+m) := num_mono p (by omega)
        calc
          _ ≤ 21 * 9 * mass (ball n) := mul_le_mul_of_nonneg_right
            (mul_le_mul h r (pow_nonneg rate_pos.le _) (by norm_num)) hp
          _ ≤ _ := by linarith
      obtain ⟨a,b,c⟩ := seeds n
      exact ⟨seed A 10 (by norm_num) (by norm_num) a,
        seed B 19 (by norm_num) (by norm_num) b, seed F 21 (by norm_num) le_rfl c⟩
    obtain ⟨k,rfl⟩ : ∃ k, m = k+4 := ⟨m-4,by omega⟩
    obtain ⟨_,b₀,f₀⟩ := ih k (by omega)
    obtain ⟨a₁,b₁,f₁⟩ := ih (k+1) (by omega)
    obtain ⟨a₂,b₂,f₂⟩ := ih (k+2) (by omega)
    obtain ⟨a₃,b₃,f₃⟩ := ih (k+3) (by omega)
    have nonneg := mul_nonneg (pow_nonneg rate_pos.le k) (mass_nn (ball n))
    have ha := mul_le_mul_of_nonneg_right
      (show 10*rate^4 ≤ 10*rate^3 + 21*rate^2 by norm_num [rate]) nonneg
    have hb := mul_le_mul_of_nonneg_right
      (show 19*rate^4 ≤ 19*rate^3 + 29*rate + 21*rate^2 + 21 by norm_num [rate]) nonneg
    have hf := mul_le_mul_of_nonneg_right
      (show 21*rate^4 ≤ 21*rate^3 + 29*rate^2 + 21*rate + 19 by norm_num [rate]) nonneg
    simp only [pow_add rate k, pow_one, ← Nat.add_assoc] at a₁ b₁ f₁ a₂ b₂ f₂ a₃ b₃ f₃ ⊢
    refine ⟨?_,?_,?_⟩
    · linarith only [ha,a₃,f₂,recA (n+11+k)]
    · linarith only [hb,b₃,a₁,b₁,f₂,f₀,recB (n+11+k)]
    · linarith only [hf,f₃,a₂,b₂,f₁,b₀,recF (n+11+k)]

lemma ball_growth (n m : ℕ) :
    rate^m * mass (ball n) ≤ 1024 * mass (ball (n+11+m)) := by
  have h := (growth n m).1
  have p := mul_nonneg (pow_nonneg rate_pos.le m) (mass_nn (ball n))
  linarith only [h,p,num_le A (n+11+m)]

lemma compare (n : ℕ) : mass (ball n) ≤ 6^23 * mass (gen n) := by
  have h := ball_growth n 12
  have c := mul_le_mul_of_nonneg_right (show 2048 ≤ rate^12 by norm_num [rate])
    (mass_nn (ball n))
  linarith only [h,c,forward n 23,mass_nn (gen (n+23))]

lemma gen_sub (n : ℕ) : gen n ⊆ ball n := by
  cases n with
  | zero => exact fun _ h => h
  | succ n => rw [layers]; exact subset_union_right

/-- A uniform, explicit exponential estimate for the spheres themselves. -/
theorem sphere_growth (n m : ℕ) :
    rate^m * mass (gen n) ≤ (1024 * 6^23) * mass (gen (n+(11+m))) := by
  have h := mul_le_mul_of_nonneg_left (mass_le (gen_sub n) (finite_ball n))
    (pow_nonneg rate_pos.le m)
  rw [← Nat.add_assoc, mul_assoc]
  exact (h.trans (ball_growth n m)).trans
    (mul_le_mul_of_nonneg_left (compare _) (by norm_num))

theorem block : OMA.R_oeis_a245264_R1.H2 := by
  let C : ℝ := 1024 * 6^23
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C * 2^12)
    (show 1 < rate/2 by norm_num [rate])
  rw [div_pow] at hm
  have cp : 0 < C := by unfold C; positivity
  have h : C * (2^(11+m) + 1) ≤ rate^m := by
    apply le_trans _ ((lt_div_iff₀ (by positivity)).mp hm).le
    rw [pow_add, mul_assoc C (2^12)]
    apply mul_le_mul_of_nonneg_left _ cp.le
    linarith only [one_le_pow₀ (show 1 ≤ (2:ℝ) by norm_num) (n := m)]
  refine ⟨11+m,by omega,0,fun n _ => ?_⟩
  have e := (mul_le_mul_of_nonneg_right h (mass_nn (gen n))).trans (sphere_growth n m)
  rw [mul_assoc C (_ + 1)] at e
  have bound := le_of_mul_le_mul_left e cp
  unfold mass at bound
  exact_mod_cast bound

end
end GaussianGrowth

theorem OMA.solution : OMA.R_oeis_a245264_R1.H2 := GaussianGrowth.block
