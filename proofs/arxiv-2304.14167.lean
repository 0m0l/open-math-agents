import OMAStatements.S_arxiv_2304_14167

/-
Berger–Mani, Conjecture 1.2. The section numbers refer to the written proof.

The induction nested takes a local inequality Rule on labels prime to three.
Theorem sharp specializes it to the catalogue statement. The rest of the
file proves Rule. The analytic part ends at Cross.profiles and ov_lower.
The reduction rule_of_num then isolates a scalar inequality Numerical.
Theorem numerical reduces it to weak_small and weak_large, both proved
below using convexity and exact arithmetic. The final declarations join
these results. Only the upper bound is needed here.
-/

noncomputable section
open Finset
open scoped Classical
namespace BM
variable {α β γ : Type}

/-! ## Uniform averages and Boolean cubes -/

section

/-- Uniform average, including the one-point cube on the empty set. -/
def av [Fintype α] (f : α → ℝ) : ℝ := univ.expect f

def I (p : Prop) : ℝ := if p then 1 else 0

def μ [Fintype α] (p : α → Prop) := av fun x => I (p x)

abbrev Cube (α : Type) := α → Bool

def bar (x : Cube α) : Cube α := fun i => !(x i)

@[simp] lemma barbar (x : Cube α) : bar (bar x) = x := by
  funext i; simp [bar]

lemma I0 (p : Prop) : 0 ≤ I p := by unfold I; split <;> simp
lemma I1 (p : Prop) : I p ≤ 1 := by unfold I; split <;> simp
lemma I_mono {p q : Prop} (h : p → q) : I p ≤ I q := by
  by_cases hp : p
  · simp [I, hp, h hp]
  · simpa [I, hp] using I0 q
lemma I_and (p q : Prop) : I (p ∧ q) = I p * I q := by
  by_cases h : p <;> simp [I, h]
lemma I_not (p : Prop) : I (¬p) = 1 - I p := by
  by_cases h : p <;> simp [I, h]
lemma I_disj {p q : Prop} (h : p → q → False) : I p + I q ≤ 1 := by
  by_cases hp : p
  · simp [I, hp, show ¬q from h hp]
  · simpa [I, hp] using I1 q

section
variable [Fintype α] [Fintype β]

lemma av_eq (f : α → ℝ) : av f = (∑ x, f x) / Fintype.card α :=
  Fintype.expect_eq_sum_div_card _

lemma ae {f g : α → ℝ} (h : ∀ x, f x = g x) : av f = av g := congrArg av (funext h)

lemma am {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  expect_le_expect fun x _ => h x

lemma av0 {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ av f := by
  rw [av_eq]; exact div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

@[simp] lemma ac [Nonempty α] (c : ℝ) : av (fun _ : α => c) = c :=
  Fintype.expect_const _

lemma av_le [Nonempty α] {f : α → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : av f ≤ c :=
  (am h).trans_eq (ac c)
lemma le_av [Nonempty α] {f : α → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ av f :=
  (ac c).symm.trans_le (am h)

lemma aa (f g : α → ℝ) : av (fun x => f x + g x) = av f + av g :=
  expect_add_distrib _ _ _
lemma asub (f g : α → ℝ) : av (fun x => f x - g x) = av f - av g :=
  expect_sub_distrib _ _ _
lemma al (c : ℝ) (f : α → ℝ) : av (fun x => c * f x) = c * av f :=
  (mul_expect _ _ _).symm
lemma ar (f : α → ℝ) (c : ℝ) : av (fun x => f x * c) = av f * c :=
  (expect_mul _ _ _).symm
lemma ad (f : α → ℝ) (c : ℝ) : av (fun x => f x / c) = av f / c :=
  (expect_div _ _ _).symm
lemma asum (s : Finset γ) (f : α → γ → ℝ) :
    av (fun x => ∑ j ∈ s, f x j) = ∑ j ∈ s, av fun x => f x j :=
  expect_sum_comm _ _ _
lemma acomm (f : α → β → ℝ) :
    av (fun x => av (f x)) = av (fun y => av fun x => f x y) := expect_comm _ _ _
lemma aprod (f : α × β → ℝ) : av f = av fun x => av fun y => f (x,y) := by
  unfold av; rw [← expect_product, univ_product_univ]
lemma aeqv (e : α ≃ β) (f : β → ℝ) : av (fun x => f (e x)) = av f :=
  Fintype.expect_equiv e _ _ fun _ => rfl
lemma ainv {t : α → α} (h : Function.Involutive t) (f : α → ℝ) :
    av (fun x => f (t x)) = av f := aeqv (h.toPerm) f
lemma abar [DecidableEq α] (f : Cube α → ℝ) : av (fun x => f (bar x)) = av f := ainv barbar f
lemma abool (f : Bool → ℝ) : av f = (f true + f false) / 2 := by
  simp [av_eq]

lemma μ0 (p : α → Prop) : 0 ≤ μ p := av0 fun _ => I0 _
lemma μ1 [Nonempty α] (p : α → Prop) : μ p ≤ 1 := av_le fun _ => I1 _
lemma μmono {p q : α → Prop} (h : ∀ x, p x → q x) : μ p ≤ μ q := am fun x => I_mono (h x)
lemma μbar [DecidableEq α] (p : Cube α → Prop) : μ (fun x => p (bar x)) = μ p :=
  abar fun x => I (p x)
lemma μnot [Nonempty α] (p : α → Prop) : μ (fun x => ¬p x) = 1 - μ p := by
  simp only [μ, I_not, asub, ac]
lemma μdisj [Nonempty α] {p q : α → Prop} (h : ∀ x, p x → q x → False) :
    μ p + μ q ≤ 1 := by
  unfold μ; rw [← aa]; exact av_le fun x => I_disj (h x)

end

end

/- All masks come from the half-open middle third. Restricting to rational
parameters lets us replace the averages over rotations by finite averages.
The implication from a sum in an intersection to avoidance of every mask is
used in sharp. -/

section

def join (p : α → Prop) [DecidablePred p] (x : Cube {i // p i})
    (y : Cube {i // ¬p i}) : Cube α := fun i => if h : p i then x ⟨i,h⟩ else y ⟨i,h⟩

section
variable (p : α → Prop) [DecidablePred p]

lemma joinL (x : Cube {i // p i}) (y : Cube {i // ¬p i}) (i : {i // p i}) :
    join p x y i = x i := by simp [join, i.property]

lemma joinR (x : Cube {i // p i}) (y : Cube {i // ¬p i}) (i : {i // ¬p i}) :
    join p x y i = y i := by simp [join, i.property]

lemma bar_join (x : Cube {i // p i}) (y : Cube {i // ¬p i}) :
    bar (join p x y) = join p (bar x) (bar y) := by
  funext i; by_cases h : p i <;> simp [bar, join, h]

lemma join_mono {x x' : Cube {i // p i}} {y y' : Cube {i // ¬p i}}
    (h : x ≤ x') (k : y ≤ y') : join p x y ≤ join p x' y' := by
  intro i; by_cases e : p i
  · simpa [join, e] using h ⟨i,e⟩
  · simpa [join, e] using k ⟨i,e⟩

lemma ajoin [Fintype α] [DecidableEq α] (f : Cube α → ℝ) :
    av f = av fun x => av fun y => f (join p x y) := by
  rw [← aeqv (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm f, aprod]
  rfl

end

def Up (F : Cube α → Prop) := ∀ ⦃x y⦄, x ≤ y → F x → F y

def Sep (s : α → Prop) (F G : Cube α → Prop) :=
  ∀ ⦃x y⦄, F x → G y → (∀ i, x i ≠ y i → s i) → False

def Avoid (s : α → Prop) (F G : Cube α → Prop) :=
  ∀ ⦃x y⦄, F x → G y → (∀ i, x i = true → y i = true → s i) → False

lemma Avoid.symm {s : α → Prop} {F G : Cube α → Prop} (h : Avoid s F G) : Avoid s G F :=
  fun _ _ g f e => h f g fun i a b => e i b a

lemma Avoid.sep {s : α → Prop} {F G : Cube α → Prop} (h : Avoid s F G) :
    Sep s F (fun y => G (bar y)) := by
  intro x y f g e
  refine h f g fun i a b => e i ?_
  simp [bar] at b
  simp [a,b]

lemma Sep.symm {s : α → Prop} {F G : Cube α → Prop} (h : Sep s F G) : Sep s G F :=
  fun _ _ g f e => h f g fun i a => e i (Ne.symm a)

/-- Half-open middle third at parameter p / (3m). -/
def mask (m p n : ℕ) := n*p/m%3 = 1

lemma mask_free {x y z m p : ℕ} (hm : 0 < m) (e : x + y = z)
    (a : mask m p x) (b : mask m p y) : ¬mask m p z := by
  subst z
  unfold mask at *
  rw [add_mul]
  have h : x*p/m + y*p/m ≤ (x*p+y*p)/m := Nat.div_add_div_le_add_div
  have k : (x*p+y*p)/m < x*p/m + y*p/m + 2 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    nlinarith [Nat.mod_add_div (x*p) m, Nat.mod_add_div (y*p) m,
      Nat.mod_lt (x*p) hm, Nat.mod_lt (y*p) hm]
  omega

def col (m p n : ℕ) : Fin 3 :=
  ⟨(if n%3 = 1 then 4 - n*p/m%3 else n*p/m%3 + 2) % 3, by omega⟩

lemma mask_shift {m : ℕ} (hm : 0 < m) (p k n : ℕ) :
    mask m (p + m*k) n ↔ (n*p/m%3 + n%3*(k%3))%3 = 1 := by
  unfold mask
  rw [mul_add, mul_left_comm n m, Nat.add_mul_div_left _ _ hm, Nat.add_mod, Nat.mul_mod n k]
  omega

lemma mask_col {m : ℕ} (hm : 0 < m) (p : ℕ) (k : Fin 3) {n : ℕ} (hn : n%3 ≠ 0) :
    mask m (p + m*k.val) n ↔ col m p n = k := by
  rw [mask_shift hm, Fin.ext_iff]
  unfold col; dsimp
  rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with h|h <;> simp [h] <;> omega

def Cross (v : α → ℕ) (F G : Cube α → Prop) :=
  ∀ (m p : ℕ), 0 < m → Avoid (fun i => mask m p (v i)) F G

def Link (F G : Cube α → Prop) :=
  ∃ c : α → Fin 3, ∀ k, Avoid (fun i => c i = k) F G

lemma Cross.symm {v : α → ℕ} {F G : Cube α → Prop} (h : Cross v F G) : Cross v G F :=
  fun m p hm => (h m p hm).symm

lemma Cross.link {v : α → ℕ} {F G : Cube α → Prop} (h : Cross v F G)
    (hv : ∀ i, v i%3 ≠ 0) : Link F G := by
  refine ⟨fun i => col 1 0 (v i), fun k x y f g e =>
    h 1 (0+1*k.val) one_pos f g fun i a b => ?_⟩
  exact (mask_col one_pos 0 k (hv i)).2 (e i a b)

def Good (v : α → ℕ) := Function.Injective v ∧ ∀ i, 0 < v i

def Low (v : α → ℕ) := Good v ∧ ∀ i, v i%3 ≠ 0

end

/-! ## 1. Nested families and the induction on the sum of the labels -/

section

/-- Layer cake on a finite sample space. -/
lemma layers [Fintype α] [Nonempty α] (f g h : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (ht : ∀ t, 0 ≤ t → 7 * μ (fun x => t < f x) ≤
      μ (fun x => t < g x) + 2 * μ (fun x => t < h x)) :
    7 * av f ≤ av g + 2 * av h := by
  let s := univ.image f ∪ univ.image g ∪ univ.image h
  have hs : ∀ x, f x ∈ insert 0 s ∧ g x ∈ insert 0 s ∧ h x ∈ insert 0 s := by
    intro x
    simp [s]
  clear_value s
  induction s using Finset.induction_on_max generalizing f g h with
  | empty =>
    simp only [mem_insert, notMem_empty, or_false] at hs
    simp [funext (fun x => (hs x).1), funext (fun x => (hs x).2.1), funext (fun x => (hs x).2.2)]
  | insert b s hb ih =>
    let t := (insert (0:ℝ) s).max' (insert_nonempty _ _)
    have ht0 : 0 ≤ t := le_max' _ _ (mem_insert_self _ _)
    have hm : t ∈ insert 0 s := max'_mem _ _
    have hl (r : ℝ) (hr : r ∈ insert 0 (insert b s)) : r = b ∨ r ∈ insert 0 s := by
      simp only [mem_insert] at *; tauto
    have cut (r : ℝ) (hr0 : 0 ≤ r) (hr : r ∈ insert 0 (insert b s)) : min t r ∈ insert 0 s := by
      rcases hl r hr with e | e
      · subst r
        rw [min_eq_left (max'_le _ _ _ (by
          intro y hy
          rcases mem_insert.mp hy with hy|hy
          · subst y; exact hr0
          · exact (hb y hy).le))]
        exact hm
      · rcases min_choice t r with h|h <;> rw [h] <;> assumption
    have a := ih (fun x => min t (f x)) (fun x => min t (g x)) (fun x => min t (h x))
      (fun x => le_min ht0 (hf x)) (fun x => le_min ht0 (hg x)) (fun x => le_min ht0 (hh x))
      (by
        intro u hu
        by_cases e : u < t
        · simpa only [lt_min_iff, e, true_and] using ht u hu
        · simp [e, μ, I])
      (fun x => ⟨cut _ (hf x) (hs x).1, cut _ (hg x) (hs x).2.1, cut _ (hh x) (hs x).2.2⟩)
    have de (v : α → ℝ) (hv : ∀ x, v x ∈ insert 0 (insert b s)) :
        av v = av (fun x => min t (v x)) + max 0 (b-t) * μ (fun x => t < v x) := by
      unfold μ
      rw [← al, ← aa]
      apply ae; intro x
      by_cases k : t < v x
      · have e : v x = b := (hl _ (hv x)).resolve_right fun r => k.not_ge (le_max' _ _ r)
        rw [I, if_pos k, min_eq_left k.le, ← e, max_eq_right (sub_nonneg.mpr k.le)]
        ring
      · simp [I, k, min_eq_right (not_lt.mp k)]
    rw [de f (fun x => (hs x).1), de g (fun x => (hs x).2.1), de h (fun x => (hs x).2.2)]
    linarith only [a, mul_le_mul_of_nonneg_left (ht t ht0) (le_max_left 0 (b-t))]

end

section

structure Duo (α : Type) where
  f : Cube α → Prop
  g : Cube α → Prop
  inc : ∀ x, f x → g x
  up : Up f
  up' : Up g

def ov [Fintype α] [DecidableEq α] (F G : Cube α → Prop) := μ fun x => ¬F x ∧ ¬G (bar x)

lemma ov_comm [Fintype α] [DecidableEq α] (F G : Cube α → Prop) : ov F G = ov G F := by
  unfold ov; rw [← μbar]; simp only [barbar, and_comm]

def cost [Fintype α] [DecidableEq α] (a b : Duo α) := 7*μ a.f + μ a.g - 1 - 2*ov a.g b.g

/-- Section lemma, with the reflected overlap included. -/
def Rule [Fintype α] [DecidableEq α] (v : α → ℕ) :=
  ∃ w m : Duo α → ℝ,
    (∀ a, 0 ≤ w a ∧ 0 ≤ m a ∧ (w a = 0 ∨ m a = 0)) ∧
    (∀ a b, Link a.f b.g → Link b.f a.g → w a ≤ m b) ∧
    (∀ a b, Cross v a.f b.g → Cross v b.f a.g →
      cost a b + cost b a ≤ 7*(w a + w b) - m a - m b - 4*min (m a) (m b))

def Claim [Fintype α] [DecidableEq α] (v : α → ℕ) :=
  ∀ F G, (∀ x, F x → G x) → Cross v F G → 7*μ F ≤ 1-μ G + 2*ov G G

def upper (F : Cube α → Prop) (x : Cube α) := ∃ y ≤ x, F y

lemma liftClaim [Fintype α] [DecidableEq α] {v : α → ℕ}
    (h : ∀ a : Duo α, Cross v a.f a.g → cost a a ≤ 0) : Claim v := by
  intro F G hi hc
  have u (H : Cube α → Prop) : Up (upper H) := by
    rintro x y e ⟨z,k,g⟩; exact ⟨z,k.trans e,g⟩
  let a : Duo α := ⟨upper F, upper G, by
    rintro x ⟨y,e,g⟩; exact ⟨y,e,hi _ g⟩, u F, u G⟩
  have k := h a (by
    rintro m p hm x y ⟨x',ex,f⟩ ⟨y',ey,g⟩ e
    exact hc m p hm f g fun i b c =>
      e i (Bool.le_iff_imp.mp (ex i) b) (Bool.le_iff_imp.mp (ey i) c))
  have f : ∀ x, F x → a.f x := fun x b => ⟨x,le_rfl,b⟩
  have g : ∀ x, G x → a.g x := fun x b => ⟨x,le_rfl,b⟩
  have o : ov a.g a.g ≤ ov G G :=
    μmono fun x l => ⟨mt (g x) l.1, mt (g _) l.2⟩
  unfold cost at k
  linarith only [o,k,μmono f,μmono g]

lemma weigh [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {u : α → ℕ} {v : β → ℕ}
    (ih : Claim u) (h : Rule v) (a : Cube α → Duo β)
    (hl : ∀ m p, 0 < m → ∀ x y, (∀ i, x i = true → y i = true → mask m p (u i)) →
      Link (a x).f (a y).g)
    (hc : ∀ x, Cross v (a x).f (a (bar x)).g) :
    av (fun x => cost (a x) (a (bar x))) ≤ 0 := by
  obtain ⟨w,m,h0,h1,h2⟩ := h
  let W := fun x => w (a x)
  let M := fun x => m (a x)
  have k := layers W M (fun x => min (M x) (M (bar x)))
    (fun x => (h0 _).1) (fun x => (h0 _).2.1)
    (fun x => le_min (h0 _).2.1 (h0 _).2.1) (by
      intro t ht
      have g := ih (fun x => t < W x) (fun x => M x ≤ t) (by
        intro x e
        rcases (h0 (a x)).2.2 with l|l
        · exact (e.not_ge (l.trans_le ht)).elim
        · exact l.trans_le ht) (by
        intro d p hd x y f g e
        have l := h1 _ _ (hl d p hd x y e) (hl d p hd y x fun i b c => e i c b)
        exact f.not_ge (l.trans g))
      rw [← μnot] at g
      simp only [ov, not_le, lt_min_iff] at g ⊢; exact g)
  have j := am fun x => h2 _ _ (hc x) (by simpa only [barbar] using hc (bar x))
  let C := fun x => cost (a x) (a (bar x))
  change av (fun x => C x + cost (a (bar x)) (a x)) ≤
    av (fun x => 7*(W x+W (bar x)) - M x - M (bar x) - 4*min (M x) (M (bar x))) at j
  have e : av (fun x => cost (a (bar x)) (a x)) = av C := by
    simpa only [C, barbar] using abar C
  rw [aa, e, asub, asub, asub, al, aa, abar, abar, al] at j
  change av C ≤ 0
  linarith! only [j,k]

lemma splitClaim [Fintype α] [DecidableEq α] (v : α → ℕ) (s : α → Prop) [DecidablePred s]
    (hs : ∀ i, s i ↔ v i%3 = 0)
    (ih : Claim fun i : {i // s i} => v i)
    (hr : Rule fun i : {i // ¬s i} => v i) : Claim v := by
  apply liftClaim
  intro b h
  let a := fun x : Cube {i // s i} =>
    (⟨fun y => b.f (join s x y), fun y => b.g (join s x y),
      fun _ => b.inc _, fun _ _ e => b.up (join_mono s le_rfl e),
      fun _ _ e => b.up' (join_mono s le_rfl e)⟩ : Duo {i // ¬s i})
  have g : av (fun x => cost (a x) (a (bar x))) ≤ 0 := by
    refine weigh ih hr a ?_ ?_
    · intro m p hm x y e
      refine ⟨fun i => col m p (v i), ?_⟩
      intro k r t f g d
      apply h _ (p+m*k.val) hm f g
      intro i
      by_cases hi : s i
      · simp only [join, dif_pos hi]
        intro l q
        rw [mask_shift hm, (hs i).mp hi]
        simpa [mask] using e ⟨i,hi⟩ l q
      · simp only [join, dif_neg hi]
        intro l q
        exact (mask_col hm p k (mt (hs i).mpr hi)).2 (d ⟨i,hi⟩ l q)
    · intro x m p hm r t f g d
      apply h m p hm f g
      intro i
      by_cases hi : s i
      · simp [join,hi,bar]; grind
      · simp only [join, dif_neg hi]; exact d ⟨i,hi⟩
  unfold cost ov μ at g ⊢
  rw [ajoin s, ajoin s (fun x => I (b.g x)), ajoin s (fun x => I (¬b.g x ∧ ¬b.g (bar x)))]
  simp only [asub, aa, al, ac, bar_join] at g ⊢
  exact g

theorem nested (r : ∀ {β : Type} [Fintype β] [DecidableEq β] {u : β → ℕ}, Low u → Rule u)
    [Fintype α] [DecidableEq α] {v : α → ℕ} (hv : Good v) : Claim v := by
  generalize hn : ∑ i, v i = n
  induction n using Nat.strong_induction_on generalizing α with
  | h n ih =>
    by_cases empty : IsEmpty α
    · intro F G inc cr
      have h : μ F = 0 := by
        have k (x : Cube α) : ¬ F x := fun f =>
          cr 1 0 one_pos f (inc x f) fun i => isEmptyElim i
        simp [μ, I, k]
      rw [h]
      linarith [μ1 G, show 0 ≤ ov G G from μ0 _]
    have ne := not_isEmpty_iff.mp empty
    let s := fun i => v i%3 = 0
    by_cases h : ∀ i, s i
    · let u := fun i => v i / 3
      have e (i) : 3 * u i = v i := by
        have k := h i
        unfold u; unfold s at k; omega
      have h' : ∑ i, u i < n := by
        rw [← hn]
        exact sum_lt_sum_of_nonempty univ_nonempty fun i _ => by
          have := hv.2 i; have := e i; omega
      have hu : Good u := by
        refine ⟨fun i j hij => hv.1 ?_, fun i => ?_⟩
        · rw [← e i, ← e j, hij]
        · have := hv.2 i; have := e i; omega
      intro F G inc cr
      apply ih _ h' hu rfl F G inc
      intro m p hm x y f g d
      apply cr (3*m) p (by omega) f g
      intro i a b
      unfold mask
      rw [← e i, mul_assoc, Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]
      exact d i a b
    · have hn' : Nonempty {i // ¬s i} := by
        obtain ⟨i,hi⟩ := not_forall.mp h
        exact ⟨i,hi⟩
      have v' (p : α → Prop) : Good fun i : {i // p i} => v i :=
        ⟨hv.1.comp Subtype.val_injective, fun i => hv.2 i⟩
      refine splitClaim v s (fun _ => Iff.rfl) (ih _ ?_ (v' s) rfl)
        (r ⟨v' _,fun i => i.property⟩)
      rw [← hn, ← Fintype.sum_subtype_add_sum_subtype s v]
      exact Nat.lt_add_of_pos_right (sum_pos (fun i _ => hv.2 i.val) univ_nonempty)

lemma diagonal [Fintype α] [DecidableEq α] {v : α → ℕ} (h : Claim v) (F : Cube α → Prop) (hc : Cross v F F) :
    4*μ F ≤ 1 := by
  have k := h F F (fun _ => id) hc
  have e : ov F F = 1 - μ F - μ F := by
    unfold ov μ
    have w := abar (fun x => I (F x))
    calc
      _ = av (fun x => 1 - I (F x) - I (F (bar x))) := by
        apply ae; intro x
        have d : F x → ¬F (bar x) := fun f g =>
          hc 1 0 one_pos f g fun i a b => by simp [bar,a] at b
        by_cases a : F x
        · simp [I,a,d a]
        · by_cases b : F (bar x) <;> simp [a,b,I]
      _ = _ := by rw [asub, asub, ac,w]
  linarith only [e,k]

end

section

theorem sharp (r : ∀ {β : Type} [Fintype β] [DecidableEq β] {u : β → ℕ}, Low u → Rule u) :
    type_of% @OMA.S_arxiv_2304_14167.main := by
  intro n F hF h
  let J := Icc 1 n
  let v := fun i : J => i.val
  let enc := fun (A : Finset ℕ) (i : J) => decide (i.val ∈ A)
  have good : Good v :=
    ⟨Subtype.val_injective, fun i => (mem_Icc.mp i.property).1⟩
  have inj : (F.image enc).card = F.card := by
    apply card_image_iff.mpr
    intro A a B b e
    ext i
    by_cases hi : i ∈ J
    · have q := congrFun e ⟨i,hi⟩
      simpa [enc] using q
    · exact iff_of_false (fun l => hi (hF A a l)) (fun l => hi (hF B b l))
  have k := diagonal (nested r good) (fun x => x ∈ F.image enc) (by
    intro m p hm x y ax by' d
    obtain ⟨A,a,rfl⟩ := mem_image.mp ax
    obtain ⟨B,b,rfl⟩ := mem_image.mp by'
    have w (i) (hi : i ∈ A ∩ B) : mask m p i :=
      d ⟨i,hF A a (mem_inter.mp hi).1⟩ (by simpa [enc] using (mem_inter.mp hi).1)
        (by simpa [enc] using (mem_inter.mp hi).2)
    obtain ⟨i,hi,j,hj,l,hl,e⟩ := h A a B b
    exact mask_free hm e (w _ hi) (w _ hj) (w _ hl))
  have em : ∀ S : Finset (Cube J), μ (fun x => x ∈ S) = S.card / (2:ℝ)^n := by
    intro S
    unfold μ I
    rw [av_eq, @sum_boole (Cube J) ℝ _ (fun x => x ∈ S) (fun x => Classical.propDecidable _) univ]
    simp [Cube, J, Nat.card_Icc]
  rw [em, inj, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul] at k
  exact_mod_cast k

end

/-! ## 2. Projection by entropy and the linked-family estimates -/

section

def proj (s : α → Prop) (F : Cube α → Prop) (x : Cube α) :=
  ∃ y, F y ∧ ∀ i, x i ≠ y i → s i

lemma proj_refl (s : α → Prop) {F : Cube α → Prop} {x} (h : F x) : proj s F x :=
  ⟨x,h,fun _ e => (e rfl).elim⟩

lemma Sep.disj {s : α → Prop} {F G : Cube α → Prop} (h : Sep s F G) (x) :
    proj s F x → proj s G x → False := by
  rintro ⟨y,f,a⟩ ⟨z,g,b⟩
  exact h f g fun i e => if h' : x i = y i then b i (h' ▸ e) else a i h'

abbrev Rest (i : α) := {j // j ≠ i}

variable [DecidableEq α]

def put (i : α) (b : Bool) (x : Cube (Rest i)) : Cube α :=
  fun j => if h : j = i then b else x ⟨j,h⟩

@[simp] lemma put_self (i : α) (b : Bool) (x : Cube (Rest i)) : put i b x i = b := by simp [put]
@[simp] lemma put_ne (i : α) (b : Bool) (x : Cube (Rest i)) (j : Rest i) :
    put i b x j = x j := by simp [put, j.property]

lemma bar_put (i : α) (b : Bool) (x : Cube (Rest i)) :
    bar (put i b x) = put i (!b) (bar x) := by
  funext j; by_cases e : j = i <;> simp [e,bar,put]

lemma aput [Fintype α] (i : α) (f : Cube α → ℝ) :
    av f = (av (fun x => f (put i true x)) + av (fun x => f (put i false x))) / 2 := by
  rw [← aeqv (Equiv.piSplitAt i (fun _ => Bool)).symm f, aprod, abool]
  have e (b : Bool) (x : Cube (Rest i)) :
      (Equiv.piSplitAt i (fun _ => Bool)).symm (b,x) = put i b x := by
    funext j; by_cases h : j = i <;> simp [Equiv.piSplitAt_symm_apply,put,h]
  simp only [e]

lemma μput [Fintype α] (i : α) (F : Cube α → Prop) :
    μ F = (μ (fun x => F (put i true x)) + μ (fun x => F (put i false x))) / 2 :=
  aput i fun x => I (F x)

lemma proj_put (i : α) {s : α → Prop} {F : Cube α → Prop} {a b : Bool} (h : a = b ∨ s i)
    (x : Cube (Rest i)) (hx : proj (fun j : Rest i => s j) (fun y => F (put i a y)) x) :
    proj s F (put i b x) := by
  obtain ⟨y,f,k⟩ := hx
  refine ⟨_,f,fun j e => ?_⟩
  by_cases u : j = i
  · subst j; simp at e; exact h.resolve_left (Ne.symm e)
  · exact k ⟨j,u⟩ (by simpa [put,u] using e)

open Real

lemma log_line {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c) :
    a*(log b - log a - log c) ≤ b/c - a := by
  rcases ha.eq_or_lt with e|e
  · subst a; simpa using div_nonneg hab hc.le
  have hb := e.trans_le hab
  rw [← log_div hb.ne' e.ne', ← log_div (by positivity) hc.ne']
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < b/a/c)) ha).trans
  field_simp
  exact le_of_eq (by ring)

lemma log_split {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : a ≤ p) (hq : b ≤ q) :
    a*(log p-log a)+b*(log q-log b) ≤
    (a+b)*(log ((p+q)/2)-log ((a+b)/2)) := by
  rcases (add_nonneg ha hb).eq_or_lt with e|e
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha',hb']
  have f := e.trans_le (add_le_add hp hq)
  let c := (p+q)/(a+b)
  have hc : 0 < c := div_pos f e
  have ec : p/c + q/c = a+b := by
    rw [← add_div]; unfold c; field_simp
  have t : log ((p+q)/2) - log ((a+b)/2) = log c := by
    rw [← log_div (by positivity) (by positivity)]; congr 1; unfold c; field_simp
  rw [t]
  linarith only [ec, log_line ha hp hc, log_line hb hq hc]

lemma xlog_mono {a p q : ℝ} (ha : 0 ≤ a) (hp : a ≤ p) (hq : p ≤ q) :
    a*log p ≤ a*log q := by
  rcases ha.eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (log_le_log (h.trans_le hp) hq) ha

end

section

open Real
variable [Fintype α] [DecidableEq α]

/-- Entropy deficits multiplied by the original density. The zero-density
case does not require a separate conditional distribution. -/
lemma deficits (F : Cube α → Prop) :
    ∃ w : α → ℝ, (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) = -(μ F * log (μ F)) ∧
      ∀ s : α → Prop, -(μ F * log (μ (proj s F))) ≤ ∑ i, I (¬s i)*w i := by
  generalize hn : Fintype.card α = n
  induction n using Nat.strong_induction_on generalizing α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl e =>
      have u (x : Cube α) : x = (fun _ => false) := by funext i; exact isEmptyElim i
      have a (G : Cube α → Prop) : μ G = I (G (fun _ => false)) :=
        (ae (g := fun _ => I (G (fun _ => false))) fun x => congrArg (fun z => I (G z)) (u x)).trans (ac _)
      have z (G : Cube α → Prop) : log (μ G) = 0 := by
        rw [a]; unfold I; split <;> simp
      exact ⟨fun _ => 0, fun _ => le_rfl, by simp [z], fun _ => by simp [z]⟩
    | inr e =>
      obtain ⟨i⟩ := e
      have lt : Fintype.card (Rest i) < n := hn ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      let f := fun b x => F (put i b x)
      let a := μ (f true)
      let b := μ (f false)
      have ha : 0 ≤ a := μ0 _
      have hb : 0 ≤ b := μ0 _
      have hf : μ F = (a+b)/2 := μput i F
      obtain ⟨u,hu,eu,lu⟩ := ih _ lt (f true) rfl
      obtain ⟨v,hv,ev,lv⟩ := ih _ lt (f false) rfl
      let d := (a*log a+b*log b)/2 - μ F * log (μ F)
      have hd : 0 ≤ d := by
        have k := log_split ha hb (show a ≤ 1 from μ1 _) (show b ≤ 1 from μ1 _)
        norm_num at k
        unfold d; rw [hf]; linarith
      let w := fun j => if h : j = i then d else (u ⟨j,h⟩ + v ⟨j,h⟩)/2
      have wi : w i = d := by simp [w]
      have wj (j : Rest i) : w j = (u j + v j)/2 := by simp [w,j.property]
      refine ⟨w,?_,?_,?_⟩
      · intro j; unfold w; split
        · exact hd
        · exact div_nonneg (add_nonneg (hu _) (hv _)) (by norm_num)
      · rw [Fintype.sum_eq_add_sum_subtype_ne _ i,wi]
        simp only [wj, ← sum_div, sum_add_distrib, eu, ev]
        unfold d a b; ring
      intro s
      let t := fun j : Rest i => s j
      let p := fun b => μ (proj t (f b))
      have hp (c) : μ (f c) ≤ p c := μmono fun _ => proj_refl _
      let q := fun b => μ (fun x => proj s F (put i b x))
      have hq (c e) (l : c = e ∨ s i) : p c ≤ q e := μmono (proj_put i l)
      have he : μ (proj s F) = (q true+q false)/2 := μput i _
      have su := lu t
      have sv := lv t
      change -(a*log (p true)) ≤ _ at su
      change -(b*log (p false)) ≤ _ at sv
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i,wi]
      have eq : (∑ j : Rest i, I (¬s j) * w j) =
          ((∑ j, I (¬t j)*u j) + (∑ j, I (¬t j)*v j))/2 := by
        rw [← sum_add_distrib, sum_div]
        apply sum_congr rfl; intro j _
        rw [wj]; unfold t; ring
      rw [eq]
      by_cases k : s i
      · have h (c) : p c ≤ μ (proj s F) := by
          rw [he]; linarith only [hq c true (.inr k),hq c false (.inr k)]
        rw [show I (¬s i) = 0 by simp [I,k],hf]
        linarith only [su,sv,xlog_mono ha (hp _) (h true),xlog_mono hb (hp _) (h false)]
      · have h : (p true+p false)/2 ≤ μ (proj s F) := by
          rw [he]; linarith only [hq true true (.inl rfl),hq false false (.inl rfl)]
        have j : μ F ≤ (p true+p false)/2 := by
          rw [hf]; exact div_le_div_of_nonneg_right (add_le_add (hp _) (hp _)) (by norm_num)
        have l := xlog_mono (μ0 F) j h
        rw [show I (¬s i) = 1 by simp [I,k]]
        unfold d; rw [hf] at l ⊢
        linarith only [su,sv,l,log_split ha hb (hp true) (hp false)]

lemma tangent (F : Cube α → Prop) {a : ℝ} (ha : 0 < a) :
    ∃ w : α → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ s : α → Prop,
      (μ F)^a - μ (proj s F) ≤ (1-a)*(∑ i, w i) - ∑ i, I (s i)*w i := by
  rcases (μ0 F).eq_or_lt with h|h
  · exact ⟨fun _ => 0,fun _ => le_rfl,fun s => by
      simpa [← h, Real.zero_rpow ha.ne'] using μ0 (proj s F)⟩
  obtain ⟨w,hw,ew,lw⟩ := deficits F
  let z := (μ F)^a
  have hz : 0 < z := rpow_pos_of_pos h _
  refine ⟨fun i => z/μ F*w i,fun i => mul_nonneg (by positivity) (hw i),?_⟩
  intro s
  have d := lw s
  simp only [I_not,sub_mul,one_mul,sum_sub_distrib,ew] at d
  have g : 0 < μ (proj s F) := h.trans_le (μmono fun _ => proj_refl _)
  have k := log_le_sub_one_of_pos (div_pos g hz)
  rw [log_div g.ne' hz.ne', show log z = a*log (μ F) from log_rpow h _] at k
  have m := (le_sub_iff_add_le.mp k)
  rw [le_div_iff₀ hz] at m
  change z - _ ≤ _
  simp only [mul_left_comm (I _) (z / μ F),← mul_sum, ew]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left d hz.le,mul_le_mul_of_nonneg_right m h.le]

def Covers [Fintype β] (P : (β → Prop) → Prop) (r : ℝ) :=
  ∀ w : β → ℝ, (∀ i, 0 ≤ w i) →
    ∃ s, P s ∧ r * (∑ i, w i) ≤ ∑ i, I (s i) * w i

lemma projection {P : (α → Prop) → Prop} {a : ℝ} (ha : 0 < a) (h : Covers P (1-a))
    (F : Cube α → Prop) :
    ∃ s, P s ∧ (μ F)^a ≤ μ (proj s F) := by
  obtain ⟨w,hw,lw⟩ := tangent F ha
  obtain ⟨s,hs,ls⟩ := h w hw
  exact ⟨s,hs,by linarith only [ls,lw s]⟩

lemma proj_pair {P : (α → Prop) → Prop} {a : ℝ} (ha : 0 < a) (h : Covers P (1-a))
    {F G : Cube α → Prop} (k : ∀ s, P s → Sep s F G) :
    (μ F)^a + (μ G)^a ≤ 1 := by
  obtain ⟨u,hu,lu⟩ := tangent F ha
  obtain ⟨v,hv,lv⟩ := tangent G ha
  obtain ⟨s,hs,ls⟩ := h (fun i => u i + v i) fun i => add_nonneg (hu i) (hv i)
  simp only [mul_add,sum_add_distrib] at ls
  linarith only [ls,lu s,lv s,μdisj (k s hs).disj]

end

section

lemma thirds [Fintype α] (c : α → Fin 3) :
    Covers (fun s => ∃ k, s = fun i => c i = k) (1-2/3) := by
  intro w _
  obtain ⟨k,_,hk⟩ := exists_le_of_sum_le (univ_nonempty (α := Fin 3))
    (f := fun _ => (1-2/3)*(∑ i, w i)) (g := fun k => ∑ i, I (c i = k)*w i) (by
      rw [sum_comm (f := fun k i => I (c i = k) * w i)]
      simp [I,ite_mul]
      linarith)
  exact ⟨_,⟨k,rfl⟩,hk⟩

variable [DecidableEq α]

def atBit (F : Cube α → Prop) (i : α) (a : Bool) := fun x => F (put i a x)

lemma Avoid.bit {s : α → Prop} {F G : Cube α → Prop} (h : Avoid s F G)
    (i : α) (a b : Bool) (e : a = true → b = true → s i) :
    Avoid (fun j : Rest i => s j) (atBit F i a) (atBit G i b) := by
  intro x y f g d
  apply h f g
  intro j
  by_cases k : j = i
  · subst j; simpa using e
  · simpa [put,k] using d ⟨j,k⟩

variable [Fintype α]

lemma Avoid.mass {s : α → Prop} {F G : Cube α → Prop} (h : Avoid s F G) :
    μ F + μ G ≤ 1 := by
  rw [← μbar G]
  exact μdisj fun x f g => h.sep f g fun _ e => (e rfl).elim

lemma Link.small {F G : Cube α → Prop} (h : Link F G) :
    (μ G)^(2/3:ℝ) + μ F ≤ 1 := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨s,⟨k,rfl⟩,l⟩ := projection (a := (2/3:ℝ)) (by norm_num) (thirds c) G
  have d := μdisj ((hc k).symm.sep.disj)
  have m : μ F ≤ μ (proj (fun i => c i = k) (fun x => F (bar x))) := by
    rw [← μbar F]; exact μmono fun x f => ⟨x,f,fun _ e => (e rfl).elim⟩
  exact (add_le_add l m).trans d

def miss (F : Cube α → Prop) (i j : α) := μ fun x => x i ∧ x j ∧ ¬F x

lemma Link.star {F G : Cube α → Prop} (h : Link F G) {i j : α} (hij : j ≠ i)
    (hs : miss F i j ≤ 0.028) : μ G ≤ 0.25 + 2.34*miss F i j := by
  let k : Rest i := ⟨j,hij⟩
  let U := atBit (atBit F i true) k true
  let V := fun a b => atBit (atBit G i a) k b
  have e : 4*miss F i j = 1 - μ U := by
    unfold miss
    rw [μput i,μput k]
    rw [← μnot U]
    simp [put,hij,k,μ,I,U,atBit]
    ring
  obtain ⟨c,hc⟩ := h
  have a : μ U + μ (V true false) ≤ 1 :=
    (((hc (c i)).bit i true true (by simp)).bit k true false (by simp)).mass
  have b : μ U + μ (V false true) ≤ 1 :=
    (((hc (c j)).bit i true false (by simp)).bit k true true (by simp [k])).mass
  have l : Link U (V false false) :=
    ⟨fun z => c z.val.val,fun t =>
      ((hc t).bit i true false (by simp)).bit k true false (by simp)⟩
  have m : μ (V false false) ≤ 1.36*miss F i j := by
    have z : 0 ≤ miss F i j := μ0 _
    have f := μ0 (V false false)
    have q : μ (V false false)^(2/3:ℝ) ≤ 4*miss F i j := by linarith only [l.small,e]
    have q' := pow_le_pow_left₀ (Real.rpow_nonneg f _) q 3
    rw [← Real.rpow_mul_natCast f] at q'
    norm_num at q'
    apply (sq_le_sq₀ f (by positivity : 0 ≤ 1.36*miss F i j)).mp
    linarith only [q', mul_le_mul_of_nonneg_right hs (sq_nonneg (miss F i j)), sq_nonneg (miss F i j)]
  have v : μ G = (μ (V true true)+μ (V true false)+μ (V false true)+μ (V false false))/4 := by
    rw [μput i,μput k,μput k (fun x => G (put i false x))]
    unfold V atBit; ring
  linarith only [e,v,a,b,m,μ1 (V true true)]

end

/-! ## Reduction to three biased bits and the cubic bound -/

section

def OK (x : ℝ) := 0 ≤ x ∧ x ≤ 1

lemma okμ [Fintype α] [Nonempty α] (F : α → Prop) : OK (μ F) := ⟨μ0 _,μ1 _⟩

def mix (t x y : ℝ) := t*x + (1-t)*y

lemma mix_mono {t x y z w : ℝ} (ht : OK t) (a : x ≤ z) (b : y ≤ w) :
    mix t x y ≤ mix t z w :=
  add_le_add (mul_le_mul_of_nonneg_left a ht.1) (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr ht.2))

lemma mix_self (t x : ℝ) : mix t x x = x := by unfold mix; ring

lemma mix_ok {t x y : ℝ} (ht : OK t) (a : OK x) (b : OK y) : OK (mix t x y) :=
  ⟨(mix_self t 0).symm.trans_le (mix_mono ht a.1 b.1), (mix_mono ht a.2 b.2).trans_eq (mix_self _ _)⟩

def bi (t : ℝ) (f : Bool → ℝ) := mix t (f true) (f false)

lemma av_bi [Fintype α] (t : ℝ) (f : α → Bool → ℝ) :
    av (fun x => bi t (f x)) = bi t fun y => av fun x => f x y := by
  simp only [bi, mix, aa, al]

lemma bi_comm (s t : ℝ) (f : Bool → Bool → ℝ) :
    bi s (fun x => bi t (f x)) = bi t fun y => bi s fun x => f x y := by
  unfold bi mix; ring

lemma above [Fintype α] [Nonempty α] (f : α → ℝ) : ∃ x, av f ≤ f x := by
  by_contra! h
  have k : av f < av (fun _ : α => av f) := by
    rw [av_eq (fun _ : α => av f),av_eq f]
    exact div_lt_div_of_pos_right (sum_lt_sum_of_nonempty univ_nonempty fun x _ => by simpa only [av_eq] using h x)
        (by exact_mod_cast Fintype.card_pos)
  exact (lt_irrefl _) (k.trans_eq (ac _))

/-- With the first mean fixed, two points suffice to majorize the second. -/
lemma two [Fintype α] [Nonempty α] (f g : α → ℝ) :
    ∃ (p : ℝ) (u : Bool → α), OK p ∧ bi p (fun x => f (u x)) = av f ∧ av g ≤ bi p (fun x => g (u x)) := by
  let X := av f
  let Y := av g
  by_cases u : ∀ x, f x = X
  · obtain ⟨i,h⟩ := above g
    exact ⟨1,fun _ => i,⟨zero_le_one,le_rfl⟩, (mix_self _ (f i)).trans (u i), h.trans_eq (mix_self _ _).symm⟩
  have below : ∃ i, f i < X := by
    by_contra! h
    obtain ⟨i,hi⟩ := not_forall.mp u
    have k : av (fun _ : α => X) < av f := by
      rw [av_eq, av_eq]
      exact div_lt_div_of_pos_right (sum_lt_sum (fun j _ => h j)
        ⟨i,mem_univ _,lt_of_le_of_ne (h i) (Ne.symm hi)⟩) (by exact_mod_cast Fintype.card_pos)
    rw [ac] at k; exact lt_irrefl _ k
  obtain ⟨i,hi,hmax⟩ := exists_max_image (univ.filter fun i => f i < X)
    (fun i => (g i-Y)/(X-f i)) (by simpa [Finset.Nonempty] using below)
  let m := (g i-Y)/(X-f i)
  have l := (mem_filter.mp hi).2
  have dm : m*(X-f i) = g i-Y := div_mul_cancel₀ _ (by linarith)
  have good : ∃ j, X ≤ f j ∧ Y ≤ g j+m*(f j-X) := by
    by_contra! k
    have z : ∀ j, g j+m*(f j-X) ≤ Y := by
      intro j; rcases lt_or_ge (f j) X with a|a
      · have d : (g j-Y)/(X-f j) ≤ m := hmax j (by simp [a])
        linarith only [(div_le_iff₀ (by linarith : 0 < X-f j)).mp d]
      · exact (k j a).le
    obtain ⟨j,hj⟩ := above f
    have t : av (fun i => g i+m*(f i-X)) < av (fun _ : α => Y) := by
      rw [av_eq, av_eq]
      exact div_lt_div_of_pos_right (sum_lt_sum (fun j _ => z j)
        ⟨j,mem_univ _,k j hj⟩) (by exact_mod_cast Fintype.card_pos)
    simp [aa,al,asub,X,Y] at t
  obtain ⟨j,r,d⟩ := good
  have pos : 0 < f j-f i := by linarith
  let p := (f j-X)/(f j-f i)
  have hp : OK p := ⟨div_nonneg (by linarith) pos.le, (div_le_one pos).mpr (by linarith)⟩
  have k : p*(f j-f i) = f j-X := div_mul_cancel₀ _ pos.ne'
  refine ⟨p,fun b => if b then i else j,hp,?_,?_⟩
  · change mix p (f i) (f j) = X
    unfold mix; linarith only [k]
  · change Y ≤ mix p (g i) (g j)
    unfold mix
    linarith only [congrArg (m*·) k,congrArg (p*·) dm,mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hp.2)]

end

section

open Real

lemma amgm3 {x y z : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ z) :
    27*x*y*z ≤ (x+y+z)^3 := by
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁:=1/3) (w₂:=1/3) (w₃:=1/3)
    (by norm_num) (by norm_num) (by norm_num) a b c (by norm_num)
  have k := pow_le_pow_left₀ (by positivity) h 3
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast a,← Real.rpow_mul_natCast b,
    ← Real.rpow_mul_natCast c] at k
  norm_num at k
  linarith only [k]

lemma root2 {x y f : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (e : f ≤ x*y) :
    2*√f ≤ x+y := by
  apply (sq_le_sq₀ (by positivity) (by positivity : 0 ≤ x+y)).mp
  have k := Real.sqrt_le_sqrt e
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg f) k 2
  rw [sq_sqrt (mul_nonneg x0 y0)] at h
  nlinarith only [h, sq_nonneg (x-y)]

lemma roots {x y f g : ℝ} (x0 : OK x) (y0 : OK y) (a : f ≤ x*y) (b : g ≤ (1-x)*(1-y)) :
    √f+√g ≤ 1 := by
  linarith only [root2 x0.1 y0.1 a,root2 (sub_nonneg.mpr x0.2) (sub_nonneg.mpr y0.2) b]

def Fit (x y : ℝ) := ∃ u v : ℝ, OK u ∧ OK v ∧ x ≤ u ∧ y ≤ v ∧
  (27*u^2 ≤ (1+2*u-v)^3 ∨ 27*v^2 ≤ (1+2*v-u)^3)

lemma Fit.symm {x y : ℝ} (h : Fit x y) : Fit y x := by
  obtain ⟨u,v,a,b,c,d,e⟩ := h; exact ⟨v,u,b,a,d,c,e.symm⟩

lemma Fit.down {x y u v : ℝ} (h : Fit u v) (a : x ≤ u) (b : y ≤ v) : Fit x y := by
  obtain ⟨i,j,c,d,e,f,g⟩ := h; exact ⟨i,j,c,d,a.trans e,b.trans f,g⟩

lemma fit_rect {x y u v : ℝ} (a : OK x) (b : OK y) (c : OK u) (d : OK v)
    (e : x ≤ u*v) (f : y ≤ (1-u)*(1-v)) : Fit x y := by
  refine ⟨x,y,a,b,le_rfl,le_rfl,.inl ?_⟩
  have t := roots c d e f
  have h := pow_le_pow_left₀ (sqrt_nonneg y) (show √y ≤ 1-√x by linarith) 2
  rw [sq_sqrt b.1] at h
  have m := amgm3 a.1 (sqrt_nonneg x) (sqrt_nonneg x)
  have l := sq_sqrt a.1
  have h' : x+√x+√x ≤ 1+2*x-y := by linarith
  exact le_trans (by nlinarith only [m,congrArg (27*x*·) l])
    (pow_le_pow_left₀ (by have := a.1; positivity) h' 3)

lemma fit_mono3 {x y u v w : ℝ} (a : OK x) (b : OK y) (c : OK u) (d : OK v) (e : OK w)
    (h : x = u*v*w) (k : y ≤ 1-u*v-u*w-v*w+2*x) : Fit x y := by
  refine ⟨x,y,a,b,le_rfl,le_rfl,.inl ?_⟩
  have hu := c.1
  have hv := d.1
  have hw := e.1
  have m := amgm3 (mul_nonneg hu hv) (mul_nonneg hu hw) (mul_nonneg hv hw)
  calc
    27*x^2 = 27*(u*v)*(u*w)*(v*w) := by rw [h]; ring
    _ ≤ _ := m.trans (pow_le_pow_left₀ (by positivity) (by linarith) 3)

end

section

abbrev Tri := Bool → Bool → Bool → Prop

def D3 (F G : α → β → γ → Prop) :=
  ∀ ⦃x y z u v w⦄, F x y z → G u v w →
    (x = u → y ≠ v) ∧ (y = v → z ≠ w) ∧ (z = w → x ≠ u)

def rot (F : α → β → γ → Prop) := fun y z x => F x y z

lemma D3.turn {F G : α → β → γ → Prop} (h : D3 F G) : D3 (BM.rot F) (BM.rot G) :=
  fun _ _ _ _ _ _ f g => ⟨(h f g).2.1,(h f g).2.2,(h f g).1⟩

lemma D3.symm {F G : α → β → γ → Prop} (h : D3 F G) : D3 G F := by
  intro x y z u v w g f
  have e := h f g
  exact ⟨fun a b => e.1 a.symm b.symm, fun a b => e.2.1 a.symm b.symm,
    fun a b => e.2.2 a.symm b.symm⟩

def m3 (p q r : ℝ) (F : Tri) := bi p fun x => bi q fun y => bi r fun z => I (F x y z)

lemma m3_ok {p q r : ℝ} (hp : OK p) (hq : OK q) (hr : OK r) (F : Tri) :
    OK (m3 p q r F) := by
  unfold m3 bi
  repeat' first | apply mix_ok hp | apply mix_ok hq | apply mix_ok hr
  all_goals exact ⟨I0 _,I1 _⟩

lemma m3_rot (p q r : ℝ) (F : Tri) : m3 p q r F = m3 q r p (rot F) := by
  unfold m3 rot
  rw [bi_comm]
  exact congrArg (bi q) (funext fun y => bi_comm p r _)

lemma bi_mono {p : ℝ} (hp : OK p) {f g : Bool → ℝ} (h : ∀ x, f x ≤ g x) :
    bi p f ≤ bi p g := mix_mono hp (h _) (h _)

lemma reduced [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {F G : α → β → γ → Prop} (d : D3 F G) :
    ∃ (p q r : ℝ) (A B : Tri), OK p ∧ OK q ∧ OK r ∧ D3 A B ∧
      (av fun x => av fun y => av fun z => I (F x y z)) = m3 p q r A ∧
      (av fun x => av fun y => av fun z => I (G x y z)) ≤ m3 p q r B := by
  obtain ⟨p,u,hp,ep,lp⟩ := two (fun x => av fun y => av fun z => I (F x y z))
    (fun x => av fun y => av fun z => I (G x y z))
  obtain ⟨q,v,hq,eq,lq⟩ := two (fun y => bi p fun x => av fun z => I (F (u x) y z))
    (fun y => bi p fun x => av fun z => I (G (u x) y z))
  obtain ⟨r,w,hr,er,lr⟩ := two (fun z => bi q fun y => bi p fun x => I (F (u x) (v y) z))
    (fun z => bi q fun y => bi p fun x => I (G (u x) (v y) z))
  refine ⟨p,q,r,fun x y z => F (u x) (v y) (w z),fun x y z => G (u x) (v y) (w z),
    hp,hq,hr,?_,?_,?_⟩
  · intro x y z a b c f g
    have e := d f g
    exact ⟨fun j k => e.1 (congrArg u j) (congrArg v k),fun j k =>
      e.2.1 (congrArg v j) (congrArg w k),fun j k => e.2.2 (congrArg w j) (congrArg u k)⟩
  · simp only [av_bi] at eq er
    rw [← ep,← eq,← er]
    unfold m3 bi mix; ring
  · simp only [av_bi] at lq lr
    exact (lp.trans (lq.trans lr)).trans_eq (by unfold m3 bi mix; ring)

def Single (F : Tri) := ∀ ⦃a b c d e f⦄, F a b c → F d e f → a=d ∧ b=e ∧ c=f
def Axis (F G : Tri) := ∀ ⦃a b c d e f⦄, F a b c → G d e f → a ≠ d

lemma D3.axis {F G : Tri} (h : D3 F G) (g : ¬ Single G)
    {a b c d e f} (u : F a b c) (v : F d e f) (w : a ≠ d) :
    Axis (rot F) (rot G) ∨ Axis (rot (rot F)) (rot (rot G)) := by
  have bin : ∀ {x y z : Bool}, y ≠ x → z ≠ x → y = z := by decide
  have a2 (x y z) (j : G x y z) : (b=e → y ≠ b) ∧ (b≠e → z ≠ c) := by
    have p := h u j
    have q := h v j
    constructor
    · rintro rfl hy
      exact w (bin (fun l => p.1 l hy.symm) (fun l => q.1 l hy.symm))
    · intro hbc zc
      have dx : d = x := bin (Ne.symm w) (Ne.symm (p.2.2 zc.symm))
      exact hbc (bin (fun l => p.2.1 l zc.symm) (q.1 dx))
  by_cases t : b = e
  · left
    intro k l m i j n p q he
    apply g
    intro x y z s t' r f₁ f₂
    have A := h (show F m k l from p) f₁
    have B := h (show F m k l from p) f₂
    have C := (a2 _ _ _ (show G n i j from q)).1 t
    have D := (a2 _ _ _ f₁).1 t
    have E := (a2 _ _ _ f₂).1 t
    have h₁ := he.trans (bin C D)
    have h₂ := he.trans (bin C E)
    exact ⟨bin (fun e => A.1 e.symm h₁) (fun e => B.1 e.symm h₂),bin D E,
      bin (A.2.1 h₁).symm (B.2.1 h₂).symm⟩
  · right
    intro k l m i j n p q he
    apply g
    intro x y z s t' r f₁ f₂
    have A := h (show F l m k from p) f₁
    have B := h (show F l m k from p) f₂
    have C := (a2 _ _ _ (show G j n i from q)).2 t
    have D := (a2 _ _ _ f₁).2 t
    have E := (a2 _ _ _ f₂).2 t
    have h₁ := he.trans (bin C D)
    have h₂ := he.trans (bin C E)
    exact ⟨bin (A.2.2 h₁).symm (B.2.2 h₂).symm,
      bin (fun e => A.2.1 e.symm h₁) (fun e => B.2.1 e.symm h₂),bin D E⟩

end

section

variable {p q r : ℝ} {F G : Tri}

lemma bio (p : ℝ) (x : Bool) (h : OK p) : OK (bi p (fun y => I (y=x))) :=
  mix_ok h ⟨I0 _,I1 _⟩ ⟨I0 _,I1 _⟩

lemma tri_le (hp : OK p) (hq : OK q) (hr : OK r) {H : Bool → Bool → Bool → ℝ}
    (h : ∀ x y z, I (F x y z) ≤ H x y z) :
    m3 p q r F ≤ bi p fun x => bi q fun y => bi r fun z => H x y z :=
  bi_mono hp fun x => bi_mono hq fun y => bi_mono hr fun z => h x y z

lemma fit_single (hp : OK p) (hq : OK q) (hr : OK r) (h : D3 F G) (s : Single F) :
    Fit (m3 p q r F) (m3 p q r G) := by
  by_cases hf : ∃ a b c, F a b c
  · obtain ⟨a,b,c,f⟩ := hf
    have d (x y z : Bool) : F x y z ↔ x = a ∧ y = b ∧ z = c := by
        refine ⟨fun l => s l f,?_⟩
        rintro ⟨rfl,rfl,rfl⟩; exact f
    refine fit_mono3 (m3_ok hp hq hr F) (m3_ok hp hq hr G) (bio p a hp) (bio q b hq) (bio r c hr) ?_ ?_
    · simp only [m3,d,I_and,bi,mix]; ring
    · have j (x y z : Bool) : I (G x y z) ≤
          1 - I (x=a)*I (y=b) - I (x=a)*I (z=c) - I (y=b)*I (z=c) +
          2*(I (x=a)*(I (y=b)*I (z=c))) := by
        by_cases g : G x y z
        · rw [I, if_pos g]
          have k := h.symm g f
          by_cases A : x=a <;> by_cases B : y=b <;> by_cases C : z=c <;>
            norm_num [I,A,B,C] <;> tauto
        · rw [I, if_neg g]
          by_cases A : x=a <;> by_cases B : y=b <;> by_cases C : z=c <;> norm_num [I,A,B,C]
      apply (tri_le hp hq hr j).trans_eq
      simp only [m3,d,I_and,bi,mix]; ring
  · push Not at hf
    have z : m3 p q r F = 0 := by simp [m3,bi,mix,I,hf]
    rw [z]
    exact ⟨0,1,⟨le_rfl,zero_le_one⟩,⟨zero_le_one,le_rfl⟩,le_rfl,(m3_ok hp hq hr G).2,
      .inl (by norm_num)⟩

lemma fit_axis (hp : OK p) (hq : OK q) (hr : OK r) (h : D3 F G) (s : Axis F G) :
    Fit (m3 p q r F) (m3 p q r G) := by
  let U := fun x => ∃ y z, F x y z
  let V := fun y z => ∃ x, F x y z
  let a := bi p fun x => I (U x)
  let b := bi q fun y => bi r fun z => I (V y z)
  have ha : OK a := mix_ok hp ⟨I0 _,I1 _⟩ ⟨I0 _,I1 _⟩
  have hb : OK b := mix_ok hq (mix_ok hr ⟨I0 _,I1 _⟩ ⟨I0 _,I1 _⟩)
    (mix_ok hr ⟨I0 _,I1 _⟩ ⟨I0 _,I1 _⟩)
  refine fit_rect (m3_ok hp hq hr F) (m3_ok hp hq hr G) ha hb ?_ ?_
  · have l (x y z) : I (F x y z) ≤ I (U x ∧ V y z) :=
      I_mono fun f => ⟨⟨y,z,f⟩,x,f⟩
    apply (tri_le hp hq hr l).trans_eq
    simp only [I_and,a,b,bi,mix]; ring
  · have l (x y z) : I (G x y z) ≤ I (¬U x ∧ ¬V y z) := by
      apply I_mono; intro g
      constructor
      · rintro ⟨u,v,f⟩; exact s f g rfl
      · rintro ⟨u,f⟩; exact (h f g).2.1 rfl rfl
    apply (tri_le hp hq hr l).trans_eq
    simp only [I_and,I_not,a,b,bi,mix]; ring

lemma fit_three (hp : OK p) (hq : OK q) (hr : OK r) (h : D3 F G) :
    Fit (m3 p q r F) (m3 p q r G) := by
  by_cases g : Single G
  · exact (fit_single hp hq hr h.symm g).symm
  by_cases u : Axis F G
  · exact fit_axis hp hq hr h u
  by_cases v : Axis (rot F) (rot G)
  · rw [m3_rot p q r F,m3_rot p q r G]
    exact fit_axis hq hr hp h.turn v
  by_cases w : Axis (rot (rot F)) (rot (rot G))
  · rw [m3_rot p q r F,m3_rot p q r G,m3_rot q r p (rot F),m3_rot q r p (rot G)]
    exact fit_axis hr hp hq h.turn.turn w
  have nr {A : Tri} (h : ¬ Single A) : ¬ Single (rot A) := by
    apply mt _ h
    intro k a b c d e f x y
    obtain ⟨l,m,n⟩ := k (show rot A b c a from x) (show rot A e f d from y)
    exact ⟨n,l,m⟩
  apply fit_single hp hq hr h
  intro a b c d e f x y
  exact ⟨by_contra fun j => (h.axis g x y j).elim v w,
    by_contra fun j => (h.turn.axis (nr g) (show rot F b c a from x) (show rot F e f d from y) j).elim w u,
    by_contra fun j => (h.turn.turn.axis (nr (nr g)) (show rot (rot F) c a b from x)
      (show rot (rot F) f d e from y) j).elim u v⟩

end

section

variable [Fintype α] [DecidableEq α]

lemma Link.fit {F G : Cube α → Prop} (h : Link F G) : Fit (μ F) (μ G) := by
  obtain ⟨c,hc⟩ := h
  let s := fun i => c i = 0
  let t := fun i : {i // ¬s i} => c i = 1
  let pack := fun a b d => join s a (join t b d)
  let U := fun a b d => F (pack a b d)
  let V := fun a b d => G (bar (pack a b d))
  have sep : D3 U V := by
    intro a b d e f g l m
    constructor
    · rintro rfl rfl
      apply (hc 2).sep l m
      intro i q
      by_cases z : c i = 0
      · simp [pack,join,s,z] at q
      by_cases o : c i = 1
      · simp [pack,join,s,t,o] at q
      exact Fin.ext (by simp only [Fin.ext_iff] at z o; omega)
    constructor
    · rintro rfl rfl
      apply (hc 0).sep l m
      intro i q
      by_contra z
      simp [pack,join,s,z] at q
    · rintro rfl rfl
      apply (hc 1).sep l m
      intro i q
      by_contra o
      by_cases z : c i = 0 <;> simp [pack,join,s,t,z,o] at q
  have mass (H : Cube α → Prop) :
      (av fun x => av fun y => av fun z => I (H (pack x y z))) = μ H := by
    unfold μ
    rw [ajoin s]
    exact ae fun x => (ajoin t (fun y => I (H (join s x y)))).symm
  obtain ⟨p,q,r,A,B,hp,hq,hr,d,a,b⟩ := reduced sep
  apply (fit_three hp hq hr d).down
  · rw [← mass F]; exact a.le
  · rw [← μbar G, ← mass]; exact b

end

/-! ## 3. Correlations of the masks on a common finite grid -/

section

/-- A rational grid with each critical endpoint present exactly once. -/
def grid (n : ℕ) (f : ℕ → ℝ) := av (fun i : Fin n => f i.val)

lemma grid_mul (m n : ℕ) (f : ℕ → ℝ) :
    grid (m*n) f = grid m fun i => grid n fun j => f (j+n*i) := by
  unfold grid
  rw [← aeqv (finProdFinEquiv (m:=m) (n:=n)),aprod]
  simp only [finProdFinEquiv_apply_val]

lemma grid_three (f : ℕ → ℝ) : grid 3 f = (f 0 + f 1 + f 2)/3 := by
  simp [grid,av_eq,Fin.sum_univ_three]

lemma grid_crt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) (f g : ℕ → ℝ) :
    (grid (a*b) fun i => f (i%a) * g (i%b)) = grid a f * grid b g := by
  let e (i : Fin (a*b)) : Fin a × Fin b :=
    (⟨i.val%a,Nat.mod_lt _ ha⟩,⟨i.val%b,Nat.mod_lt _ hb⟩)
  have he : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_,by simp⟩
    intro i j eq
    have x : i.val ≡ j.val [MOD a] := congrArg (fun t => (t : Fin a × Fin b).1.val) eq
    have y : i.val ≡ j.val [MOD b] := congrArg (fun t => (t : Fin a × Fin b).2.val) eq
    exact Fin.ext (((Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨x,y⟩).eq_of_lt_of_lt i.isLt j.isLt)
  unfold grid
  rw [← ar,← show (av fun z : Fin a × Fin b => f z.1.val * g z.2.val) =
      av (fun x : Fin a => f x.val * av (fun i : Fin b => g i.val)) by rw [aprod]; simp only [al]]
  exact Fintype.expect_bijective e he _ _ fun _ => rfl

lemma mod3_div {n : ℕ} (hn : 0 < n) (t i : ℕ) :
    (t+3*i)/n%3 = (t+3*(i%n))/n%3 := by
  rw [show t+3*i = t+3*(i%n)+n*(3*(i/n)) by
    linear_combination (norm:=ring) 3* (Nat.mod_add_div i n).symm,
    Nat.add_mul_div_left _ _ hn]
  omega

def hits (n t : ℕ) := grid n fun i => I ((t+3*i)/n%3 = 1)

lemma hits_sum {n t : ℕ} (hn : 0 < n) (ht : t < 3) :
    (∑ i ∈ range n, I ((t+3*i)/n%3 = 1)) = (↑((2*n+2-t)/3 - (n+2-t)/3 : ℕ) : ℝ) := by
  let l := (n+2-t)/3
  let u := (2*n+2-t)/3
  have e : (range n).filter (fun i => (t+3*i)/n%3 = 1) = Ico l u := by
    ext i
    rw [mem_filter,mem_range,mem_Ico]
    unfold u l
    have d : i < n → (t+3*i)/n < 3 := by rw [Nat.div_lt_iff_lt_mul hn]; omega
    have a := Nat.le_div_iff_mul_le (x := 1) (y := t+3*i) hn
    have b := Nat.div_lt_iff_lt_mul (x := t+3*i) (y := 2) hn
    generalize (t+3*i)/n = q at a b d ⊢
    omega
  have c : (∑ i ∈ range n, I ((t+3*i)/n%3 = 1)) = (↑((range n).filter
      (fun i => (t+3*i)/n%3 = 1)).card : ℝ) := by
    rw [← sum_boole]
    apply sum_congr rfl; intro i _; simp [I]
  rw [c,e,Nat.card_Ico]

def eps (n : ℕ) : ℝ := if n%3 = 1 then 1 else -1

lemma hits_eq {n t : ℕ} (hn : n%3 ≠ 0) (ht : t < 3) :
    hits n t = ((n:ℝ)+eps n * (if t = 1 then 2 else -1))/(3*n) := by
  have h : 0 < n := by omega
  unfold hits grid
  rw [av_eq, Fin.sum_univ_eq_sum_range (fun i => I ((t+3*i)/n%3=1)), hits_sum h ht,
    Fintype.card_fin]
  let k := (2*n+2-t)/3 - (n+2-t)/3
  have l : 3*(k:ℝ) = (n:ℝ)+eps n * (if t = 1 then 2 else -1) := by
    have u : 3*(k:ℤ) = (n:ℤ) + (if n%3 = 1 then 1 else -1)*(if t=1 then 2 else -1) := by
      unfold k; split <;> split <;> omega
    unfold eps; exact_mod_cast u
  rw [← l]; change (k:ℝ)/n = _
  field_simp

lemma hits_prod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) (t : ℕ) :
    (grid (a*b) fun i => I ((t+3*i)/a%3 = 1) * I ((t+3*i)/b%3 = 1)) = hits a t * hits b t := by
  unfold hits
  rw [← grid_crt ha hb h]
  unfold grid
  exact ae fun i => by dsimp only; rw [mod3_div ha t i,mod3_div hb t i]

lemma grid_swap (a b : ℕ) (f : ℕ → ℕ → ℝ) :
    (grid a fun x => grid b (f x)) = grid b fun y => grid a fun x => f x y :=
  acomm (fun x : Fin a => fun y : Fin b => f x y)

lemma grid_both {a b : ℕ} (ha : a%3 ≠ 0) (hb : b%3 ≠ 0) (h : a.Coprime b) :
    3 * (grid (a*b*3) fun i => I (i/a%3 = 1) * I (i/b%3 = 1)) =
      (a*b + 2*eps a*eps b)/(3*(a:ℝ)*b) := by
  have pa : 0 < a := by omega
  have pb : 0 < b := by omega
  rw [grid_mul,grid_swap,grid_three]
  simp only [hits_prod pa pb h,hits_eq ha (by decide : 0<3),hits_eq ha (by decide : 1<3),
    hits_eq ha (by decide : 2<3),hits_eq hb (by decide : 0<3),hits_eq hb (by decide : 1<3),
    hits_eq hb (by decide : 2<3)]
  norm_num; field_simp; ring

end

section

def rho (m i j : ℕ) :=
  3 * grid (3*m) fun p => I (mask m p i) * I (mask m p j)

lemma grid_const {n : ℕ} (hn : 0 < n) (r : ℝ) : (grid n fun _ => r) = r := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact ac _

lemma grid_ext {n : ℕ} {f g : ℕ → ℝ} (h : ∀ i, i < n → f i = g i) : grid n f = grid n g :=
  ae fun i => h i.val i.isLt

lemma rho_col {m i j : ℕ} (hm : 0 < m) (hi : i%3 ≠ 0) (hj : j%3 ≠ 0) :
    rho m i j = grid m fun p => I (col m p i = col m p j) := by
  unfold rho; rw [grid_mul, grid_swap]; unfold grid
  rw [← al]; apply ae; intro p
  have e : ∀ a b : Fin 3, 3*(av fun k : Fin 3 => I (a=k)*I (b=k)) = I (a=b) := by
    intro a b
    rw [av_eq,Fintype.card_fin]
    simp [I,eq_comm]; ring
  simp only [mask_col hm _ _ hi, mask_col hm _ _ hj]
  exact e _ _

lemma rho_self {m i : ℕ} (hm : 0 < m) (hi : i%3 ≠ 0) :
    3*(grid (3*m) fun p => I (mask m p i)) = 1 := by
  have h := rho_col hm hi hi
  unfold rho at h
  have k (p : Prop) : I p * I p = I p := by by_cases hp : p <;> simp [I,hp]
  simpa only [k,show I True = 1 by simp [I],grid_const hm] using h

lemma rho_calc {m g d a b : ℕ} (hg : 0 < g) (hd : 0 < d) (ha : a%3 ≠ 0)
    (hb : b%3 ≠ 0) (h : a.Coprime b) (em : m = g*(a*b)*d) :
    rho m (g*b) (g*a) = (a*b + 2*eps a*eps b)/(3*(a:ℝ)*b) := by
  have e (a b : ℕ) (ha : a%3 ≠ 0) (hb : b%3 ≠ 0) (k t z : ℕ) (hz : z < d) :
      mask (g*(a*b)*d) ((z+d*t)+(a*b*3*d)*k) (g*b) ↔ t/a%3 = 1 := by
    have pa : 0 < a := by omega
    have pb : 0 < b := by omega
    unfold mask
    rw [show g*(a*b)*d = (g*b)*(d*a) by ring,
      Nat.mul_div_mul_left _ _ (by positivity : 0 < g*b),
      show z + d*t + a*b*3*d*k = z + d*(t+a*(3*(b*k))) by ring,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hz, zero_add,
      Nat.add_mul_div_left _ _ pa]
    omega
  unfold rho
  rw [show 3*m = g*(a*b*3*d) by rw [em]; ring,grid_mul,← grid_both ha hb h]
  congr 1
  refine Eq.trans ?_ (grid_const hg _)
  apply grid_ext; intro k _
  rw [grid_mul]
  apply grid_ext; intro t _
  refine Eq.trans ?_ (grid_const hd _)
  apply grid_ext; intro z hz
  rw [em,e a b ha hb _ _ _ hz]
  have eb := e b a hb ha k t z hz
  rw [mul_comm b a] at eb
  rw [eb]

end

section

def Ratio (k i j : ℕ) := j = k*i ∨ i = k*j

lemma Ratio.symm {k i j : ℕ} (h : Ratio k i j) : Ratio k j i := Or.symm h

def Opp (i j : ℕ) := i%3 ≠ 0 ∧ j%3 ≠ 0 ∧ i%3 ≠ j%3

lemma Opp.symm {i j : ℕ} (h : Opp i j) : Opp j i := ⟨h.2.1,h.1,h.2.2.symm⟩

lemma rho_est {m i j : ℕ} (hm : 0 < m) (hd : i*j ∣ m) (o : Opp i j)
    (hn : ¬Ratio 2 i j) :
    1/5 ≤ rho m i j ∧ (Ratio 5 i j ∨ 1/4 ≤ rho m i j) ∧
      (Ratio 5 i j ∨ Ratio 11 i j ∨ (Ratio 8 i j ∧ 1/4 ≤ rho m i j) ∨ 2/7 ≤ rho m i j) := by
  let g := i.gcd j
  let a := j/g
  let b := i/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by have := o.1; omega)
  have h : a.Coprime b := (Nat.coprime_div_gcd_div_gcd hg).symm
  have ei : g*b = i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ej : g*a = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have x : g%3*(b%3)%3 = i%3 := (Nat.mul_mod _ _ _).symm.trans (congrArg (·%3) ei)
  have y : g%3*(a%3)%3 = j%3 := (Nat.mul_mod _ _ _).symm.trans (congrArg (·%3) ej)
  have e : (a%3 = 1 ∧ b%3 = 2) ∨ (a%3 = 2 ∧ b%3 = 1) := by
    have nn : a%3 ≠ 0 := fun e => o.2.1 (by rw [← y,e]; simp)
    have nn' : b%3 ≠ 0 := fun e => o.1 (by rw [← x,e]; simp)
    have neq : a%3 ≠ b%3 := fun e => o.2.2 (by rw [← x,← y,e])
    have aa := Nat.mod_lt a (by decide : 0 < 3)
    have bb := Nat.mod_lt b (by decide : 0 < 3)
    omega
  have ha : a%3 ≠ 0 := by omega
  have hb : b%3 ≠ 0 := by omega
  have e2 : (a*b)%3 = 2 := by rw [Nat.mul_mod]; rcases e with e|e <;> rw [e.1,e.2]
  have d : g*(a*b) ∣ m := by
    apply dvd_trans _ hd
    exact ⟨g,by rw [← ei,← ej]; ring⟩
  obtain ⟨d,ed⟩ := d
  have pd : 0 < d := Nat.pos_of_ne_zero fun k => by simp [k] at ed; omega
  have eq : rho m i j = ((a:ℝ)*b-2)/(3*a*b) := by
    rw [← ei,← ej,rho_calc hg pd ha hb h ed]
    rcases e with e|e <;> norm_num [eps,e.1,e.2] <;> ring
  have pa : 0 < a := Nat.pos_of_ne_zero (fun h => ha (by rw [h]))
  have pb : 0 < b := Nat.pos_of_ne_zero (fun h => hb (by rw [h]))
  have l (r : ℝ) (t : (3*r)*((a:ℝ)*b) ≤ a*b-2) : r ≤ rho m i j := by
    rw [eq,le_div_iff₀ (by positivity)]
    linarith only [t]
  by_cases k : 14 ≤ a*b
  · have lb := l (2/7) (by linarith [show (14:ℝ) ≤ a*b by exact_mod_cast k])
    exact ⟨by linarith, .inr (by linarith),.inr (.inr (.inr lb))⟩
  have fa : a < 14 := lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos pa pb) (dvd_mul_right _ _)) (by omega)
  have fb : b < 14 := lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos pa pb) (dvd_mul_left _ _)) (by omega)
  have check : ∀ u v : Fin 14, u.val.Coprime v.val → u.val*v.val < 14 →
      u.val%3 ≠ 0 → v.val%3 ≠ 0 → (u.val = 1 ∨ v.val = 1) ∨ u.val*v.val%3 ≠ 2 := by decide
  have rat : Ratio (a*b) i j := by
    rcases (check ⟨a,fa⟩ ⟨b,fb⟩ h (lt_of_not_ge k) ha hb).resolve_right (not_not.mpr e2) with u|u
    · right; rw [← ei,← ej,show a = 1 from u]; ring
    · left; rw [← ei,← ej,show b = 1 from u]; ring
  have k2 : a*b ≠ 2 := fun u => hn (u ▸ rat)
  have h5 := l (1/5) (by linarith [show (5:ℝ) ≤ a*b by exact_mod_cast (by omega : 5 ≤ a*b)])
  refine ⟨h5,?_⟩
  by_cases v : a*b = 5
  · rw [v] at rat; exact ⟨.inl rat,.inl rat⟩
  have h8 := l (1/4) (by linarith [show (8:ℝ) ≤ a*b by exact_mod_cast (by omega : 8 ≤ a*b)])
  refine ⟨.inr h8,.inr ?_⟩
  rcases (show a*b = 11 ∨ a*b = 8 by omega) with r|r <;> rw [r] at rat
  · exact .inl rat
  · exact .inr (.inl ⟨rat,h8⟩)

end

section

lemma mask_scale {i : ℕ} (hi : 0 < i) (a b k : ℕ) :
    mask (a*i) b (k*i) ↔ k*b/a%3 = 1 := by
  unfold mask
  rw [show k*i*b = i*(k*b) by ring, mul_comm a i, Nat.mul_div_mul_left _ _ hi]

lemma mask_sharp {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    ((Ratio 5 i j ∨ Ratio 11 i j) → mask (2*i) 165 j) ∧ (Ratio 8 i j → mask (16*i) 165 j) := by
  constructor
  · rintro (⟨⟩|⟨⟩)
    · rcases ‹Ratio 5 i j› with h|h
      · rw [h,mask_scale hi]
      · rw [h,← mul_assoc]
        simpa using (mask_scale hj (2*5) 165 1).mpr (by decide)
    · rcases ‹Ratio 11 i j› with h|h
      · rw [h,mask_scale hi]
      · rw [h,← mul_assoc]
        simpa using (mask_scale hj (2*11) 165 1).mpr (by decide)
  · rintro (h|h)
    · rw [h,mask_scale hi]
    · rw [h,← mul_assoc]
      simpa using (mask_scale hj (16*8) 165 1).mpr (by decide)

lemma special {i : ℕ} (hi : 0 < i) : mask (2*i) 165 i ∧ mask (16*i) 165 i :=
  ⟨by simpa using (mask_scale hi 2 165 1).mpr (by decide),
   by simpa using (mask_scale hi 16 165 1).mpr (by decide)⟩

lemma cover_bound {m i j : ℕ} (hm : 0 < m) (hd : i*j ∣ m) (o : Opp i j)
    (hn : ¬Ratio 2 i j) :
    1/4 ≤ 0.9*rho m i j + 3/40*I (mask (2*i) 165 j) + 1/40*I (mask (16*i) 165 j) := by
  obtain ⟨a,_,b⟩ := rho_est hm hd o hn
  have k := mask_sharp (i:=i) (j:=j) (by have := o.1; omega) (by have := o.2.1; omega)
  rcases b with b|b|⟨u,v⟩|b
  · rw [I, if_pos (k.1 (.inl b))]
    linarith [I0 (mask (16*i) 165 j)]
  · rw [I, if_pos (k.1 (.inr b))]
    linarith [I0 (mask (16*i) 165 j)]
  · rw [show I (mask (16*i) 165 j) = 1 from if_pos (k.2 u)]
    linarith [I0 (mask (2*i) 165 j)]
  · linarith [I0 (mask (2*i) 165 j),I0 (mask (16*i) 165 j)]

lemma common_mult [Fintype α] [Fintype β] {u : α → ℕ} {v : β → ℕ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    ∃ m : ℕ, 0 < m ∧ ∀ i j, u i*v j ∣ m :=
  ⟨(∏ i, u i)*(∏ j, v j),Nat.mul_pos (prod_pos fun i _ => hu i) (prod_pos fun j _ => hv j),
    fun i j => mul_dvd_mul (dvd_prod_of_mem u (mem_univ i)) (dvd_prod_of_mem v (mem_univ j))⟩

/-- Free coordinates may form the empty type. -/
lemma pivot_cover [Fintype α] {i : ℕ} (hi : i%3 ≠ 0) (v : α → ℕ) (o : ∀ j, Opp i (v j))
    (n : ∀ j, ¬Ratio 2 i (v j)) :
    Covers (fun s => ∃ m p, 0 < m ∧ mask m p i ∧ s = fun j => mask m p (v j)) (1-3/4) := by
  have pi : 0 < i := by omega
  have pv (j) : 0 < v j := by have := (o j).2.1; omega
  obtain ⟨m,hm,hd⟩ := common_mult (fun _ : Unit => pi) pv
  intro w hw
  let T := (1-3/4)*(∑ j, w j)
  let f := fun d p => ∑ j, I (mask d p (v j)) * w j
  by_contra bad
  have b (d p) (pd : 0 < d) (k : mask d p i) : f d p < T :=
    lt_of_not_ge fun ge => bad ⟨_,⟨d,p,pd,k,rfl⟩,ge⟩
  have u := b _ _ (by positivity : 0 < 2*i) (special pi).1
  have z := b _ _ (by positivity : 0 < 16*i) (special pi).2
  have l : (∑ j, rho m i (v j)*w j) ≤ T := by
    have e : (grid (3*m) fun p => I (mask m p i) * f m p) ≤
        grid (3*m) fun p => I (mask m p i) * T := by
      apply am; intro p
      by_cases h : mask m p.val i
      · exact mul_le_mul_of_nonneg_left (b _ _ hm h).le (I0 _)
      · simp [I,h]
    have c := rho_self hm hi
    simp only [grid,f,mul_sum,← mul_assoc,asum,ar] at e
    unfold grid at c
    simp only [rho,grid,mul_assoc,← mul_sum]
    exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by rw [← mul_assoc,c,one_mul])
  have r := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_right (cover_bound hm (hd () j) (o j) (n j)) (hw j)
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum] at r
  unfold f T at u z
  unfold T at l
  linarith only [r,u,z,l]

end

/-! ## Walsh expansion and resampling -/

/- For each color, exchange its coordinates with those of an independent
uniform string. This involution gives both single and simultaneous change
probabilities from the same Walsh expansion. -/

section

def signB (b : Bool) : ℝ := if b then 1 else -1

def chi (D : Finset α) (x : Cube α) := ∏ i ∈ D, signB (x i)

def Touch (s : α → Prop) (D : Finset α) := ∃ i ∈ D, s i

abbrev Twin (α : Type) := Cube α × Cube α

def repl (s : α → Prop) (x z : Cube α) : Cube α := fun i => if s i then z i else x i

def swapOn (s : α → Prop) (u : Twin α) : Twin α := (repl s u.1 u.2, repl s u.2 u.1)

lemma swap_inv (s : α → Prop) : Function.Involutive (swapOn s) := by
  intro u; ext i <;> by_cases h : s i <;> simp [swapOn,repl,h]

lemma swap_or {s t : α → Prop} (h : ∀ i, s i → t i → False) (u : Twin α) :
    swapOn t (swapOn s u) = swapOn (fun i => s i ∨ t i) u := by
  ext i <;> by_cases a : s i <;> by_cases b : t i
  all_goals first | exact (h i a b).elim | simp [swapOn,repl,a,b]

lemma chi_abs (D : Finset α) (x : Cube α) : |chi D x| = 1 := by
  unfold chi; rw [Finset.abs_prod]
  exact prod_eq_one fun i _ => by cases h : x i <;> simp [signB]

lemma chi_eq {D : Finset α} {x y : Cube α} (h : ∀ i ∈ D, x i = y i) : chi D x = chi D y :=
  prod_congr rfl fun i l => congrArg signB (h i l)

variable [Fintype α] [DecidableEq α]

def hat (R : Cube α → Prop) (D : Finset α) := av fun x => I (R x) * chi D x

def wt (R : Cube α → Prop) (D : Finset α) := (hat R D)^2

lemma kernel (x y : Cube α) :
    ∑ D : Finset α, chi D x * chi D y = if x = y then (Fintype.card (Cube α) : ℝ) else 0 := by
  simp only [chi,← prod_mul_distrib]
  rw [← powerset_univ,← prod_add_one]
  by_cases h : x = y
  · subst y
    have e (i) : signB (x i) * signB (x i) + 1 = 2 := by cases x i <;> norm_num [signB]
    simp [e,Cube]
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (by cases a : x i <;> cases b : y i <;> simp_all [signB])

lemma expansion (R : Cube α → Prop) (y : Cube α) :
    I (R y) = ∑ D, hat R D * chi D y := by
  simp only [hat,← ar,← asum,mul_assoc,← mul_sum,kernel]
  rw [av_eq]
  simp [mul_ite]

omit [Fintype α] in
lemma chi_put {D : Finset α} {i : α} (h : i ∈ D) (x : Cube (Rest i)) :
    chi D (put i false x) = -chi D (put i true x) := by
  have e : chi (D.erase i) (put i false x) = chi (D.erase i) (put i true x) :=
    chi_eq fun j k => by simp [put,(mem_erase.mp k).1]
  unfold chi at *
  rw [← mul_prod_erase _ _ h,← mul_prod_erase D (fun j => signB (put i true x j)) h,e]
  simp [signB]

lemma chi_repl (s : α → Prop) (x : Cube α) (D : Finset α) :
    (av fun z => chi D (repl s x z)) = chi D x * I (¬Touch s D) := by
  by_cases h : Touch s D
  · rw [show I (¬Touch s D) = 0 by simp [I,h],mul_zero]
    obtain ⟨i,hi,d⟩ := h
    rw [aput i]
    have e (z : Cube (Rest i)) :
        chi D (repl s x (put i false z)) = -chi D (repl s x (put i true z)) := by
      have k (b : Bool) : repl s x (put i b z) =
          put i b (fun j => repl s x (put i true z) j) := by
        funext j; by_cases a : j=i <;> simp [a,put,repl,d]
      rw [k false,k true,chi_put hi]; simp
    rw [← aa]
    simp [e]
  · have k (z) : chi D (repl s x z) = chi D x :=
      chi_eq fun i hi => by simp [repl,show ¬s i from fun a => h ⟨i,hi,a⟩]
    simp [k,I,h]

end

section

def leaves (R : Cube α → Prop) (s : α → Prop) (u : Twin α) :=
  R u.1 ∧ ¬R (swapOn s u).1

def turns (R : Cube α → Prop) (s : α → Prop) (u : Twin α) :=
  ¬(R u.1 ↔ R (swapOn s u).1)

def variance (x : ℝ) := x*(1-x)

lemma var0 {x : ℝ} (a : OK x) : 0 ≤ variance x := mul_nonneg a.1 (sub_nonneg.mpr a.2)
lemma var1 (x : ℝ) : variance x ≤ 1/4 := by unfold variance; nlinarith [sq_nonneg (x-1/2)]

variable [Fintype α] [DecidableEq α]
variable (R : Cube α → Prop)

def st (s : α → Prop) := av fun u : Twin α => I (R u.1) * I (R (swapOn s u).1)
def chg (s : α → Prop) := μ (leaves R s)
def both (s t : α → Prop) := μ fun u => turns R s u ∧ turns R t u

lemma st_eq (s : α → Prop) : st R s = ∑ D, wt R D * I (¬Touch s D) := by
  unfold st; rw [aprod]
  change (av fun x => av fun z => I (R x) * I (R (repl s x z))) = _
  simp only [al, expansion R (repl s _ _),asum,chi_repl,mul_sum]
  apply sum_congr rfl; intro D _
  unfold wt
  rw [sq]
  simp only [← mul_assoc,ar]
  conv_rhs => lhs; lhs; unfold hat
  rw [← ar, ← ar, ← ar]
  apply ae; intro x; ring

lemma chg_eq (s : α → Prop) : chg R s = μ R - st R s := by
  have k : (av fun u : Twin α => I (R u.1)) = μ R := by rw [aprod]; simp [μ]
  unfold chg μ leaves st
  simp only [I_and,I_not,mul_sub,mul_one,asub,k]
  rfl

lemma parseval : ∑ D, wt R D = μ R := by
  have h := st_eq R (fun _ => False)
  have eq (u : Twin α) : (swapOn (fun _ => False) u).1 = u.1 := by
    funext i; simp [swapOn,repl]
  have k (p : Prop) : I p*I p = I p := by by_cases p <;> simp [I, *]
  unfold st at h
  rw [aprod] at h
  simp only [eq,k,ac] at h
  simpa [Touch,I,μ] using h.symm

lemma chg_w (s : α → Prop) : chg R s = ∑ D, wt R D * I (Touch s D) := by
  rw [chg_eq,st_eq,← parseval,← sum_sub_distrib]
  apply sum_congr rfl; intro D _; rw [I_not]; ring

lemma both_eq {s t : α → Prop} (h : ∀ i, s i → t i → False) :
    both R s t = μ R - st R s - st R t + st R (fun i => s i ∨ t i) := by
  have point (a b c : Prop) :
      I (¬(a ↔ b) ∧ ¬(a ↔ c)) = I a-I a*I b-I a*I c+I b*I c := by
    by_cases a <;> by_cases b <;> by_cases c <;> norm_num [I, *]
  have k : (av fun u : Twin α => I (R u.1)) = μ R := by rw [aprod]; simp [μ]
  have j : (av fun u : Twin α => I (R (swapOn s u).1) * I (R (swapOn t u).1)) =
      st R (fun i => s i ∨ t i) := by
    rw [← ainv (swap_inv s)]
    simp only [swap_or h,swap_inv s _,st]
  unfold both μ turns
  simp only [point,aa,asub,k,j]
  rfl

lemma both_w {s t : α → Prop} (h : ∀ i, s i → t i → False) :
    both R s t = ∑ D, wt R D * (I (Touch s D) * I (Touch t D)) := by
  rw [both_eq R h, st_eq, st_eq, st_eq, ← parseval, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl; intro D _
  have e : Touch (fun i => s i ∨ t i) D ↔ Touch s D ∨ Touch t D := by
    unfold Touch; grind
  by_cases a : Touch s D <;> by_cases b : Touch t D <;> simp [e,I,a,b]

lemma wt0 (D) : 0 ≤ wt R D := sq_nonneg _

lemma wt_empty : wt R ∅ = (μ R)^2 := by simp [wt,hat,chi,μ]

lemma var_w : (∑ D, wt R D * I (D ≠ ∅)) = variance (μ R) := by
  simp only [ne_eq,I_not,mul_sub,mul_one,sum_sub_distrib,parseval]
  have e : (∑ D, wt R D*I (D = ∅)) = (μ R)^2 := by simp [I,wt_empty]
  rw [e]; unfold variance; ring

end

section

lemma sum_I {ι : Type} (s : Finset ι) (f : ι → ℝ) (p : ι → Prop) [DecidablePred p] :
    ∑ i ∈ s, f i * I (p i) = ∑ i ∈ s with p i, f i := by
  rw [sum_filter]
  apply sum_congr rfl; intro i _
  by_cases h : p i <;> simp [I,h]

variable [Fintype α] [DecidableEq α] (R : Cube α → Prop)

def submass (A : Finset α) := ∑ D ∈ A.powerset.erase ∅, wt R D

lemma submass_sum (A : Finset α) :
    submass R A = ∑ D, wt R D * I (D ≠ ∅ ∧ D ⊆ A) := by
  rw [sum_I]; unfold submass
  congr 1; ext D; simp

lemma submass_chg (A : Finset α) :
    chg R (fun i => i ∉ A) = variance (μ R) - submass R A := by
  rw [chg_w,← var_w,submass_sum,← sum_sub_distrib]
  apply sum_congr rfl; intro D _
  have e : Touch (fun i => i ∉ A) D ↔ ¬D ⊆ A := by
    simp [Touch,subset_iff]
  by_cases h : D = ∅
  · simp [h, Touch,I]
  by_cases k : D ⊆ A <;> simp [e,h,k,I]

lemma ajoinFin (A : Finset α) (f : Cube α → ℝ) :
    av f = av fun x => av fun y => f (join (· ∈ A) x y) := by
  have h := ajoin (· ∈ A) f
  rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ A)) (Finset.Subtype.fintype A)] at h
  exact h

def fib (A : Finset α) (x : Cube {i // i ∈ A}) := fun y => R (join (· ∈ A) x y)

lemma fib_avg (A : Finset α) : av (fun x => μ (fib R A x)) = μ R :=
  (ajoinFin A (fun x => I (R x))).symm

lemma fib_var (A : Finset α) :
    (av fun x => variance (μ (fib R A x))) = variance (μ R) - submass R A := by
  rw [← submass_chg,chg_eq,← fib_avg R A]
  have e (x z : Cube {i // i ∈ A}) (y w : Cube {i // i ∉ A}) :
      repl (fun i => i ∉ A) (join (· ∈ A) x y) (join (· ∈ A) z w) = join (· ∈ A) x w := by
    funext i; by_cases h : i ∈ A <;> simp [repl,h,join]
  unfold st; rw [aprod]
  change _ = _ - av (fun x => av fun z => I (R x)*I (R (repl _ x z)))
  rw [ajoinFin A (fun x => av fun z => I (R x)*I (R (repl (fun i => i ∉ A) x z)))]
  simp_rw [ajoinFin A (fun z => I (R _) * I (R (repl (fun i => i ∉ A) _ z)))]
  simp only [e,al,ac,ar]
  rw [← asub]
  apply ae; intro x
  unfold variance fib μ; ring

lemma cap_weight {A : Finset α} {q : ℝ}
    (h : ∀ D : Finset α, D ≠ ∅ → D ⊆ A → wt R D ≤ q^2) :
    submass R A ≤ ((2:ℝ)^A.card-1)*q^2 := by
  have u : (∅ : Finset α) ∈ A.powerset := by simp
  have e : ((A.powerset.erase ∅).card:ℝ) = 2^A.card-1 := by
    rw [card_erase_of_mem u,Nat.cast_sub (card_pos.mpr ⟨_,u⟩),card_powerset]
    push_cast; rfl
  rw [← e,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun D d => h D (mem_erase.mp d).1 (mem_powerset.mp (mem_erase.mp d).2)

end

section

def pivot [DecidableEq α] (R : Cube α → Prop) (i : α) (x : Cube (Rest i)) :=
  R (put i true x) ∧ ¬R (put i false x)

def err (R : Cube α → Prop) (i : α) (x : Cube α) := ¬(R x ↔ x i = true)

variable [Fintype α] [DecidableEq α] {R : Cube α → Prop}

def coeff (R : Cube α → Prop) (i : α) := hat R {i}

lemma plus_minus (R : Cube α → Prop) (i : α) :
    μ (fun x => R x ∧ x i) = (μ R + coeff R i)/2 ∧
    μ (fun x => R x ∧ ¬x i) = (μ R - coeff R i)/2 := by
  unfold coeff hat μ
  simp only [chi,prod_singleton,← aa,← asub,← ad]
  constructor <;> apply ae <;> intro x <;> cases e : x i <;> by_cases g : R x <;> norm_num [I,signB,g]

lemma bit_half (i : α) : μ (fun x : Cube α => x i) = 1/2 := by
  rw [μput i]; simp [μ,I]

lemma coeff_le (R : Cube α → Prop) (i : α) :
    coeff R i ≤ μ R ∧ coeff R i ≤ 1-μ R := by
  have l : μ (fun x => R x ∧ x i) ≤ 1/2 :=
    (μmono (fun x h => h.2)).trans_eq (bit_half i)
  constructor <;> linarith only [l,(plus_minus R i).1,(plus_minus R i).2,
    μ0 (fun x => R x ∧ ¬x i)]

lemma err_eq (R : Cube α → Prop) (i : α) : μ (err R i) = 1/2 - coeff R i := by
  have e : μ (err R i) = μ (fun x : Cube α => x i) - coeff R i := by
    unfold μ err coeff hat
    rw [← asub]; apply ae; intro x
    by_cases h : R x <;> cases k : x i <;> norm_num [I,h,k,chi,signB]
  rw [e,bit_half]

lemma coeff_pivot (h : Up R) (i : α) : coeff R i = μ (pivot R i)/2 := by
  unfold coeff hat μ
  rw [aput i,← aa]; congr 1; apply ae; intro x
  have a : R (put i false x) → R (put i true x) := h (by
    intro j; by_cases k : j = i <;> simp [put,k])
  simp only [pivot,chi,prod_singleton,put_self]
  by_cases l : R (put i false x)
  · norm_num [I,signB,l,a l]
  · by_cases k : R (put i true x) <;> norm_num [I,signB,l,k]

lemma coeff0 (h : Up R) (i : α) : 0 ≤ coeff R i := by
  rw [coeff_pivot h]; exact div_nonneg (μ0 _) (by norm_num)

lemma coeff_bound (h : Up R) {i : α} {D : Finset α} (d : i ∈ D) :
    |hat R D| ≤ coeff R i := by
  rw [coeff_pivot h]
  unfold hat μ
  rw [aput i,← aa,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply abs_le.mpr
  have j (x : Cube (Rest i)) :
      |I (R (put i true x))*chi D (put i true x) + I (R (put i false x))*chi D (put i false x)| ≤
        I (pivot R i x) := by
    rw [chi_put d]
    have a : R (put i false x) → R (put i true x) := h (by
      intro j; by_cases k : j = i <;> simp [put,k])
    by_cases l : R (put i false x)
    · simp [pivot,I,l,a l]
    · by_cases k : R (put i true x) <;> simp [pivot,I,l,k,chi_abs]
  refine ⟨?_,am fun x => (abs_le.mp (j x)).2⟩
  have k := am fun x => (abs_le.mp (j x)).1
  simpa only [av,expect_neg_distrib] using k

lemma wt_le (h : Up R) {i : α} {D : Finset α} (d : i ∈ D) :
    wt R D ≤ (coeff R i)^2 := by
  unfold wt
  exact sq_le_sq.mpr ((coeff_bound h d).trans (le_abs_self _))

end

/-! ## Stability for two complementary rectangles -/

section

abbrev Rect (α β : Type) := Cube α → Cube β → Prop

def Sep2 (s : α → Prop) (t : β → Prop) (F G : Rect α β) :=
  ∀ ⦃x y z w⦄, F x y → G z w → (∀ i, x i ≠ z i → s i) → (∀ j, y j ≠ w j → t j) → False

/-- The second family of the cross pair has already been reflected. -/
structure Board (α β : Type) where
  R : Cube α → Prop
  S : Cube β → Prop
  F : Rect α β
  G : Rect α β
  up : Up R
  up' : Up S
  ins : ∀ ⦃x y⦄, F x y → R x ∧ S y
  out : ∀ ⦃x y⦄, G x y → ¬R x ∧ ¬S y

variable (B : Board α β)

def Board.rev : Board β α :=
  ⟨B.S,B.R,flip B.F,flip B.G,B.up',B.up,fun _ _ e => (B.ins e).symm,fun _ _ e => (B.out e).symm⟩

def Board.hf : Rect α β := fun x y => B.R x ∧ B.S y ∧ ¬B.F x y
def Board.hg : Rect α β := fun x y => ¬B.R x ∧ ¬B.S y ∧ ¬B.G x y
def Board.hole : Rect α β := fun x y => B.hf x y ∨ B.hg x y

structure Valid (u : α → ℕ) (v : β → ℕ) (B : Board α β) : Prop where
  x : Low u
  y : Low v
  diff : ∀ i j, Opp (u i) (v j)
  sep : ∀ m p, 0 < m → Sep2 (fun i => mask m p (u i)) (fun j => mask m p (v j)) B.F B.G

lemma Valid.rev {u : α → ℕ} {v : β → ℕ} {B : Board α β} (h : Valid u v B) :
    Valid v u B.rev :=
  ⟨h.y,h.x,fun i j => (h.diff j i).symm,fun m p k _ _ _ _ f g a b => h.sep m p k f g b a⟩

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def dens (F : Rect α β) := av fun x => μ (F x)

lemma dens0 (F : Rect α β) : 0 ≤ dens F := av0 fun _ => μ0 _
lemma dens1 (F : Rect α β) : dens F ≤ 1 := av_le fun _ => μ1 _
lemma dok (F : Rect α β) : OK (dens F) := ⟨dens0 _,dens1 _⟩
lemma dens_flip (F : Rect α β) : dens (flip F) = dens F := (acomm (fun x y => I (F x y))).symm
lemma dens_mono {F G : Rect α β} (h : ∀ x y, F x y → G x y) :
    dens F ≤ dens G := am fun x => μmono (h x)

lemma rect_prod (R : Cube α → Prop) (S : Cube β → Prop) :
    dens (fun x y => R x ∧ S y) = μ R * μ S := by simp only [dens,μ,I_and,al,ar]

def Board.loss := dens B.hole

lemma Board.fbound : dens B.F + dens B.hf = μ B.R * μ B.S := by
  rw [← rect_prod]; unfold dens μ; rw [← aa]; apply ae; intro x
  rw [← aa]; apply ae; intro y
  by_cases h : B.F x y
  · simp [I,h,Board.hf,(B.ins h).1,(B.ins h).2]
  · simp [I,h,Board.hf]

lemma Board.gbound : dens B.G + dens B.hg = (1-μ B.R)*(1-μ B.S) := by
  rw [← μnot,← μnot B.S,← rect_prod]
  unfold dens μ; rw [← aa]; apply ae; intro x
  rw [← aa]; apply ae; intro y
  by_cases h : B.G x y
  · simp [I,h,Board.hg,(B.out h).1,(B.out h).2]
  · simp [I,h,Board.hg]

lemma Board.fle : dens B.F ≤ μ B.R * μ B.S := by linarith only [B.fbound,dens0 B.hf]
lemma Board.gle : dens B.G ≤ (1-μ B.R)*(1-μ B.S) := by linarith only [B.gbound,dens0 B.hg]

lemma Board.loss_eq : B.loss = dens B.hf + dens B.hg := by
  unfold Board.loss dens μ; rw [← aa]; apply ae; intro x
  rw [← aa]; apply ae; intro y
  by_cases h : B.hf x y
  · have k : ¬B.hg x y := fun e => e.1 h.1
    simp [Board.hole,I,h,k]
  · simp [Board.hole,I,h]

lemma Board.loss_rev : B.rev.loss = B.loss := by
  rw [Board.loss_eq,Board.loss_eq,← dens_flip B.hf,← dens_flip B.hg]
  have a : B.rev.hf = flip B.hf := by funext x y; simp [Board.hf,Board.rev,flip,and_left_comm]
  have b : B.rev.hg = flip B.hg := by funext x y; simp [Board.hg,Board.rev,flip,and_left_comm]
  rw [a,b]

lemma Board.loss0 : 0 ≤ B.loss := dens0 _

end

section

abbrev Sample (α β : Type) := Twin α × Twin β
def step (s : α → Prop) (t : β → Prop) (p : Sample α β) :=
  (swapOn s p.1,swapOn t p.2)
lemma step_inv (s : α → Prop) (t : β → Prop) : Function.Involutive (step s t) :=
  fun p => Prod.ext (swap_inv s p.1) (swap_inv t p.2)

variable (B : Board α β)

def event (s : α → Prop) (t : β → Prop) (p : Sample α β) := turns B.R s p.1 ∧ turns B.S t p.2

def bill (s : α → Prop) (t : β → Prop) (p : Sample α β) :=
  B.hole p.1.1 p.2.1 ∧ event B s t p

lemma agrees (s : α → Prop) (u : Twin α) (i : α) (d : u.1 i ≠ (swapOn s u).1 i) : s i := by
  by_contra e; simp [swapOn,repl,e] at d

lemma turn_back (R : Cube α → Prop) (s : α → Prop) (u : Twin α) (h : leaves R s u) :
    turns R s u ∧ turns R s (swapOn s u) := by
  unfold turns; rw [swap_inv s u]
  exact ⟨fun k => h.2 (k.mp h.1), fun k => h.2 (k.mpr h.1)⟩

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma one_bill (s : α → Prop) (t : β → Prop) (h : Sep2 s t B.F B.G) :
    chg B.R s * chg B.S t ≤ μ (bill B s t) := by
  let e := fun p : Sample α β => leaves B.R s p.1 ∧ leaves B.S t p.2
  let f := fun p : Sample α β => B.hf p.1.1 p.2.1 ∧ event B s t p
  let g := fun p : Sample α β => B.hg p.1.1 p.2.1 ∧ event B s t p
  have k : chg B.R s * chg B.S t = μ e := by
    unfold chg μ; rw [aprod (fun p => I (e p))]; simp only [e,I_and,al,ar]
  have j : μ e ≤ μ f + μ (fun p => g (step s t p)) := by
    unfold μ; rw [← aa]; apply am; intro p
    by_cases a : e p
    · have x := turn_back _ _ _ a.1
      have y := turn_back _ _ _ a.2
      have l : f p ∨ g (step s t p) := by
        by_cases m : B.F p.1.1 p.2.1
        · right
          exact ⟨⟨a.1.2,a.2.2,fun n => h m n (agrees s p.1) (agrees t p.2)⟩,x.2,y.2⟩
        · exact .inl ⟨⟨a.1.1,a.2.1,m⟩,x.1,y.1⟩
      rcases l with l|l
      · exact (I1 _).trans (by rw [show I (f p) = 1 from if_pos l]; exact le_add_of_nonneg_right (I0 _))
      · exact (I1 _).trans (by rw [show I (g (step s t p)) = 1 from if_pos l]; exact le_add_of_nonneg_left (I0 _))
    · rw [show I (e p) = 0 from if_neg a]; exact add_nonneg (I0 _) (I0 _)
  have l : μ (fun p => g (step s t p)) = μ g := ainv (step_inv s t) (fun p => I (g p))
  rw [k]; rw [l] at j
  apply j.trans_eq
  unfold μ; rw [← aa]; apply ae; intro p
  by_cases hf : B.hf p.1.1 p.2.1
  · have hg : ¬B.hg p.1.1 p.2.1 := fun a => a.1 hf.1
    simp [I,f,g,bill,Board.hole,hf,hg]
  · simp [I,f,g,bill,Board.hole,hf]

lemma event_pair (s u : α → Prop) (t v : β → Prop) :
    μ (fun p => event B s t p ∧ event B u v p) = both B.R s u * both B.S t v := by
  unfold both μ
  rw [aprod]
  simp only [event,I_and]
  conv_rhs => rw [← ar]
  apply ae; intro x
  rw [← al]; apply ae; intro y; ring

lemma hole_mass : μ (fun p : Sample α β => B.hole p.1.1 p.2.1) = B.loss := by
  unfold μ Board.loss dens
  rw [aprod]
  simp_rw [aprod (α := Cube α) (β := Cube α),aprod (α := Cube β) (β := Cube β)]
  simp [μ]

end

/- At a hole with k possible changes, charge twice for each change and
subtract once for each pair. For k at most three, the charge is at most
three and is at least two if any change occurs. Averaging this inequality
over colors gives Valid.fair below. -/

section

def paint (c : α → Fin 3) (k : Fin 3) := fun i => c i = k

def common (c : α → Fin 3) (d : β → Fin 3) (D : Finset α) (E : Finset β) :=
  ∃ i ∈ D, ∃ j ∈ E, c i = d j

def poly3 (f : Fin 3 → ℝ) (g : Fin 3 → Fin 3 → ℝ) :=
  2*(f 0 + f 1 + f 2) - (g 0 1 + g 0 2 + g 1 2)

lemma charge3 (H : Prop) (p : Fin 3 → Prop) :
    poly3 (fun k => I (H ∧ p k)) (fun k l => I (p k ∧ p l)) ≤ 3*I H := by
  by_cases a : p 0 <;> by_cases b : p 1 <;> by_cases c : p 2 <;>
    by_cases h : H <;> norm_num [poly3,I,a,b,c,h]

lemma pay3 (Q : Prop) (p : Fin 3 → Prop) (u : Q → ∃ i, p i) :
    2*I Q ≤ poly3 (fun k => I (p k)) (fun k l => I (p k ∧ p l)) := by
  have e : Q → p 0 ∨ p 1 ∨ p 2 := by
    intro h; obtain ⟨i,hi⟩ := u h; fin_cases i <;> tauto
  by_cases a : p 0 <;> by_cases b : p 1 <;> by_cases c : p 2 <;>
    by_cases h : Q <;> norm_num [poly3,I,a,b,c,h]
  tauto

lemma am_poly [Fintype γ] (f : Fin 3 → γ → ℝ) (g : Fin 3 → Fin 3 → γ → ℝ) :
    av (fun x => poly3 (fun k => f k x) (fun k l => g k l x)) =
    poly3 (fun k => av (f k)) (fun k l => av (g k l)) := by
  simp only [poly3,aa,al,asub]

variable (c : α → Fin 3) (d : β → Fin 3)
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (B : Board α β)

lemma charge_colors (h : ∀ k, Sep2 (paint c k) (paint d k) B.F B.G) :
    poly3 (fun k => chg B.R (paint c k) * chg B.S (paint d k))
      (fun k l => both B.R (paint c k) (paint c l) * both B.S (paint d k) (paint d l)) ≤
    3*B.loss := by
  have a := am fun p : Sample α β =>
    charge3 (B.hole p.1.1 p.2.1) (fun k => event B (paint c k) (paint d k) p)
  change av (fun p => poly3 (fun k => I (bill B (paint c k) (paint d k) p))
    (fun k l => I (event B (paint c k) (paint d k) p ∧ event B (paint c l) (paint d l) p))) ≤
    av (fun p : Sample α β => 3*I (B.hole p.1.1 p.2.1)) at a
  rw [am_poly,al] at a
  have e := hole_mass B
  have b := fun k l => event_pair B (paint c k) (paint c l) (paint d k) (paint d l)
  have j := fun k => one_bill B _ _ (h k)
  unfold poly3
  unfold μ at e b j
  unfold poly3 at a
  linarith only [a,e,b 0 1,b 0 2,b 1 2,j 0,j 1,j 2]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma pay_colors (D : Finset α) (E : Finset β) :
    2*I (common c d D E) ≤
      poly3 (fun k => I (Touch (paint c k) D) * I (Touch (paint d k) E))
      (fun k l => (I (Touch (paint c k) D)*I (Touch (paint c l) D)) *
        (I (Touch (paint d k) E)*I (Touch (paint d l) E))) := by
  apply le_trans (pay3 _ (fun k => Touch (paint c k) D ∧ Touch (paint d k) E) ?_)
  · simp only [I_and,poly3]; exact le_of_eq (by ring)
  · rintro ⟨i,hi,j,hj,e⟩
    exact ⟨c i,⟨i,hi,rfl⟩,j,hj,e.symm⟩

lemma both_paint (R : Cube α → Prop) {k l : Fin 3} (h : k ≠ l) :
    both R (paint c k) (paint c l) =
      ∑ D, wt R D * (I (Touch (paint c k) D) * I (Touch (paint c l) D)) :=
  both_w R fun _ e f => h (Eq.trans (Eq.symm e) f)

lemma coupled (h : ∀ k, Sep2 (paint c k) (paint d k) B.F B.G) :
    (∑ D, ∑ E, wt B.R D * wt B.S E * (2*I (common c d D E))) ≤ 3*B.loss := by
  apply le_trans _ (charge_colors c d B h)
  have e₁ : (0:Fin 3) ≠ 1 := by decide
  have e₂ : (0:Fin 3) ≠ 2 := by decide
  have e₃ : (1:Fin 3) ≠ 2 := by decide
  simp only [poly3, chg_w, both_paint _ _ e₁,both_paint _ _ e₂,both_paint _ _ e₃,
    sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum; intro D _
  apply sum_le_sum; intro E _
  apply (mul_le_mul_of_nonneg_left (pay_colors c d D E) (mul_nonneg (wt0 _ _) (wt0 _ _))).trans_eq
  unfold poly3; ring

end

section

def near [Fintype β] (v : β → ℕ) (i k : ℕ) := univ.filter fun j => Ratio k i (v j)

lemma mem_near [Fintype β] {v : β → ℕ} {i k : ℕ} {j : β} :
    j ∈ near v i k ↔ Ratio k i (v j) := by simp [near]

lemma near_card [Fintype β] {v : β → ℕ} (h : Function.Injective v) (i : ℕ) {k : ℕ}
    (hk : 0 < k) : (near v i k).card ≤ 2 := by
  have e : (near v i k).image v ⊆ {k*i,i/k} := by
    intro y m; obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    rw [mem_insert,mem_singleton]
    rcases mem_near.mp hj with l|l
    · exact .inl l
    · right; rw [l,Nat.mul_div_cancel_left _ hk]
  rw [← card_image_iff.mpr h.injOn]
  exact (card_le_card e).trans ((card_insert_le _ _).trans (by simp))

def share (m : ℕ) (u : α → ℕ) (v : β → ℕ) (D : Finset α) (E : Finset β) :=
  grid m fun p => I (common (fun i => col m p (u i)) (fun j => col m p (v j)) D E)

lemma share0 (m : ℕ) (u : α → ℕ) (v : β → ℕ) (D : Finset α) (E : Finset β) :
    0 ≤ share m u v D E := av0 fun _ => I0 _

lemma share_ge {m} (hm : 0 < m) {u : α → ℕ} {v : β → ℕ} {D : Finset α} {E : Finset β}
    {i : α} {j : β} (hi : i ∈ D) (hj : j ∈ E) (o : Opp (u i) (v j)) :
    rho m (u i) (v j) ≤ share m u v D E := by
  rw [rho_col hm o.1 o.2.1]
  exact am fun _ => I_mono fun e => ⟨i,hi,j,hj,e⟩

variable {u : α → ℕ} {v : β → ℕ} {m : ℕ} [Fintype β] [DecidableEq β]

lemma share_row (hm : 0 < m) (hd : ∀ i j, u i*v j ∣ m) (o : ∀ i j, Opp (u i) (v j))
    {D : Finset α} {i} (hi : i ∈ D) (E : Finset β) :
    1/4 * I (E ≠ ∅) - 1/5 * I (E ≠ ∅ ∧ E ⊆ near v (u i) 2) -
      1/20 * I (E ≠ ∅ ∧ E ⊆ near v (u i) 2 ∪ near v (u i) 5) ≤ share m u v D E := by
  have k := share0 m u v D E
  by_cases he : E = ∅
  · simpa [he,I] using k
  by_cases h : E ⊆ near v (u i) 2
  · have l : E ⊆ near v (u i) 2 ∪ near v (u i) 5 := h.trans subset_union_left
    norm_num [I,he,h,l]; exact k
  obtain ⟨j,hj,nj⟩ := not_subset.mp h
  have r := rho_est hm (hd _ _) (o i j) (mt mem_near.mpr nj)
  by_cases t : E ⊆ near v (u i) 2 ∪ near v (u i) 5
  · norm_num [I,he,h,t]; exact r.1.trans (share_ge hm hi hj (o i j))
  obtain ⟨l,hl,nl⟩ := not_subset.mp t
  simp only [mem_union,mem_near,not_or] at nl
  have z := (rho_est hm (hd _ _) (o i l) nl.1).2.1.resolve_left nl.2
  simpa [I,he,h,t] using z.trans (share_ge hm hi hl (o i l))

lemma submass_cap {R : Cube β → Prop} (hr : Up R) {q : ℝ} (A : Finset β)
    (h : ∀ i ∈ A, coeff R i ≤ q) {n : ℕ} (c : A.card ≤ n) :
    submass R A ≤ ((2:ℝ)^n-1)*q^2 := by
  refine le_trans (cap_weight R (q:=q) ?_) (mul_le_mul_of_nonneg_right
    (sub_le_sub (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) c) le_rfl) (sq_nonneg _))
  intro D d a
  obtain ⟨i,e⟩ := nonempty_iff_ne_empty.mpr d
  exact (wt_le hr e).trans (pow_le_pow_left₀ (coeff0 hr i) (h i (a e)) 2)

lemma share_avg (hm : 0 < m) (hd : ∀ i j, u i*v j ∣ m) (o : ∀ i j, Opp (u i) (v j))
    (hv : Function.Injective v) {S : Cube β → Prop} (hs : Up S)
    (h : ∀ j, coeff S j ≤ 0.25 * variance (μ S)) (D : Finset α) :
    0.21 * variance (μ S) * I (D ≠ ∅) ≤ ∑ E, wt S E * share m u v D E := by
  by_cases he : D = ∅
  · rw [show I (D ≠ ∅) = 0 by simp [he,I],mul_zero]
    exact sum_nonneg fun _ _ => mul_nonneg (wt0 _ _) (share0 _ _ _ _ _)
  rw [show I (D ≠ ∅) = 1 by simp [he,I],mul_one]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  let A := near v (u i) 2
  let C := near v (u i) 5
  have a : A.card ≤ 2 := near_card hv _ (by decide)
  have b : (A ∪ C).card ≤ 4 :=
    (card_union_le _ _).trans (add_le_add a (near_card hv _ (by decide)))
  have j := submass_cap hs A (fun i _ => h i) a
  have k := submass_cap hs (A ∪ C) (fun i _ => h i) b
  have l := sum_le_sum (s:=univ) fun E _ =>
    mul_le_mul_of_nonneg_left (share_row hm hd o hi E) (wt0 S E)
  simp only [mul_sub, mul_left_comm (wt S _) (1/4:ℝ),mul_left_comm (wt S _) (1/5:ℝ),
    mul_left_comm (wt S _) (1/20:ℝ),sum_sub_distrib,← mul_sum,var_w,← submass_sum] at l
  have n := var0 (okμ S)
  unfold C A at k
  unfold A at j
  linarith only [l,j,k,n,mul_le_mul_of_nonneg_right (var1 (μ S)) n]

variable [Fintype α] [DecidableEq α] {B : Board α β}

lemma Valid.fair (h : Valid u v B) (hm : 0 < m) :
    (∑ D, ∑ E, wt B.R D*wt B.S E*(2*share m u v D E)) ≤ 3*B.loss := by
  have j (p : Fin m) : ∀ k, Sep2 (paint (fun i => col m p (u i)) k)
      (paint (fun j => col m p (v j)) k) B.F B.G := by
    intro k x y z w f g a b
    apply h.sep m (p+m*k.val) hm f g
    · exact fun i e => (mask_col hm _ _ (h.x.2 i)).2 (a i e)
    · exact fun i e => (mask_col hm _ _ (h.y.2 i)).2 (b i e)
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have l := av_le fun p => coupled _ _ B (j p)
  simpa only [asum,al,share,grid] using l

lemma Valid.large (h : Valid u v B)
    (l : B.loss < 0.14*variance (μ B.R)*variance (μ B.S)) :
    ∃ j, 0.25 * variance (μ B.S) < coeff B.S j := by
  by_contra! small
  obtain ⟨m,hm,hd⟩ := common_mult h.x.1.2 h.y.1.2
  have k := h.fair hm
  have z := sum_le_sum (s:=univ) fun D _ => mul_le_mul_of_nonneg_left
    (share_avg hm hd h.diff h.y.1.1 B.up' small D) (wt0 B.R D)
  simp only [mul_left_comm (wt B.R _) (0.21 * variance (μ B.S)),← mul_sum,var_w] at z
  simp only [mul_assoc, mul_left_comm (wt B.S _) (2:ℝ),mul_left_comm (wt B.R _) (2:ℝ),← mul_sum] at k
  linarith only [k,z,l]

end

/-! ## Pivotal fibers and the loss estimates -/

section

open Real

lemma between {a b x : ℝ} (l : a ≤ x) (h : x ≤ b) :
    ∃ t, OK t ∧ x = mix t a b := by
  rcases (l.trans h).eq_or_lt with e|e
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by unfold mix; linarith⟩
  have p : 0 < b-a := by linarith
  refine ⟨(b-x)/(b-a),⟨div_nonneg (by linarith) p.le,(div_le_one p).mpr (by linarith)⟩,?_⟩
  unfold mix; field_simp; ring

def rp (x : ℝ) := x^(3/4:ℝ)

lemma rp4 {x : ℝ} (h : 0 ≤ x) : rp x ^ 4 = x^3 := by
  unfold rp; rw [← rpow_mul_natCast h]; norm_num

lemma rp_lo {x y : ℝ} (h : 0 ≤ x) (hy : y^4 ≤ x^3) : y ≤ rp x := by
  by_cases k : y ≤ 0
  · exact k.trans (rpow_nonneg h _)
  exact (pow_le_pow_iff_left₀ (le_of_not_ge k) (rpow_nonneg h _) (by decide : 4 ≠ 0)).mp
    (hy.trans_eq (rp4 h).symm)

lemma rp_line (u v a b : ℝ) (ha : 0 ≤ a) (p : (u*a+v)^4 ≤ a^3) (q : (u*b+v)^4 ≤ b^3)
    {x : ℝ} (h : a ≤ x) (k : x ≤ b) : u*x+v ≤ rp x := by
  have hb := (ha.trans h).trans k
  obtain ⟨t,ht,rfl⟩ := between h k
  have e := (Real.concaveOn_rpow (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).2
    (show a ∈ Set.Ici (0:ℝ) from ha) (show b ∈ Set.Ici (0:ℝ) from hb)
    ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul] at e
  apply le_trans _ e
  exact le_trans (le_of_eq (by unfold mix; ring))
    (mix_mono ht (rp_lo ha p) (rp_lo hb q))

lemma rp_half {z : ℝ} (a : 1/2 ≤ z) (b : z ≤ 1) : 0.82*z + 0.18 ≤ rp z :=
  rp_line _ _ _ _ (by norm_num) (by norm_num) (by norm_num) a b

lemma loss_high {z t r : ℝ} (a : 1/2 ≤ z) (b : z ≤ r) (c : r ≤ 1)
    (ht : 0 ≤ t) (e : rp z + rp t ≤ 1) :
    0.68*variance r ≤ 1-z-t := by
  have hz := b.trans c
  have h := rp_half a hz
  have p : rp t ≤ 0.82*(1-z) := by linarith
  have q := pow_le_pow_left₀ (show 0 ≤ rp t from rpow_nonneg ht _) p 4
  rw [rp4 ht,mul_pow] at q
  have n : 0 ≤ 1-z := sub_nonneg.mpr hz
  have l : 0.82^4*(1-z) ≤ (1-0.68*z)^3 := by
    linarith only [n, amgm3 (by norm_num : (0:ℝ) ≤ 0.16) (by norm_num : (0:ℝ) ≤ 0.16)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.68) n)]
  have m : t ≤ (1-z)*(1-0.68*z) := by
    apply (pow_le_pow_iff_left₀ ht (mul_nonneg n (by linarith : 0 ≤ 1-0.68*z)) (by decide : 3 ≠ 0)).mp
    rw [mul_pow]
    linarith only [q,mul_le_mul_of_nonneg_left l (pow_nonneg n 3)]
  unfold variance
  linarith only [m,mul_nonneg (sub_nonneg.mpr b) (by linarith : 0 ≤ r+z-1)]

lemma loss_main {s t r : ℝ} (a : 0 ≤ s) (b : 0 ≤ t) (c : s ≤ r) (d : t ≤ 1-r)
    (e : rp s+rp t ≤ 1) : 0.68*variance r ≤ 1-s-t := by
  rcases le_total (1/2) s with l|l
  · exact loss_high l c (by linarith) b e
  rcases le_total (1/2) t with k|k
  · have j := loss_high k d (by linarith) a (by linarith : rp t+rp s ≤ 1)
    unfold variance at *; linarith
  have h (x : ℝ) (u : 0.33 ≤ x) (v : x ≤ 1/2) : 1*x+0.09 ≤ rp x :=
    rp_line _ _ _ _ (by norm_num) (by norm_num) (by norm_num) u v
  by_cases p : s+t ≤ 0.83
  · linarith [var1 r]
  linarith [h s (by linarith) l,h t (by linarith) k,var1 r]

lemma loss_small {s t : ℝ} (a : 0 ≤ s) (b : s ≤ 0.128) (c : t ≤ 1)
    (e : rp s+rp t ≤ 1) : 2*s+t ≤ 1 := by
  by_cases k : t ≤ 1/2
  · linarith
  have j := rp_line 1.64 0 _ _ (by norm_num) (by norm_num) (by norm_num) a b
  linarith [rp_half (le_of_not_ge k) c]

end

section

lemma empty_bit [Fintype α] [DecidableEq α] [IsEmpty α] (F : Cube α → Prop) :
    μ F = 0 ∨ μ F = 1 := by
  let z : Cube α := fun _ => false
  have e : μ F = I (F z) := by
    unfold μ; exact (ae fun x => congrArg (fun y => I (F y)) (Subsingleton.elim x z)).trans (ac _)
  rw [e]; unfold I; split <;> simp

lemma sep_rp [Fintype α] [DecidableEq α] {i : ℕ} (hi : i%3 ≠ 0) (v : α → ℕ)
    (o : ∀ j, Opp i (v j)) (n : ∀ j, ¬Ratio 2 i (v j)) (F G : Cube α → Prop)
    (h : ∀ m p, 0 < m → mask m p i → Sep (fun j => mask m p (v j)) F G) :
    rp (μ F)+rp (μ G) ≤ 1 := by
  by_cases empty : IsEmpty α
  · have l := μdisj (p:=F) (q:=G) fun x f g =>
      h i 1 (by omega) (by simp [mask,Nat.div_self (show 0 < i by omega)]) f g fun _ e => (e rfl).elim
    rcases empty_bit F with a|a <;> rcases empty_bit G with b|b <;>
      rw [a,b] at l ⊢ <;> norm_num [rp,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0)]
    linarith
  · apply proj_pair (a:=3/4) (by norm_num) (pivot_cover hi v o n)
    rintro _ ⟨m,p,k,l,rfl⟩; exact h m p k l

def fee (B : Board α β) (i : α) (l r : Cube β → ℝ) (x : Cube α) (y : Cube β) :=
  if x i then l y * I (B.hf x y) else r y * I (B.hg x y)

variable {B : Board α β} {u : α → ℕ} {v : β → ℕ} [DecidableEq α] [Fintype β] [DecidableEq β]

lemma Valid.slice (h : Valid u v B) (i : α) (x : Cube (Rest i)) (A : Finset β)
    (e : A = near v (u i) 2) (z : Cube A) :
    rp (μ (fib (B.F (put i true x)) A z)) + rp (μ (fib (B.G (put i false x)) A z)) ≤ 1 := by
  apply sep_rp (h.x.2 i) (fun j : {j // j ∉ A} => v j) (fun j => h.diff _ _)
  · intro j a; subst A; exact j.property (mem_near.mpr a)
  intro m p hm hi y w f g k
  apply h.sep m p hm f g
  · intro j d
    by_cases a : j = i
    · exact a.symm ▸ hi
    · simp [put,a] at d
  · intro j d
    by_cases a : j ∈ A
    · simp [join,a] at d
    · exact k ⟨j,a⟩ (by simpa [join,a] using d)

lemma pivot_fees (i : α) {x : Cube (Rest i)} (p : pivot B.R i x)
    (A : Finset β) (z : Cube A) :
    μ (fib (B.hf (put i true x)) A z) = μ (fib B.S A z) - μ (fib (B.F (put i true x)) A z) ∧
    μ (fib (B.hg (put i false x)) A z) = 1-μ (fib B.S A z) - μ (fib (B.G (put i false x)) A z) := by
  constructor
  · unfold μ; rw [← asub]; apply ae; intro y
    unfold fib Board.hf
    by_cases f : B.F (put i true x) (join (· ∈ A) z y)
    · simp [I,f,p.1,(B.ins f).2]
    · simp [I,f,p.1]
  · rw [← μnot]
    unfold μ; rw [← asub]; apply ae; intro y
    unfold fib Board.hg
    by_cases f : B.G (put i false x) (join (· ∈ A) z y)
    · simp [I,f,p.2,(B.out f).2]
    · simp [I,f,p.2]

end

section

def pull (A : Finset β) (l : Cube A → ℝ) (y : Cube β) := l (fun j => y j)

lemma pull_fib [Fintype β] [DecidableEq β] (A : Finset β) (l : Cube A → ℝ)
    (V : Cube β → Prop) :
    (av fun y => pull A l y * I (V y)) = av fun z => l z * μ (fib V A z) := by
  rw [ajoinFin A]; apply ae; intro z
  unfold μ; rw [← al]; apply ae; intro y
  have k : (fun j : A => join (· ∈ A) z y j) = z := funext (joinL _ _ _)
  unfold pull; rw [k]; rfl

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {u : α → ℕ} {v : β → ℕ} {B : Board α β}

/-- Sum a fiber estimate over pivotal pairs in the first axis. -/
lemma Valid.collect (h : Valid u v B) (i : α) (A : Finset β) (e : A = near v (u i) 2)
    (l r w : Cube A → ℝ) (hl : ∀ z, 0 ≤ l z) (hr : ∀ z, 0 ≤ r z)
    (bound : ∀ z s t, OK s → OK t → s ≤ μ (fib B.S A z) → t ≤ 1 - μ (fib B.S A z) →
      rp s + rp t ≤ 1 → w z ≤
      l z*(μ (fib B.S A z)-s) + r z*(1-μ (fib B.S A z)-t)) :
    coeff B.R i * av w ≤ av fun x => av (fee B i (pull A l) (pull A r) x) := by
  rw [coeff_pivot B.up,aput i (fun x => av (fee B i (pull A l) (pull A r) x)),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold μ
  rw [← ar,← aa]; apply am; intro x
  unfold fee
  simp only [put_self,Bool.false_eq_true,if_true,if_false,pull_fib]
  rw [← al,← aa]; apply am; intro z
  by_cases p : pivot B.R i x
  · obtain ⟨j,k⟩ := pivot_fees i p A z
    rw [show I (pivot B.R i x) = 1 from if_pos p,one_mul,j,k]
    apply bound z _ _ (okμ _) (okμ _) _ _ (h.slice i x A e z)
    · exact sub_nonneg.mp (j ▸ μ0 _)
    · exact sub_nonneg.mp (k ▸ μ0 _)
  · rw [show I (pivot B.R i x) = 0 from if_neg p,zero_mul]
    exact add_nonneg (mul_nonneg (hl z) (μ0 _)) (mul_nonneg (hr z) (μ0 _))

lemma Valid.single (h : Valid u v B) (i : α) :
    0.68 * coeff B.R i * (variance (μ B.S) - submass B.S (near v (u i) 2)) ≤ B.loss := by
  let A := near v (u i) 2
  have a := h.collect i A rfl (fun _ => 1) (fun _ => 1) (fun z => 0.68*variance (μ (fib B.S A z)))
    (fun _ => zero_le_one) (fun _ => zero_le_one) (by
      intro z s t hs ht x y k
      linarith only [loss_main hs.1 ht.1 x y k])
  rw [al,fib_var] at a
  apply le_trans (le_of_eq (by show _ = coeff B.R i * (0.68 * (variance (μ B.S) - submass B.S A)); unfold A; ring))
  apply a.trans
  unfold Board.loss dens μ
  apply am; intro x; apply am; intro y
  unfold fee pull
  split <;> rw [one_mul] <;> exact I_mono (by unfold Board.hole; tauto)

end

section

lemma le_four [Fintype β] [DecidableEq β] (A : Finset β) (ha : A.card ≤ 2)
    (f : Cube A → ℝ) (h : ∀ x, 0 ≤ f x) (x) : f x ≤ 4 * av f := by
  have p : (Fintype.card (Cube A) : ℝ) ≤ 4 := by
    simp only [Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ 2) ha)
  calc
    f x ≤ ∑ x, f x := single_le_sum (fun i _ => h i) (mem_univ _)
    _ = (Fintype.card (Cube A):ℝ) * av f := by rw [av_eq,mul_div_cancel₀]; positivity
    _ ≤ _ := mul_le_mul_of_nonneg_right p (av0 h)

def finalFee (B : Board α β) (i : α) (j : β) :=
  fee B i (fun y => if y j then 1 else 2) (fun y => if y j then 2 else 1)

variable {u : α → ℕ} {v : β → ℕ} {B : Board α β}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma Valid.halfCharge (h : Valid u v B) {i : α} {j : β} (e : Ratio 2 (u i) (v j))
    (a : μ (err B.S j) ≤ 0.032) :
    coeff B.R i * μ (err B.S j) ≤ av fun x => av (finalFee B i j x) := by
  let A := near v (u i) 2
  let k : A := ⟨j,mem_near.mpr e⟩
  let w := fun z => μ (fib (err B.S j) A z)
  have l (z : Cube A) : w z ≤ 0.128 := by
    have k' := le_four A (near_card h.y.1.1 _ (by decide)) w (fun z => μ0 _) z
    have m : av w = μ (err B.S j) := fib_avg _ _
    linarith only [a,k',m]
  have val (z : Cube A) : w z = if z k then 1 - μ (fib B.S A z) else μ (fib B.S A z) := by
    have m (y) : join (· ∈ A) z y j = z k := joinL _ _ _ k
    unfold w fib err
    rw [← μnot]
    cases q : z k <;> simp [m,q]
  rw [← fib_avg (err B.S j) A]
  apply h.collect i A rfl (fun z => if z k then 1 else 2) (fun z => if z k then 2 else 1) w
    (fun z => by split <;> norm_num) (fun z => by split <;> norm_num)
  intro z s t hs ht c d p
  have q := l z
  rw [val] at q ⊢
  split at q
  · rename_i h'
    rw [if_pos h',if_pos h',if_pos h']
    linarith only [loss_small ht.1 (d.trans q) hs.2 (by linarith : rp t+rp s ≤ 1)]
  · rename_i h'
    rw [if_neg h',if_neg h',if_neg h']
    linarith only [loss_small hs.1 (c.trans q) ht.2 p]

lemma Valid.charge (h : Valid u v B) {i : α} {j : β} (e : Ratio 2 (u i) (v j))
    (a : μ (err B.R i) ≤ 0.032) (b : μ (err B.S j) ≤ 0.032) :
    μ (err B.R i) + μ (err B.S j) ≤ 4.3 * B.loss := by
  have x := h.halfCharge e b
  have y := h.rev.halfCharge e.symm a
  rw [acomm] at y
  have z : (av fun u => av (finalFee B i j u)) + (av fun v => av fun u => finalFee B.rev j i u v) ≤
      2 * B.loss := by
    unfold Board.loss dens μ
    rw [← aa,← al]
    apply am; intro u
    rw [← aa,← al]; apply am; intro v
    have hf : B.rev.hf v u = B.hf u v := by simp [Board.hf,Board.rev,flip,and_left_comm]
    have hg : B.rev.hg v u = B.hg u v := by simp [Board.hg,Board.rev,flip,and_left_comm]
    unfold finalFee fee
    rw [hf,hg]
    have ban : B.hf u v → ¬B.hg u v := fun k l => l.1 k.1
    dsimp only
    cases a' : u i <;> cases b' : v j <;> by_cases f : B.hf u v
    all_goals first
      | norm_num [f,ban f,Board.hole,I]
      | by_cases g : B.hg u v <;> norm_num [f,g,Board.hole,I]
  change coeff B.S j * μ (err B.R i) ≤ _ at y
  have l : 0.468 ≤ coeff B.R i := by rw [err_eq] at a; linarith
  have r : 0.468 ≤ coeff B.S j := by rw [err_eq] at b; linarith
  linarith only [B.loss0,z,x,y,mul_le_mul_of_nonneg_right l (μ0 (err B.S j)),
    mul_le_mul_of_nonneg_right r (μ0 (err B.R i))]

end

/-! ## Concentration on doubling neighbors -/

section

variable [Fintype α] [DecidableEq α] {R : Cube α → Prop} {i j : α}

lemma coeff_pair (R : Cube α → Prop) (h : i ≠ j) :
    μ R + coeff R i + coeff R j + hat R {i,j} ≤ 1 ∧
    0 ≤ μ R - coeff R i - coeff R j + hat R {i,j} := by
  have av1 : (av fun x : Cube α => (1+signB (x i))*(1+signB (x j))) = 1 := by
    rw [aput i]; simp [put,h.symm,signB]
    have e : av (fun x : Cube (Rest i) => if x ⟨j,h.symm⟩ then (1:ℝ) else -1) = 0 := by
      rw [aput ⟨j,h.symm⟩]; norm_num
    simp [aa,al,ac,e]
  unfold μ coeff hat
  simp only [chi,prod_insert (show i ∉ ({j}:Finset α) by simp [h]),prod_singleton,
    ← aa,← asub]
  constructor
  · apply le_trans _ av1.le
    apply am; intro x
    by_cases f : R x <;> cases a : x i <;> cases b : x j <;> norm_num [I,signB,f,a,b]
  · apply av0; intro x
    by_cases f : R x <;> cases a : x i <;> cases b : x j <;> norm_num [I,signB,f,a,b]

lemma coeff_sum (R : Cube α → Prop) (h : i ≠ j) : coeff R i + coeff R j ≤ 1/2 :=
  by linarith only [(coeff_pair R h).1, (coeff_pair R h).2]

lemma submass_two (R : Cube α → Prop) (h : i ≠ j) :
    submass R {i,j} = (coeff R i)^2 + (coeff R j)^2 + (hat R {i,j})^2 := by
  have e : ({i,j} : Finset α).powerset.erase ∅ = {{i},{j},{i,j}} := by
    rw [powerset_insert, show ({j}:Finset α) = insert j ∅ from rfl,powerset_insert]
    ext D; simp only [mem_erase,mem_union,mem_insert,mem_singleton,powerset_empty,
      image_union,image_singleton,insert_empty_eq]
    by_cases d : D = ∅
    · subst D; simp; exact Ne.symm (insert_nonempty _ _).ne_empty
    tauto
  unfold submass
  rw [e]
  have a : ({i} : Finset α) ∉ ({{j},{i,j}} : Finset (Finset α)) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun r => h (by simpa using singleton_inj.mp r), fun r => h (by
      have k : j ∈ ({i} : Finset α) := r.symm ▸ (show j ∈ ({i,j} : Finset α) by simp)
      exact (mem_singleton.mp k).symm)⟩
  have b : ({j} : Finset α) ∉ ({{i,j}} : Finset (Finset α)) := by
    intro r
    have k : i ∈ ({j} : Finset α) := (mem_singleton.mp r).symm ▸ (show i ∈ ({i,j} : Finset α) by simp)
    exact h (mem_singleton.mp k)
  rw [sum_insert a,sum_insert b,sum_singleton,← add_assoc]; rfl

lemma two_bit_num {l r b v : ℝ} (lr : r ≤ l) (hv : 0 ≤ v) (h : l+r ≤ 1/2)
    (u : |b| ≤ r) (w : |b| ≤ 1/2 + v-l-r) :
    l^2+r^2+b^2 ≤ 1/8+v^2+2*(max (l-1/4) 0)^2 := by
  have a : b^2 ≤ v^2+2*r*(1/2-l-r) := by
    have k : 0 ≤ 1/2-l-r := by linarith
    rcases le_total |b| v with e|e
    · have z : 0 ≤ r := (abs_nonneg _).trans u
      nlinarith only [mul_nonneg z k, pow_le_pow_left₀ (abs_nonneg _) e 2, sq_abs b]
    · have t := mul_le_mul (show |b|-v ≤ 1/2-l-r by linarith)
        (show |b|+v ≤ 2*r by linarith) (by positivity) k
      nlinarith only [t,sq_abs b]
  rcases le_total l (1/4) with e|e
  · rw [max_eq_right (by linarith : l-1/4 ≤ 0)]
    linarith only [a, mul_nonneg (sub_nonneg.mpr lr) (by linarith : 0 ≤ 1-3*l-r),sq_nonneg (l-1/4)]
  · rw [max_eq_left (by linarith : 0 ≤ l-1/4)]
    linarith only [a,sq_nonneg (1/2-l-r)]

end

section

def mx (R : Cube α → Prop) [Fintype α] [DecidableEq α] (i : α) :=
  ∀ j, coeff R j ≤ coeff R i

variable [Fintype α] [DecidableEq α] {R : Cube α → Prop}

lemma unique_max {i : α} (h : 0.33 < coeff R i) :
    mx R i ∧ ∀ j, mx R j → j = i := by
  have e {j} (d : i ≠ j) : coeff R j < coeff R i := by linarith [coeff_sum R d]
  constructor
  · intro j; by_cases d : i = j
    · rw [d]
    exact (e d).le
  · intro j m; exact by_contra fun t => (e (Ne.symm t)).not_ge (m i)

lemma submass_sharp {A : Finset α} (h : Up R) (ha : A.card ≤ 2) {q}
    (p : ∀ i ∈ A, coeff R i ≤ q) :
    submass R A ≤ 1/8+(μ R-1/2)^2+2*(max (q-1/4) 0)^2 := by
  have j {l : ℝ} (e : l ≤ q) : (max (l-1/4) 0)^2 ≤ (max (q-1/4) 0)^2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub e le_rfl) le_rfl) _
  rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega) with t|t|t
  · rw [card_eq_zero.mp t]; simp [submass]; positivity
  · obtain ⟨i,rfl⟩ := card_eq_one.mp t
    have l := submass_cap h ({i} : Finset α) (q:=coeff R i) (by simp) (by simp : (#{i} : ℕ) ≤ 1)
    have b := j (p i (mem_singleton_self _))
    linarith only [l,b,sq_nonneg (μ R - 1/2),
      show coeff R i ^ 2 ≤ 1/8 + 2 * max (coeff R i - 1/4) 0 ^ 2 by
        rcases le_total (coeff R i) (1/4) with r|r
        · nlinarith [coeff0 h i, sq_nonneg (max (coeff R i - 1/4) 0)]
        · rw [max_eq_left (sub_nonneg.mpr r)]
          nlinarith [sq_nonneg (coeff R i - 1/2)]]
  obtain ⟨i,k,d,rfl⟩ := card_eq_two.mp t
  have e (i k : α) (d : i ≠ k) (a : coeff R k ≤ coeff R i) (b : coeff R i ≤ q) :
      submass R {i,k} ≤ 1/8+(μ R-1/2)^2+2*(max (q-1/4) 0)^2 := by
    have u := coeff_bound h (D:={i,k}) (show k ∈ ({i,k} : Finset α) by simp)
    have w : |hat R {i,k}| ≤ 1/2+|μ R-1/2|-coeff R i-coeff R k := by
      obtain ⟨l,m⟩ := coeff_pair R d
      exact abs_le.mpr ⟨by linarith [le_abs_self (μ R-1/2)],by linarith [neg_le_abs (μ R-1/2)]⟩
    rw [submass_two R d]
    have g := two_bit_num a (abs_nonneg _) (coeff_sum R d) u w
    rw [sq_abs] at g
    linarith only [g,j b]
  rcases le_total (coeff R k) (coeff R i) with r|r
  · exact e i k d r (p _ (by simp))
  · rw [pair_comm]; exact e k i d.symm r (p _ (by simp))

end

section

open Real
def Exc (f g : ℝ) := g ≤ f ∧ f ≤ 0.375 ∧ (1-√g)^2-f < 0.14*f*g

def center (x : ℝ) := |x-1/2| ≤ 0.18

lemma in_center {x y : ℝ} (hx : OK x) (hy : OK y)
    (l : 0.99 ≤ x+y) (p : x*y ≤ 0.38375)
    (d : (√(1-x)-√(1-y))^2 < 0.00875) : center x := by
  have h := sq_sqrt (sub_nonneg.mpr hx.2)
  have k := sq_sqrt (sub_nonneg.mpr hy.2)
  have a := sqrt_nonneg (1-x)
  have b := sqrt_nonneg (1-y)
  have s : √(1-x) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by linarith [hx.1]⟩
  have t : √(1-y) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by linarith [hy.1]⟩
  have j : √(1-x)-√(1-y) < 0.094 := by
    nlinarith only [d,sq_nonneg (√(1-x)-√(1-y)-0.094)]
  have j' : √(1-y)-√(1-x) < 0.094 := by
    nlinarith only [d,sq_nonneg (√(1-y)-√(1-x)-0.094)]
  apply abs_le.mpr
  constructor
  · linarith only [l,h,k,a,b,s,t,
      mul_nonneg (sub_nonneg.mpr j.le) (add_nonneg a b)]
  · by_contra! z
    have m : √(1-x) ≤ 0.566 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have n : √(1-y) ≤ 0.66 := by linarith
    have v : 1-0.66^2 ≤ y := by linarith only [k,pow_le_pow_left₀ b n 2]
    linarith only [p,v,z,mul_le_mul (by linarith : 0.68 ≤ x) v
      (by norm_num : (0:ℝ) ≤ 1-0.66^2) hx.1]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (B : Board α β)

structure Tight : Prop where
  low : B.loss < 0.14*variance (μ B.R)*variance (μ B.S)
  small : B.loss < 0.00875
  cx : center (μ B.R)
  cy : center (μ B.S)

lemma Tight.rev {B : Board α β} (h : Tight B) : Tight B.rev := by
  refine ⟨?_,by rw [B.loss_rev]; exact h.small,h.cy,h.cx⟩
  rw [B.loss_rev]; change _ < 0.14*variance (μ B.S)*variance (μ B.R)
  linarith only [h.low]

lemma tighten (h : Exc (dens B.F) (dens B.G)) : Tight B := by
  let x := μ B.R
  let y := μ B.S
  let f := dens B.F
  let g := dens B.G
  let s := (1-x)*(1-y)
  have x0 : OK x := okμ _
  have y0 : OK y := okμ _
  have f0 : 0 ≤ f := dens0 _
  have g0 : 0 ≤ g := dens0 _
  have s0 : 0 ≤ s := mul_nonneg (sub_nonneg.mpr x0.2) (sub_nonneg.mpr y0.2)
  have a : f ≤ x*y := B.fle
  have b : g ≤ s := B.gle
  obtain ⟨gf,hf,l⟩ := h
  have i : √s+√g ≤ 1 := by
    have r := roots x0 y0 (gf.trans a) (le_refl s)
    linarith
  have t := mul_nonneg (sub_nonneg.mpr (sqrt_le_sqrt b)) (sub_nonneg.mpr i)
  have e : B.loss = x*y-f+(s-g) := by
    unfold x y f s g; linarith only [B.loss_eq,B.fbound,B.gbound]
  have j : (√(1-x)-√(1-y))^2 + B.loss ≤ (1-√g)^2-f := by
    have r : √s = √(1-x)*√(1-y) := sqrt_mul (sub_nonneg.mpr x0.2) _
    have k := sq_sqrt s0
    unfold s at k t e r
    linarith only [t,e,k,r,sq_sqrt g0,sq_sqrt (sub_nonneg.mpr x0.2),sq_sqrt (sub_nonneg.mpr y0.2)]
  have m : f*g ≤ variance x * variance y := by
    unfold variance
    exact (mul_le_mul a b g0 (f0.trans a)).trans_eq (by unfold s; ring)
  have n : variance x * variance y ≤ 1/4*(1/4) :=
    mul_le_mul (var1 _) (var1 _) (var0 y0) (by norm_num)
  have low := j.trans_lt l
  have c : (√(1-x)-√(1-y))^2 + B.loss < 0.00875 := by
    change _ < 0.14*f*g at low; linarith only [low,m,n]
  have d : (√(1-x)-√(1-y))^2 < 0.00875 := by linarith only [c,B.loss0]
  have k : B.loss < 0.00875 := by linarith only [c,sq_nonneg (√(1-x)-√(1-y))]
  have q : 0.99 ≤ x+y := by
    unfold s at e; change g ≤ f at gf; linarith only [a,gf,e,k]
  have w : x*y ≤ 0.38375 := by change f ≤ _ at hf; linarith only [b,e,k,hf]
  refine ⟨?_,k,in_center x0 y0 q w d,in_center y0 x0 (by linarith) (by linarith) (by linarith)⟩
  change _ < 0.14*variance x*variance y
  change _ < 0.14*f*g at low
  linarith only [m,low,sq_nonneg (√(1-x)-√(1-y))]

end

section

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {B : Board α β}
  {u : α → ℕ} {v : β → ℕ}

lemma Valid.mass (h : Valid u v B) (t : Tight B) (i : α)
    {c k : ℝ} (hk : k ≤ 1) (num : 0.14 ≤ 0.68*c*(1-k))
    (p : c*variance (μ B.R) ≤ coeff B.R i) :
    k*variance (μ B.S) < submass B.S (near v (u i) 2) := by
  by_contra! z
  have a := var0 (okμ B.R)
  have b := var0 (okμ B.S)
  have l := mul_le_mul p (show (1-k)*variance (μ B.S) ≤
      variance (μ B.S)-submass B.S (near v (u i) 2) by linarith only [z])
    (mul_nonneg (sub_nonneg.mpr hk) b) (coeff0 B.up i)
  have r := mul_le_mul_of_nonneg_right num (mul_nonneg a b)
  linarith only [r,l,h.single i,t.low]

lemma Valid.boost (h : Valid u v B) (t : Tight B) {i : α} {j : β} (q : mx B.S j)
    {c d : ℝ} (hd : 3*d^2/4 ≤ 1) (num : 0.14 ≤ 0.68*c*(1-3*d^2/4))
    (p : c*variance (μ B.R) ≤ coeff B.R i) :
    d*variance (μ B.S) ≤ coeff B.S j := by
  by_contra! z
  have l := h.mass t i hd num p
  have b := submass_cap B.up' (near v (u i) 2) (fun x _ => (q x).trans z.le)
    (near_card h.y.1.1 _ (by decide))
  have a := mul_le_mul_of_nonneg_right (var1 (μ B.S)) (var0 (okμ B.S))
  linarith only [b,l,mul_le_mul_of_nonneg_left a (sq_nonneg d)]

lemma Valid.high (h : Valid u v B) (t : Tight B) {i : α} {j : β} (p : mx B.R i) (q : mx B.S j) :
    variance (μ B.R) ≤ coeff B.R i ∧ variance (μ B.S) ≤ coeff B.S j := by
  have g {c d : ℝ} (hd : 3*d^2/4 ≤ 1) (num : 0.14 ≤ 0.68*c*(1-3*d^2/4))
      (z : c*variance (μ B.R) ≤ coeff B.R i ∧ c*variance (μ B.S) ≤ coeff B.S j) :
      d*variance (μ B.R) ≤ coeff B.R i ∧ d*variance (μ B.S) ≤ coeff B.S j :=
    ⟨h.rev.boost t.rev p hd num z.2,h.boost t q hd num z.1⟩
  obtain ⟨x,hx⟩ := h.rev.large t.rev.low
  obtain ⟨y,hy⟩ := h.large t.low
  have a := g (c:=0.25) (d:=0.47) (by norm_num) (by norm_num)
    ⟨hx.le.trans (p x),hy.le.trans (q y)⟩
  have b := g (d:=0.85) (by norm_num) (by norm_num) a
  simpa using g (d:=1) (by norm_num) (by norm_num) b

lemma Valid.find_neighbor (h : Valid u v B) (t : Tight B) {i : α}
    (p : variance (μ B.R) ≤ coeff B.R i) :
    ∃ j, Ratio 2 (u i) (v j) ∧ 0.33 < coeff B.S j ∧ mx B.S j ∧ ∀ k, mx B.S k → k = j := by
  have l := h.mass t i (c:=1) (k:=0.79) (by norm_num) (by norm_num) (by simpa)
  by_contra e
  have q (j) (d : j ∈ near v (u i) 2) : coeff B.S j ≤ 0.33 := by
    by_contra! z
    obtain ⟨a,b⟩ := unique_max z
    exact e ⟨j,mem_near.mp d,z,a,b⟩
  have b := submass_sharp B.up' (near_card h.y.1.1 _ (by decide)) q
  have w := pow_le_pow_left₀ (abs_nonneg _) t.cy 2
  rw [sq_abs] at w
  norm_num at b
  unfold variance at l
  linarith only [b,l,w]

end

/- Applying the argument to the reversed board also supplies a maximizer
on the first axis. Uniqueness identifies it with the original choice.
The two applications of large supply witnesses even when the axes were
not assumed to be inhabited. -/

section

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {B : Board α β} {u : α → ℕ} {v : β → ℕ}

lemma margin (R : Cube α → Prop) (i : α) : |μ R - 1/2| ≤ μ (err R i) := by
  rw [err_eq]
  exact abs_le.mpr ⟨by linarith [(coeff_le R i).1],by linarith [(coeff_le R i).2]⟩

lemma Valid.err_bound (h : Valid u v B) (i : α) {j : β} (q : mx B.S j)
    (hj : 0.33 < coeff B.S j) :
    0.68*(1/2-μ (err B.R i))*(μ (err B.S j)*(1-4*μ (err B.S j))) ≤ B.loss := by
  have r := submass_sharp (A:=near v (u i) 2) B.up' (near_card h.y.1.1 _ (by decide))
    (fun k _ => q k)
  rw [max_eq_left (by linarith : 0 ≤ coeff B.S j - 1/4)] at r
  have w := pow_le_pow_left₀ (abs_nonneg _) (margin B.S j) 2
  rw [sq_abs] at w
  rw [err_eq B.R i, sub_sub_cancel]
  apply le_trans _ (h.single i)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (coeff0 B.up _))
  rw [err_eq] at w ⊢
  unfold variance; linarith only [w,r]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
lemma shrink {a b x y : ℝ} (lo : 0 ≤ a) (hi : b ≤ 1/4)
    (m : 0.00875 ≤ 0.68*(1/2-b)*(a*(1-4*a)))
    (n : 0.00875 ≤ 0.68*(1/2-b)*(b*(1-4*b)))
    (p : x ≤ b) (q : y ≤ b) (e : 0.68*(1/2-x)*(y*(1-4*y)) < 0.00875) : y ≤ a := by
  by_contra! l
  have j : 0.68*(1/2-b)*(y*(1-4*y)) < 0.00875 := by
    apply lt_of_le_of_lt _ e
    exact mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (by linarith) (by linarith))
  obtain ⟨t,ht,w⟩ := between l.le q
  rw [w] at j
  have z := mix_mono ht m n
  rw [mix_self] at z
  unfold mix at z j
  linarith only [z,j,mul_nonneg (by linarith : 0 ≤ 1/2-b)
    (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (a-b)))]

/-- Stability with both endpoint identifications recorded explicitly. -/
theorem Valid.stability (h : Valid u v B) (t : Tight B) :
    ∃ i j, Ratio 2 (u i) (v j) ∧ μ (err B.R i)+μ (err B.S j) ≤ 4.3*B.loss := by
  obtain ⟨a,_⟩ := h.rev.large t.rev.low
  obtain ⟨b,_⟩ := h.large t.low
  obtain ⟨i,_,p⟩ := exists_max_image univ (coeff B.R) ⟨a,mem_univ _⟩
  obtain ⟨k,_,q⟩ := exists_max_image univ (coeff B.S) ⟨b,mem_univ _⟩
  have pi : mx B.R i := fun x => p x (mem_univ _)
  have qk : mx B.S k := fun x => q x (mem_univ _)
  obtain ⟨hi,hk⟩ := h.high t pi qk
  obtain ⟨j,ij,lj,qj,uj⟩ := h.find_neighbor t hi
  have kj : k = j := uj k qk
  subst k
  obtain ⟨i',_,li,pi',ui⟩ := h.rev.find_neighbor t.rev hk
  have identify : i' = i := (ui i pi).symm
  subst i'
  change 0.33 < coeff B.R i at li
  have l := (h.err_bound i qj lj).trans_lt t.small
  have r := (h.rev.err_bound j pi li).trans_lt t.rev.small
  let x := μ (err B.R i)
  let y := μ (err B.S j)
  have move {a b : ℝ} (lo : 0 ≤ a) (hi : b ≤ 1/4)
      (m : 0.00875 ≤ 0.68*(1/2-b)*(a*(1-4*a)))
      (n : 0.00875 ≤ 0.68*(1/2-b)*(b*(1-4*b)))
      (s : x ≤ b ∧ y ≤ b) : x ≤ a ∧ y ≤ a :=
    ⟨shrink lo hi m n s.2 s.1 r,shrink lo hi m n s.1 s.2 l⟩
  have z : x ≤ 0.17 ∧ y ≤ 0.17 := by
    unfold x y; rw [err_eq,err_eq]; constructor <;> linarith
  have z' := move (a:=0.05) (by norm_num) (by norm_num) (by norm_num) (by norm_num) z
  have z'' := move (a:=0.034) (by norm_num) (by norm_num) (by norm_num) (by norm_num) z'
  have s := move (a:=0.032) (by norm_num) (by norm_num) (by norm_num) (by norm_num) z''
  exact ⟨i,j,ij,h.charge ij s.1 s.2⟩

end

/-! ## 4. Ordinary and exceptional cross pairs -/

section

def missing (P Q : Cube α → Prop) := fun x => P x ∧ ¬Q x

lemma missBit [Fintype α] [DecidableEq α] (R : Cube α → Prop) (i : α) :
    μ (missing (fun x => x i) R) = (μ (err R i) - (μ R-1/2))/2 ∧
    μ (missing (fun x => ¬x i) (fun x => ¬R x)) = (μ (err R i) + (μ R-1/2))/2 := by
  have a : μ (missing (fun x => x i) R) + μ (fun x => R x ∧ x i) =
      μ (fun x : Cube α => x i) := by
    unfold μ; rw [← aa]; apply ae; intro x
    by_cases h : R x <;> simp [h,I,missing]
  have b : missing (fun x => ¬x i) (fun x => ¬R x) = fun x => R x ∧ ¬x i := by
    funext x; simp [missing,and_comm]
  rw [b,err_eq]
  constructor <;> linarith only [a,bit_half i,(plus_minus R i).1,(plus_minus R i).2]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def gap (F : Rect α β) (P : Cube α → Prop) (Q : Cube β → Prop) :=
  dens (fun x y => P x ∧ Q y ∧ ¬F x y)

lemma gap_le (F : Rect α β) (R P : Cube α → Prop) (S Q : Cube β → Prop) :
    gap F P Q ≤ gap F R S + μ (missing P R)*μ Q + μ P*μ (missing Q S) := by
  rw [← rect_prod,← rect_prod]
  unfold gap dens μ; rw [← aa,← aa]
  apply am; intro x; rw [← aa,← aa]; apply am; intro y
  by_cases h : P x ∧ Q y ∧ ¬F x y
  · rw [show I (P x ∧ Q y ∧ ¬F x y) = 1 from if_pos h]
    obtain ⟨a,b,c⟩ := h
    by_cases r : R x <;> by_cases s : S y <;> norm_num [I,a,b,c,missing,r,s]
  · rw [show I (P x ∧ Q y ∧ ¬F x y) = 0 from if_neg h]
    exact add_nonneg (add_nonneg (I0 _) (I0 _)) (I0 _)

structure CloseNum (f g a b t : ℝ) : Prop where
  pos : 0 ≤ t
  small : t ≤ 0.00875
  el : 0.9*t ≤ 1/2-f-g
  eu : 1/2-f-g ≤ 0.00875
  diff : |f-g| ≤ 5.3*t
  fa : a ≤ 1.825*t+(g-f)/4
  gb : b ≤ 1.825*t+(f-g)/4

def gapF (B : Board α β) (i : α) (j : β) := gap B.F (fun x => x i) (fun y => y j)
def gapG (B : Board α β) (i : α) (j : β) := gap B.G (fun x => ¬x i) (fun y => ¬y j)

open Real

lemma close_board (B : Board α β) (he : Exc (dens B.F) (dens B.G)) (i : α) (j : β)
    (h : μ (err B.R i)+μ (err B.S j) ≤ 4.3*B.loss) :
    CloseNum (dens B.F) (dens B.G) (gapF B i j) (gapG B i j) B.loss := by
  have E := tighten B he
  have H := B.loss_eq
  have U := B.fbound
  have V := B.gbound
  have f := dens0 B.hf
  have g := dens0 B.hg
  have a := abs_le.mp (margin B.R i)
  have b := abs_le.mp (margin B.S j)
  refine ⟨B.loss0,E.small.le,?_,?_,?_,?_,?_⟩
  · have l : |(μ B.R-1/2)+(μ B.S-1/2)| ≤ 4.3*B.loss :=
      (abs_add_le _ _).trans ((add_le_add (margin _ _) (margin _ _)).trans h)
    have d := pow_le_pow_left₀ (abs_nonneg _) l 2
    rw [sq_abs] at d
    linarith only [H,U,V,d,sq_nonneg (μ B.R-μ B.S),B.loss0,
      mul_le_mul_of_nonneg_right E.small.le B.loss0]
  · have k := he.2.2
    have m : 0.14*dens B.F*dens B.G ≤ 0.00875 := by
      have z := mul_le_mul B.fle B.gle (dens0 _) ((dens0 _).trans B.fle)
      have t := mul_le_mul (var1 (μ B.R)) (var1 (μ B.S)) (var0 (okμ B.S)) (by norm_num)
      unfold variance at t; linarith only [z,t]
    linarith only [k,m,sq_nonneg (√(dens B.G)-1/2),sq_sqrt (dens0 B.G)]
  · exact abs_le.mpr (by constructor <;> linarith only [a.1,a.2,b.1,b.2,h,f,g,H,U,V])
  · have p := gap_le B.F B.R (fun x => x i) B.S (fun y => y j)
    rw [bit_half,bit_half,(missBit _ _).1,(missBit _ _).1] at p
    change gapF B i j ≤ dens B.hf + _ + _ at p
    linarith only [p,h,H,U,V,f,g]
  · have p := gap_le B.G (fun x => ¬B.R x) (fun x => ¬x i) (fun y => ¬B.S y) (fun y => ¬y j)
    rw [μnot (fun y : Cube β => y j),μnot (fun x : Cube α => x i),bit_half,bit_half,
      (missBit _ _).2,(missBit _ _).2] at p
    change gapG B i j ≤ dens B.hg + _ + _ at p
    linarith only [p,h,H,U,V,f,g]

end

section

variable (s : α → Prop) [DecidablePred s] {u : α → ℕ} {F G : Cube α → Prop}

def splitGrid (P : Cube α → Prop) : Rect {i // s i} {i // ¬s i} :=
  fun x y => P (join s x y)

def rows (B : Rect α β) (x : Cube α) := ∃ y, B x y
def cols (B : Rect α β) (y : Cube β) := ∃ x, B x y
def refl (F : Cube α → Prop) := fun x => F (bar x)

lemma Cross.splitGrid_sep (h : Cross u F G) (m p : ℕ) (hm : 0 < m) :
    Sep2 (fun i => mask m p (u i.val)) (fun j => mask m p (u j.val))
      (splitGrid s F) (splitGrid s (refl G)) := by
  intro x y z w f g a b
  refine (h m p hm).sep (x:=join s x y) (y:=join s z w) f g fun i e => ?_
  by_cases hi : s i
  · exact a ⟨i,hi⟩ (by simpa [join,hi] using e)
  · exact b ⟨i,hi⟩ (by simpa [join,hi] using e)

variable (hs : ∀ i, s i ↔ u i % 3 = 1) (l : Low u)
include hs l

lemma Cross.projections (h : Cross u F G) :
    (∀ x, rows (splitGrid s F) x → rows (splitGrid s (refl G)) x → False) ∧
    (∀ y, cols (splitGrid s F) y → cols (splitGrid s (refl G)) y → False) := by
  constructor
  · rintro x ⟨y,f⟩ ⟨w,g⟩
    refine h.splitGrid_sep s 1 2 one_pos f g (fun _ e => e rfl |>.elim) fun j _ => ?_
    have n := l.2 j
    have k := mt (hs j).mpr j.property
    change u j.val*2/1%3=1; rw [Nat.div_one,Nat.mul_mod,show u j.val % 3 = 2 by omega]
  · rintro y ⟨x,f⟩ ⟨z,g⟩
    refine h.splitGrid_sep s 1 1 one_pos f g (fun i _ => ?_) fun _ e => e rfl |>.elim
    simpa [mask] using (hs i).mp i.property

def Cross.board (hs : ∀ i, s i ↔ u i % 3 = 1) (l : Low u) (h : Cross u F G) (r : Up F) :
    Board {i // s i} {i // ¬s i} where
  R := rows (splitGrid s F)
  S := cols (splitGrid s F)
  F := splitGrid s F
  G := splitGrid s (refl G)
  up := by rintro x z e ⟨y,f⟩; exact ⟨y,r (join_mono s e le_rfl) f⟩
  up' := by rintro y w e ⟨x,f⟩; exact ⟨x,r (join_mono s le_rfl e) f⟩
  ins := fun x y f => ⟨⟨y,f⟩,⟨x,f⟩⟩
  out := fun x y g => ⟨fun f => (h.projections s hs l).1 x f ⟨y,g⟩,
    fun f => (h.projections s hs l).2 y f ⟨x,g⟩⟩

lemma Cross.valid (h : Cross u F G) (r : Up F) :
    Valid (fun i => u i.val) (fun j => u j.val) (h.board s hs l r) := by
  refine ⟨⟨⟨l.1.1.comp Subtype.val_injective,fun i => l.1.2 _⟩,fun i => l.2 _⟩,
    ⟨⟨l.1.1.comp Subtype.val_injective,fun i => l.1.2 _⟩,fun i => l.2 _⟩,?_,h.splitGrid_sep s⟩
  exact fun i j => ⟨l.2 _,l.2 _,fun e => j.property ((hs j).mpr (e.symm.trans ((hs i).mp i.property)))⟩

end

section

open Real
variable [Fintype α] [DecidableEq α] (s : α → Prop) [DecidablePred s]
  {u : α → ℕ} {F G : Cube α → Prop}

lemma μsplit (P : Cube α → Prop) : μ P = dens (splitGrid s P) :=
  ajoin s (fun x => I (P x))

lemma μsplit' (P : Cube α → Prop) : μ P = dens (splitGrid s (refl P)) :=
  (μbar P).symm.trans (μsplit s (refl P))

lemma Cross.tight_pair (hs : ∀ i, s i ↔ u i % 3 = 1) (l : Low u) (h : Cross u F G) (r : Up F)
    (he : Exc (μ F) (μ G)) :
    ∃ i j t, j ≠ i ∧ CloseNum (μ F) (μ G) (miss F i j) (miss G i j) t := by
  let B := h.board s hs l r
  have f : μ F = dens B.F := μsplit s F
  have g : μ G = dens B.G := μsplit' s G
  rw [f,g] at he ⊢
  obtain ⟨i,j,_,z⟩ := (h.valid s hs l r).stability (tighten B he)
  have e : j.val ≠ i.val := fun n => j.property (n.symm ▸ i.property)
  refine ⟨i,j,B.loss,e,?_⟩
  have a : miss F i j = gapF B i j := by
    unfold miss; rw [μsplit s]
    unfold splitGrid; simp only [joinL,joinR]; rfl
  have b : miss G i j = gapG B i j := by
    unfold miss; rw [μsplit' s]
    unfold splitGrid refl; simp [gapG,gap,bar,joinL,joinR]; rfl
  rw [a,b]
  exact close_board B he i j z

lemma Cross.roots (l : Low u) (h : Cross u F G) (r : Up F) :
    √(μ F)+√(μ G) ≤ 1 := by
  let p i := u i % 3 = 1
  let B := h.board p (fun _ => Iff.rfl) l r
  rw [μsplit p F,μsplit' p G]
  exact BM.roots (okμ B.R) (okμ B.S) B.fle B.gle

end

section

open Real
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma proj_prod (B : Rect α β) : dens B ≤ μ (rows B)*μ (cols B) := by
  rw [← rect_prod]
  exact dens_mono fun x y f => ⟨⟨y,f⟩,⟨x,f⟩⟩

lemma apart (F H G K : Rect α β) (a : ∀ x y, F x y → H x y)
    (p : ∀ x, rows F x → rows K x → False) (q : ∀ y, cols F y → cols K y → False)
    (r : ∀ x, rows H x → rows G x → False) (s : ∀ y, cols H y → cols G y → False) :
    2*√(dens F*dens G) ≤ dens (fun x y => ¬H x y ∧ ¬K x y) := by
  have t : dens F*dens G ≤ μ (rows F)*μ (cols G) * (μ (rows G)*μ (cols F)) := by
    apply (mul_le_mul (proj_prod F) (proj_prod G) (dens0 _) (mul_nonneg (μ0 _) (μ0 _))).trans
    exact le_of_eq (by ring)
  apply (root2 (mul_nonneg (μ0 _) (μ0 _)) (mul_nonneg (μ0 _) (μ0 _)) t).trans
  rw [← rect_prod,← rect_prod]
  unfold dens μ; rw [← aa]; apply am; intro x; rw [← aa]; apply am; intro y
  by_cases h : rows F x ∧ cols G y
  · have n : ¬rows G x := by
      obtain ⟨z,f⟩ := h.1; exact r x ⟨z,a _ _ f⟩
    have i : ¬H x y := fun e => s y ⟨x,e⟩ h.2
    have j : ¬K x y := fun e => p x h.1 ⟨y,e⟩
    simp [I,h,n,i,j]
  · rw [show I (rows F x ∧ cols G y) = 0 from if_neg h,zero_add]
    exact I_mono fun e => ⟨fun f => r x ⟨y,f⟩ e.1,fun f => q y e.2 ⟨x,f⟩⟩

lemma ov_lower {u : α → ℕ} (l : Low u) {a b : Duo α}
    (h : Cross u a.f b.g) (k : Cross u b.f a.g) :
    2*√(μ a.f*μ b.f) ≤ ov a.g b.g := by
  let s i := u i % 3 = 1
  have p := h.projections s (fun _ => Iff.rfl) l
  have q := k.symm.projections s (fun _ => Iff.rfl) l
  unfold ov
  rw [μsplit s a.f,μsplit' s b.f,μsplit s]
  exact apart _ (splitGrid s a.g) _ (splitGrid s (refl b.g))
    (fun _ _ => a.inc _) p.1 p.2 q.1 q.2

lemma ov_union (F G : Cube α → Prop) : 1-μ F-μ G ≤ ov F G := by
  rw [← μbar G]
  unfold ov μ
  rw [← ac (α:=Cube α) 1,← asub,← asub]
  apply am; intro x
  by_cases f : F x <;> by_cases g : G (bar x) <;> norm_num [I,f,g]

end

section

open Real
/- Use the largest actual linked density as the cap for a neighboring section. -/
variable [Fintype α] [DecidableEq α] {F G : Cube α → Prop}

lemma has_cap (F : Cube α → Prop) :
    ∃ G, Link F G ∧ ∀ H, Link F H → μ H ≤ μ G := by
  let s := univ.filter (Link F)
  have e : Link F (fun _ => False) := ⟨fun _ => 0,fun _ _ _ _ h => h.elim⟩
  obtain ⟨G,h,k⟩ := exists_max_image s μ ⟨_,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  exact ⟨G,(mem_filter.mp h).2,fun H a => k H (mem_filter.mpr ⟨mem_univ _,a⟩)⟩

def cap (F : Cube α → Prop) := μ (has_cap F).choose

lemma cap_ok (F : Cube α → Prop) : OK (cap F) := okμ _
lemma cap_fit (F : Cube α → Prop) : Fit (μ F) (cap F) := (has_cap F).choose_spec.1.fit
lemma Link.bound (h : Link F G) : μ G ≤ cap F := (has_cap F).choose_spec.2 _ h
lemma cap_anti (i : ∀ x, F x → G x) : cap G ≤ cap F := by
  obtain ⟨c,k⟩ := (has_cap G).choose_spec.1
  exact Link.bound (F:=F) (G:=(has_cap G).choose)
    ⟨c,fun j x _ f => k j (i x f)⟩

omit [Fintype α] [DecidableEq α] in
lemma Link.rev (h : Link F G) : Link G F := by
  obtain ⟨c,k⟩ := h; exact ⟨c,fun j => (k j).symm⟩

structure Usual (f g : ℝ) : Prop where
  proj : √f+√g ≤ 1
  left : g ≤ f → f ≤ 0.375 → 0.14*f*g ≤ (1-√g)^2-f
  right : f ≤ g → g ≤ 0.375 → 0.14*g*f ≤ (1-√f)^2-g

lemma Usual.symm {f g : ℝ} (h : Usual f g) : Usual g f :=
  ⟨by rw [add_comm]; exact h.proj,h.right,h.left⟩

def Rare (f g a b : ℝ) := ∃ t : ℝ,
  0 ≤ t ∧ t ≤ 0.00875 ∧ 0.9*t ≤ 1/2-f-g ∧ 1/2-f-g ≤ 0.00875 ∧
  |f-g| ≤ 5.3*t ∧ a ≤ 0.25+2.34*(1.825*t+(g-f)/4) ∧ b ≤ 0.25+2.34*(1.825*t+(f-g)/4)

lemma Rare.symm {f g a b : ℝ} (h : Rare f g a b) : Rare g f b a := by
  obtain ⟨t,p,q,r,s,d,x,y⟩ := h
  rw [abs_sub_comm] at d
  exact ⟨t,p,q,by linarith,by linarith,d,y,x⟩

lemma Cross.rare {u : α → ℕ} (l : Low u) (h : Cross u F G) (r : Up F)
    (he : Exc (μ F) (μ G)) : Rare (μ F) (μ G) (cap F) (cap G) := by
  obtain ⟨i,j,t,n,z⟩ := h.tight_pair (fun i => u i%3 = 1) (fun _ => Iff.rfl) l r he
  refine ⟨t,z.pos,z.small,z.el,z.eu,z.diff,?_,?_⟩
  · have m : miss F i j ≤ 0.028 := by linarith only [z.fa,(abs_le.mp z.diff).1,z.small]
    exact ((has_cap F).choose_spec.1.star n m).trans (by linarith only [z.fa])
  · have m : miss G i j ≤ 0.028 := by linarith only [z.gb,(abs_le.mp z.diff).2,z.small]
    exact ((has_cap G).choose_spec.1.star n m).trans (by linarith only [z.gb])

theorem Cross.profiles {u : α → ℕ} (l : Low u) (h : Cross u F G) (r : Up F) (s : Up G) :
    Usual (μ F) (μ G) ∨ Rare (μ F) (μ G) (cap F) (cap G) := by
  by_cases e : Exc (μ F) (μ G)
  · exact .inr (h.rare l r e)
  by_cases d : Exc (μ G) (μ F)
  · exact .inr (h.symm.rare l s d).symm
  exact .inl ⟨h.roots l r,fun a b => le_of_not_gt fun t => e ⟨a,b,t⟩,
    fun a b => le_of_not_gt fun t => d ⟨a,b,t⟩⟩

end

/-! ## 5. Convex upper bounds for the possible densities -/

/- Phi x y certifies an upper bound y for the linked density at x. We use
the epigraph directly. Its chord property permits rational upper witnesses
and avoids solving for the inverse cubic. Curve plays the same role for the
square-root constraints. -/

section

open Real

lemma zero_ok : OK 0 := ⟨le_rfl,zero_le_one⟩
lemma one_ok : OK 1 := ⟨zero_le_one,le_rfl⟩

variable {x y a b t z u v : ℝ}

lemma mix_lo (h : OK t) (f : z ≤ x) (g : z ≤ y) : z ≤ mix t x y :=
  (mix_self t z).symm.trans_le (mix_mono h f g)

lemma mix_hi (h : OK t) (f : x ≤ z) (g : y ≤ z) : mix t x y ≤ z :=
  (mix_mono h f g).trans_eq (mix_self t z)

lemma mix_zero (h : OK t) (f : 0 ≤ x) (g : 0 ≤ y) : 0 ≤ mix t x y := mix_lo h f g

lemma mix_max (h : OK t) (x y a b : ℝ) :
    max (mix t x a) (mix t y b) ≤ mix t (max x y) (max a b) :=
  max_le (mix_mono h (le_max_left _ _) (le_max_left _ _))
    (mix_mono h (le_max_right _ _) (le_max_right _ _))

lemma root_mix (h : OK t) (a : 0 ≤ x) (b : 0 ≤ y) :
    mix t √x √y ≤ √(mix t x y) := by
  have e := (concaveOn_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).2
    (show x ∈ Set.Ici (0:ℝ) from a) (show y ∈ Set.Ici (0:ℝ) from b)
    h.1 (sub_nonneg.mpr h.2) (by ring)
  simpa only [mix,smul_eq_mul,sqrt_eq_rpow] using e

def baseP (x : ℝ) := 1+2*x-3*x^(2/3:ℝ)

lemma baseP_chord (h : OK t) (a : 0 ≤ x) (b : 0 ≤ y) :
    baseP (mix t x y) ≤ mix t (baseP x) (baseP y) := by
  have e := (concaveOn_rpow (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).2
    (show x ∈ Set.Ici (0:ℝ) from a) (show y ∈ Set.Ici (0:ℝ) from b)
    h.1 (sub_nonneg.mpr h.2) (by ring)
  simp only [smul_eq_mul] at e
  unfold baseP mix; linarith only [e]

lemma baseP_iff (f : OK x) (g : OK y) :
    (1+2*x-y)^3 ≤ 27*x^2 ↔ baseP x ≤ y := by
  have a := f.1
  have e := pow_le_pow_iff_left₀ (by linarith [g.2] : 0 ≤ 1+2*x-y)
    (by positivity : 0 ≤ 3*x^(2/3:ℝ)) (by decide : 3 ≠ 0)
  rw [mul_pow,← rpow_mul_natCast a] at e
  norm_num at e
  rw [e]; unfold baseP; constructor <;> intro k <;> linarith only [k]

lemma below_base (f : OK x) (g : OK y) (h : 27*x^2 ≤ (1+2*x-y)^3) : y ≤ baseP x := by
  have a := f.1
  have e := pow_le_pow_iff_left₀ (by positivity : 0 ≤ 3*x^(2/3:ℝ))
    (by linarith [g.2] : 0 ≤ 1+2*x-y) (by decide : 3 ≠ 0)
  rw [mul_pow,← rpow_mul_natCast a] at e
  norm_num at e
  rw [e] at h; unfold baseP; linarith only [h]

structure Phi (x y : ℝ) : Prop where
  fst : OK x
  snd : OK y
  l : baseP x ≤ y
  r : baseP y ≤ x

lemma Phi.test (f : OK x) (g : OK y) (a : (1+2*x-y)^3 ≤ 27*x^2)
    (b : (1+2*y-x)^3 ≤ 27*y^2) : Phi x y :=
  ⟨f,g,(baseP_iff f g).mp a,(baseP_iff g f).mp b⟩

lemma Phi.symm (f : Phi x y) : Phi y x := ⟨f.snd,f.fst,f.r,f.l⟩

lemma Phi.chord (f : Phi x y) (g : Phi a b) (h : OK t) :
    Phi (mix t x a) (mix t y b) :=
  ⟨mix_ok h f.fst g.fst,mix_ok h f.snd g.snd,
    (baseP_chord h f.fst.1 g.fst.1).trans (mix_mono h f.l g.l),
    (baseP_chord h f.snd.1 g.snd.1).trans (mix_mono h f.r g.r)⟩

lemma Phi.zero : Phi 0 1 := Phi.test zero_ok one_ok (by norm_num) (by norm_num)

lemma Phi.compare (f : Phi x y) (h : Fit x z) : z ≤ y := by
  obtain ⟨u,v,c,d,i,j,k⟩ := h
  by_contra! w
  rcases k with k|k
  · obtain ⟨t,p,rfl⟩ := between i c.2
    exact w.not_ge (j.trans ((below_base c d k).trans
      ((f.chord Phi.zero.symm p).l.trans (mix_hi p le_rfl f.snd.1))))
  · have pos : 0 < x := by
      by_contra! e
      have a := le_antisymm e f.fst.1
      have b := f.l
      rw [a] at b
      norm_num [baseP,zero_rpow] at b
      linarith only [b,w,j,d.2]
    obtain ⟨t,p,rfl⟩ := between (w.le.trans j) d.2
    have a := (below_base d c k).trans (f.symm.chord Phi.zero.symm p).l
    have b : t < 1 := p.2.lt_of_ne (by rintro rfl; simp [mix] at j; linarith)
    unfold mix at a
    linarith only [a,i,mul_lt_mul_of_pos_right b pos]

lemma Phi.bound (f : Phi x y) (h : Fit a z) (k : x ≤ a) : z ≤ y :=
  f.compare (h.down k le_rfl)

end

section

open Real
def g0 (x : ℝ) := (1-√x)^2

variable {x y a b t z u v r : ℝ}

lemma g0_mono (h : x ≤ y) (k : y ≤ 1) : g0 y ≤ g0 x :=
  pow_le_pow_left₀ (sub_nonneg.mpr (sqrt_le_one.mpr k))
    (sub_le_sub_left (sqrt_le_sqrt h) _) _

lemma g0_strict (p : 0 ≤ x) (h : x < y) (k : y ≤ 1) : g0 y < g0 x := by
  exact pow_lt_pow_left₀ (sub_lt_sub_left (sqrt_lt_sqrt p h) _)
    (sub_nonneg.mpr (sqrt_le_one.mpr k)) (by decide)

lemma g0_chord (h : OK t) (p : 0 ≤ x) (q : 0 ≤ y) :
    g0 (mix t x y) ≤ mix t (g0 x) (g0 y) := by
  have e := sq_sqrt (mix_zero h p q)
  have f := root_mix h p q
  have b : mix t (√x^2) (√y^2) = mix t x y := by rw [sq_sqrt p,sq_sqrt q]
  unfold g0 mix at *
  linarith only [e,f,b]

/-- A common epigraph for the ordinary-pair bounds, in either orientation. -/
structure Curve (r x y : ℝ) : Prop where
  rate : 0 ≤ r
  fst : OK x
  snd : OK y
  le : g0 x ≤ y+r*x*y

lemma Curve.test (hr : 0 ≤ r) (f : OK x) (g : OK y)
    (h : (1+x-y-r*x*y)^2 ≤ 4*x) : Curve r x y := by
  refine ⟨hr,f,g,?_⟩
  have p := sq_sqrt f.1
  have d : 1+x-y-r*x*y ≤ 2*√x := by
    by_cases w : 1+x-y-r*x*y ≤ 0
    · exact w.trans (by positivity)
    apply (sq_le_sq₀ (le_of_not_ge w) (by positivity : 0 ≤ 2*√x)).mp
    linarith only [h,p]
  unfold g0; linarith only [p,d]

lemma Curve.up (e : Curve r x y) (p : OK a) (q : OK b) (u : x ≤ a) (v : y ≤ b) :
    Curve r a b :=
  ⟨e.rate,p,q,((g0_mono u p.2).trans e.le).trans (add_le_add v
    (mul_le_mul (mul_le_mul_of_nonneg_left u e.rate) v e.snd.1 (mul_nonneg e.rate p.1)))⟩

lemma Curve.chord (f : Curve r x y) (g : Curve r a b) (h : OK t) :
    Curve r (mix t x a) (mix t y b) := by
  have i := mix_ok h f.fst g.fst
  have j := mix_ok h f.snd g.snd
  by_cases e : x ≤ a ∧ y ≤ b
  · exact f.up i j (mix_lo h le_rfl e.1) (mix_lo h le_rfl e.2)
  by_cases d : a ≤ x ∧ b ≤ y
  · exact g.up i j (mix_lo h d.1 le_rfl) (mix_lo h d.2 le_rfl)
  have k : 0 ≤ (a-x)*(y-b) := by
    rcases le_total x a with l|l
    · exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (le_of_not_ge fun z => e ⟨l,z⟩))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l)
        (sub_nonpos.mpr (le_of_not_ge fun z => d ⟨l,z⟩))
  refine ⟨f.rate,i,j,((g0_chord h f.fst.1 g.fst.1).trans (mix_mono h f.le g.le)).trans ?_⟩
  unfold mix
  linarith only [mul_nonneg (mul_nonneg f.rate (mul_nonneg h.1 (sub_nonneg.mpr h.2))) k]

lemma Curve.inv (e : Curve r x y) (f : OK a) (k : y+r*a*y ≤ g0 a) : a ≤ x := by
  by_contra! l
  have d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l.le e.rate) e.snd.1
  linarith only [e.le,k,d,g0_strict e.fst.1 l f.2]

lemma Curve.dir (e : Curve r x y) (k : a+r*x*a ≤ g0 x) : a ≤ y := by
  by_contra! l
  linarith only [l,e.le,k,mul_le_mul_of_nonneg_left l.le (mul_nonneg e.rate e.fst.1)]

abbrev Geo := Curve 0
def Quad (x y : ℝ) := Curve 0.14 x y ∧ Curve 0.14 y x

lemma Quad.chord (f : Quad x y) (g : Quad a b) (h : OK t) :
    Quad (mix t x a) (mix t y b) := ⟨f.1.chord g.1 h,f.2.chord g.2 h⟩

lemma geo_bound (f : Geo x y) : g0 x ≤ y := by simpa using f.le

lemma geo_relax (f : Geo x y) : Curve 0.14 y x := by
  have k : 1-√x ≤ √y := by
    exact (sq_le_sq₀ (sub_nonneg.mpr (sqrt_le_one.mpr f.fst.2)) (sqrt_nonneg y)).mp
      ((geo_bound f).trans_eq (sq_sqrt f.snd.1).symm)
  refine ⟨by norm_num,f.snd,f.fst,?_⟩
  have i : g0 y ≤ x := (pow_le_pow_left₀ (sub_nonneg.mpr (sqrt_le_one.mpr f.snd.2))
    (by linarith only [k] : 1-√y ≤ √x) 2).trans_eq (sq_sqrt f.fst.1)
  exact i.trans (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) f.snd.1) f.fst.1))

lemma Usual.geo (e : Usual x y) (q : OK y) : y ≤ g0 x := by
  exact (sq_sqrt q.1).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _)
    (by linarith only [e.proj] : √y ≤ 1-√x) 2)

lemma Usual.small (e : Usual x y) (q : OK y) (a : y ≤ x) (b : x ≤ 0.375)
    (p : Curve 0.14 z x) : y ≤ z :=
  p.inv q (by unfold g0; linarith only [e.left a b])

lemma Usual.quad (e : Usual x y) (q : OK y) (a : x ≤ 0.375) (b : y ≤ 0.375)
    (p : Quad x z) : y ≤ z := by
  rcases le_total y x with l|l
  · exact e.small q l a p.2
  · exact p.1.dir (by unfold g0; linarith only [e.right l b])

end

/-! ## Assignment of the section weights -/

section

/- The four positive-slope pieces. Their maximum is convex even to
   the left of the first positive knot. -/
def band (y : ℝ) :=
  max (max ((y-0.285)/2) ((5*y-1.47)/7)) (max (y-0.31) ((86*y-31)/55))

def D (y : ℝ) := max 0 (band y)
def adj (x y : ℝ) := max 0 (band y - 2/7*(y-x))
def ell (y : ℝ) := if y ≤ 1/2 then 0.35*(1-y) else 0.25*(1-y)
def H (x y : ℝ) := min (adj x y) (max 0 (x-ell y))

variable {x y a b c t z u v : ℝ}

lemma band_bounds (y : ℝ) :
    (y-0.285)/2 ≤ band y ∧ (5*y-1.47)/7 ≤ band y ∧
    y-0.31 ≤ band y ∧ (86*y-31)/55 ≤ band y := by
  unfold band
  exact ⟨le_max_of_le_left (le_max_left _ _),le_max_of_le_left (le_max_right _ _),
    le_max_of_le_right (le_max_left _ _),le_max_of_le_right (le_max_right _ _)⟩

lemma D_bounds (y : ℝ) :
    0 ≤ D y ∧ (y-0.285)/2 ≤ D y ∧ (5*y-1.47)/7 ≤ D y ∧
    y-0.31 ≤ D y ∧ (86*y-31)/55 ≤ D y := by
  have k : band y ≤ D y := le_max_right _ _
  obtain ⟨a,b,c,d⟩ := band_bounds y
  exact ⟨le_max_left _ _,a.trans k,b.trans k,c.trans k,d.trans k⟩

lemma band_slope (h : y ≤ b) : band y ≤ band b - 2/7*(b-y) := by
  obtain ⟨p,q,r,s⟩ := band_bounds b
  unfold band at *
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith only [p,q,r,s,h]

lemma D_mono (h : y ≤ b) : D y ≤ D b :=
  max_le_max le_rfl ((band_slope h).trans (by linarith))

lemma adj_mono (i : x ≤ a) (j : y ≤ b) : adj x y ≤ adj a b :=
  max_le_max le_rfl (by linarith only [band_slope j,i])

lemma H_zero (x y : ℝ) : 0 ≤ H x y :=
  le_min (le_max_left _ _) (le_max_left _ _)

lemma H_mono (i : x ≤ a) (j : y ≤ b) : H x y ≤ H a b := by
  refine min_le_min (adj_mono i j) (max_le_max le_rfl ?_)
  unfold ell; split_ifs <;> linarith

lemma H_adj (x y : ℝ) : H x y ≤ adj x y := min_le_left _ _
lemma H_D (i : x ≤ y) : H x y ≤ D y :=
  (H_adj x y).trans (max_le_max le_rfl (by linarith only [i]))

lemma H_ell (x y : ℝ) : H x y ≤ max 0 (x-ell y) := min_le_right _ _
lemma H_lin (x y : ℝ) (_b : y ≤ 1) : H x y ≤ max 0 (x-0.25*(1-y)) := by
  apply (H_ell x y).trans
  apply max_le_max le_rfl; unfold ell; split <;> linarith
lemma H_small (x y : ℝ) (b : y ≤ 1/2) : H x y ≤ max 0 (x-0.35*(1-y)) := by
  simpa only [ell, if_pos b] using H_ell x y
lemma H_fst (a : 0 ≤ x) (b : y ≤ 1) : H x y ≤ x :=
  (H_lin _ _ b).trans (max_le a (by linarith))

lemma H_lower (i : x ≤ y) : D y - 2/7*(y-x) ≤ adj x y := by
  unfold D adj
  rw [sub_le_iff_le_add]
  refine max_le ?_ ?_
  · exact add_nonneg (le_max_left _ _) (by linarith)
  · rw [← sub_le_iff_le_add]; exact le_max_right _ _

lemma band_chord (h : OK t) (x y : ℝ) :
    band (mix t x y) ≤ mix t (band x) (band y) := by
  obtain ⟨p,q,r,s⟩ := band_bounds x
  obtain ⟨u,v,w,z⟩ := band_bounds y
  have e := mix_mono h p u
  have f := mix_mono h q v
  have g := mix_mono h r w
  have k := mix_mono h s z
  unfold band mix at *
  exact max_le (max_le (by linarith only [e]) (by linarith only [f]))
    (max_le (by linarith only [g]) (by linarith only [k]))

lemma D_chord (h : OK t) (x y : ℝ) : D (mix t x y) ≤ mix t (D x) (D y) :=
  max_le (mix_zero h (D_bounds _).1 (D_bounds _).1)
    ((band_chord h x y).trans (mix_mono h (le_max_right _ _) (le_max_right _ _)))

lemma adj_chord (h : OK t) (x y a b : ℝ) :
    adj (mix t x a) (mix t y b) ≤ mix t (adj x y) (adj a b) := by
  apply max_le (mix_zero h (le_max_left _ _) (le_max_left _ _))
  have k := mix_mono h (show band y-2/7*(y-x) ≤ adj x y from le_max_right _ _)
    (show band b-2/7*(b-a) ≤ adj a b from le_max_right _ _)
  have e := band_chord h y b
  unfold adj at k
  unfold mix at *
  linarith only [k,e]

lemma D_one : D 1 = 1 := by norm_num [D,band,max_def]

end

section

open Real

/-- The two densities and their respective upper bounds on linked densities. -/
structure Size (a b u v : ℝ) : Prop where
  ao : OK a
  bo : OK b
  uo : OK u
  vo : OK v
  ab : a ≤ b
  vu : v ≤ u
  au : Fit a u
  bv : Fit b v

/-- Two upper bounds on the sum of the costs, from the two overlap estimates. -/
structure Z (a b c d z : ℝ) : Prop where
  lin : z ≤ 7*(a+c)+5*(b+d)-6
  root : z ≤ 7*(a+c)+b+d-2-8*√(a*c)

def credit (a b : ℝ) := if Fit a b then 0 else H a b
def debit (a b u v : ℝ) := if Fit a b then H v u else 0
def Pay (a b c d u v i j z : ℝ) :=
  z ≤ 7*(credit a b+credit c d) - debit a b u v - debit c d i j -
    4*min (debit a b u v) (debit c d i j)

variable {a b c d u v i j z : ℝ}

lemma Z.symm (p : Z a b c d z) : Z c d a b z :=
  ⟨by linarith only [p.lin],by rw [mul_comm c a]; linarith only [p.root]⟩

lemma Pay.symm (p : Pay a b c d u v i j z) : Pay c d a b i j u v z := by
  unfold Pay at *
  rw [min_comm] at p; linarith only [p]

lemma tally (a b u v : ℝ) :
    0 ≤ credit a b ∧ 0 ≤ debit a b u v ∧ (credit a b = 0 ∨ debit a b u v = 0) := by
  unfold credit debit
  split <;> simp [H_zero]

lemma Pay.plain (p : z + H v u + H j i + 4*min (H v u) (H j i) ≤ 0) :
    Pay a b c d u v i j z := by
  have m : debit a b u v ≤ H v u := by unfold debit; split; exact le_rfl; exact H_zero _ _
  have n : debit c d i j ≤ H j i := by unfold debit; split; exact le_rfl; exact H_zero _ _
  unfold Pay
  linarith only [p,m,n,min_le_min m n,(tally a b u v).1,(tally c d i j).1]

lemma Pay.strong (s : ¬Fit a b) (p : z + H j i ≤ 7*H a b) :
    Pay a b c d u v i j z := by
  have n : debit c d i j ≤ H j i := by unfold debit; split; exact le_rfl; exact H_zero _ _
  have m : debit a b u v = 0 := if_neg s
  unfold Pay
  rw [m,show credit a b = H a b from if_neg s,min_eq_left (tally c d i j).2.1]
  linarith only [p,n,(tally c d i j).1]

lemma strict_pair (s : ¬Fit a b) (l : Fit a d) (r : Fit c b) :
    c < a ∧ d < b ∧ Fit c d := by
  have e : d < b := lt_of_not_ge fun h => s (l.down le_rfl h)
  exact ⟨lt_of_not_ge fun h => s (r.down h le_rfl),e,r.down le_rfl e.le⟩

lemma linked_pay (l : Fit a d) (r : Fit c b) (f : a ≤ j) (g : b ≤ i) :
    credit a b ≤ debit c d i j := by
  by_cases p : Fit a b
  · rw [credit,if_pos p]; exact (tally c d i j).2.1
  rw [credit,if_neg p,debit,if_pos (strict_pair p l r).2.2]
  exact H_mono f g

lemma linear_tally {θ x y : ℝ} (a : 1 ≤ θ) (b : θ ≤ 5) :
    x+y+4*min x y ≤ θ*x+(6-θ)*y := by
  linarith only [mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.mpr a),
    mul_le_mul_of_nonneg_left (min_le_right x y) (sub_nonneg.mpr b)]

lemma H_at (p : Size a b u v) : H v u ≤ D u := H_D p.vu

end

section

def Numerical := ∀ {a b c d u v i j z : ℝ}, Size a b u v → Size c d i j →
  Fit a d → Fit c b → (Usual a d ∨ Rare a d u j) → (Usual b c ∨ Rare b c v i) →
  Z a b c d z → Pay a b c d u v i j z

variable [Fintype α] [DecidableEq α]

lemma Duo.size (a : Duo α) : Size (μ a.f) (μ a.g) (cap a.f) (cap a.g) :=
  ⟨okμ _,okμ _,cap_ok _,cap_ok _,μmono a.inc,cap_anti a.inc,cap_fit _,cap_fit _⟩

lemma rule_of_num (n : Numerical) {u : α → ℕ} (l : Low u) : Rule u := by
  refine ⟨fun a => credit (μ a.f) (μ a.g),fun a => debit (μ a.f) (μ a.g) (cap a.f) (cap a.g),
    fun _ => tally _ _ _ _,?_,?_⟩
  · intro a b f g
    exact linked_pay f.fit g.fit f.rev.bound g.bound
  intro a b f g
  refine n a.size b.size (f.link l.2).fit (g.link l.2).fit
    (f.profiles l a.up b.up') (g.symm.profiles l a.up' b.up) ?_
  unfold cost; rw [ov_comm b.g]
  constructor
  · linarith only [ov_union a.g b.g]
  · linarith only [ov_lower l f g]

end

/-! ## A strong section, inequalities (11) through (13) -/

section

variable {x y a b t i j : ℝ}

/-- An upper bound for max(1, p*x + f(Φ(x))). -/
def Peak (p : ℝ) (f : ℝ → ℝ) (x a : ℝ) :=
  ∃ y, Phi x y ∧ 1 ≤ a ∧ p*x+f y ≤ a

def Shape (f : ℝ → ℝ) := f 1 = 1 ∧ (∀ ⦃x y⦄, x ≤ y → f x ≤ f y) ∧
  ∀ ⦃t⦄, OK t → ∀ x y, f (mix t x y) ≤ mix t (f x) (f y)

lemma D_shape : Shape D := ⟨D_one,fun _ _ => D_mono,fun _ => D_chord⟩
lemma id_shape : Shape id := ⟨rfl,fun _ _ h => h,fun _ _ _ _ => le_rfl⟩

variable {p : ℝ} {f : ℝ → ℝ}

lemma Peak.chord (h : Peak p f x a) (k : Peak p f y b) (s : Shape f) (e : OK t) :
    Peak p f (mix t x y) (mix t a b) := by
  obtain ⟨i,g,r,u⟩ := h
  obtain ⟨j,w,l,v⟩ := k
  refine ⟨_,g.chord w e,mix_lo e r l,?_⟩
  have m := mix_mono e u v
  have n := s.2.2 e i j
  unfold mix at *
  linarith only [m,n]

lemma Peak.value (h : Peak p f x a) (s : Shape f) (e : Fit y j) (l : 0 ≤ y) (r : y ≤ x) :
    p*y+f j ≤ a := by
  obtain ⟨t,g,b⟩ := between l r
  obtain ⟨i,w,d,u⟩ := h
  have k := Phi.zero.chord w g
  rw [← b] at k
  have m := (s.2.1 (k.compare e)).trans (s.2.2 g 1 i)
  have n := mix_hi g d u
  rw [s.1] at m
  subst y; unfold mix at *
  linarith only [m,n]

lemma Peak.Dval {c d : ℝ} (h : Peak 7 D x a) (k : Size c d i j) (r : c ≤ x) :
    7*c+H j i ≤ a := by
  linarith only [h.value D_shape k.au k.ao.1 r,H_at k]

end

section

variable {b x y t L s h k : ℝ} {m : Bool}

def Tb (m : Bool) (b t : ℝ) := if m then Geo b t else Curve 0.14 t b

lemma Tb.chord {a c : ℝ} (f : Tb m x a) (g : Tb m y c) (p : OK t) :
    Tb m (mix t x y) (mix t a c) := by
  cases m
  · exact Curve.chord (r:=0.14) (x:=a) (y:=x) (a:=c) (b:=y) f g p
  · exact Curve.chord (r:=0) (x:=x) (y:=a) (a:=y) (b:=c) f g p

def End13 (m : Bool) (L b w : ℝ) :=
  ∃ t, Tb m b t ∧ L ≤ b+t ∧ Peak 7 D t (7*w-12*b+6-5*t)

lemma end_segment (l : x ≤ b) (r : b ≤ y)
    (u : End13 m L x (s*x+h)) (v : End13 m L y (s*y+h))
    (k : s*b+h ≤ D b) : End13 m L b (D b) := by
  obtain ⟨t,p,e⟩ := between l r
  obtain ⟨a,f,w,u⟩ := u
  obtain ⟨c,g,z,v⟩ := v
  have d := f.chord g p
  rw [← e] at d
  refine ⟨_,d,?_,?_⟩
  · have i := mix_lo p w z
    unfold mix at *
    linarith only [i,e]
  obtain ⟨i,j,q,r⟩ := u.chord v D_shape p
  have h' : mix t (7*(s*x+h)-12*x+6-5*a) (7*(s*y+h)-12*y+6-5*c) ≤
      7*D b-12*b+6-5*mix t a c := by
    rw [e] at k ⊢
    unfold mix at *; linarith only [k]
  exact ⟨i,j,q.trans h',r.trans h'⟩

def Budget (b t : ℝ) :=
  0.492 ≤ b+t ∧ (0.315 ≤ b → 0.5 ≤ b+t) ∧ Curve 0.14 t b ∧
  (0.375 < b → Geo b t ∧ 0.5253 ≤ b+t) ∧ Peak 7 D t (7*D b-12*b+6-5*t)

lemma early13 (p : b < 0.315) (q : End13 false 0.492 b (D b)) : ∃ t, Budget b t := by
  obtain ⟨t,e,f,g⟩ := q
  exact ⟨t,f,by intro k; linarith,e,by intro k; linarith,g⟩

lemma mid13 (p : b ≤ 0.375) (q : End13 false 0.5 b (D b)) : ∃ t, Budget b t := by
  obtain ⟨t,e,f,g⟩ := q
  exact ⟨t,by linarith,fun _ => f,e,by intro k; linarith,g⟩

lemma late13 (q : End13 true 0.5253 b (D b)) : ∃ t, Budget b t := by
  obtain ⟨t,e,f,g⟩ := q
  exact ⟨t,by linarith,by intro; linarith,geo_relax e,fun _ => ⟨e,f⟩,g⟩

end

section

lemma budget {b : ℝ} (l : 0.27 ≤ b) (r : b ≤ 1) : ∃ t, Budget b t := by
  obtain ⟨p,q,u,v,w⟩ := D_bounds b
  rcases lt_or_ge b 0.285 with h|h
  · apply early13 (by linarith)
    apply end_segment (s:=0) (h:=0) l h.le
    · refine ⟨0.2231,?_,?_, 0.3427,?_,?_,?_⟩
      · apply Curve.test <;> norm_num [OK]
      · norm_num
      · apply Phi.test <;> norm_num [OK]
      all_goals norm_num [D,band,max_def]
    · refine ⟨0.2101,?_,?_, 0.36,?_,?_,?_⟩
      · apply Curve.test <;> norm_num [OK]
      · norm_num
      · apply Phi.test <;> norm_num [OK]
      all_goals norm_num [D,band,max_def]
    · linarith

  rcases lt_or_ge b 0.315 with i|i
  · apply early13 i
    apply end_segment (s:=1/2) (h:=-0.1425) h i.le
    · refine ⟨0.2101,?_,?_, 0.36,?_,?_,?_⟩
      · apply Curve.test <;> norm_num [OK]
      · norm_num
      · apply Phi.test <;> norm_num [OK]
      all_goals norm_num [D,band,max_def]
    · refine ⟨0.1862,?_,?_, 0.3942,?_,?_,?_⟩
      · apply Curve.test <;> norm_num [OK]
      · norm_num
      · apply Phi.test <;> norm_num [OK]
      all_goals norm_num [D,band,max_def]
    · linarith
  rcases lt_or_ge b 0.35 with j|j
  · apply mid13 (by linarith)
    apply end_segment (s:=5/7) (h:=-0.21) i j.le
    · refine ⟨0.1862,?_,?_, 0.3942,?_,?_,?_⟩
      · apply Curve.test <;> norm_num [OK]
      · norm_num
      · apply Phi.test <;> norm_num [OK]
      all_goals norm_num [D,band,max_def]
    · refine ⟨0.1614,?_,?_, 0.4335,?_,?_,?_⟩
      · apply Curve.test <;> norm_num [OK]
      · norm_num
      · apply Phi.test <;> norm_num [OK]
      all_goals norm_num [D,band,max_def]
    · linarith
  rcases lt_or_ge b 0.375 with k|k
  · apply mid13 k.le
    apply end_segment (s:=1) (h:=-0.31) j k.le
    · refine ⟨0.1614,?_,?_, 0.4335,?_,?_,?_⟩
      · apply Curve.test <;> norm_num [OK]
      · norm_num
      · apply Phi.test <;> norm_num [OK]
      all_goals norm_num [D,band,max_def]
    · refine ⟨0.1503,?_,?_, 0.4526,?_,?_,?_⟩
      · apply Curve.test <;> norm_num [OK]
      · norm_num
      · apply Phi.test <;> norm_num [OK]
      all_goals norm_num [D,band,max_def]
    · linarith
  rcases lt_or_ge b 0.45 with s|s
  · apply late13
    apply end_segment (s:=1) (h:=-0.31) k s.le
    · refine ⟨0.1503,?_,?_, 0.4526,?_,?_,?_⟩
      · apply Curve.test <;> norm_num [OK]
      · norm_num
      · apply Phi.test <;> norm_num [OK]
      all_goals norm_num [D,band,max_def]
    · refine ⟨0.1084,?_,?_, 0.5348,?_,?_,?_⟩
      · apply Curve.test <;> norm_num [OK]
      · norm_num
      · apply Phi.test <;> norm_num [OK]
      all_goals norm_num [D,band,max_def]
    · linarith
  · apply late13
    apply end_segment (s:=86/55) (h:=-31/55) s r
    · refine ⟨0.1084,?_,?_, 0.5348,?_,?_,?_⟩
      · apply Curve.test <;> norm_num [OK]
      · norm_num
      · apply Phi.test <;> norm_num [OK]
      all_goals norm_num [D,band,max_def]
    · refine ⟨0,?_,?_, 1,?_,?_,?_⟩
      · apply Curve.test <;> norm_num [OK]
      · norm_num
      · apply Phi.test <;> norm_num [OK]
      all_goals norm_num [D,band,max_def]
    · linarith

end

section

variable {a b c d u v i j z t : ℝ}

lemma Budget.side (h : Budget b t) (e : Usual b c) (co : OK c) (k : c ≤ b) : c ≤ t := by
  rcases le_or_gt b 0.375 with l|l
  · exact e.small co k l h.2.2.1
  · exact (e.geo co).trans (geo_bound (h.2.2.2.1 l).1)

lemma Budget.sum (h : Budget b t) (e : Usual a d) (o : OK d) (p : d ≤ a) (r : a ≤ b) :
    a+d ≤ b+t := by
  rcases le_or_gt a 0.246 with k|k
  · linarith only [k,p,h.1]
  rcases le_or_gt a 0.375 with l|l
  · obtain ⟨s,q,w⟩ := between k.le r
    have g : Curve 0.14 0.246 0.246 := by apply Curve.test <;> norm_num [OK]
    have f := g.chord h.2.2.1 q
    rw [← w] at f
    have m := e.small o p l f
    have n := mix_hi q (by linarith only [h.1] : (0.246:ℝ)+0.246 ≤ b+t) le_rfl
    unfold mix at *
    linarith only [w,m,n]
  · obtain ⟨s,q,w⟩ := between l.le r
    have g : Geo 0.375 0.1503 := by apply Curve.test <;> norm_num [OK]
    obtain ⟨f,j⟩ := h.2.2.2.1 (l.trans_le r)
    have m := g.chord f q
    rw [← w] at m
    have n := mix_hi q (by linarith only [j] : (0.375:ℝ)+0.1503 ≤ b+t) le_rfl
    unfold mix at *
    linarith only [w,(e.geo o).trans (geo_bound m),n]

lemma Rare.half (h : Rare a d u j) : a+d ≤ 1/2 := by
  obtain ⟨t,p,_,q,_⟩ := h; linarith only [p,q]

lemma strong12 (A : Size a b u v) (C : Size c d i j)
    (lo : 0.27 ≤ b) (ca : c ≤ a) (db : d ≤ b) (p : Usual a d ∨ (0.315 ≤ b ∧ a+d ≤ 1/2))
    (q : Usual b c) (k : Z a b c d z) : z+H j i ≤ 7*adj a b := by
  obtain ⟨t,h⟩ := budget lo A.bo.2
  have ct := h.side q C.ao (ca.trans A.ab)
  have ad : a+d ≤ b+t := by
    rcases p with r|⟨r,f⟩
    · rcases le_total d a with l|l
      · exact h.sum r C.bo l A.ab
      · rw [add_comm]; exact h.sum r.symm A.ao l db
    · linarith only [h.2.1 r,f]
  linarith only [h.2.2.2.2.Dval C ct,ad,k.lin,H_lower A.ab]

end

/-! ## The three ranges of inequality (14) -/

section

open Real
variable {a b c d u v i j z t x y : ℝ}

lemma Rare.geo (h : Rare a d u j) (f : OK a) : d ≤ g0 a := by
  unfold g0
  linarith only [h.half,sq_nonneg (√a-1/2),sq_sqrt f.1]

lemma g0_trade (f : 0.2 ≤ a) (k : a ≤ b) : 7*a+5*g0 a ≤ 7*b+5*g0 b := by
  have i : 0 ≤ a := by linarith
  have j : 0 ≤ b := i.trans k
  have p : (5:ℝ)/12 ≤ √a := by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 5/12) (sqrt_nonneg _)).mp
    rw [sq_sqrt i]; linarith
  have q := sqrt_le_sqrt k
  have h := mul_nonneg (sub_nonneg.mpr q) (show 0 ≤ 12*(√a+√b)-10 by linarith)
  unfold g0
  linarith only [h,sq_sqrt i,sq_sqrt j]

lemma g0_charge (l : 0.2 ≤ a) (p : d ≤ g0 a) (q : a ≤ 1) :
    7*a+5*d ≤ 7*max 0 (a-x) + 7*x+5*g0 x := by
  rcases le_total a x with k|k
  · linarith only [g0_trade l k,p,le_max_left (0:ℝ) (a-x)]
  · linarith only [p,g0_mono k q,le_max_right (0:ℝ) (a-x)]

def baseL (b : ℝ) := 0.35*(1-b)
def Low14 (b : ℝ) :=
  ∃ t y, Curve 0.14 t b ∧ Geo (baseL b) y ∧ Peak 7 D t (6-7*baseL b-5*y-5*b)

lemma Low14.chord (f : Low14 x) (g : Low14 y) (h : OK t) : Low14 (mix t x y) := by
  obtain ⟨r,s,m,n,k⟩ := f
  obtain ⟨u,v,p,q,l⟩ := g
  refine ⟨_,mix t s v,m.chord p h,?_,?_⟩
  · rw [show baseL (mix t x y) = mix t (baseL x) (baseL y) by unfold baseL mix; ring]
    exact n.chord q h
  · have e : 6-7*baseL (mix t x y)-5*mix t s v-5*mix t x y =
        mix t (6-7*baseL x-5*s-5*x) (6-7*baseL y-5*v-5*y) := by
      unfold baseL mix; ring
    rw [e]; exact k.chord l D_shape h

lemma low_14 (l : 0.27 ≤ b) (h : b ≤ 0.36) : Low14 b := by
  obtain ⟨t,e,rfl⟩ := between l h
  apply Low14.chord _ _ e
  · refine ⟨0.224,0.245,?_,?_,0.343,?_,?_,?_⟩
    · apply Curve.test <;> norm_num [OK]
    · apply Curve.test <;> norm_num [OK,baseL]
    · apply Phi.test <;> norm_num [OK]
    all_goals norm_num [D,band,max_def,baseL]
  · refine ⟨0.155,0.278,?_,?_,0.447,?_,?_,?_⟩
    · apply Curve.test <;> norm_num [OK]
    · apply Curve.test <;> norm_num [OK,baseL]
    · apply Phi.test <;> norm_num [OK]
    all_goals norm_num [D,band,max_def,baseL]

lemma fit_test (f : OK x) (g : OK y)
    (h : 27*x^2 ≤ (1+2*x-y)^3 ∨ 27*y^2 ≤ (1+2*y-x)^3) : Fit x y :=
  ⟨x,y,f,g,le_rfl,le_rfl,h⟩

lemma strong_low (C : Size c d i j) (s : ¬Fit a b)
    (l : 0.27 ≤ b) (h : b ≤ 0.36) (ab : a ≤ b) (cb : c ≤ b)
    (p : d ≤ g0 a) (q : Usual b c) (k : Z a b c d z) :
    z+H j i ≤ 7*max 0 (a-ell b) := by
  have f : Fit 0.2 0.36 := by apply fit_test <;> norm_num [OK]
  have r : 0.2 ≤ a := le_of_not_ge fun e => s (f.down e h)
  obtain ⟨t,y,e,g,u⟩ := low_14 l h
  have m := q.small C.ao cb (by linarith) e
  have w := g0_charge (x:=baseL b) r p (by linarith)
  rw [show ell b = baseL b by unfold ell baseL; rw [if_pos (by linarith)]]
  linarith only [w,geo_bound g,u.Dval C m,k.lin]

end

section

open Real
variable {x y a b u v t z : ℝ}

lemma geom_chord (h : OK t) (p : 0 ≤ x) (q : 0 ≤ y) (r : 0 ≤ a) (s : 0 ≤ b) :
    mix t (√(x*y)) (√(a*b)) ≤ √(mix t x a * mix t y b) := by
  have m := root2 (mul_nonneg p s) (mul_nonneg r q)
    (show x*y*(a*b) ≤ x*b*(a*y) by apply le_of_eq; ring)
  rw [sqrt_mul (mul_nonneg p q)] at m
  have k := mul_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2))
    (sub_nonneg.mpr m)
  have l := mul_nonneg (mix_zero h p r) (mix_zero h q s)
  apply (sq_le_sq₀ (mix_zero h (sqrt_nonneg _) (sqrt_nonneg _)) (sqrt_nonneg _)).mp
  rw [sq_sqrt l]
  unfold mix
  have i := congrArg (fun z => t^2*z) (sq_sqrt (mul_nonneg p q))
  have j := congrArg (fun z => (1-t)^2*z) (sq_sqrt (mul_nonneg r s))
  linarith only [i,j,k]

def Conv2 (P : ℝ → ℝ → Prop) :=
  ∀ ⦃x y a b t⦄, P x y → P a b → OK t → P (mix t x a) (mix t y b)

lemma Conv2.slice {P : ℝ → ℝ → Prop} (h : Conv2 P) (l : a ≤ y) (r : y ≤ b)
    (p : P x a) (q : P x b) : P x y := by
  obtain ⟨t,e,rfl⟩ := between l r
  simpa only [mix_self] using h p q e

lemma Conv2.strip {P : ℝ → ℝ → Prop} (h : Conv2 P) {c d : ℝ}
    (l : a ≤ x) (r : x ≤ b)
    (f : P a u) (g : P a v) (i : P b c) (j : P b d)
    (lo : ∀ t, OK t → x = mix t a b → mix t u c ≤ y)
    (hi : ∀ t, OK t → x = mix t a b → y ≤ mix t v d) : P x y := by
  obtain ⟨t,e,w⟩ := between l r
  have m := h f i e
  have n := h g j e
  rw [← w] at m n
  exact h.slice (lo t e w) (hi t e w) m n

end

section

open Real

def Mid14 (b x : ℝ) := ∃ y w u p, Geo b y ∧ Phi y w ∧ Geo x u ∧ Peak 3 id u p ∧
  7*x+3*b-4+p ≤ 0 ∧ 7*x+3*b-4+p+7*y-4*√(x*y)-(1-w)/4 ≤ 0

lemma mid_chord : Conv2 Mid14 := by
  rintro b x a r t ⟨y,w,u,p,f,g,i,j,m,n⟩ ⟨z,v,h,q,F,G,I,J,M,N⟩ e
  refine ⟨_,_,_,_,f.chord F e,g.chord G e,i.chord I e,j.chord J id_shape e,?_,?_⟩
  · have k := mix_hi e m M
    unfold mix at *; linarith only [k]
  · have k := mix_hi e n N
    have l := geom_chord e i.fst.1 f.snd.1 I.fst.1 F.snd.1
    unfold mix at *; linarith only [k,l]

variable {a b c d x y w u v i j z p : ℝ}

lemma corner14 (f : Geo b y) (g : Phi y w) (h : Geo x u) (k : Phi u v)
    (m : 7*x+3*b-4+max 1 (3*u+v) ≤ 0)
    (n : (max 0 (7*x+3*b-4+max 1 (3*u+v)+7*y-(1-w)/4))^2 ≤ 16*x*y) : Mid14 b x := by
  refine ⟨y,w,u,max 1 (3*u+v),f,g,h,⟨v,k,le_max_left _ _,le_max_right _ _⟩,m,?_⟩
  have e : max 0 (7*x+3*b-4+max 1 (3*u+v)+7*y-(1-w)/4) ≤ 4*√(x*y) := by
    apply (sq_le_sq₀ (le_max_left _ _) (by positivity : 0 ≤ 4*√(x*y))).mp
    linarith only [n,sq_sqrt (mul_nonneg h.fst.1 f.snd.1)]
  linarith only [(max_le_iff.mp e).2]

lemma mid_14 (l : 0.36 ≤ b) (r : b ≤ 0.5) (p : 0.125 ≤ x) (s : x ≤ baseL b) : Mid14 b x := by
  refine mid_chord.strip (u:=0.125) (v:=0.224) (c:=0.125) (d:=0.175) l r ?_ ?_ ?_ ?_ ?_ ?_
  · apply corner14 (y:=0.16) (w:=0.48) (u:=0.418) (v:=0.171)
    all_goals first | apply Curve.test | apply Phi.test | skip
    all_goals norm_num [OK,max_def]
  · apply corner14 (y:=0.16) (w:=0.48) (u:=0.278) (v:=0.279)
    all_goals first | apply Curve.test | apply Phi.test | skip
    all_goals norm_num [OK,max_def]
  · apply corner14 (y:=0.086) (w:=0.628) (u:=0.418) (v:=0.171)
    all_goals first | apply Curve.test | apply Phi.test | skip
    all_goals norm_num [OK,max_def]
  · apply corner14 (y:=0.086) (w:=0.628) (u:=0.339) (v:=0.226)
    all_goals first | apply Curve.test | apply Phi.test | skip
    all_goals norm_num [OK,max_def]
  · intro t _ _; rwa [mix_self]
  · intro t _ e; unfold mix at *; unfold baseL at s; linarith only [s,e]

lemma Mid14.bound (h : Mid14 b x) (f : 0 ≤ c) (g : c ≤ g0 b) (l : Fit c i)
    (r : 0 ≤ d) (k : d ≤ g0 x) (m : Fit d j) :
    7*x+3*b-4+3*d+j+7*c-4*√(x*c)-(1-i)/4 ≤ 0 := by
  obtain ⟨y,w,u,p,F,G,I,J,M,N⟩ := h
  obtain ⟨t,e,s⟩ := between f (g.trans (geo_bound F))
  have a := Phi.zero.chord G e
  rw [← s] at a
  have n := a.compare l
  have q : 3*d+j ≤ p := J.value id_shape m r (k.trans (geo_bound I))
  have z := mix_hi e M N
  have v := geom_chord e I.fst.1 (le_refl 0) I.fst.1 F.snd.1
  rw [mix_self,← s,mul_zero,sqrt_zero] at v
  unfold mix at *
  linarith only [q,n,s,v,z]

lemma Fit.max_right (f : Fit x y) (g : Fit x z) : Fit x (max y z) := by
  rcases le_total y z with l|l
  · rwa [max_eq_right l]
  · rwa [max_eq_left l]

lemma strong_mid (A : Size a b u v) (C : Size c d i j) (s : ¬Fit a b)
    (l : 0.36 ≤ b) (h : b ≤ 0.5) (p : d ≤ g0 a) (q : Usual b c) (k : Z a b c d z) :
    z+H j i ≤ 7*max 0 (a-ell b) := by
  let x := min a (ell b)
  have e : ell b = baseL b := by unfold ell baseL; rw [if_pos (by linarith)]
  have f : Fit 0.125 0.5 := by apply fit_test <;> norm_num [OK]
  have xa : x ≤ a := min_le_left _ _
  have lo : 0.125 ≤ x := by
    refine le_min (le_of_not_ge fun w => s (f.down w h)) ?_
    rw [e]; unfold baseL; linarith
  have hi : x ≤ baseL b := (min_le_right _ _).trans_eq e
  have cg := q.geo C.ao
  have dg := p.trans (g0_mono xa A.ao.2)
  have c1 : c ≤ 0.16 := (cg.trans (g0_mono l A.bo.2)).trans
    (geo_bound (by apply Curve.test <;> norm_num [OK]))
  have d1 : d ≤ 0.418 := (dg.trans (g0_mono lo (xa.trans A.ao.2))).trans
    (geo_bound (by apply Curve.test <;> norm_num [OK]))
  have i' : Fit c (max i 0.4) := C.au.max_right
    ((show Fit 0.16 0.4 by apply fit_test <;> norm_num [OK]).down c1 le_rfl)
  have j' : Fit d (max j 0.16) := C.bv.max_right
    ((show Fit 0.418 0.16 by apply fit_test <;> norm_num [OK]).down d1 le_rfl)
  have m := (mid_14 l h lo hi).bound C.ao.1 cg i' C.bo.1 dg j'
  have w : H j i ≤ max j 0.16-(1-max i 0.4)/4 := by
    apply (H_lin _ _ C.uo.2).trans
    exact max_le (by linarith only [le_max_right i (0.4:ℝ),le_max_right j (0.16:ℝ)])
      (by linarith only [le_max_left i (0.4:ℝ),le_max_left j (0.16:ℝ)])
  have n : a ≤ x+max 0 (a-ell b) := by
    unfold x; rw [← sub_le_iff_le_add,le_min_iff]
    constructor <;> linarith only [le_max_left (0:ℝ) (a-ell b),le_max_right (0:ℝ) (a-ell b)]
  linarith only [m,w,k.lin,k.root,n,sqrt_le_sqrt (mul_le_mul_of_nonneg_right xa C.ao.1)]

end

section

open Real
variable {a b c d u v i j z x y w : ℝ}

lemma Phi.linear {r s : ℝ} (g : Phi a u) (h : Phi b v) (l : a ≤ x) (k : x ≤ b)
    (p : u ≤ r*a+s) (q : v ≤ r*b+s) (f : Fit x y) : y ≤ r*x+s := by
  obtain ⟨t,e,rfl⟩ := between l k
  have m := ((g.chord h e).compare f).trans (mix_mono e p q)
  unfold mix at *; linarith only [m]

lemma Fit.sum (f : Fit x y) (p : OK x) : x+y ≤ 1 := by
  have z := Phi.zero.linear (r:=-1) (s:=1) Phi.zero.symm p.1 p.2
    (by norm_num) (by norm_num) f
  linarith only [z]

lemma fit_loss (f : Fit d j) (l : (1-b)/2 ≤ d) (r : d ≤ b) (k : 1/2 ≤ b) (o : b ≤ 1) :
    d+j+0.75*(1-b) ≤ 1 := by
  have p : Phi 0.25 0.375 := by apply Phi.test <;> norm_num [OK]
  have q : Phi 0.5 0.125 := by apply Phi.test <;> norm_num [OK]
  have d0 : 0 ≤ d := by linarith
  rcases le_or_gt d 0.25 with m|m
  · have h := Phi.zero.linear (r:=-2.5) (s:=1) p d0 m (by norm_num) (by norm_num) f
    linarith only [l,h]
  rcases le_or_gt d 0.5 with n|n
  · have h := p.linear (r:=-1) (s:=0.625) q m.le n (by norm_num) (by norm_num) f
    linarith only [k,h]
  · have h := q.linear (r:=-0.25) (s:=0.25) Phi.zero.symm n.le (by linarith)
      (by norm_num) (by norm_num) f
    linarith only [r,h]

lemma strong_high (A : Size a b u v) (C : Size c d i j) (l : 0.5 < b)
    (ca : c ≤ a) (db : d ≤ b) (q : Usual b c) (k : Z a b c d z) :
    z+H j i ≤ 7*max 0 (a-ell b) := by
  have m := H_fst C.vo.1 C.uo.2
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (a-ell b)) (by norm_num : (0:ℝ) ≤ 7))
  rw [ell,if_neg (by linarith)]
  rcases le_or_gt ((1-b)/2) d with r|r
  · have n := fit_loss C.bv r db (by linarith) A.bo.2
    have e := sqrt_le_sqrt (mul_le_mul_of_nonneg_right ca C.ao.1)
    rw [sqrt_mul_self C.ao.1] at e
    linarith only [n,e,m,k.root,C.ao.1]
  · obtain ⟨t,e,h⟩ := between l.le A.bo.2
    have w : Geo 0.5 0.086 := by apply Curve.test <;> norm_num [OK]
    have f : Geo 1 0 := by apply Curve.test <;> norm_num [OK]
    have y := w.chord f e
    rw [← h] at y
    have v := (q.geo C.ao).trans (geo_bound y)
    unfold mix at *
    linarith only [r,k.lin,m,h,v,C.bv.sum C.bo,A.bo.2]

theorem strong_pay (A : Size a b u v) (C : Size c d i j)
    (s : ¬Fit a b) (l : Fit a d) (r : Fit c b) (q : Usual b c)
    (p : Usual a d ∨ (0.315 ≤ b ∧ Rare a d u j)) (k : Z a b c d z) :
    Pay a b c d u v i j z := by
  obtain ⟨e,f,_⟩ := strict_pair s l r
  have m : Fit 0.27 0.27 := by apply fit_test <;> norm_num [OK]
  have g : 0.27 ≤ b := le_of_not_ge fun h => s (m.down (A.ab.trans h) h)
  have h : d ≤ g0 a := p.elim (fun t => t.geo C.bo) (fun t => t.2.geo A.ao)
  have w := strong12 A C g e.le f.le (p.imp_right fun v => ⟨v.1,v.2.half⟩) q k
  apply Pay.strong s
  conv_rhs => unfold H
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 7)]
  refine le_min w ?_
  rcases le_or_gt b 0.36 with y|y
  · exact strong_low C s g y A.ab (e.le.trans A.ab) h q k
  rcases le_or_gt b 0.5 with z|z
  · exact strong_mid A C s y.le z h q k
  · exact strong_high A C z e.le f.le q k

end

/-! ## One or two exceptional pairs -/

section

variable {a b c d u v i j z x y t : ℝ}

lemma Rare.bounds (p : Rare a d u j) : 0.222 ≤ a ∧ a ≤ 0.270 ∧ u ≤ 0.315 := by
  obtain ⟨t,p,q,r,s,e,f,_⟩ := p
  obtain ⟨k,l⟩ := abs_le.mp e
  refine ⟨?_,?_,?_⟩ <;> linarith only [p,q,r,s,k,l,f]

lemma Rare.charge (A : Size a b u v) (p : Rare a d u j) :
    H v u ≤ 2*(1/2-a-d) ∧ 2*a+5*(H v u-(1/2-a-d)) ≤ 0.5 ∧
      (a ≤ 0.23 → 2*a+5*(H v u-(1/2-a-d)) ≤ 0.482) := by
  obtain ⟨w,_,m⟩ := p.bounds
  obtain ⟨t,l,h,r,s,e,f,_⟩ := p
  obtain ⟨k,n⟩ := abs_le.mp e
  have b1 : band u ≤ (u-0.285)/2 := by
    unfold band
    refine max_le (max_le le_rfl ?_) (max_le ?_ ?_) <;> linarith only [m]
  have b2 : H v u ≤ max 0 ((u-0.285)/2) := (H_at A).trans (max_le_max le_rfl b1)
  rcases max_choice 0 ((u-0.285)/2) with h'|h' <;> rw [h'] at b2
  · refine ⟨?_,?_,fun i => ?_⟩
    · linarith only [b2,l,r]
    · linarith only [b2,n,r,l]
    · linarith only [b2,i,l,r]
  · refine ⟨?_,?_,fun _ => ?_⟩
    · linarith only [b2,l,h,r,k,f]
    · linarith only [b2,w,r,h,f]
    · linarith only [b2,w,r,h,f]

lemma two_rare (A : Size a b u v) (C : Size c d i j) (p : Rare a d u j)
    (q : Rare b c v i) (k : Z a b c d z) : Pay a b c d u v i j z := by
  have m := (p.charge A).1
  have n := (q.symm.charge C).1
  apply Pay.plain
  linarith only [m,n,k.lin,A.ab,C.ab,min_le_left (H v u) (H j i),min_le_right (H v u) (H j i)]

def SingleLimit (b L : ℝ) := ∃ y, Quad b y ∧ Peak 7 D y (L-5*b)

lemma SingleLimit.chord (p : SingleLimit x a) (q : SingleLimit y b) (h : OK t) :
    SingleLimit (mix t x y) (mix t a b) := by
  obtain ⟨i,f,w⟩ := p
  obtain ⟨j,g,v⟩ := q
  refine ⟨_,f.chord g h,?_⟩
  rw [show mix t a b-5*mix t x y = mix t (a-5*x) (b-5*y) by unfold mix; ring]
  exact w.chord v D_shape h

lemma single_23 : SingleLimit 0.23 3 := by
  refine ⟨0.2624,⟨?_,?_⟩,0.296,?_,?_,?_⟩
  · apply Curve.test <;> norm_num [OK]
  · apply Curve.test <;> norm_num [OK]
  · apply Phi.test <;> norm_num [OK]
  all_goals norm_num [D,band,max_def]

lemma single_first (l : 0.222 ≤ b) (h : b ≤ 0.23) : SingleLimit b 3.01 := by
  have f : SingleLimit 0.222 3.01 := by
    refine ⟨0.2713,⟨?_,?_⟩,0.286,?_,?_,?_⟩
    · apply Curve.test <;> norm_num [OK]
    · apply Curve.test <;> norm_num [OK]
    · apply Phi.test <;> norm_num [OK]
    all_goals norm_num [D,band,max_def]
  obtain ⟨t,k,rfl⟩ := between l h
  obtain ⟨y,q,z,g,u,v⟩ := f.chord single_23 k
  have m := mix_hi k (le_refl (3.01:ℝ)) (by norm_num : (3:ℝ) ≤ 3.01)
  exact ⟨y,q,z,g,by linarith only [m,u],by linarith only [m,v]⟩

lemma single_last (l : 0.23 ≤ b) (h : b ≤ 0.345) : SingleLimit b 3 := by
  have f : SingleLimit 0.345 3 := by
    refine ⟨0.1648,⟨?_,?_⟩,0.428,?_,?_,?_⟩
    · apply Curve.test <;> norm_num [OK]
    · apply Curve.test <;> norm_num [OK]
    · apply Phi.test <;> norm_num [OK]
    all_goals norm_num [D,band,max_def]
  obtain ⟨t,k,rfl⟩ := between l h
  simpa only [mix_self] using single_23.chord f k

lemma one_rare (A : Size a b u v) (C : Size c d i j)
    (l : Fit a d) (r : Fit c b) (p : Rare a d u j) (q : Usual b c)
    (k : Z a b c d z) : Pay a b c d u v i j z := by
  have hi : Phi 0.222 0.345 := by apply Phi.test <;> norm_num [OK]
  have lo := p.bounds.1
  by_cases w : 0.345 < b
  · have s : ¬Fit a b := fun e => w.not_ge (hi.bound e lo)
    exact strong_pay A C s l r q (.inr ⟨by linarith,p⟩) k
  have hb := le_of_not_gt w
  have hc := C.ab.trans p.symm.bounds.2.1
  have bound {L : ℝ} (e : SingleLimit b L) : 5*b+7*c+H j i ≤ L := by
    obtain ⟨y,f,g⟩ := e
    have y' := q.quad C.ao (by linarith) (by linarith) f
    linarith only [g.Dval C y']
  apply Pay.plain
  have m := (p.charge A).2
  rcases le_total b 0.23 with e|e
  · linarith only [k.lin,bound (single_first (lo.trans A.ab) e),
      m.2 (A.ab.trans e),min_le_left (H v u) (H j i)]
  · linarith only [k.lin,bound (single_last e hb),m.1,min_le_left (H v u) (H j i)]

end

/-! ## 6. Reduction to the two ordinary weak-section comparisons -/

section

/-- The remaining numerical comparison for two ordinary pairs.
    The smaller first density is called a. -/
def Weak (l h : ℝ) := ∀ {a b c d u v i j z : ℝ},
  Size a b u v → Size c d i j → a ≤ c → l ≤ c → c ≤ h →
  Fit c d → Usual a d → Usual b c → Z a b c d z →
  Pay a b c d u v i j z

theorem numerical (small : Weak 0 0.17) (large : Weak 0.17 0.28) : Numerical := by
  have plain {a b c d u v i j z : ℝ}
      (A : Size a b u v) (C : Size c d i j) (ac : a ≤ c)
      (f : Fit c d) (p : Usual a d) (q : Usual b c) (k : Z a b c d z) :
      Pay a b c d u v i j z := by
    rcases le_total c 0.17 with l|l
    · exact small A C ac C.ao.1 l f p q k
    have w : Phi 0.28 0.28 := by apply Phi.test <;> norm_num [OK]
    have h : c ≤ 0.28 := le_of_not_gt fun e => e.not_ge (C.ab.trans (w.bound f e.le))
    exact large A C ac l h f p q k
  intro a b c d u v i j z A C l r p q k
  rcases p with p|p <;> rcases q with q|q
  · by_cases s : Fit a b
    · by_cases t : Fit c d
      · rcases le_total a c with e|e
        · exact plain A C e t p q k
        · exact (plain C A e s q.symm p.symm k.symm).symm
      · exact (strong_pay C A t r l p.symm (.inl q.symm) k.symm).symm
    · exact strong_pay A C s l r q (.inl p) k
  · exact (one_rare C A r l q.symm p.symm k.symm).symm
  · exact one_rare A C l r p q k
  · exact two_rare A C p q k

end

/-! ## The five polygons for c at least 0.17, inequality (17) -/

section

/- Rectangular envelope in (17). Carry upper bounds for Φ at the endpoints
   so the corner estimates never require evaluating an inverse function. -/
def Side (a u b v r : ℝ) := 7*a+5*b+adj v u ≤ r

structure Room (a b r : ℝ) : Prop where
  good : ∃ u v, Phi a u ∧ Phi b v ∧ Side 0 1 0 1 r ∧ Side a u 0 1 r ∧
    Side 0 1 b v r ∧ Side a u b v r

variable {a b c d u v i j x y r s t : ℝ}

lemma Side.chord (p : Side a u b v r) (q : Side c i d j s) (h : OK t) :
    Side (mix t a c) (mix t u i) (mix t b d) (mix t v j) (mix t r s) := by
  unfold Side at *
  have m := mix_mono h p q
  have n := adj_chord h v u j i
  unfold mix at *
  linarith only [m,n]

lemma Room.chord (p : Room a b r) (q : Room c d s) (h : OK t) :
    Room (mix t a c) (mix t b d) (mix t r s) := by
  obtain ⟨u,v,f,g,v₀,v₁,v₂,v₃⟩ := p.good
  obtain ⟨i,j,k,l,w₀,w₁,w₂,w₃⟩ := q.good
  exact ⟨_,_,f.chord k h,g.chord l h,
    by simpa only [mix_self] using v₀.chord w₀ h,
    by simpa only [mix_self] using v₁.chord w₁ h,
    by simpa only [mix_self] using v₂.chord w₂ h,v₃.chord w₃ h⟩

lemma room_side (l : 0 ≤ d) (g : d ≤ b) (f : Fit d j)
    (n : Phi b v) (k : Side a u 0 1 r) (m : Side a u b v r) : Side a u d j r := by
  obtain ⟨t,e,q⟩ := between l g
  have p := k.chord m e
  rw [mix_self,mix_self,mix_self,← q] at p
  have z := Phi.zero.chord n e
  rw [← q] at z
  exact (add_le_add le_rfl (adj_mono (z.compare f) le_rfl)).trans p

lemma Room.bound (w : Room a b r) (p : Size c d i j) (l : c ≤ a) (g : d ≤ b) :
    7*c+5*d+H j i ≤ r := by
  obtain ⟨u,v,f,n,k,m,h,z⟩ := w.good
  have s := room_side p.bo.1 g p.bv n k h
  have q := room_side p.bo.1 g p.bv n m z
  obtain ⟨t,e,y⟩ := between p.ao.1 l
  have x := s.chord q e
  rw [mix_self,mix_self,mix_self,← y] at x
  have a' := Phi.zero.chord f e
  rw [← y] at a'
  exact (add_le_add le_rfl ((H_adj j i).trans (adj_mono le_rfl (a'.compare p.au)))).trans x

def cut (y x : ℝ) := max 0 (x-0.35*(1-y))

lemma cut_chord (h : OK t) (x y a b : ℝ) :
    cut (mix t x a) (mix t y b) ≤ mix t (cut x y) (cut a b) := by
  unfold cut
  apply max_le (mix_zero h (le_max_left _ _) (le_max_left _ _))
  have m := mix_mono h (le_max_right 0 (y-0.35*(1-x))) (le_max_right 0 (b-0.35*(1-a)))
  unfold mix at *
  linarith only [m]

def blend (s u v : ℝ) := mix s (adj v u) (cut u v)

lemma blend_chord (p : OK s) (h : OK t) (x y a b : ℝ) :
    blend s (mix t x a) (mix t y b) ≤ mix t (blend s x y) (blend s a b) := by
  apply (mix_mono p (adj_chord h y x b a) (cut_chord h x y a b)).trans_eq
  unfold blend mix; ring

lemma high_cut (p : Size c d i j) (l : 0.125 ≤ c) (f : Phi c u) (g : Phi d v)
    (w : OK s) : H j i ≤ blend s u v := by
  have a : Phi 0.125 0.5 := by apply Phi.test <;> norm_num [OK]
  have b := a.bound p.au l
  have k := f.compare p.au
  have m := g.compare p.bv
  unfold blend
  exact mix_lo w ((H_adj _ _).trans (adj_mono m k))
    ((H_small _ _ (by linarith)).trans (max_le_max le_rfl (by linarith only [k,m])))

end

section

abbrev Mode := ℝ → ℝ → ℝ → Prop
def flat : Mode := fun c _ x => x = c
def quadAt : Mode := fun _ d x => Quad d x
def geoAt : Mode := fun _ d x => Geo d x

def Joint (M : Mode) :=
  ∀ ⦃c d x a b y t⦄, M c d x → M a b y → OK t → M (mix t c a) (mix t d b) (mix t x y)

lemma joint_flat : Joint flat := by
  intro _ _ _ _ _ _ _ p q _
  unfold flat at *; rw [p,q]

lemma joint_quad : Joint quadAt := fun _ _ _ _ _ _ _ p q e => Quad.chord p q e
lemma joint_geo : Joint geoAt := fun _ _ _ _ _ _ _ p q e => Curve.chord p q e

def Panel (M : Mode) (s c d : ℝ) :=
  ∃ x y r u v, M c d x ∧ Quad c y ∧ Room x y r ∧ Phi c u ∧ Phi d v ∧
    7*c+5*d-6+r+5*blend s u v ≤ 0

variable {M : Mode} {a b c d x y s u v i j z : ℝ}

lemma panel_chord (h : Joint M) (o : OK s) : Conv2 (Panel M s) := by
  rintro c d a b t ⟨x,y,r,u,v,f,g,m,n,k,l⟩ ⟨z,w,p,i,j,F,G,R,N,K,L⟩ e
  refine ⟨_,_,_,_,_,h f F e,g.chord G e,m.chord R e,n.chord N e,k.chord K e,?_⟩
  have q := mix_hi e l L
  have r := blend_chord o e u v i j
  unfold mix at *
  linarith only [q,r]

lemma Panel.pay (h : Panel M s c d) (o : OK s) (A : Size a b u v) (C : Size c d i j)
    (l : 0.17 ≤ c) (hc : c ≤ 0.28) (q : Usual b c) (k : Z a b c d z) (ax : ∀ {x}, M c d x → a ≤ x) :
    Pay a b c d u v i j z := by
  have hb : b ≤ 0.346 := by
    have e : Geo 0.17 0.346 := by apply Curve.test <;> norm_num [OK]
    exact ((q.symm.geo A.bo).trans (g0_mono l C.ao.2)).trans (geo_bound e)
  obtain ⟨x,y,r,w,t,f,g,m,n,p,h⟩ := h
  have by' := q.symm.quad A.bo (by linarith) (by linarith) g
  have r' := m.bound A (ax f) by'
  have u' := high_cut C (by linarith) n p o
  apply Pay.plain
  linarith only [k.lin,r',u',h,min_le_right (H v u) (H j i)]

lemma panel_point {r : ℝ} (f : M c d x) (g : Quad c y)
    (h : Phi x i) (k : Phi y j) (m : Phi c u) (n : Phi d v)
    (p : Side 0 1 0 1 r) (q : Side x i 0 1 r) (w : Side 0 1 y j r) (e : Side x i y j r)
    (z : 7*c+5*d-6+r+5*blend s u v ≤ 0) : Panel M s c d :=
  ⟨x,y,r,u,v,f,g,⟨i,j,h,k,p,q,w,e⟩,m,n,z⟩

end

section

lemma node1700 : Phi 0.17 0.4194 ∧ Quad 0.17 0.3374 ∧ Phi 0.3374 0.2272 := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  all_goals first | apply Phi.test | apply Curve.test
  all_goals norm_num [OK]

lemma node2000 : Phi 0.2 0.3741 ∧ Quad 0.2 0.2973 ∧ Phi 0.2973 0.2606 := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  all_goals first | apply Phi.test | apply Curve.test
  all_goals norm_num [OK]

lemma node2460 : Phi 0.246 0.3142 ∧ Quad 0.246 0.2456 ∧ Phi 0.2456 0.3147 := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  all_goals first | apply Phi.test | apply Curve.test
  all_goals norm_num [OK]

lemma node2800 : Phi 0.28 0.2763 ∧ Quad 0.28 0.2144 ∧ Phi 0.2144 0.3542 := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  all_goals first | apply Phi.test | apply Curve.test
  all_goals norm_num [OK]

lemma node2920 : Phi 0.292 0.2653 ∧ Quad 0.292 0.2043 ∧ Phi 0.2043 0.368 := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  all_goals first | apply Phi.test | apply Curve.test
  all_goals norm_num [OK]

lemma node3000 : Phi 0.3 0.2582 ∧ Quad 0.3 0.1978 ∧ Phi 0.1978 0.3772 := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  all_goals first | apply Phi.test | apply Curve.test
  all_goals norm_num [OK]

lemma node3300 : Phi 0.33 0.2331 ∧ Quad 0.33 0.1752 ∧ Phi 0.1752 0.4111 := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  all_goals first | apply Phi.test | apply Curve.test
  all_goals norm_num [OK]

lemma node3750 : Phi 0.375 0.1994 ∧ Quad 0.375 0.1455 ∧ Phi 0.1455 0.4611 := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  all_goals first | apply Phi.test | apply Curve.test
  all_goals norm_num [OK]

lemma node3750g : Phi 0.375 0.1994 ∧ Geo 0.375 0.1503 ∧ Phi 0.1503 0.4526 := by
  refine ⟨?_,?_,?_⟩
  all_goals first | apply Phi.test | apply Curve.test
  all_goals norm_num [OK]

lemma node4200g : Phi 0.42 0.1697 ∧ Geo 0.42 0.1239 ∧ Phi 0.1239 0.5023 := by
  refine ⟨?_,?_,?_⟩
  all_goals first | apply Phi.test | apply Curve.test
  all_goals norm_num [OK]

end

section

lemma flat_50_1700_1700 : Panel flat 0.5 0.17 0.17 := by
  refine panel_point (r:=2.932) rfl node1700.2.1 node1700.1 node1700.2.2
    node1700.1 node1700.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma flat_50_1700_3300 : Panel flat 0.5 0.17 0.33 := by
  refine panel_point (r:=2.932) rfl node1700.2.1 node1700.1 node1700.2.2
    node1700.1 node3300.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma flat_50_2000_2000 : Panel flat 0.5 0.2 0.2 := by
  refine panel_point (r:=2.919) rfl node2000.2.1 node2000.1 node2000.2.2
    node2000.1 node2000.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma flat_50_2000_3000 : Panel flat 0.5 0.2 0.3 := by
  refine panel_point (r:=2.919) rfl node2000.2.1 node2000.1 node2000.2.2
    node2000.1 node3000.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

end

section

lemma quadAt_25_1700_3300 : Panel quadAt 0.25 0.17 0.33 := by
  refine panel_point (r:=2.962) node3300.2.1 node1700.2.1 node3300.2.2 node1700.2.2
    node1700.1 node3300.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma quadAt_25_1700_3750 : Panel quadAt 0.25 0.17 0.375 := by
  refine panel_point (r:=2.797) node3750.2.1 node1700.2.1 node3750.2.2 node1700.2.2
    node1700.1 node3750.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma quadAt_25_2000_3000 : Panel quadAt 0.25 0.2 0.3 := by
  refine panel_point (r:=2.905) node3000.2.1 node2000.2.1 node3000.2.2 node2000.2.2
    node2000.1 node3000.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma quadAt_25_2000_3750 : Panel quadAt 0.25 0.2 0.375 := by
  refine panel_point (r:=2.606) node3750.2.1 node2000.2.1 node3750.2.2 node2000.2.2
    node2000.1 node3750.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma geoAt_0_1700_3750 : Panel geoAt 0 0.17 0.375 := by
  refine panel_point (r:=2.819) node3750g.2.1 node1700.2.1 node3750g.2.2 node1700.2.2
    node1700.1 node3750g.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma geoAt_0_1700_4200 : Panel geoAt 0 0.17 0.42 := by
  refine panel_point (r:=2.698) node4200g.2.1 node1700.2.1 node4200g.2.2 node1700.2.2
    node1700.1 node4200g.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma geoAt_0_2000_3750 : Panel geoAt 0 0.2 0.375 := by
  refine panel_point (r:=2.628) node3750g.2.1 node2000.2.1 node3750g.2.2 node2000.2.2
    node2000.1 node3750g.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma flat_100_2000_2000 : Panel flat 1 0.2 0.2 := by
  refine panel_point (r:=2.919) rfl node2000.2.1 node2000.1 node2000.2.2
    node2000.1 node2000.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma flat_100_2000_2920 : Panel flat 1 0.2 0.292 := by
  refine panel_point (r:=2.919) rfl node2000.2.1 node2000.1 node2000.2.2
    node2000.1 node2920.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma flat_100_2460_2460 : Panel flat 1 0.246 0.246 := by
  refine panel_point (r:=2.965) rfl node2460.2.1 node2460.1 node2460.2.2
    node2460.1 node2460.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma quadAt_100_2000_2920 : Panel quadAt 1 0.2 0.292 := by
  refine panel_point (r:=2.944) node2920.2.1 node2000.2.1 node2920.2.2 node2000.2.2
    node2000.1 node2920.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma quadAt_100_2000_3750 : Panel quadAt 1 0.2 0.375 := by
  refine panel_point (r:=2.606) node3750.2.1 node2000.2.1 node3750.2.2 node2000.2.2
    node2000.1 node3750.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma quadAt_100_2460_2460 : Panel quadAt 1 0.246 0.246 := by
  refine panel_point (r:=2.963) node2460.2.1 node2460.2.1 node2460.2.2 node2460.2.2
    node2460.1 node2460.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

lemma quadAt_100_2800_2800 : Panel quadAt 1 0.28 0.28 := by
  refine panel_point (r:=2.617) node2800.2.1 node2800.2.1 node2800.2.2 node2800.2.2
    node2800.1 node2800.1 ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Side,blend,mix,cut,adj,band,max_def]

end

section

variable {c d : ℝ}

lemma first_panel (l : 0.17 ≤ c) (h : c ≤ 0.2) (e : c ≤ d) (g : c+d ≤ 0.5) :
    Panel flat 0.5 c d := by
  apply (panel_chord joint_flat (by norm_num [OK] : OK 0.5)).strip l h
    flat_50_1700_1700 flat_50_1700_3300 flat_50_2000_2000 flat_50_2000_3000
  all_goals intro t _ m; unfold mix at *; linarith

lemma second_panel (l : 0.17 ≤ c) (h : c ≤ 0.2) (e : 0.5 ≤ c+d) (g : d ≤ 0.375) :
    Panel quadAt 0.25 c d := by
  apply (panel_chord joint_quad (by norm_num [OK] : OK 0.25)).strip l h
    quadAt_25_1700_3300 quadAt_25_1700_3750 quadAt_25_2000_3000 quadAt_25_2000_3750
  all_goals intro t _ m; unfold mix at *; linarith

lemma third_panel (l : 0.17 ≤ c) (h : c ≤ 0.2) (e : 0.375 ≤ d) (g : d ≤ -1.5*c+0.675) :
    Panel geoAt 0 c d := by
  apply (panel_chord joint_geo zero_ok).strip l h
    geoAt_0_1700_3750 geoAt_0_1700_4200 geoAt_0_2000_3750 geoAt_0_2000_3750
  all_goals intro t _ m; unfold mix at *; linarith

lemma fourth_panel (l : 0.2 ≤ c) (e : c ≤ d) (g : c+d ≤ 0.492) : Panel flat 1 c d := by
  have h : c ≤ 0.246 := by linarith
  apply (panel_chord joint_flat one_ok).strip l h
    flat_100_2000_2000 flat_100_2000_2920 flat_100_2460_2460 flat_100_2460_2460
  all_goals intro t _ m; unfold mix at *; linarith

lemma fifth_panel (l : 0.2 ≤ c) (h : c ≤ 0.28) (e : 0.492 ≤ c+d)
    (m : c ≤ d) (g : d ≤ -1.1875*c+0.6125) : Panel quadAt 1 c d := by
  have q := panel_chord joint_quad one_ok
  obtain ⟨t,p,f⟩ := between l h
  have top := q quadAt_100_2000_3750 quadAt_100_2800_2800 p
  rw [← f] at top
  have r : d ≤ mix t 0.375 0.28 := by unfold mix at *; linarith
  rcases le_total c 0.246 with a|a
  · obtain ⟨s,k,i⟩ := between l a
    have bot := q quadAt_100_2000_2920 quadAt_100_2460_2460 k
    rw [← i] at bot
    exact q.slice (by unfold mix at *; linarith) r bot top
  · obtain ⟨s,k,i⟩ := between a h
    have bot := q quadAt_100_2460_2460 quadAt_100_2800_2800 k
    rw [← i] at bot
    exact q.slice m r bot top

theorem weak_large : Weak 0.17 0.28 := by
  intro a b c d u v i j z A C ac l r f p q k
  have flatBound : ∀ {x}, flat c d x → a ≤ x := fun h => ac.trans_eq (Eq.symm h)
  have quadBound (e : d ≤ 0.375) : ∀ {x}, quadAt c d x → a ≤ x :=
    fun h => p.symm.quad A.ao e (by linarith) h
  have geoBound : ∀ {x}, geoAt c d x → a ≤ x :=
    fun h => (p.symm.geo A.ao).trans (geo_bound h)
  rcases le_total c 0.2 with m|m
  · have hi := node1700.1.linear (r:=-1.5) (s:=0.675) node2000.1 l m
      (by norm_num) (by norm_num) f
    rcases le_total (c+d) 0.5 with n|n
    · exact (first_panel l m C.ab n).pay (by norm_num [OK]) A C l r q k flatBound
    rcases le_total d 0.375 with g|g
    · exact (second_panel l m n g).pay (by norm_num [OK]) A C l r q k (quadBound g)
    · exact (third_panel l m g hi).pay zero_ok A C l r q k geoBound
  · have hi := node2000.1.linear (r:=-1.1875) (s:=0.6125) node2800.1 m r
      (by norm_num) (by norm_num) f
    rcases le_total (c+d) 0.492 with n|n
    · exact (fourth_panel m C.ab n).pay one_ok A C l r q k flatBound
    · exact (fifth_panel m r n C.ab hi).pay one_ok A C l r q k (quadBound (by linarith))

end

/-! ## The three slabs for c at most 0.17, inequality (18) -/

/- Start with the sixteen corners of a slab, keeping coincident corners.
For each cut, keep the points on the chosen side and intersect every segment
between opposite sides with the cutting plane. Some resulting points can
be redundant. gen5_cut proves coverage, so the calculation does not depend
on a list of edges or on nondegeneracy of the polytope. -/

section

/- Homogeneous coordinates for the small-density polytopes.
   A ray through (a,b,c,d,1) represents the point (a,b,c,d). -/
abbrev V5 := ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Form := V5 →ₗ[ℝ] ℝ

structure Cone5 (P : V5 → Prop) : Prop where
  zero : P 0
  add : ∀ ⦃x y⦄, P x → P y → P (x+y)
  scale : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃x⦄, P x → P (t • x)

def Gen5 (S : V5 → Prop) (x : V5) :=
  ∀ P, Cone5 P → (∀ y, S y → P y) → P x

variable {S T P : V5 → Prop} {x y z : V5} {L : Form}

lemma gen5_cone (S : V5 → Prop) : Cone5 (Gen5 S) :=
  ⟨fun _ c _ => c.zero,
    fun _ _ f g _ c h => c.add (f _ c h) (g _ c h),
    fun _ t _ f _ c h => c.scale t (f _ c h)⟩

lemma gen5_self (e : S x) : Gen5 S x := fun _ _ h => h _ e

lemma gen5_split (h : Gen5 S z) (L : Form) :
    ∃ x y, Gen5 (fun v => S v ∧ 0 ≤ L v) x ∧ Gen5 (fun v => S v ∧ L v < 0) y ∧ z = x+y := by
  let A v := S v ∧ 0 ≤ L v
  let B v := S v ∧ L v < 0
  have a := gen5_cone A
  have b := gen5_cone B
  refine h (fun z => ∃ x y, Gen5 A x ∧ Gen5 B y ∧ z = x+y) ?_ ?_
  · refine ⟨⟨0,0,a.zero,b.zero,(zero_add _).symm⟩,?_,?_⟩
    · rintro _ _ ⟨x,y,p,q,rfl⟩ ⟨u,v,f,g,rfl⟩
      exact ⟨x+u,y+v,a.add p f,b.add q g,by abel⟩
    · rintro t e _ ⟨x,y,p,q,rfl⟩
      exact ⟨t • x,t • y,a.scale e p,b.scale e q,smul_add _ _ _⟩
  · intro v p
    rcases le_or_gt 0 (L v) with q|q
    · exact ⟨v,0,gen5_self ⟨p,q⟩,b.zero,(add_zero _).symm⟩
    · exact ⟨0,v,a.zero,gen5_self ⟨p,q⟩,(zero_add _).symm⟩

lemma gen5_neg (h : Gen5 (fun v => S v ∧ L v < 0) y) : y = 0 ∨ L y < 0 := by
  refine h (fun v => v = 0 ∨ L v < 0) ⟨.inl rfl,?_,?_⟩ fun _ w => .inr w.2
  · rintro a b (rfl|p) q
    · rwa [zero_add]
    rcases q with rfl|q
    · rw [add_zero]; exact .inr p
    · exact .inr (by rw [map_add]; exact add_neg p q)
  · intro t e x k
    rcases e.eq_or_lt with rfl|p
    · exact .inl (zero_smul _ _)
    rcases k with rfl|k
    · exact .inl (smul_zero _)
    · exact .inr (by rw [map_smul,smul_eq_mul]; exact mul_neg_of_pos_of_neg p k)

/-- Intersection with L = 0, without division by the distances. -/
def hit (L : Form) (x y : V5) := (-L y) • x + L x • y

lemma hit_left (p : Cone5 P) (L : Form) (y : V5) : Cone5 (fun x => P (hit L x y)) := by
  refine ⟨by simpa [hit] using p.zero,?_,?_⟩
  · intro a b m n
    have e : hit L (a+b) y = hit L a y + hit L b y := by
      unfold hit; rw [map_add,smul_add,add_smul]; abel
    rw [e]; exact p.add m n
  · intro t g a m
    have e : hit L (t • a) y = t • hit L a y := by
      unfold hit; rw [map_smul,smul_eq_mul,smul_add,smul_comm (-L y) t,mul_smul]
    rw [e]; exact p.scale g m

lemma hit_right (p : Cone5 P) (L : Form) (x : V5) : Cone5 (fun y => P (hit L x y)) := by
  refine ⟨by simpa [hit] using p.zero,?_,?_⟩
  · intro a b m n
    have e : hit L x (a+b) = hit L x a + hit L x b := by
      unfold hit; rw [map_add,neg_add,add_smul,smul_add]; abel
    rw [e]; exact p.add m n
  · intro t g a m
    have e : hit L x (t • a) = t • hit L x a := by
      unfold hit; rw [map_smul,smul_eq_mul,← mul_neg,smul_add,smul_comm (L x) t,mul_smul]
    rw [e]; exact p.scale g m

lemma gen5_cut (h : Gen5 S z) (e : 0 ≤ L z) (p : Cone5 P)
    (a : ∀ x, S x → 0 ≤ L x → P x)
    (b : ∀ x y, S x → S y → 0 < L x → L y < 0 → P (hit L x y)) : P z := by
  obtain ⟨u,v,f,g,rfl⟩ := gen5_split h L
  have m := f P p (fun x i => a x i.1 i.2)
  rcases gen5_neg g with rfl|n
  · rwa [add_zero]
  have k : P (hit L u v) := by
    refine f _ (hit_left p L v) fun x i => g _ (hit_right p L x) fun y j => ?_
    rcases i.2.eq_or_lt with w|w
    · rw [hit,← w,zero_smul,add_zero]
      exact p.scale (neg_nonneg.mpr j.2.le) (a _ i.1 i.2)
    · exact b x y i.1 j.1 w j.2
  rw [map_add] at e
  have r : 0 < L u := by linarith
  have d : (L u + L v) • u + hit L u v = L u • (u+v) := by
    unfold hit; rw [add_smul,neg_smul,smul_add]; abel
  have q := p.add (p.scale e m) k
  rw [d] at q
  simpa only [inv_smul_smul₀ r.ne'] using p.scale (inv_pos.mpr r).le q

end

section

abbrev Region := ℝ → ℝ → ℝ → ℝ → Prop
def Conv4 (P : Region) :=
  ∀ ⦃a b c d e f g h t⦄, P a b c d → P e f g h → OK t →
    P (mix t a e) (mix t b f) (mix t c g) (mix t d h)

def pt4 (a b c d : ℝ) : V5 := (a,b,c,d,1)
def Rays (P : Region) (x : V5) :=
  x = 0 ∨ ∃ t a b c d : ℝ, 0 < t ∧ x = t • pt4 a b c d ∧ P a b c d

variable {P : Region}

lemma pt4_mix (a b c d e f g h t : ℝ) :
    pt4 (mix t a e) (mix t b f) (mix t c g) (mix t d h) =
    t • pt4 a b c d + (1-t) • pt4 e f g h := by
  simp [pt4,mix,Prod.smul_mk]

lemma Cone5.conv {S : V5 → Prop} (p : Cone5 S) : Conv4 (fun a b c d => S (pt4 a b c d)) := by
  intro a b c d e f g h t i j k
  rw [pt4_mix]
  exact p.add (p.scale k.1 i) (p.scale (sub_nonneg.mpr k.2) j)

lemma Conv4.rays (p : Conv4 P) : Cone5 (Rays P) := by
  refine ⟨.inl rfl,?_,?_⟩
  · rintro x y (rfl|⟨t,a,b,c,d,k,rfl,i⟩) j
    · rwa [zero_add]
    rcases j with rfl|⟨u,e,f,g,h,l,rfl,j⟩
    · rw [add_zero]; exact .inr ⟨t,a,b,c,d,k,rfl,i⟩
    have m := add_pos k l
    have r : OK (t/(t+u)) := ⟨div_nonneg k.le m.le,(div_le_one m).mpr (by linarith)⟩
    refine .inr ⟨t+u,_,_,_,_,m,?_,p i j r⟩
    rw [pt4_mix,smul_add,smul_smul,smul_smul,
      show (t+u)*(t/(t+u)) = t by field_simp,show (t+u)*(1-t/(t+u)) = u by field_simp; ring]
  · rintro t l v h
    rcases l.eq_or_lt with e|e
    · rw [← e,zero_smul]; exact .inl rfl
    rcases h with rfl|⟨q,a,b,c,d,m,rfl,h⟩
    · exact .inl (smul_zero _)
    · exact .inr ⟨t*q,a,b,c,d,mul_pos e m,smul_smul _ _ _,h⟩

lemma Rays.pt {a b c d : ℝ} (h : Rays P (pt4 a b c d)) : P a b c d := by
  rcases h with m|⟨t,e,f,g,l,_,m,p⟩
  · simp [pt4,Prod.ext_iff] at m
  · have q := congrArg (fun v : V5 => v.2.2.2.2) m
    simp [pt4,Prod.smul_mk] at q
    rw [← q,one_smul] at m
    simp only [pt4,Prod.mk.injEq] at m
    obtain ⟨rfl,rfl,rfl,rfl,_⟩ := m
    exact p

end

section

/- The clipping algorithm works with natural numbers only, including
   the fifth (scale) coordinate. No rounding of intersections is needed. -/
structure Dot where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  n : ℕ

def Dot.vec (p : Dot) : V5 := (p.a,p.b,p.c,p.d,p.n)
def Dot.combine (s t : ℕ) (p q : Dot) : Dot :=
  ⟨s*p.a+t*q.a,s*p.b+t*q.b,s*p.c+t*q.c,s*p.d+t*q.d,s*p.n+t*q.n⟩

abbrev Cut := Dot → ℕ × ℕ

def okSide (f : Cut) (p : Dot) := decide ((f p).2 ≤ (f p).1)
def strictSide (f : Cut) (p : Dot) := decide ((f p).2 < (f p).1)

def meetDot (f : Cut) (p q : Dot) :=
  Dot.combine ((f q).2-(f q).1) ((f p).1-(f p).2) p q

def clip (f : Cut) (s : List Dot) :=
  let left := s.filter (okSide f)
  let right := s.filter (fun p => !okSide f p)
  left ++ (s.filter (strictSide f)).flatMap fun p => right.map (meetDot f p)

def Holds (s : List Dot) := Gen5 (fun v => ∃ p ∈ s, p.vec = v)

def Matches (f : Cut) (L : Form) := ∀ p : Dot, L p.vec = (f p).1-(↑(f p).2 : ℝ)

variable {L : Form} {f : Cut} {x : V5} {s : List Dot} {p q : Dot}

lemma Dot.vec_combine (s t : ℕ) (p q : Dot) :
    (Dot.combine s t p q).vec = (s:ℝ) • p.vec + (t:ℝ) • q.vec := by
  simp [Dot.combine,Dot.vec,Prod.smul_mk]

lemma Matches.nonneg (m : Matches f L) : 0 ≤ L p.vec ↔ (f p).2 ≤ (f p).1 := by
  rw [m p,sub_nonneg]; norm_cast
lemma Matches.pos (m : Matches f L) : 0 < L p.vec ↔ (f p).2 < (f p).1 := by
  rw [m p,sub_pos]; norm_cast

lemma Matches.meet (m : Matches f L) (a : 0 < L p.vec) (b : L q.vec < 0) :
    (meetDot f p q).vec = hit L p.vec q.vec := by
  have h := (m.pos.mp a).le
  have k := (lt_of_not_ge (mt m.nonneg.mpr b.not_ge)).le
  rw [meetDot,Dot.vec_combine,Nat.cast_sub k,Nat.cast_sub h,hit,m p,m q,neg_sub]

lemma Holds.clip (h : Holds s x) (m : Matches f L) (e : 0 ≤ L x) : Holds (BM.clip f s) x := by
  refine gen5_cut h e (gen5_cone _) ?_ ?_
  · rintro _ ⟨p,i,rfl⟩ k
    exact gen5_self ⟨p,List.mem_append_left _ (List.mem_filter.mpr
      ⟨i,decide_eq_true (m.nonneg.mp k)⟩),rfl⟩
  · rintro _ _ ⟨p,i,rfl⟩ ⟨q,j,rfl⟩ k l
    refine gen5_self ⟨meetDot f p q,List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨p,List.mem_filter.mpr ⟨i,decide_eq_true (m.pos.mp k)⟩,List.mem_map.mpr
        ⟨q,List.mem_filter.mpr ⟨j,?_⟩,rfl⟩⟩),m.meet k l⟩
    simpa [okSide] using (mt m.nonneg.mpr l.not_ge)

lemma Holds.of_mem (m : p ∈ s) : Holds s p.vec := gen5_self ⟨p,m,rfl⟩

lemma Holds.finish {P : Region} {a b c d : ℝ} (h : Holds s (pt4 a b c d))
    (k : Conv4 P) (e : ∀ p ∈ s, Rays P p.vec) : P a b c d := by
  apply Rays.pt
  refine h _ k.rays ?_
  rintro _ ⟨p,m,rfl⟩
  exact e _ m

end

section

def sumCut : Cut := fun p => (2*p.a+p.b+p.d,p.n)
def otherCut (high : Bool) : Cut := fun p =>
  if high then (4*p.d,p.n) else (p.d+2*p.c,2*p.a+p.b)

def sumForm : Form where
  toFun x := 2*x.1 + x.2.1 + x.2.2.2.1 - x.2.2.2.2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

def otherForm (high : Bool) : Form where
  toFun x := if high then 4*x.2.2.2.1 - x.2.2.2.2
    else x.2.2.2.1 + 2*x.2.2.1 - (2*x.1+x.2.1)
  map_add' := by intros; cases high <;> simp <;> ring
  map_smul' := by intros; cases high <;> simp <;> ring

lemma sum_matches : Matches sumCut sumForm := by
  intro p; simp [sumCut,sumForm,Dot.vec]
lemma other_matches (b : Bool) : Matches (otherCut b) (otherForm b) := by
  intro p; cases b <;> simp [otherCut,otherForm,Dot.vec]

def orient (f : Cut) (b : Bool) : Cut := if b then f else fun p => ((f p).2,(f p).1)

lemma clip_side {s : List Dot} {x : V5} (h : Holds s x) {f : Cut} {L : Form}
    (m : Matches f L) : ∃ b, Holds (clip (orient f b) s) x := by
  rcases le_total 0 (L x) with l|l
  · exact ⟨true,h.clip m l⟩
  · have e : Matches (orient f false) (-L) := by
      intro p; simp [orient,m p]
    exact ⟨false,h.clip e (by simpa using l)⟩

def slice4 (s : List Dot) (high l r : Bool) :=
  clip (orient (otherCut high) r) (clip (orient sumCut l) s)

lemma Holds.slice4 {s : List Dot} {x : V5} (h : Holds s x) (high : Bool) :
    ∃ l r, Holds (BM.slice4 s high l r) x := by
  obtain ⟨l,a⟩ := clip_side h sum_matches
  obtain ⟨r,b⟩ := clip_side a (other_matches high)
  exact ⟨l,r,b⟩

end

section

/-- Eight corners at a fixed value of c. -/
def corners (c b d : ℕ) : List Dot :=
  [⟨0,0,c,c,10000⟩, ⟨0,0,c,d,10000⟩, ⟨0,b,c,c,10000⟩, ⟨0,b,c,d,10000⟩,
   ⟨c,c,c,c,10000⟩, ⟨c,c,c,d,10000⟩, ⟨c,b,c,c,10000⟩, ⟨c,b,c,d,10000⟩]

def Frame (P : Region) (c b d : ℝ) :=
  P 0 0 c c ∧ P 0 0 c d ∧ P 0 b c c ∧ P 0 b c d ∧
  P c c c c ∧ P c c c d ∧ P c b c c ∧ P c b c d

variable {P : Region} {a b c d u v i j x y t : ℝ}

lemma Frame.chord (f : Frame P c u v) (g : Frame P d i j) (k : Conv4 P) (e : OK t) :
    Frame P (mix t c d) (mix t u i) (mix t v j) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅,f₆,f₇,f₈⟩ := f
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈⟩ := g
  exact ⟨by simpa only [mix_self] using k f₁ g₁ e,by simpa only [mix_self] using k f₂ g₂ e,
    by simpa only [mix_self] using k f₃ g₃ e,by simpa only [mix_self] using k f₄ g₄ e,
    k f₅ g₅ e,k f₆ g₆ e,k f₇ g₇ e,k f₈ g₈ e⟩

lemma Frame.inside (f : Frame P c u v) (k : Conv4 P) (p : 0 ≤ a) (q : a ≤ c)
    (r : a ≤ b) (s : b ≤ u) (l : c ≤ d) (h : d ≤ v) : P a b c d := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈⟩ := f
  obtain ⟨t,j,m⟩ := between p q
  have i₁ : P a a c c := by simpa only [mix_self,← m] using k e₁ e₅ j
  have i₂ : P a a c v := by simpa only [mix_self,← m] using k e₂ e₆ j
  have i₃ : P a u c c := by simpa only [mix_self,← m] using k e₃ e₇ j
  have i₄ : P a u c v := by simpa only [mix_self,← m] using k e₄ e₈ j
  obtain ⟨w,g,n⟩ := between r s
  have y₁ : P a b c c := by simpa only [mix_self,← n] using k i₁ i₃ g
  have y₂ : P a b c v := by simpa only [mix_self,← n] using k i₂ i₄ g
  obtain ⟨z,o,i⟩ := between l h
  simpa only [mix_self,← i] using k y₁ y₂ o

def inside (s : List Dot) : Region := fun a b c d => Holds s (pt4 a b c d)

lemma inside_conv (s : List Dot) : Conv4 (inside s) :=
  (gen5_cone (fun v => ∃ p ∈ s, p.vec = v)).conv

lemma inside_dot {s : List Dot} (a b c d : ℕ) (e : (⟨a,b,c,d,10000⟩ : Dot) ∈ s) :
    inside s (a/10000) (b/10000) (c/10000) (d/10000) := by
  have k : Cone5 (Holds s) := gen5_cone _
  have h := k.scale (by norm_num : (0:ℝ) ≤ 1/10000) (Holds.of_mem e)
  unfold inside
  convert h using 1
  simp [pt4,Dot.vec,Prod.smul_mk,div_eq_mul_inv,mul_comm]

lemma inside_frame {s : List Dot} (c b d : ℕ) (e : ∀ p ∈ corners c b d, p ∈ s) :
    Frame (inside s) (c/10000) (b/10000) (d/10000) := by
  have g (x y z w : ℕ) (h : (⟨x,y,z,w,10000⟩ : Dot) ∈ corners c b d) :=
    inside_dot x y z w (e _ h)
  exact ⟨by simpa using g 0 0 c c (by simp [corners]),
    by simpa using g 0 0 c d (by simp [corners]),
    by simpa using g 0 b c c (by simp [corners]),
    by simpa using g 0 b c d (by simp [corners]),
    g c c c c (by simp [corners]),g c c c d (by simp [corners]),
    g c b c c (by simp [corners]),g c b c d (by simp [corners])⟩

end

section

def slab1 := corners 0 10000 10000 ++ corners 625 5625 6835
def slab2 := corners 625 5625 6835 ++ corners 1250 4180 5000
def slab3 := corners 1250 4180 5000 ++ corners 1700 3460 4200

variable {a b c d u v i j l r x y m n : ℝ} {s : List Dot}

def Edge (c b d : ℝ) := Geo c b ∧ Phi c d

lemma slab_inside (A : Size a b u v) (C : Size c d i j) (ac : a ≤ c)
    (f : Fit c d) (q : Usual b c) (p : l ≤ c) (h : c ≤ r)
    (g : Edge l x y) (k : Edge r m n)
    (e₁ : Frame (inside s) l x y) (e₂ : Frame (inside s) r m n) : inside s a b c d := by
  obtain ⟨t,e,w⟩ := between p h
  have E := e₁.chord e₂ (inside_conv s) e
  have F := g.1.chord k.1 e
  have G := g.2.chord k.2 e
  rw [← w] at E F G
  exact E.inside (inside_conv s) A.ao.1 ac A.ab
    ((q.symm.geo A.bo).trans (geo_bound F)) C.ab (G.compare f)

lemma slab_cases (A : Size a b u v) (C : Size c d i j) (ac : a ≤ c) (r : c ≤ 0.17)
    (f : Fit c d) (q : Usual b c) :
    inside slab1 a b c d ∨ inside slab2 a b c d ∨ 0.125 ≤ c ∧ inside slab3 a b c d := by
  have e₁ : Edge 0 1 1 := ⟨by apply Curve.test <;> norm_num [OK],Phi.zero⟩
  have e₂ : Edge 0.0625 0.5625 0.6835 :=
    ⟨by apply Curve.test <;> norm_num [OK],by apply Phi.test <;> norm_num [OK]⟩
  have e₃ : Edge 0.125 0.418 0.5 :=
    ⟨by apply Curve.test <;> norm_num [OK],by apply Phi.test <;> norm_num [OK]⟩
  have e₄ : Edge 0.17 0.346 0.42 :=
    ⟨by apply Curve.test <;> norm_num [OK],by apply Phi.test <;> norm_num [OK]⟩
  rcases le_total c 0.0625 with h|h
  · left
    apply slab_inside A C ac f q C.ao.1 h e₁ e₂
    · convert inside_frame (s:=slab1) 0 10000 10000 (fun _ h => List.mem_append_left _ h) using 1 <;> norm_num
    · convert inside_frame (s:=slab1) 625 5625 6835 (fun _ h => List.mem_append_right _ h) using 1 <;> norm_num
  rcases le_total c 0.125 with l|l
  · right; left
    apply slab_inside A C ac f q h l e₂ e₃
    · convert inside_frame (s:=slab2) 625 5625 6835 (fun _ h => List.mem_append_left _ h) using 1 <;> norm_num
    · convert inside_frame (s:=slab2) 1250 4180 5000 (fun _ h => List.mem_append_right _ h) using 1 <;> norm_num
  · right; right; refine ⟨l,?_⟩
    apply slab_inside A C ac f q l r e₃ e₄
    · convert inside_frame (s:=slab3) 1250 4180 5000 (fun _ h => List.mem_append_left _ h) using 1 <;> norm_num
    · convert inside_frame (s:=slab3) 1700 3460 4200 (fun _ h => List.mem_append_right _ h) using 1 <;> norm_num

end

/-! ## Integer verification of the clipped regions -/

section

/- Common denominator for the affine pieces of the interpolant in (18).
   The scale is a multiple of all slopes' and intercepts' denominators. -/
def scaleP : ℕ := 40710852000
def profile (n a : ℕ) : ℕ :=
  if 10000*a ≤ 625*n then 40710852000*n - 226026650304*a else
  if 10000*a ≤ 1250*n then 32812946712*n - 99660165696*a else
  if 10000*a ≤ 1700*n then 29402282000*n - 72374848000*a else
  if 10000*a ≤ 2500*n then 26614719495*n - 55977421500*a else
  if 10000*a ≤ 3150*n then 22641496920*n - 40084531200*a else
  if 10000*a ≤ 3750*n then 19846540350*n - 31211653200*a else
  if 10000*a ≤ 4180*n then 18438228900*n - 27456156000*a else
  if 10000*a ≤ 5625*n then 15676213644*n - 20848464000*a else
  9026177472*n - 9026177472*a

def theta (high r : Bool) : ℕ := if r then 1 else if high then 3 else 5
def rate (high : Bool) : ℕ := if high then 7 else 5

/-- Twenty times the positive part, in units of 1/(scaleP*n). -/
def pos20 (n a b γ : ℕ) :=
  20*profile n b + γ*profile n a - γ*(scaleP*n)

def vertexTest (high l r : Bool) (p : Dot) : Bool :=
  let θ := theta high r
  let fee := θ * pos20 p.n p.a p.b 5 + (6-θ) * pos20 p.n p.c p.d (rate high)
  let left := if l then 7*p.c+p.b+p.d else 7*(p.a+p.c)+5*(p.b+p.d)
  let right := if l then p.a+2*p.n else 6*p.n
  decide (0 < p.n ∧ p.a ≤ p.n ∧ p.b ≤ p.n ∧ p.c ≤ p.n ∧ p.d ≤ p.n ∧
    20*scaleP*left + fee ≤ 20*scaleP*right)

def scan (s : List Dot) (high l r : Bool) :=
  (slice4 s high l r).all (vertexTest high l r)

end

section

def Checked (s : List Dot) (high : Bool) := ∀ l r, scan s high l r = true

theorem scan₁ : Checked slab1 false := by
  intro l r; cases l <;> cases r <;> decide +kernel

theorem scan₂ : Checked slab2 false := by
  intro l r; cases l <;> cases r <;> decide +kernel

theorem scan₃ : Checked slab3 true := by
  intro l r; cases l <;> cases r <;> decide +kernel

end

/-! ## Soundness of the integer tests -/

section

lemma scaleP_pos : 0 < (scaleP : ℝ) := by norm_num [scaleP]

lemma phi_piece {n a C M : ℕ} {x y u v : ℝ}
    (h : 0 < n) (l : x ≤ (a:ℝ)/n) (r : (a:ℝ)/n ≤ y)
    (p : Phi x u) (q : Phi y v)
    (f : (scaleP:ℝ)*u = C-(M:ℝ)*x) (g : (scaleP:ℝ)*v = C-(M:ℝ)*y) :
    Phi ((a:ℝ)/n) ((↑(C*n-M*a : ℕ) : ℝ)/((scaleP:ℝ)*n)) := by
  obtain ⟨t,i,e⟩ := between l r
  have k := p.chord q i
  rw [← e] at k
  have j : (scaleP:ℝ)*mix t u v = C-(M:ℝ)*((a:ℝ)/n) := by
    rw [e]
    unfold mix
    linear_combination t*f+(1-t)*g
  have hn : 0 < (n:ℝ) := by exact_mod_cast h
  have hs := scaleP_pos
  have z : mix t u v*((scaleP:ℝ)*n) = (C:ℝ)*n-M*a := by
    field_simp at j
    linarith only [j]
  have m : M*a ≤ C*n := by
    have d := (mul_nonneg k.snd.1 (mul_nonneg hs.le hn.le)).trans_eq z
    exact_mod_cast sub_nonneg.mp d
  rw [Nat.cast_sub m,Nat.cast_mul,Nat.cast_mul,← z,mul_div_cancel_right₀ _
    (mul_pos hs hn).ne']
  exact k

lemma frac_test {n a t : ℕ} (h : 0 < n) :
    10000*a ≤ t*n ↔ (a:ℝ) / n ≤ (t:ℝ)/10000 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 10000),mul_comm (a:ℝ)]
  norm_cast

theorem profile_phi {n a : ℕ} (h : 0 < n) (e : a ≤ n) :
    Phi ((a:ℝ)/n) ((profile n a:ℝ)/((scaleP:ℝ)*n)) := by
  have knot₀ := Phi.zero
  have p1 : Phi (625/10000) 0.653 := by apply Phi.test <;> norm_num [OK]
  have p2 : Phi (1250/10000) 0.5 := by apply Phi.test <;> norm_num [OK]
  have p3 : Phi (1700/10000) 0.42 := by apply Phi.test <;> norm_num [OK]
  have p4 : Phi (2500/10000) 0.31 := by apply Phi.test <;> norm_num [OK]
  have p5 : Phi (3150/10000) 0.246 := by apply Phi.test <;> norm_num [OK]
  have p6 : Phi (3750/10000) 0.2 := by apply Phi.test <;> norm_num [OK]
  have p7 : Phi (4180/10000) 0.171 := by apply Phi.test <;> norm_num [OK]
  have p8 : Phi (5625/10000) 0.097 := by apply Phi.test <;> norm_num [OK]
  have p9 := Phi.zero.symm
  have l0 : (0:ℝ) ≤ (a:ℝ)/n := by positivity
  have r : (a:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast e)
  unfold profile
  split
  · next g => apply phi_piece h l0 ((frac_test h).mp g) knot₀ p1 <;> norm_num [scaleP]
  rename_i ng1
  have l1 := le_of_not_ge (mt (frac_test h).mpr ng1)
  split
  · next g => apply phi_piece h l1 ((frac_test h).mp g) p1 p2 <;> norm_num [scaleP]
  rename_i ng2
  have l2 := le_of_not_ge (mt (frac_test h).mpr ng2)
  split
  · next g => apply phi_piece h l2 ((frac_test h).mp g) p2 p3 <;> norm_num [scaleP]
  rename_i ng3
  have l3 := le_of_not_ge (mt (frac_test h).mpr ng3)
  split
  · next g => apply phi_piece h l3 ((frac_test h).mp g) p3 p4 <;> norm_num [scaleP]
  rename_i ng4
  have l4 := le_of_not_ge (mt (frac_test h).mpr ng4)
  split
  · next g => apply phi_piece h l4 ((frac_test h).mp g) p4 p5 <;> norm_num [scaleP]
  rename_i ng5
  have l5 := le_of_not_ge (mt (frac_test h).mpr ng5)
  split
  · next g => apply phi_piece h l5 ((frac_test h).mp g) p5 p6 <;> norm_num [scaleP]
  rename_i ng6
  have l6 := le_of_not_ge (mt (frac_test h).mpr ng6)
  split
  · next g => apply phi_piece h l6 ((frac_test h).mp g) p6 p7 <;> norm_num [scaleP]
  rename_i ng7
  have l7 := le_of_not_ge (mt (frac_test h).mpr ng7)
  split
  · next g => apply phi_piece h l7 ((frac_test h).mp g) p7 p8 <;> norm_num [scaleP]
  rename_i ng8
  have l8 := le_of_not_ge (mt (frac_test h).mpr ng8)
  apply phi_piece h l8 r p8 p9 <;> norm_num [scaleP]

end

section

def shadow (γ : ℕ) (u v : ℝ) := max 0 (v-(γ:ℝ)/20*(1-u))

def branch (l : Bool) (a b c d : ℝ) :=
  if l then 7*c-a+b+d-2 else 7*(a+c)+5*(b+d)-6

def Pass (high l r : Bool) : Region := fun a b c d =>
  ∃ u v i j, Phi a u ∧ Phi b v ∧ Phi c i ∧ Phi d j ∧
    branch l a b c d + theta high r * shadow 5 u v + (6-(theta high r:ℝ))*shadow (rate high) i j ≤ 0

lemma theta_range (h r : Bool) : 1 ≤ theta h r ∧ theta h r ≤ 5 := by
  cases h <;> cases r <;> decide

lemma theta_ok (h r : Bool) : 1 ≤ (theta h r : ℝ) ∧ (theta h r : ℝ) ≤ 5 := by
  exact_mod_cast theta_range h r

lemma sub_pos_part (x y : ℕ) : (↑(x-y:ℕ) : ℝ) = max 0 ((x:ℝ)-y) := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]

lemma shadow_scale {n : ℕ} (h : 0 < n) (a b γ : ℕ) :
    shadow γ ((profile n a : ℝ)/((scaleP:ℝ)*n)) ((profile n b : ℝ)/((scaleP:ℝ)*n)) =
      (pos20 n a b γ : ℝ)/(20*(scaleP:ℝ)*n) := by
  have s := scaleP_pos
  have p : 0 < (20:ℝ)*scaleP*n := by positivity
  apply (eq_div_iff p.ne').mpr
  rw [shadow,pos20,sub_pos_part,max_mul_of_nonneg _ _ p.le,zero_mul]
  push_cast
  congr 1
  field_simp
  ring

lemma Dot.normalize (p : Dot) (h : 0 < p.n) :
    p.vec = (p.n:ℝ) • pt4 (p.a/p.n) (p.b/p.n) (p.c/p.n) (p.d/p.n) := by
  have j : (p.n:ℝ) ≠ 0 := by positivity
  simp [Dot.vec,pt4,Prod.smul_mk,mul_div_cancel₀ _ j]

lemma vertex_sound {p : Dot} {high l r : Bool} (e : vertexTest high l r p = true) :
    Rays (Pass high l r) p.vec := by
  simp only [vertexTest,decide_eq_true_eq] at e
  obtain ⟨h,a,b,c,d,m⟩ := e
  refine .inr ⟨_,_,_,_,_,by exact_mod_cast h,p.normalize h,
    _,_,_,_,profile_phi h a,profile_phi h b,profile_phi h c,profile_phi h d,?_⟩
  rw [shadow_scale h,shadow_scale h]
  have t : theta high r ≤ 6 := (theta_range high r).2.trans (by decide)
  have k := (Nat.cast_le (α:=ℝ)).mpr m
  have s := scaleP_pos
  have n : 0 < (p.n : ℝ) := by exact_mod_cast h
  cases l <;> simp only [branch,Bool.false_eq_true,if_false,if_true] at k ⊢
  all_goals
    push_cast [Nat.cast_sub t] at k
    field_simp
    linarith only [k]

end

section

variable {a b c d u v i j z t : ℝ} {high l r : Bool}

lemma shadow_chord (p : OK t) (g : ℕ) (x y w s : ℝ) :
    shadow g (mix t x w) (mix t y s) ≤ mix t (shadow g x y) (shadow g w s) := by
  unfold shadow
  apply max_le (mix_zero p (le_max_left _ _) (le_max_left _ _))
  have m := mix_mono p (le_max_right 0 (y-(g:ℝ)/20*(1-x))) (le_max_right 0 (s-(g:ℝ)/20*(1-w)))
  unfold mix at *
  linarith only [m]

lemma branch_chord (l : Bool) (a b c d e f g h t : ℝ) :
    branch l (mix t a e) (mix t b f) (mix t c g) (mix t d h) =
      mix t (branch l a b c d) (branch l e f g h) := by
  unfold branch mix; split <;> ring

lemma pass_chord (high l r : Bool) : Conv4 (Pass high l r) := by
  rintro a b c d e f g h t ⟨u,v,i,j,A,B,C,D,s⟩ ⟨w,x,y,z,E,F,G,H,q⟩ k
  refine ⟨_,_,_,_,A.chord E k,B.chord F k,C.chord G k,D.chord H k,?_⟩
  rw [branch_chord]
  have n := mix_hi k s q
  have m := mul_le_mul_of_nonneg_left (shadow_chord k 5 u v w x)
    (Nat.cast_nonneg (α:=ℝ) (theta high r))
  have o := mul_le_mul_of_nonneg_left (shadow_chord k (rate high) i j y z)
    (by linarith only [(theta_ok high r).2] : 0 ≤ 6-(theta high r:ℝ))
  unfold mix at *
  linarith only [n,m,o]

lemma shadow_mono (g : ℕ) (p : i ≤ u) (q : j ≤ v) : shadow g i j ≤ shadow g u v :=
  max_le_max le_rfl (sub_le_sub q (mul_le_mul_of_nonneg_left
    (sub_le_sub_left p _) (by positivity)))

lemma shadow_bound (A : Size a b u v) (e : high = true → 0.125 ≤ a)
    {x y : ℝ} (f : Phi a x) (g : Phi b y) : H v u ≤ shadow (rate high) x y := by
  apply le_trans _ (shadow_mono _ (f.compare A.au) (g.compare A.bv))
  cases high
  · apply (H_lin v u A.uo.2).trans_eq; norm_num [shadow,rate]
  · have l : Phi 0.125 0.5 := by apply Phi.test <;> norm_num [OK]
    have m := l.bound A.au (e rfl)
    apply (H_small v u (by linarith)).trans_eq; norm_num [shadow,rate]

open Real

lemma Z.branch_le (k : Z a b c d z) (a₀ : 0 ≤ a) (e : a ≤ c) (l : Bool) :
    z ≤ branch l a b c d := by
  unfold branch; split
  · have h := sqrt_le_sqrt (mul_le_mul_of_nonneg_left e a₀)
    rw [sqrt_mul_self a₀] at h
    linarith only [k.root,h]
  · exact k.lin

lemma Pass.pay (p : Pass high l r a b c d) (A : Size a b u v) (C : Size c d i j)
    (ac : a ≤ c) (e : high = true → 0.125 ≤ c) (k : Z a b c d z) : Pay a b c d u v i j z := by
  obtain ⟨w,x,y,t,f,g,m,n,h⟩ := p
  have q : H v u ≤ shadow 5 w x := shadow_bound (high:=false) A (by simp) f g
  have a' := shadow_bound C e m n
  obtain ⟨l',r'⟩ := theta_ok high r
  apply Pay.plain
  linarith only [k.branch_le A.ao.1 ac l,h,
    linear_tally (x:=H v u) (y:=H j i) l' r',
    mul_le_mul_of_nonneg_left q (by linarith only [l'] : 0 ≤ (theta high r:ℝ)),
    mul_le_mul_of_nonneg_left a' (by linarith only [r'] : 0 ≤ 6-(theta high r:ℝ))]

lemma Checked.pay {s : List Dot} (f : Checked s high) (h : inside s a b c d)
    (A : Size a b u v) (C : Size c d i j) (ac : a ≤ c) (e : high = true → 0.125 ≤ c)
    (k : Z a b c d z) : Pay a b c d u v i j z := by
  obtain ⟨l,r,m⟩ := Holds.slice4 h high
  have n : Pass high l r a b c d :=
    m.finish (pass_chord _ _ _) fun _ i => vertex_sound (List.all_eq_true.mp (f l r) _ i)
  exact n.pay A C ac e k

theorem weak_small : Weak 0 0.17 := by
  intro a b c d u v i j z A C ac _ r f _ q k
  rcases slab_cases A C ac r f q with h|h|⟨l,h⟩
  · exact scan₁.pay h A C ac (by simp) k
  · exact scan₂.pay h A C ac (by simp) k
  · exact scan₃.pay h A C ac (fun _ => l) k

end

theorem section_rule [Fintype α] [DecidableEq α] {v : α → ℕ}
    (h : Low v) : Rule v :=
  rule_of_num (numerical weak_small weak_large) h

end BM
end

theorem OMA.proof : type_of% @OMA.S_arxiv_2304_14167.main :=
  BM.sharp (fun h => BM.section_rule h)

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_14167.main := OMA.proof

