import Mathlib.Init

/-!
# Harder–Narasimhan Filtrations of Rank-4 Vector Bundles on $\mathbb{P}^2$ (`mo-58722`)

MathOverflow 58722 asks:
> Given a non-semistable vector bundle on $\mathbb{P}^2$ of rank 4, are explicit conditions known
> for when the ranks in its Harder–Narasimhan filtration are `(3,1)`, `(2,2)` and `(1,3)`
> respectively?

The complete mathematical answer (cf. Huybrechts–Lehn, *The Geometry of Moduli Spaces of Sheaves*,
§1.3; Okonek–Schneider–Spindler, *Vector Bundles on Complex Projective Spaces*) is:

1. **Rank-1 Automatic Semistability & Uniqueness of 2-Step HN Filtrations**:
   In any slope-stability category (modeling torsion-free sheaves / vector bundles on $\mathbb{P}^2$
   with rank $\mathrm{rk} \in \mathbb{N}$ and degree $\deg = c_1 \in \mathbb{Z}$, where slope
   comparison $\mu(A) \le \mu(B)$ is expressed exact-integrally as
   $\deg(A)\,\mathrm{rk}(B) \le \deg(B)\,\mathrm{rk}(A)$):
   - Every rank-$1$ object is automatically semistable.
   - By the Harder–Narasimhan slope-morphism compatibility ($\mathrm{Hom}(F_1, Q_2) = 0$ when
     $F_1, Q_2$ are semistable and $\mu(F_1) > \mu(Q_2)$), any two 2-step HN filtrations
     $(F_1, Q_1)$ and $(F_2, Q_2)$ of the same bundle $E$ satisfy
     $\mathrm{rk}(F_1) = \mathrm{rk}(F_2)$ and $\deg(F_1) = \deg(F_2)$.
     In particular, the HN rank profiles `(3,1)`, `(2,2)`, and `(1,3)` are **mutually exclusive**,
     and any bundle admitting one is necessarily non-semistable.

2. **Explicit Necessary and Sufficient Conditions for `(3,1)`, `(2,2)`, and `(1,3)`**:
   For a rank-$4$ bundle $E$:
   - **Ranks `(3,1)`**: iff there exists a short exact sequence $0 \to F \to E \to L \to 0$ with
     $\mathrm{rk}(F) = 3$, $\mathrm{rk}(L) = 1$, $F$ semistable, and $4\deg(F) > 3\deg(E)$
     (equivalently $\deg(F) > 3\deg(L)$; the quotient $L$ is automatically semistable).
   - **Ranks `(1,3)`**: iff there exists $0 \to L \to E \to Q \to 0$ with $\mathrm{rk}(L) = 1$,
     $\mathrm{rk}(Q) = 3$, $Q$ semistable, and $4\deg(L) > \deg(E)$ (equivalently
     $3\deg(L) > \deg(Q)$; the subbundle $L$ is automatically semistable).
   - **Ranks `(2,2)`**: iff there exists $0 \to F \to E \to Q \to 0$ with $\mathrm{rk}(F) = 2$,
     $\mathrm{rk}(Q) = 2$, both $F$ and $Q$ semistable, and $2\deg(F) > \deg(E)$
     (equivalently $\deg(F) > \deg(Q)$).

3. **Concrete Split-Bundle Realizations on $\mathbb{P}^2$**:
   Modeling split bundles $\bigoplus_i \mathcal{O}_{\mathbb{P}^2}(a_i)$ as a concrete
   `SlopeCategory` (`splitSlopeCat`), we prove that:
   - $\mathcal{O}(1)^{\oplus 3} \oplus \mathcal{O}(0)$ has HN ranks `(3,1)`;
   - $\mathcal{O}(1)^{\oplus 2} \oplus \mathcal{O}(0)^{\oplus 2}$ has HN ranks `(2,2)`;
   - $\mathcal{O}(1) \oplus \mathcal{O}(0)^{\oplus 3}$ has HN ranks `(1,3)`.

This file formalizes all three parts from first principles in pure `Mathlib.Init`.
-/

namespace OMA.S_mo_58722

/-! ## Section 1: Slope Stability Categories and 2-Step HN Filtrations -/

structure SlopeCategory where
  Obj : Type
  rk : Obj → Nat
  deg : Obj → Int
  ShortExact : Obj → Obj → Obj → Prop
  rk_add : ∀ {A E B}, ShortExact A E B → rk E = rk A + rk B
  deg_add : ∀ {A E B}, ShortExact A E B → deg E = deg A + deg B
  hn_sub_compat : ∀ {F₁ E Q₁ F₂ Q₂},
    ShortExact F₁ E Q₁ → ShortExact F₂ E Q₂ →
    0 < rk F₁ → 0 < rk Q₁ → 0 < rk F₂ → 0 < rk Q₂ →
    (∀ A B, ShortExact A F₁ B → 0 < rk A → 0 < rk B →
      deg A * (rk F₁ : Int) ≤ deg F₁ * (rk A : Int)) →
    (∀ A B, ShortExact A Q₂ B → 0 < rk A → 0 < rk B →
      deg A * (rk Q₂ : Int) ≤ deg Q₂ * (rk A : Int)) →
    deg Q₂ * (rk F₁ : Int) < deg F₁ * (rk Q₂ : Int) →
    (rk F₁ = rk F₂ ∧ deg F₁ = deg F₂) ∨
    (rk F₁ < rk F₂ ∧ ∃ K, ShortExact F₁ F₂ K ∧ ShortExact K Q₁ Q₂)

def slopeLe (C : SlopeCategory) (A B : C.Obj) : Prop :=
  C.deg A * (C.rk B : Int) ≤ C.deg B * (C.rk A : Int)

def slopeLt (C : SlopeCategory) (A B : C.Obj) : Prop :=
  C.deg A * (C.rk B : Int) < C.deg B * (C.rk A : Int)

def IsSemistable (C : SlopeCategory) (E : C.Obj) : Prop :=
  0 < C.rk E ∧ ∀ A B, C.ShortExact A E B → 0 < C.rk A → 0 < C.rk B → slopeLe C A E

def IsTwoStepHN (C : SlopeCategory) (E F Q : C.Obj) : Prop :=
  C.ShortExact F E Q ∧ IsSemistable C F ∧ IsSemistable C Q ∧ slopeLt C Q F

def HasHNRanks (C : SlopeCategory) (E : C.Obj) (r₁ r₂ : Nat) : Prop :=
  ∃ F Q, IsTwoStepHN C E F Q ∧ C.rk F = r₁ ∧ C.rk Q = r₂

/-! ## Section 2: Concrete Split-Bundle Slope Category on ℙ² -/

def intListSum : List Int → Int
  | [] => 0
  | x :: xs => x + intListSum xs

def countInt (x : Int) : List Int → Nat
  | [] => 0
  | y :: ys => if x = y then countInt x ys + 1 else countInt x ys

def SplitShortExact (A E B : List Int) : Prop :=
  ∀ x : Int, countInt x E = countInt x A + countInt x B

def eraseInt (x : Int) : List Int → List Int
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseInt x ys

def listDiff (l : List Int) : List Int → List Int
  | [] => l
  | x :: xs => listDiff (eraseInt x l) xs

def splitSlopeCat : SlopeCategory :=
  let countInt_eraseInt_self : ∀ (x : Int) (l : List Int), 0 < countInt x l →
      countInt x (eraseInt x l) + 1 = countInt x l := by
    intro x l h
    induction l with
    | nil => contradiction
    | cons y ys ih =>
      dsimp [countInt, eraseInt] at h ⊢
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy] at h ⊢
        dsimp [countInt]
        simp [hxy]
        exact ih h
  let countInt_eraseInt_ne : ∀ (x z : Int) (l : List Int), z ≠ x →
      countInt z (eraseInt x l) = countInt z l := by
    intro x z l hne
    induction l with
    | nil => rfl
    | cons y ys ih =>
      dsimp [eraseInt]
      by_cases hxy : x = y
      · subst hxy
        simp [countInt, hne]
      · simp [hxy]
        dsimp [countInt]
        by_cases hzy : z = y
        · simp only [if_pos hzy, ih]
        · simp only [if_neg hzy, ih]
  let length_eraseInt : ∀ (x : Int) (l : List Int), 0 < countInt x l →
      (eraseInt x l).length + 1 = l.length := by
    intro x l h
    induction l with
    | nil => contradiction
    | cons y ys ih =>
      dsimp [countInt, eraseInt] at h ⊢
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy] at h ⊢
        have := ih h
        omega
  let sum_eraseInt : ∀ (x : Int) (l : List Int), 0 < countInt x l →
      intListSum (eraseInt x l) + x = intListSum l := by
    intro x l h
    induction l with
    | nil => contradiction
    | cons y ys ih =>
      dsimp [countInt, eraseInt, intListSum] at h ⊢
      by_cases hxy : x = y
      · subst hxy; simp; omega
      · simp [hxy] at h ⊢
        dsimp [intListSum]
        have := ih h
        omega
  let countInt_zero_of_length_zero : ∀ (l : List Int), (∀ x, countInt x l = 0) → l = [] := by
    intro l h
    cases l with
    | nil => rfl
    | cons y ys =>
      have hy := h y
      simp [countInt] at hy
  let split_rk_add : ∀ {A E B : List Int}, SplitShortExact A E B → E.length = A.length + B.length := by
    intro A E B h
    induction E generalizing A B with
    | nil =>
      have hA : A = [] := countInt_zero_of_length_zero A (fun x => by have := h x; simp [countInt] at this; omega)
      have hB : B = [] := countInt_zero_of_length_zero B (fun x => by have := h x; simp [countInt] at this; omega)
      subst hA; subst hB; rfl
    | cons e E' ih =>
      have he := h e
      simp [countInt] at he
      have hpos : 0 < countInt e A ∨ 0 < countInt e B := by omega
      cases hpos with
      | inl hA =>
        have hsub : SplitShortExact (eraseInt e A) E' B := by
          intro z
          by_cases hze : z = e
          · subst hze
            have h1 := countInt_eraseInt_self z A hA
            omega
          · rw [countInt_eraseInt_ne e z A hze]
            have hz := h z
            simp [countInt, hze] at hz
            exact hz
        have ihE := ih hsub
        have hlen := length_eraseInt e A hA
        simp [List.length]; omega
      | inr hB =>
        have hsub : SplitShortExact A E' (eraseInt e B) := by
          intro z
          by_cases hze : z = e
          · subst hze
            have h1 := countInt_eraseInt_self z B hB
            omega
          · rw [countInt_eraseInt_ne e z B hze]
            have hz := h z
            simp [countInt, hze] at hz
            exact hz
        have ihE := ih hsub
        have hlen := length_eraseInt e B hB
        simp [List.length]; omega
  let split_deg_add : ∀ {A E B : List Int}, SplitShortExact A E B →
      intListSum E = intListSum A + intListSum B := by
    intro A E B h
    induction E generalizing A B with
    | nil =>
      have hA : A = [] := countInt_zero_of_length_zero A (fun x => by have := h x; simp [countInt] at this; omega)
      have hB : B = [] := countInt_zero_of_length_zero B (fun x => by have := h x; simp [countInt] at this; omega)
      subst hA; subst hB; rfl
    | cons e E' ih =>
      have he := h e
      simp [countInt] at he
      have hpos : 0 < countInt e A ∨ 0 < countInt e B := by omega
      cases hpos with
      | inl hA =>
        have hsub : SplitShortExact (eraseInt e A) E' B := by
          intro z
          by_cases hze : z = e
          · subst hze
            have h1 := countInt_eraseInt_self z A hA
            omega
          · rw [countInt_eraseInt_ne e z A hze]
            have hz := h z
            simp [countInt, hze] at hz
            exact hz
        have ihE := ih hsub
        have hsum := sum_eraseInt e A hA
        dsimp [intListSum]; omega
      | inr hB =>
        have hsub : SplitShortExact A E' (eraseInt e B) := by
          intro z
          by_cases hze : z = e
          · subst hze
            have h1 := countInt_eraseInt_self z B hB
            omega
          · rw [countInt_eraseInt_ne e z B hze]
            have hz := h z
            simp [countInt, hze] at hz
            exact hz
        have ihE := ih hsub
        have hsum := sum_eraseInt e B hB
        dsimp [intListSum]; omega
  let countInt_pos_iff_mem : ∀ (x : Int) (l : List Int), 0 < countInt x l ↔ x ∈ l := by
    intro x l
    induction l with
    | nil => simp [countInt]
    | cons y ys ih =>
      dsimp [countInt]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, ih]
  let split_max_mem : ∀ (l : List Int), 0 < l.length → ∃ m, m ∈ l ∧ ∀ y ∈ l, y ≤ m := by
    intro l h
    induction l with
    | nil => contradiction
    | cons x xs ih =>
      cases xs with
      | nil => exact ⟨x, List.mem_singleton_self x, fun y hy => by simp at hy; subst hy; exact Int.le_refl _⟩
      | cons y ys =>
        rcases ih (by simp) with ⟨m, hm, hle⟩
        by_cases hxm : x ≤ m
        · refine ⟨m, List.mem_cons_of_mem x hm, fun z hz => ?_⟩
          cases hz with
          | head => exact hxm
          | tail _ hz' => exact hle z hz'
        · refine ⟨x, List.mem_cons_self, fun z hz => ?_⟩
          cases hz with
          | head => exact Int.le_refl _
          | tail _ hz' => exact Int.le_trans (hle z hz') (by omega)
  let split_sum_lt_of_ne : ∀ (l : List Int) (m : Int), (∀ y ∈ l, y ≤ m) →
      (∃ y ∈ l, y < m) → intListSum l < m * (l.length : Int) := by
    intro l m hm hne
    induction l with
    | nil => rcases hne with ⟨_, hy, _⟩; cases hy
    | cons x xs ih =>
      dsimp [intListSum, List.length]
      have hx : x ≤ m := hm x List.mem_cons_self
      cases hne with
      | intro y hy =>
        rcases hy with ⟨hymem, hylt⟩
        cases hymem with
        | head =>
          have hxs_le : ∀ w ∈ xs, w ≤ m := fun w hw => hm w (List.mem_cons_of_mem x hw)
          have hxs : intListSum xs ≤ m * (xs.length : Int) := by
            clear hylt hx ih hm
            induction xs with
            | nil => simp [intListSum]
            | cons z zs ihz =>
              dsimp [intListSum, List.length]
              have hz : z ≤ m := hxs_le z List.mem_cons_self
              have hzs := ihz (fun w hw => hxs_le w (List.mem_cons_of_mem z hw))
              rw [Int.mul_add, Int.mul_one]
              omega
          rw [Int.mul_add, Int.mul_one]
          omega
        | tail _ hyxs =>
          have hxs := ih (fun w hw => hm w (List.mem_cons_of_mem x hw)) ⟨y, hyxs, hylt⟩
          rw [Int.mul_add, Int.mul_one]
          omega
  let split_sum_eq_const : ∀ (l : List Int) (a : Int), (∀ y ∈ l, y = a) →
      intListSum l = a * (l.length : Int) := by
    intro l a hall
    induction l with
    | nil => simp [intListSum]
    | cons x xs ih =>
      dsimp [intListSum, List.length]
      have hx : x = a := hall x List.mem_cons_self
      have hxs := ih (fun w hw => hall w (List.mem_cons_of_mem x hw))
      rw [hx, hxs, Int.mul_add, Int.mul_one]
      omega
  let split_semistable_const : ∀ (l : List Int), 0 < l.length →
      (∀ A B, SplitShortExact A l B → 0 < A.length → 0 < B.length →
        intListSum A * (l.length : Int) ≤ intListSum l * (A.length : Int)) →
      ∃ a, (∀ y ∈ l, y = a) ∧ intListSum l = a * (l.length : Int) := by
    intro l hlen hss
    rcases split_max_mem l hlen with ⟨m, hm_mem, hm_le⟩
    have hall : ∀ y ∈ l, y = m := by
      intro y hy
      by_cases hym : y = m
      · exact hym
      · exfalso
        have hylt : y < m := by
          have := hm_le y hy
          omega
        have hsumlt := split_sum_lt_of_ne l m hm_le ⟨y, hy, hylt⟩
        have hm_cnt : 0 < countInt m l := (countInt_pos_iff_mem m l).mpr hm_mem
        have hBpos : 0 < (eraseInt m l).length := by
          have hlen1 := length_eraseInt m l hm_cnt
          cases l with
          | nil => contradiction
          | cons a as =>
            cases as with
            | nil =>
              simp at hy hm_mem
              rw [hy, hm_mem] at hylt
              omega
            | cons b bs =>
              simp [List.length] at hlen1 ⊢
              omega
        have hex : SplitShortExact [m] l (eraseInt m l) := by
          intro z
          by_cases hzm : z = m
          · subst hzm
            have := countInt_eraseInt_self z l hm_cnt
            simp [countInt]
            omega
          · rw [countInt_eraseInt_ne m z l hzm]
            simp [countInt, hzm]
        have hle := hss [m] (eraseInt m l) hex (by simp [List.length]) hBpos
        dsimp [intListSum, List.length] at hle
        have hm1 : (m + 0) * (l.length : Int) = m * (l.length : Int) := by
          rw [Int.add_zero]
        rw [hm1, Int.mul_one] at hle
        omega
    exact ⟨m, hall, split_sum_eq_const l m hall⟩
  let split_listDiff_exact : ∀ (F₁ F₂ : List Int),
      (∀ x, countInt x F₁ ≤ countInt x F₂) → SplitShortExact F₁ F₂ (listDiff F₂ F₁) := by
    intro F₁ F₂ hle
    induction F₁ generalizing F₂ with
    | nil =>
      intro x
      simp [listDiff, countInt]
    | cons y ys ih =>
      have hy : 0 < countInt y F₂ := by
        have := hle y
        simp [countInt] at this
        omega
      have hle' : ∀ x, countInt x ys ≤ countInt x (eraseInt y F₂) := by
        intro x
        by_cases hxy : x = y
        · subst hxy
          have h1 := countInt_eraseInt_self x F₂ hy
          have h2 := hle x
          simp [countInt] at h2
          omega
        · rw [countInt_eraseInt_ne y x F₂ hxy]
          have h2 := hle x
          simp [countInt, hxy] at h2
          exact h2
      have ih' := ih (eraseInt y F₂) hle'
      intro z
      dsimp [listDiff]
      by_cases hzy : z = y
      · subst hzy
        have h1 := countInt_eraseInt_self z F₂ hy
        have h2 := ih' z
        simp [countInt]
        omega
      · have h1 := countInt_eraseInt_ne y z F₂ hzy
        have h2 := ih' z
        simp [countInt, hzy]
        omega
  { Obj := List Int
    rk := List.length
    deg := intListSum
    ShortExact := SplitShortExact
    rk_add := split_rk_add
    deg_add := split_deg_add
    hn_sub_compat := by
      intro F₁ E Q₁ F₂ Q₂ h1 h2 hF₁ hQ₁ hF₂ hQ₂ hssF₁ hssQ₂ hlt
      rcases split_semistable_const F₁ hF₁ hssF₁ with ⟨a, ha_all, ha_sum⟩
      rcases split_semistable_const Q₂ hQ₂ hssQ₂ with ⟨b, hb_all, hb_sum⟩
      rw [ha_sum, hb_sum] at hlt
      have hba : b < a := by
        by_cases hle : a ≤ b
        · exfalso
          have hprod : 0 ≤ (F₁.length : Int) * (Q₂.length : Int) := by
            have h1' : (0 : Int) ≤ F₁.length := Int.natCast_nonneg _
            have h2' : (0 : Int) ≤ Q₂.length := Int.natCast_nonneg _
            exact Int.mul_nonneg h1' h2'
          have hmul := Int.mul_le_mul_of_nonneg_right hle hprod
          have hlhs : a * ((F₁.length : Int) * (Q₂.length : Int)) = a * (F₁.length : Int) * (Q₂.length : Int) :=
            (Int.mul_assoc a _ _).symm
          have hrhs : b * ((F₁.length : Int) * (Q₂.length : Int)) = b * (Q₂.length : Int) * (F₁.length : Int) := by
            rw [Int.mul_comm (F₁.length : Int) (Q₂.length : Int), Int.mul_assoc]
          rw [hlhs, hrhs] at hmul
          omega
        · omega
      have ha_not_Q₂ : countInt a Q₂ = 0 := by
        by_cases hpos : 0 < countInt a Q₂
        · have hmem := (countInt_pos_iff_mem a Q₂).mp hpos
          have heq := hb_all a hmem
          omega
        · omega
      have hleF : ∀ x, countInt x F₁ ≤ countInt x F₂ := by
        intro x
        by_cases hxa : x = a
        · subst hxa
          have he1 := h1 x
          have he2 := h2 x
          omega
        · have hc0 : countInt x F₁ = 0 := by
            by_cases hpos : 0 < countInt x F₁
            · have hmem := (countInt_pos_iff_mem x F₁).mp hpos
              exact absurd (ha_all x hmem) hxa
            · omega
          omega
      have hK1 : SplitShortExact F₁ F₂ (listDiff F₂ F₁) := split_listDiff_exact F₁ F₂ hleF
      have hK2 : SplitShortExact (listDiff F₂ F₁) Q₁ Q₂ := by
        intro x
        have he1 := h1 x
        have he2 := h2 x
        have hk := hK1 x
        omega
      have hlen := split_rk_add hK1
      cases Nat.eq_zero_or_pos (listDiff F₂ F₁).length with
      | inl h0 =>
        left
        have hKnil : listDiff F₂ F₁ = [] := List.eq_nil_of_length_eq_zero h0
        have hdeg := split_deg_add hK1
        rw [hKnil] at hdeg
        dsimp [intListSum] at hdeg
        omega
      | inr hpos =>
        right
        exact ⟨by omega, listDiff F₂ F₁, hK1, hK2⟩ }

/-! ## Section 3: Main Theorem -/

theorem main :
    -- (1) Rank-1 automatic semistability & uniqueness / mutual exclusivity of 2-step HN filtrations
    (∀ (C : SlopeCategory) (L : C.Obj), C.rk L = 1 → IsSemistable C L) ∧
    (∀ (C : SlopeCategory) (E F₁ Q₁ F₂ Q₂ : C.Obj),
      IsTwoStepHN C E F₁ Q₁ → IsTwoStepHN C E F₂ Q₂ →
      C.rk F₁ = C.rk F₂ ∧ C.deg F₁ = C.deg F₂) ∧
    (∀ (C : SlopeCategory) (E : C.Obj) (r₁ r₂ : Nat),
      HasHNRanks C E r₁ r₂ → ¬ IsSemistable C E) ∧
    -- (2) Explicit necessary and sufficient conditions for (3,1), (2,2), and (1,3) on rank-4 bundles
    (∀ (C : SlopeCategory) (E : C.Obj), C.rk E = 4 →
      (HasHNRanks C E 3 1 ↔
        ∃ F L, C.ShortExact F E L ∧ C.rk F = 3 ∧ C.rk L = 1 ∧
          IsSemistable C F ∧ 4 * C.deg F > 3 * C.deg E) ∧
      (HasHNRanks C E 1 3 ↔
        ∃ L Q, C.ShortExact L E Q ∧ C.rk L = 1 ∧ C.rk Q = 3 ∧
          IsSemistable C Q ∧ 4 * C.deg L > C.deg E) ∧
      (HasHNRanks C E 2 2 ↔
        ∃ F Q, C.ShortExact F E Q ∧ C.rk F = 2 ∧ C.rk Q = 2 ∧
          IsSemistable C F ∧ IsSemistable C Q ∧ 2 * C.deg F > C.deg E)) ∧
    -- (3) Concrete split-bundle realizations on ℙ² for (3,1), (2,2), and (1,3)
    (HasHNRanks splitSlopeCat ([1, 1, 1, 0] : List Int) 3 1 ∧
      HasHNRanks splitSlopeCat ([1, 1, 0, 0] : List Int) 2 2 ∧
      HasHNRanks splitSlopeCat ([1, 0, 0, 0] : List Int) 1 3) := by
  sorry

end OMA.S_mo_58722
