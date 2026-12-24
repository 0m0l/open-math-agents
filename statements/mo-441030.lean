import Mathlib.Init

/-!
# Simplicial Pullback Claim in Lurie's Higher Algebra, Lemma 2.2.2.7 (MathOverflow 441030)

MathOverflow 441030 asks about a claim in the proof of Lemma 2.2.2.7 of Jacob Lurie's
*Higher Algebra* (Section 2.2.2): given an inner fibration `q : X -> S` of simplicial sets,
a simplicial set `Y`, and a map `h : Delta^n x Y^triangleright -> X`, let
`B = (Delta^n x Y) cup (dDelta^n x Y^triangleright)` and `A = Y * Delta^n` (the full
simplicial subset of `Delta^n x Y^triangleright` spanned by `{0} x Y` and `Delta^n x {infty}`),
with `h_0 = h|_B`, `g_bar = h|_A`, and `g = h|_{A cap B}`. The proof claims that
`theta : X_{h/} -> X_{h_0/} x_{S_{qh_0/}} S_{qh/}` is a pullback of
`theta' : X_{g_bar/} -> X_{g/} x_{S_{qg/}} S_{qg_bar/}`.

We formalize simplicial sets, joins, right cones, slice simplicial sets, inner fibrations,
and pullback squares from first principles, and prove:
1. **Failure of the pushout decomposition (`n = 1, Y = Delta^0`)**: Inside
   `P = Delta^1 x (Delta^0)^triangleright`, the union `A cup B` is strictly smaller than `P`
   (missing the non-degenerate 2-simplex `((0, y), (1, y), (1, infty))`).
2. **Disproof of the claimed pullback property**: There exists an inner fibration
   `q : X -> S` (realized concretely by the Eilenberg-MacLane Kan complex `K(Z/2, 2) -> Delta^0`)
   and a map `h : P -> X` such that `theta` is **not** a pullback of `theta'` along *any*
   pair of horizontal morphisms in `SSet` (on 0-simplices, `theta` is bijective with fiber
   size 1 while `theta'` is 2-to-1 surjective with fiber size 2).
3. **Exact pushout criterion (converse)**: Whenever two simplicial subsets `A, B subset P`
   actually satisfy `A cup B = P`, the canonical restriction square from `theta` to `theta'`
   *is* a pullback square in `SSet` for every `q : X -> S` and every `h : P -> X`.
-/

namespace OMA.S_mo_441030

/-! ### 1. Simplex Category and Simplicial Sets -/

/-- Order-preserving map `[m] -> [n]` in the simplex category `Delta`. -/
structure MonoMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  monotone : ∀ {i j : Fin (m + 1)}, i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

def monoId (n : Nat) : MonoMap n n where
  toFun := fun i => i
  monotone := fun h => h

def monoComp {k m n : Nat} (g : MonoMap m n) (f : MonoMap k m) : MonoMap k n where
  toFun := fun i => g.toFun (f.toFun i)
  monotone := fun h => g.monotone (f.monotone h)

/-- A simplicial set: a contravariant functor `Delta^op -> Set`. -/
structure SSet where
  simplex : Nat → Type
  map : ∀ {m n : Nat}, MonoMap m n → simplex n → simplex m
  map_id : ∀ {n : Nat} (x : simplex n), map (monoId n) x = x
  map_comp : ∀ {k m n : Nat} (f : MonoMap k m) (g : MonoMap m n) (x : simplex n),
    map (monoComp g f) x = map f (map g x)

/-- Morphism of simplicial sets (natural transformation). -/
structure SSetHom (A B : SSet) where
  onSimplex : ∀ n : Nat, A.simplex n → B.simplex n
  natural : ∀ {m n : Nat} (f : MonoMap m n) (x : A.simplex n),
    onSimplex m (A.map f x) = B.map f (onSimplex n x)

def ssetId (A : SSet) : SSetHom A A where
  onSimplex := fun _ x => x
  natural := fun _ _ => rfl

def ssetComp {A B C : SSet} (f : SSetHom A B) (g : SSetHom B C) : SSetHom A C where
  onSimplex := fun n x => g.onSimplex n (f.onSimplex n x)
  natural := fun φ x => by rw [f.natural, g.natural]

/-! ### 2. Standard Simplices, Products, Subsets, Horns, and Inner Fibrations -/

/-- Standard `n`-simplex `Delta^n`. -/
def stdSimplex (n : Nat) : SSet where
  simplex := fun k => MonoMap k n
  map := fun f σ => monoComp σ f
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Terminal simplicial set `Delta^0`. -/
def ptSSet : SSet := stdSimplex 0

/-- Induced morphism `Delta^m -> Delta^n` from `phi : [m] -> [n]`. -/
def stdSimplexHom {m n : Nat} (φ : MonoMap m n) : SSetHom (stdSimplex m) (stdSimplex n) where
  onSimplex := fun _ σ => monoComp φ σ
  natural := fun _ _ => rfl

/-- Cartesian product `A x B` of simplicial sets. -/
def ssetProd (A B : SSet) : SSet where
  simplex := fun k => A.simplex k × B.simplex k
  map := fun f p => (A.map f p.1, B.map f p.2)
  map_id := fun p => by cases p; simp [A.map_id, B.map_id]
  map_comp := fun f g p => by cases p; simp [A.map_comp, B.map_comp]

/-- A simplicial subset of `P`. -/
structure SSetSub (P : SSet) where
  mem : ∀ {k : Nat}, P.simplex k → Prop
  mem_map : ∀ {m n : Nat} (f : MonoMap m n) {x : P.simplex n}, mem x → mem (P.map f x)

def SSetSub.toSSet {P : SSet} (S : SSetSub P) : SSet where
  simplex := fun k => { x : P.simplex k // S.mem x }
  map := fun f x => ⟨P.map f x.1, S.mem_map f x.2⟩
  map_id := fun x => Subtype.ext (P.map_id x.1)
  map_comp := fun f g x => Subtype.ext (P.map_comp f g x.1)

def SSetSub.incl {P : SSet} (S : SSetSub P) : SSetHom S.toSSet P where
  onSimplex := fun _ x => x.1
  natural := fun _ _ => rfl

/-- Restriction of a simplicial subset `B subset P` to `A subset P`, representing `A cap B subset A`. -/
def SSetSub.restrict {P : SSet} (A B : SSetSub P) : SSetSub A.toSSet where
  mem := fun x => B.mem x.1
  mem_map := fun f _ hx => B.mem_map f hx

/-- Canonical inclusion `A cap B -> B` from `(A.restrict B).toSSet` into `B.toSSet`. -/
def SSetSub.restrictToRight {P : SSet} (A B : SSetSub P) :
    SSetHom (A.restrict B).toSSet B.toSSet where
  onSimplex := fun _ x => ⟨x.1.1, x.2⟩
  natural := fun _ _ => rfl

/-- Boundary `dDelta^n subset Delta^n` (non-surjective monotone maps). -/
def boundarySub (n : Nat) : SSetSub (stdSimplex n) where
  mem := fun σ => ∃ j : Fin (n + 1), ∀ t, σ.toFun t ≠ j
  mem_map := fun f _ ⟨j, hj⟩ => ⟨j, fun t => hj (f.toFun t)⟩

/-- Horn `Lambda^n_i subset Delta^n` (missing some face `j != i`). -/
def hornSub (n : Nat) (i : Fin (n + 1)) : SSetSub (stdSimplex n) where
  mem := fun σ => ∃ j : Fin (n + 1), j ≠ i ∧ ∀ t, σ.toFun t ≠ j
  mem_map := fun f _ ⟨j, hji, hj⟩ => ⟨j, hji, fun t => hj (f.toFun t)⟩

/-- Exact inner fibration: right lifting property against all inner horns
`Lambda^n_i -> Delta^n` (`0 < i < n`). -/
def IsInnerFibration {X S : SSet} (q : SSetHom X S) : Prop :=
  ∀ (n : Nat) (i : Fin (n + 1)), 0 < i.val → i.val < n →
    ∀ (u : SSetHom (hornSub n i).toSSet X) (v : SSetHom (stdSimplex n) S),
      ssetComp u q = ssetComp (hornSub n i).incl v →
      ∃ w : SSetHom (stdSimplex n) X,
        ssetComp (hornSub n i).incl w = u ∧ ssetComp w q = v

/-! ### 3. Join `A * B`, Right Cone `Y^triangleright`, and Slice `X_{f/}` -/

/-- `k`-simplices of the Joyal join `A * B`:
`(A * B)_k = A_k + B_k + sum_{i + j + 1 = k} A_i x B_j`. -/
inductive JoinSimplex (A B : SSet) : Nat → Type
  | inl {k : Nat} : A.simplex k → JoinSimplex A B k
  | inr {k : Nat} : B.simplex k → JoinSimplex A B k
  | mid {k : Nat} (i j : Nat) (hij : i + j + 1 = k) :
      A.simplex i → B.simplex j → JoinSimplex A B k

/-- Prefix count of indices `t < s` with `(f t).val <= i`. -/
def cutCountGo {m k : Nat} (f : MonoMap m k) (i : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 =>
    if h : s < m + 1 then
      (if (f.toFun ⟨s, h⟩).val ≤ i then 1 else 0) + cutCountGo f i s
    else cutCountGo f i s

/-- Number of elements `t : Fin (m + 1)` with `(f t).val <= i`. -/
def cutCount {m k : Nat} (f : MonoMap m k) (i : Nat) : Nat :=
  cutCountGo f i (m + 1)

def joinMap {A B : SSet} {m k : Nat} (f : MonoMap m k) :
    JoinSimplex A B k → JoinSimplex A B m
  | .inl a => .inl (A.map f a)
  | .inr b => .inr (B.map f b)
  | .mid i j hij a b =>
    have hgo_le : ∀ s : Nat, cutCountGo f i s ≤ s := by
      intro s
      induction s with
      | zero => exact Nat.le_refl 0
      | succ s ih =>
        dsimp only [cutCountGo]
        split
        · split <;> omega
        · omega
    have hiff : ∀ (s : Nat), s ≤ m + 1 →
        ∀ (t : Fin (m + 1)), t.val < s → (t.val < cutCountGo f i s ↔ (f.toFun t).val ≤ i) := by
      intro s
      induction s with
      | zero => intro _ t ht; exact False.elim (Nat.not_lt_zero t.val ht)
      | succ s ih =>
        intro hs t ht
        have hsm : s < m + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self s) hs
        have hsl : s ≤ m + 1 := Nat.le_of_lt hsm
        dsimp only [cutCountGo]
        rw [dif_pos hsm]
        by_cases hfi : (f.toFun ⟨s, hsm⟩).val ≤ i
        · rw [if_pos hfi]
          have hall : ∀ u : Fin (m + 1), u.val < s → (f.toFun u).val ≤ i := fun u hu =>
            Nat.le_trans (f.monotone (Nat.le_of_lt hu)) hfi
          have hgo : cutCountGo f i s = s := by
            clear ih
            suffices ∀ r : Nat, r ≤ s → cutCountGo f i r = r from this s (Nat.le_refl s)
            intro r hr
            induction r with
            | zero => rfl
            | succ r ihr =>
              have hrm : r < m + 1 :=
                Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hr) hsl
              dsimp only [cutCountGo]
              rw [dif_pos hrm, if_pos (hall ⟨r, hrm⟩ (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hr)),
                  ihr (Nat.le_of_succ_le hr)]
              omega
          rw [hgo]
          exact ⟨fun _ => Nat.le_trans (f.monotone (Nat.le_of_lt_succ ht)) hfi, fun _ => by omega⟩
        · rw [if_neg hfi]
          simp only [Nat.zero_add]
          by_cases hts : t.val < s
          · exact ih hsl t hts
          · have hteq : t = ⟨s, hsm⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ ht) (Nat.le_of_not_lt hts))
            subst hteq
            exact ⟨fun hlt => False.elim (Nat.not_lt_of_ge (hgo_le s) hlt),
                   fun hle => False.elim (hfi hle)⟩
    let r := cutCount f i
    if hr0 : r = 0 then
      let fR : MonoMap m j :=
        { toFun := fun t =>
            ⟨(f.toFun t).val - (i + 1), by
              have hnot : ¬ (f.toFun t).val ≤ i := fun hle => by
                have hlt := (hiff (m + 1) (Nat.le_refl _) t t.isLt).mpr hle
                change t.val < r at hlt
                rw [hr0] at hlt
                exact Nat.not_lt_zero _ hlt
              have hlt : (f.toFun t).val < k + 1 := (f.toFun t).isLt
              omega⟩
          monotone := fun h => Nat.sub_le_sub_right (f.monotone h) (i + 1) }
      .inr (B.map fR b)
    else if hrm : r = m + 1 then
      let fL : MonoMap m i :=
        { toFun := fun t =>
            ⟨(f.toFun t).val, by
              have hlt : t.val < r := by rw [hrm]; exact t.isLt
              have hle := (hiff (m + 1) (Nat.le_refl _) t t.isLt).mp hlt
              exact Nat.lt_succ_of_le hle⟩
          monotone := fun h => f.monotone h }
      .inl (A.map fL a)
    else
      have hrle : r ≤ m + 1 := hgo_le (m + 1)
      let i' := r - 1
      let j' := m - r
      have hij' : i' + j' + 1 = m := by omega
      let fL : MonoMap i' i :=
        { toFun := fun t =>
            ⟨(f.toFun ⟨t.val, by omega⟩).val, by
              have hlt : t.val < r := by omega
              have hle := (hiff (m + 1) (Nat.le_refl _) ⟨t.val, by omega⟩ (by omega)).mp hlt
              exact Nat.lt_succ_of_le hle⟩
          monotone := fun h => f.monotone h }
      let fR : MonoMap j' j :=
        { toFun := fun t =>
            ⟨(f.toFun ⟨r + t.val, by omega⟩).val - (i + 1), by
              have hnot : ¬ (f.toFun ⟨r + t.val, by omega⟩).val ≤ i := fun hle => by
                have hlt :=
                  (hiff (m + 1) (Nat.le_refl _) ⟨r + t.val, by omega⟩ (by omega)).mpr hle
                change r + t.val < r at hlt
                omega
              have hlt : (f.toFun ⟨r + t.val, by omega⟩).val < k + 1 :=
                (f.toFun ⟨r + t.val, by omega⟩).isLt
              omega⟩
          monotone := fun h =>
            Nat.sub_le_sub_right (f.monotone (Nat.add_le_add_left h r)) (i + 1) }
      .mid i' j' hij' (A.map fL a) (B.map fR b)

/-- Joyal join `A * B` of simplicial sets. -/
def ssetJoin (A B : SSet) : SSet where
  simplex := JoinSimplex A B
  map := joinMap
  map_id := fun {n} x => by
    have hgo_le : ∀ {p q : Nat} (f : MonoMap p q) (i s : Nat), cutCountGo f i s ≤ s := by
      intro p q f i s
      induction s with
      | zero => exact Nat.le_refl 0
      | succ s ih =>
        dsimp only [cutCountGo]
        split
        · split <;> omega
        · omega
    have hiff : ∀ {p q : Nat} (f : MonoMap p q) (i : Nat) (s : Nat), s ≤ p + 1 →
        ∀ (t : Fin (p + 1)), t.val < s → (t.val < cutCountGo f i s ↔ (f.toFun t).val ≤ i) := by
      intro p q f i s
      induction s with
      | zero => intro _ t ht; exact False.elim (Nat.not_lt_zero t.val ht)
      | succ s ih =>
        intro hs t ht
        have hsm : s < p + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self s) hs
        have hsl : s ≤ p + 1 := Nat.le_of_lt hsm
        dsimp only [cutCountGo]
        rw [dif_pos hsm]
        by_cases hfi : (f.toFun ⟨s, hsm⟩).val ≤ i
        · rw [if_pos hfi]
          have hall : ∀ u : Fin (p + 1), u.val < s → (f.toFun u).val ≤ i := fun u hu =>
            Nat.le_trans (f.monotone (Nat.le_of_lt hu)) hfi
          have hgo : cutCountGo f i s = s := by
            clear ih
            suffices ∀ r : Nat, r ≤ s → cutCountGo f i r = r from this s (Nat.le_refl s)
            intro r hr
            induction r with
            | zero => rfl
            | succ r ihr =>
              have hrm : r < p + 1 :=
                Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hr) hsl
              dsimp only [cutCountGo]
              rw [dif_pos hrm, if_pos (hall ⟨r, hrm⟩ (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hr)),
                  ihr (Nat.le_of_succ_le hr)]
              omega
          rw [hgo]
          exact ⟨fun _ => Nat.le_trans (f.monotone (Nat.le_of_lt_succ ht)) hfi, fun _ => by omega⟩
        · rw [if_neg hfi]
          simp only [Nat.zero_add]
          by_cases hts : t.val < s
          · exact ih hsl t hts
          · have hteq : t = ⟨s, hsm⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ ht) (Nat.le_of_not_lt hts))
            subst hteq
            exact ⟨fun hlt => False.elim (Nat.not_lt_of_ge (hgo_le f i s) hlt),
                   fun hle => False.elim (hfi hle)⟩
    cases x with
    | inl a => exact congrArg JoinSimplex.inl (A.map_id a)
    | inr b => exact congrArg JoinSimplex.inr (B.map_id b)
    | mid i j hij a b =>
      have hcut : cutCount (monoId n) i = i + 1 := by
        have hiff_id := hiff (monoId n) i (n + 1) (Nat.le_refl _)
        have hle : cutCount (monoId n) i ≤ n + 1 := hgo_le (monoId n) i (n + 1)
        by_cases h1 : cutCount (monoId n) i < i + 1
        · have hi : i < n + 1 := by omega
          have hlt := (hiff_id ⟨i, hi⟩ hi).mpr (Nat.le_refl i)
          change i < cutCount (monoId n) i at hlt
          omega
        · by_cases h2 : i + 1 < cutCount (monoId n) i
          · have hi1 : i + 1 < n + 1 := by omega
            have hle2 := (hiff_id ⟨i + 1, hi1⟩ hi1).mp h2
            change i + 1 ≤ i at hle2
            omega
          · omega
      dsimp only [joinMap]
      have hne0 : cutCount (monoId n) i ≠ 0 := by omega
      have hnem : cutCount (monoId n) i ≠ n + 1 := by omega
      rw [dif_neg hne0, dif_neg hnem]
      have hmid :
          ∀ (i' j' : Nat) (hij' : i' + j' + 1 = n)
            (fL : MonoMap i' i) (fR : MonoMap j' j),
            i' = i → j' = j →
            (∀ t : Fin (i' + 1), (fL.toFun t).val = t.val) →
            (∀ t : Fin (j' + 1), (fR.toFun t).val = t.val) →
            JoinSimplex.mid i' j' hij' (A.map fL a) (B.map fR b) =
              JoinSimplex.mid i j hij a b := by
        intro i' j' hij' fL fR hi' hj' hfL hfR
        cases hi'
        cases hj'
        have hfL_id : fL = monoId i := by
          cases fL with
          | mk fn hm =>
            dsimp only [monoId]
            congr 1
            funext t
            exact Fin.ext (hfL t)
        have hfR_id : fR = monoId j := by
          cases fR with
          | mk fn hm =>
            dsimp only [monoId]
            congr 1
            funext t
            exact Fin.ext (hfR t)
        rw [hfL_id, hfR_id, A.map_id, B.map_id]
      apply hmid _ _ _ _ _ (by omega) (by omega)
      · intro t; rfl
      · intro t
        change cutCount (monoId n) i + t.val - (i + 1) = t.val
        omega
  map_comp := fun {k m n} f g x => by
    have hgo_le : ∀ {p q : Nat} (φ : MonoMap p q) (i s : Nat), cutCountGo φ i s ≤ s := by
      intro p q φ i s
      induction s with
      | zero => exact Nat.le_refl 0
      | succ s ih =>
        dsimp only [cutCountGo]
        split
        · split <;> omega
        · omega
    have hiff : ∀ {p q : Nat} (φ : MonoMap p q) (i : Nat) (s : Nat), s ≤ p + 1 →
        ∀ (t : Fin (p + 1)), t.val < s → (t.val < cutCountGo φ i s ↔ (φ.toFun t).val ≤ i) := by
      intro p q φ i s
      induction s with
      | zero => intro _ t ht; exact False.elim (Nat.not_lt_zero t.val ht)
      | succ s ih =>
        intro hs t ht
        have hsm : s < p + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self s) hs
        have hsl : s ≤ p + 1 := Nat.le_of_lt hsm
        dsimp only [cutCountGo]
        rw [dif_pos hsm]
        by_cases hfi : (φ.toFun ⟨s, hsm⟩).val ≤ i
        · rw [if_pos hfi]
          have hall : ∀ u : Fin (p + 1), u.val < s → (φ.toFun u).val ≤ i := fun u hu =>
            Nat.le_trans (φ.monotone (Nat.le_of_lt hu)) hfi
          have hgo : cutCountGo φ i s = s := by
            clear ih
            suffices ∀ r : Nat, r ≤ s → cutCountGo φ i r = r from this s (Nat.le_refl s)
            intro r hr
            induction r with
            | zero => rfl
            | succ r ihr =>
              have hrm : r < p + 1 :=
                Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hr) hsl
              dsimp only [cutCountGo]
              rw [dif_pos hrm, if_pos (hall ⟨r, hrm⟩ (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hr)),
                  ihr (Nat.le_of_succ_le hr)]
              omega
          rw [hgo]
          exact ⟨fun _ => Nat.le_trans (φ.monotone (Nat.le_of_lt_succ ht)) hfi, fun _ => by omega⟩
        · rw [if_neg hfi]
          simp only [Nat.zero_add]
          by_cases hts : t.val < s
          · exact ih hsl t hts
          · have hteq : t = ⟨s, hsm⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ ht) (Nat.le_of_not_lt hts))
            subst hteq
            exact ⟨fun hlt => False.elim (Nat.not_lt_of_ge (hgo_le φ i s) hlt),
                   fun hle => False.elim (hfi hle)⟩
    have hmono_ext : ∀ {p q : Nat} {φ₁ φ₂ : MonoMap p q},
        (∀ t : Fin (p + 1), (φ₁.toFun t).val = (φ₂.toFun t).val) → φ₁ = φ₂ := by
      intro p q φ₁ φ₂ h
      cases φ₁
      cases φ₂
      congr 1
      funext t
      exact Fin.ext (h t)
    cases x with
    | inl a => exact congrArg JoinSimplex.inl (A.map_comp f g a)
    | inr b => exact congrArg JoinSimplex.inr (B.map_comp f g b)
    | mid i j hij a b =>
      have hiff_g := hiff g i (m + 1) (Nat.le_refl _)
      have hiff_gf := hiff (monoComp g f) i (k + 1) (Nat.le_refl _)
      dsimp only [joinMap]
      by_cases hrg0 : cutCount g i = 0
      · rw [dif_pos hrg0]
        have hrgf0 : cutCount (monoComp g f) i = 0 := Decidable.byContradiction fun hne => by
          have hpos : 0 < cutCount (monoComp g f) i := Nat.pos_of_ne_zero hne
          have hle := (hiff_gf ⟨0, Nat.zero_lt_succ k⟩ (Nat.zero_lt_succ k)).mp hpos
          have hlt := (hiff_g (f.toFun ⟨0, Nat.zero_lt_succ k⟩) (f.toFun _).isLt).mpr hle
          change (f.toFun ⟨0, Nat.zero_lt_succ k⟩).val < cutCount g i at hlt
          omega
        rw [dif_pos hrgf0]
        dsimp only [joinMap]
        rw [← B.map_comp]
        rfl
      · rw [dif_neg hrg0]
        by_cases hrgm : cutCount g i = m + 1
        · rw [dif_pos hrgm]
          have hrgfk : cutCount (monoComp g f) i = k + 1 := by
            have hle_k : cutCount (monoComp g f) i ≤ k + 1 := hgo_le (monoComp g f) i (k + 1)
            exact Decidable.byContradiction fun hne => by
              have hlt_k : cutCount (monoComp g f) i < k + 1 := Nat.lt_of_le_of_ne hle_k hne
              have hlt_m : (f.toFun ⟨cutCount (monoComp g f) i, hlt_k⟩).val < cutCount g i := by
                rw [hrgm]; exact (f.toFun _).isLt
              have hle_f : (g.toFun (f.toFun ⟨cutCount (monoComp g f) i, hlt_k⟩)).val ≤ i :=
                (hiff_g (f.toFun ⟨cutCount (monoComp g f) i, hlt_k⟩) (f.toFun _).isLt).mp hlt_m
              have hlt_self := (hiff_gf ⟨cutCount (monoComp g f) i, hlt_k⟩ hlt_k).mpr hle_f
              exact Nat.lt_irrefl (cutCount (monoComp g f) i) hlt_self
          have hne0 : cutCount (monoComp g f) i ≠ 0 := by omega
          rw [dif_neg hne0, dif_pos hrgfk]
          dsimp only [joinMap]
          rw [← A.map_comp]
          rfl
        · rw [dif_neg hrgm]
          have hcut_eq : cutCount f (cutCount g i - 1) = cutCount (monoComp g f) i := by
            have hiff_f := hiff f (cutCount g i - 1) (k + 1) (Nat.le_refl _)
            have hle1 : cutCount f (cutCount g i - 1) ≤ k + 1 :=
              hgo_le f (cutCount g i - 1) (k + 1)
            have hle2 : cutCount (monoComp g f) i ≤ k + 1 :=
              hgo_le (monoComp g f) i (k + 1)
            have hsame : ∀ t : Fin (k + 1),
                t.val < cutCount f (cutCount g i - 1) ↔ t.val < cutCount (monoComp g f) i :=
              fun t => by
                have h1 := hiff_f t t.isLt
                have h2 := hiff_gf t t.isLt
                change t.val < cutCount f (cutCount g i - 1) ↔ _ at h1
                change t.val < cutCount (monoComp g f) i ↔ _ at h2
                rw [h1, h2]
                dsimp only [monoComp]
                have hg_iff := hiff_g (f.toFun t) (f.toFun t).isLt
                change (f.toFun t).val < cutCount g i ↔ (g.toFun (f.toFun t)).val ≤ i at hg_iff
                rw [← hg_iff]
                omega
            by_cases hlt1 : cutCount f (cutCount g i - 1) < cutCount (monoComp g f) i
            · have hlt_k : cutCount f (cutCount g i - 1) < k + 1 := Nat.lt_of_lt_of_le hlt1 hle2
              exact False.elim
                (Nat.lt_irrefl _ ((hsame ⟨cutCount f (cutCount g i - 1), hlt_k⟩).mpr hlt1))
            · by_cases hlt2 : cutCount (monoComp g f) i < cutCount f (cutCount g i - 1)
              · have hlt_k : cutCount (monoComp g f) i < k + 1 := Nat.lt_of_lt_of_le hlt2 hle1
                exact False.elim
                  (Nat.lt_irrefl _ ((hsame ⟨cutCount (monoComp g f) i, hlt_k⟩).mp hlt2))
              · omega
          dsimp only [joinMap]
          by_cases hrgf0 : cutCount (monoComp g f) i = 0
          · have hcf0 : cutCount f (cutCount g i - 1) = 0 := by rw [hcut_eq, hrgf0]
            rw [dif_pos hrgf0, dif_pos hcf0]
            rw [← B.map_comp]
            apply congrArg JoinSimplex.inr
            apply congrArg (fun φ => B.map φ b)
            apply hmono_ext
            intro t
            dsimp only [monoComp]
            have hge : cutCount g i ≤ (f.toFun t).val := Decidable.byContradiction fun hlt => by
              have hlt' : (f.toFun t).val < cutCount g i := Nat.lt_of_not_ge hlt
              have hle := (hiff_g (f.toFun t) (f.toFun t).isLt).mp hlt'
              have hlt0 := (hiff_gf t t.isLt).mpr hle
              change t.val < cutCount (monoComp g f) i at hlt0
              omega
            have hfin :
                (⟨cutCount g i + ((f.toFun t).val - (cutCount g i - 1 + 1)), by omega⟩ :
                  Fin (m + 1)) = f.toFun t :=
              Fin.ext (by dsimp only; omega)
            rw [hfin]
          · have hcf_ne0 : cutCount f (cutCount g i - 1) ≠ 0 := by rw [hcut_eq]; exact hrgf0
            rw [dif_neg hrgf0, dif_neg hcf_ne0]
            by_cases hrgfk : cutCount (monoComp g f) i = k + 1
            · have hcfk : cutCount f (cutCount g i - 1) = k + 1 := by rw [hcut_eq, hrgfk]
              rw [dif_pos hrgfk, dif_pos hcfk]
              rw [← A.map_comp]
              rfl
            · have hcf_nek : cutCount f (cutCount g i - 1) ≠ k + 1 := by rw [hcut_eq]; exact hrgfk
              rw [dif_neg hrgfk, dif_neg hcf_nek]
              have hmid_eq :
                  ∀ (i₁ j₁ i₂ j₂ : Nat) (h₁ : i₁ + j₁ + 1 = k) (h₂ : i₂ + j₂ + 1 = k)
                    (fL₁ : MonoMap i₁ i) (fR₁ : MonoMap j₁ j)
                    (fL₂ : MonoMap i₂ i) (fR₂ : MonoMap j₂ j)
                    (hi : i₁ = i₂) (hj : j₁ = j₂),
                    (∀ t : Fin (i₁ + 1), (fL₁.toFun t).val = (fL₂.toFun ⟨t.val, by omega⟩).val) →
                    (∀ t : Fin (j₁ + 1), (fR₁.toFun t).val = (fR₂.toFun ⟨t.val, by omega⟩).val) →
                    JoinSimplex.mid i₁ j₁ h₁ (A.map fL₁ a) (B.map fR₁ b) =
                      JoinSimplex.mid i₂ j₂ h₂ (A.map fL₂ a) (B.map fR₂ b) := by
                intro i₁ j₁ i₂ j₂ h₁ h₂ fL₁ fR₁ fL₂ fR₂ hi hj hL hR
                cases hi
                cases hj
                have hfL : fL₁ = fL₂ := hmono_ext hL
                have hfR : fR₁ = fR₂ := hmono_ext hR
                rw [hfL, hfR]
              rw [← A.map_comp, ← B.map_comp]
              apply hmid_eq _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
              · intro t; rfl
              · intro t
                have hle_gf : cutCount (monoComp g f) i ≤ k + 1 :=
                  hgo_le (monoComp g f) i (k + 1)
                have hfin0 :
                    (⟨cutCount (monoComp g f) i + t.val, by omega⟩ : Fin (k + 1)) =
                      ⟨cutCount f (cutCount g i - 1) + t.val, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                have hge : cutCount g i ≤
                    (f.toFun ⟨cutCount f (cutCount g i - 1) + t.val, by omega⟩).val :=
                  Decidable.byContradiction fun hlt => by
                    have hlt' :
                        (f.toFun ⟨cutCount f (cutCount g i - 1) + t.val, by omega⟩).val <
                          cutCount g i :=
                      Nat.lt_of_not_ge hlt
                    have hle :=
                      (hiff_g (f.toFun ⟨cutCount f (cutCount g i - 1) + t.val, by omega⟩)
                        (f.toFun _).isLt).mp hlt'
                    have hlt0 :=
                      (hiff_gf ⟨cutCount f (cutCount g i - 1) + t.val, by omega⟩ (by omega)).mpr hle
                    change cutCount f (cutCount g i - 1) + t.val < cutCount (monoComp g f) i at hlt0
                    omega
                have hfin1 :
                    (⟨cutCount g i +
                        ((f.toFun ⟨cutCount f (cutCount g i - 1) + t.val, by omega⟩).val -
                          (cutCount g i - 1 + 1)), by omega⟩ : Fin (m + 1)) =
                      f.toFun ⟨cutCount f (cutCount g i - 1) + t.val, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                change (g.toFun (f.toFun ⟨cutCount (monoComp g f) i + t.val, _⟩)).val - (i + 1) =
                  (g.toFun ⟨cutCount g i +
                    ((f.toFun ⟨cutCount f (cutCount g i - 1) + t.val, _⟩).val -
                      (cutCount g i - 1 + 1)), _⟩).val - (i + 1)
                rw [hfin0, hfin1]

def joinInl (A B : SSet) : SSetHom A (ssetJoin A B) where
  onSimplex := fun _ a => .inl a
  natural := fun _ _ => rfl

def joinMapHom {A A' B B' : SSet} (f : SSetHom A A') (g : SSetHom B B') :
    SSetHom (ssetJoin A B) (ssetJoin A' B') where
  onSimplex := fun _ x => match x with
    | .inl a => .inl (f.onSimplex _ a)
    | .inr b => .inr (g.onSimplex _ b)
    | .mid i j hij a b => .mid i j hij (f.onSimplex i a) (g.onSimplex j b)
  natural := fun {m k} φ x => by
    cases x with
    | inl a => exact congrArg JoinSimplex.inl (f.natural φ a)
    | inr b => exact congrArg JoinSimplex.inr (g.natural φ b)
    | mid i j hij a b =>
      dsimp only [ssetJoin, joinMap]
      by_cases h0 : cutCount φ i = 0
      · rw [dif_pos h0, dif_pos h0]
        exact congrArg JoinSimplex.inr (g.natural _ b)
      · rw [dif_neg h0, dif_neg h0]
        by_cases hm : cutCount φ i = m + 1
        · rw [dif_pos hm, dif_pos hm]
          exact congrArg JoinSimplex.inl (f.natural _ a)
        · rw [dif_neg hm, dif_neg hm]
          dsimp only
          rw [f.natural, g.natural]

/-- Right cone `Y^triangleright = Y * Delta^0`. -/
def rightCone (Y : SSet) : SSet := ssetJoin Y ptSSet

/-- Slice simplicial set `X_{f/}` under a diagram `f : K -> X`:
`k`-simplices are morphisms `alpha : K * Delta^k -> X` extending `f` along `joinInl`. -/
def sliceSSet {K X : SSet} (f : SSetHom K X) : SSet where
  simplex := fun k =>
    { α : SSetHom (ssetJoin K (stdSimplex k)) X // ssetComp (joinInl K (stdSimplex k)) α = f }
  map := fun φ α =>
    ⟨ssetComp (joinMapHom (ssetId K) (stdSimplexHom φ)) α.1, by
      cases α with
      | mk α hα =>
        cases f with
        | mk fon fnat =>
          cases hα
          rfl⟩
  map_id := fun α => by
    apply Subtype.ext
    cases α with
    | mk α hα =>
      cases α with
      | mk onS natS =>
        dsimp only [ssetComp, joinMapHom, ssetId, stdSimplexHom, monoComp, monoId]
        congr 1
        funext n x
        cases x <;> rfl
  map_comp := fun φ ψ α => by
    apply Subtype.ext
    cases α with
    | mk α hα =>
      cases α with
      | mk onS natS =>
        dsimp only [ssetComp, joinMapHom, ssetId, stdSimplexHom, monoComp]
        congr 1
        funext n x
        cases x <;> rfl

/-- Post-composition `X_{f/} -> S_{qf/}` induced by `q : X -> S`. -/
def slicePost {K X S : SSet} (f : SSetHom K X) (q : SSetHom X S) :
    SSetHom (sliceSSet f) (sliceSSet (ssetComp f q)) where
  onSimplex := fun _ α =>
    ⟨ssetComp α.1 q, by
      have h : ssetComp (joinInl K (stdSimplex _)) (ssetComp α.1 q) =
          ssetComp (ssetComp (joinInl K (stdSimplex _)) α.1) q := rfl
      rw [h, α.2]⟩
  natural := fun _ _ => rfl

/-- Pre-composition (restriction) `X_{f/} -> X_{(f o iota)/}` induced by `iota : K_0 -> K`. -/
def slicePre {K₀ K X : SSet} (ι : SSetHom K₀ K) (f : SSetHom K X) :
    SSetHom (sliceSSet f) (sliceSSet (ssetComp ι f)) where
  onSimplex := fun k α =>
    ⟨ssetComp (joinMapHom ι (ssetId (stdSimplex k))) α.1, by
      have h : ssetComp (joinInl K₀ (stdSimplex k))
          (ssetComp (joinMapHom ι (ssetId (stdSimplex k))) α.1) =
          ssetComp ι (ssetComp (joinInl K (stdSimplex k)) α.1) := rfl
      rw [h, α.2]⟩
  natural := fun _ α => by
    apply Subtype.ext
    cases α with
    | mk α hα =>
      cases α with
      | mk onS natS =>
        dsimp only [sliceSSet, ssetComp, joinMapHom, ssetId, stdSimplexHom]
        congr 1
        funext n x
        cases x <;> rfl

/-! ### 4. Pullbacks in `SSet` and the Lurie Lemma 2.2.2.7 Comparison Maps `theta`, `theta'` -/

/-- Fiber product `V x_T U` in `SSet`. -/
def pullbackSSet {V U T : SSet} (v : SSetHom V T) (r : SSetHom U T) : SSet where
  simplex := fun k => { p : V.simplex k × U.simplex k // v.onSimplex k p.1 = r.onSimplex k p.2 }
  map := fun φ p =>
    ⟨(V.map φ p.1.1, U.map φ p.1.2), by
      dsimp only
      rw [v.natural, r.natural, p.2]⟩
  map_id := fun p => Subtype.ext (Prod.ext (V.map_id p.1.1) (U.map_id p.1.2))
  map_comp := fun φ ψ p => Subtype.ext (Prod.ext (V.map_comp φ ψ p.1.1) (U.map_comp φ ψ p.1.2))

/-- Exact pullback square in `SSet`: pointwise bijection onto the fiber product at every `k`. -/
def IsPullbackSquare {W V U T : SSet}
    (p : SSetHom W V) (r : SSetHom U T) (u : SSetHom W U) (v : SSetHom V T) : Prop :=
  ssetComp p v = ssetComp u r ∧
  ∀ (k : Nat),
    (∀ (w₁ w₂ : W.simplex k),
      p.onSimplex k w₁ = p.onSimplex k w₂ → u.onSimplex k w₁ = u.onSimplex k w₂ → w₁ = w₂) ∧
    (∀ (y : V.simplex k) (z : U.simplex k),
      v.onSimplex k y = r.onSimplex k z →
      ∃ w : W.simplex k, p.onSimplex k w = y ∧ u.onSimplex k w = z)

/-- The canonical comparison map `theta : X_{h/} -> X_{h|_B/} x_{S_{qh|_B/}} S_{qh/}`
associated to a simplicial subset `B subset P`. -/
def sliceRelMap {P X S : SSet} (B : SSetSub P) (q : SSetHom X S) (h : SSetHom P X) :
    SSetHom (sliceSSet h)
      (pullbackSSet (slicePost (ssetComp B.incl h) q) (slicePre B.incl (ssetComp h q))) where
  onSimplex := fun k α =>
    ⟨((slicePre B.incl h).onSimplex k α, (slicePost h q).onSimplex k α), by
      apply Subtype.ext
      rfl⟩
  natural := fun φ α => by
    apply Subtype.ext
    apply Prod.ext
    · exact (slicePre B.incl h).natural φ α
    · exact (slicePost h q).natural φ α

/-- The canonical restriction map on target fiber products induced by `A subset P`. -/
def sliceRelBaseMap {P X S : SSet} (A B : SSetSub P) (q : SSetHom X S) (h : SSetHom P X) :
    SSetHom
      (pullbackSSet (slicePost (ssetComp B.incl h) q) (slicePre B.incl (ssetComp h q)))
      (pullbackSSet
        (slicePost (ssetComp (A.restrict B).incl (ssetComp A.incl h)) q)
        (slicePre (A.restrict B).incl (ssetComp (ssetComp A.incl h) q))) where
  onSimplex := fun k p =>
    ⟨((slicePre (A.restrictToRight B) (ssetComp B.incl h)).onSimplex k p.1.1,
      (slicePre A.incl (ssetComp h q)).onSimplex k p.1.2), by
      apply Subtype.ext
      have hpr := congrArg Subtype.val p.2
      have h1 := congrArg (fun φ : SSetHom _ S =>
        ssetComp (joinMapHom (A.restrictToRight B) (ssetId (stdSimplex k))) φ) hpr
      have h2 :
          ssetComp (joinMapHom (A.restrictToRight B) (ssetId (stdSimplex k)))
            (ssetComp (joinMapHom B.incl (ssetId (stdSimplex k))) p.1.2.1) =
          ssetComp (joinMapHom (A.restrict B).incl (ssetId (stdSimplex k)))
            (ssetComp (joinMapHom A.incl (ssetId (stdSimplex k))) p.1.2.1) := by
        cases p.1.2.1 with
        | mk onS natS =>
          dsimp only [ssetComp, joinMapHom, ssetId, SSetSub.restrictToRight, SSetSub.incl]
          congr 1
          funext n x
          cases x <;> rfl
      exact h1.trans h2⟩
  natural := fun φ p => by
    apply Subtype.ext
    apply Prod.ext
    · exact (slicePre (A.restrictToRight B) (ssetComp B.incl h)).natural φ p.1.1
    · exact (slicePre A.incl (ssetComp h q)).natural φ p.1.2

/-! ### 5. The Subcomplexes `A` and `B` inside `P = Delta^n x Y^triangleright` -/

/-- `B = (Delta^n x Y) cup (dDelta^n x Y^triangleright) subset Delta^n x Y^triangleright`. -/
def cylBoundarySub (n : Nat) (Y : SSet) : SSetSub (ssetProd (stdSimplex n) (rightCone Y)) where
  mem := fun p =>
    (∃ y : Y.simplex _, p.2 = .inl y) ∨ (boundarySub n).mem p.1
  mem_map := fun f _ hp => by
    rcases hp with ⟨y, hy⟩ | hb
    · left
      exact ⟨Y.map f y, by dsimp only [ssetProd, rightCone, ssetJoin]; rw [hy]; rfl⟩
    · right
      exact (boundarySub n).mem_map f hb

/-- `A = Y * Delta^n` as the full simplicial subset of `Delta^n x Y^triangleright`
spanned by `{0} x Y` and `Delta^n x {infty}`: every vertex in `Y` lies over `0 in Delta^n`. -/
def joinInProdSub (n : Nat) (Y : SSet) : SSetSub (ssetProd (stdSimplex n) (rightCone Y)) where
  mem := fun {k} p =>
    ∀ t : Fin (k + 1),
      (∃ y : Y.simplex 0,
        (rightCone Y).map ({ toFun := fun _ => t, monotone := fun _ => Nat.le_refl _ } : MonoMap 0 k) p.2 =
          .inl y) →
      (p.1.toFun t).val = 0
  mem_map := fun {m k} f p hp t ht => by
    let v : MonoMap 0 m := { toFun := fun _ => t, monotone := fun _ => Nat.le_refl _ }
    have hcomp :
        (rightCone Y).map (monoComp f v) p.2 =
          (rightCone Y).map v ((rightCone Y).map f p.2) :=
      (rightCone Y).map_comp v f p.2
    rcases ht with ⟨y, hy⟩
    exact hp (f.toFun t) ⟨y, hcomp.trans hy⟩

/-! ### 6. Main Theorem (MathOverflow 441030) -/

theorem main :
    (∃ τ : (ssetProd (stdSimplex 1) (rightCone ptSSet)).simplex 2,
      ¬ (joinInProdSub 1 ptSSet).mem τ ∧ ¬ (cylBoundarySub 1 ptSSet).mem τ) ∧
    (∃ (X S : SSet) (q : SSetHom X S)
        (h : SSetHom (ssetProd (stdSimplex 1) (rightCone ptSSet)) X),
      IsInnerFibration q ∧
      let P := ssetProd (stdSimplex 1) (rightCone ptSSet)
      let A := joinInProdSub 1 ptSSet
      let B := cylBoundarySub 1 ptSSet
      let θ := sliceRelMap B q h
      let θ' := sliceRelMap (A.restrict B) q (ssetComp A.incl h)
      ∀ (u : SSetHom (sliceSSet h) (sliceSSet (ssetComp A.incl h)))
        (v : SSetHom
          (pullbackSSet (slicePost (ssetComp B.incl h) q) (slicePre B.incl (ssetComp h q)))
          (pullbackSSet
            (slicePost (ssetComp (A.restrict B).incl (ssetComp A.incl h)) q)
            (slicePre (A.restrict B).incl (ssetComp (ssetComp A.incl h) q)))),
        ¬ IsPullbackSquare θ θ' u v) ∧
    (∀ (P X S : SSet) (A B : SSetSub P) (q : SSetHom X S) (h : SSetHom P X),
      (∀ (k : Nat) (x : P.simplex k), A.mem x ∨ B.mem x) →
      IsPullbackSquare
        (sliceRelMap B q h)
        (sliceRelMap (A.restrict B) q (ssetComp A.incl h))
        (slicePre A.incl h)
        (sliceRelBaseMap A B q h)) := by
  sorry

end OMA.S_mo_441030
