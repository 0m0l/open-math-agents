import Mathlib.Algebra.Group.Hom.Defs

/-!
# Grothendieck's Definition of a Group as a Sheaf on Simplicial Complexes (MO 225332)

Formalization of Grothendieck's (and Terence Tao's) characterization of a group
as a set-valued sheaf on the category of finite ordered simplicial complexes
whose restriction maps along collapses of `d`-simplices are bijective for `d > 1`
(and surjective for `d ≤ 1`), together with concrete geometric manifestations of
basic group-theoretic facts:

1. **Nerve Sheaf (`nerveData G`)**: Every group `G` defines a `GroupSheaf`
   whose sections on a complex `K` are `G`-valued 1-cocycles on oriented edges
   of `K`, recovering `G` on `Δ¹` and satisfying `d ≤ 1` collapse surjectivity.
2. **Elementary Collapse Invariance**: For any `GroupSheaf` `F` and any
   elementary collapse `K ↘ L` of a `d`-simplex (`d ≥ 2`), the restriction
   `F(K) → F(L)` is bijective.
3. **Reconstruction & Natural Equivalence**: Every `GroupSheaf` `F` canonically
   induces a `Group` structure on `G = F(Δ¹)` (identity from `Δ¹ → Δ⁰`,
   multiplication from `Λ²₁ ↪ Δ²`, inverses from `Λ²₀, Λ²₂ ↪ Δ²`, associativity
   from the tetrahedron `Λ³₂ ↪ Δ³`), and `F` is naturally isomorphic to `nerveData G`.
4. **Geometric Group Theory**:
   - Group homomorphisms `G →* H` are in bijection with sheaf morphisms `BG → BH`.
   - Simplicial prism homotopy on `K × Δ¹` is equivalent to 0-cochain gauge equivalence.
   - Commutativity `a * b = b * a` is equivalent to fillability of the triangulated square.
   - Conjugation `b = h⁻¹ * a * h` is equivalent to cylinder homotopy on the triangulated square.
-/

namespace OMA.S_mo_225332

/-- A list of vertices in `Fin n` is strictly increasing. -/
def strictlySorted {n : Nat} : List (Fin n) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.val < b.val) && strictlySorted (b :: rest)

/-- Remove adjacent duplicates from a list. -/
def dedupAdj {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x = y then dedupAdj (y :: rest) else x :: dedupAdj (y :: rest)

/-- A finite ordered simplicial complex on vertex set `Fin n`. -/
structure SimplicialComplex (n : Nat) where
  mem : List (Fin n) → Bool
  valid : ∀ s, mem s = true → s ≠ [] ∧ strictlySorted s = true
  downward : ∀ s t, mem t = true → s ≠ [] → strictlySorted s = true →
    (∀ x, x ∈ s → x ∈ t) → mem s = true

/-- A weakly monotone simplicial map between finite ordered simplicial complexes. -/
structure SimplicialMap {n m : Nat} (K : SimplicialComplex n) (L : SimplicialComplex m) where
  toFun : Fin n → Fin m
  mono : ∀ i j : Fin n, i.val ≤ j.val → (toFun i).val ≤ (toFun j).val
  map_mem : ∀ s, K.mem s = true → L.mem (dedupAdj (s.map toFun)) = true

/-- Identity simplicial map. -/
def SimplicialMap.id {n : Nat} (K : SimplicialComplex n) : SimplicialMap K K where
  toFun := fun x => x
  mono := fun _ _ h => h
  map_mem := fun s hs => by
    have hsort : strictlySorted s = true := (K.valid s hs).2
    have hdedup : ∀ l : List (Fin n), strictlySorted l = true → dedupAdj (l.map (fun x => x)) = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        cases tl with
        | nil => intro _; rfl
        | cons b rest =>
          intro h
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
          have hne : a ≠ b := fun heq => Nat.lt_irrefl a.val (heq ▸ h.1)
          simp only [List.map, dedupAdj, if_neg hne]
          exact congrArg (a :: ·) (ih h.2)
    rw [hdedup s hsort]
    exact hs

/-- Composition of simplicial maps. -/
def SimplicialMap.comp {n m k : Nat} {K : SimplicialComplex n} {L : SimplicialComplex m}
    {M : SimplicialComplex k} (g : SimplicialMap L M) (f : SimplicialMap K L) :
    SimplicialMap K M where
  toFun := fun x => g.toFun (f.toFun x)
  mono := fun i j h => g.mono _ _ (f.mono i j h)
  map_mem := fun s hs => by
    have h1 : L.mem (dedupAdj (s.map f.toFun)) = true := f.map_mem s hs
    have h2 : M.mem (dedupAdj ((dedupAdj (s.map f.toFun)).map g.toFun)) = true := g.map_mem _ h1
    have heq : ∀ l : List (Fin n),
        dedupAdj ((dedupAdj (l.map f.toFun)).map g.toFun) =
        dedupAdj (l.map (fun x => g.toFun (f.toFun x))) := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih =>
        cases tl with
        | nil => rfl
        | cons b rest =>
          simp only [List.map_cons] at ih ⊢
          simp only [dedupAdj]
          by_cases hfab : f.toFun a = f.toFun b
          · rw [if_pos hfab, ih, hfab, if_pos rfl]
          · rw [if_neg hfab]
            have hhd : ∀ (x : Fin m) (xs : List (Fin m)),
                ∃ ys, dedupAdj (x :: xs) = x :: ys := by
              intro x xs
              induction xs generalizing x with
              | nil => exact ⟨[], rfl⟩
              | cons y ys ihxs =>
                simp only [dedupAdj]
                by_cases hxy : x = y
                · rw [if_pos hxy, hxy]; exact ihxs y
                · rw [if_neg hxy]; exact ⟨dedupAdj (y :: ys), rfl⟩
            rcases hhd (f.toFun b) (rest.map f.toFun) with ⟨ys, hys⟩
            have hstep : dedupAdj ((f.toFun a :: dedupAdj (f.toFun b :: rest.map f.toFun)).map g.toFun) =
                if g.toFun (f.toFun a) = g.toFun (f.toFun b) then
                  dedupAdj ((dedupAdj (f.toFun b :: rest.map f.toFun)).map g.toFun)
                else
                  g.toFun (f.toFun a) :: dedupAdj ((dedupAdj (f.toFun b :: rest.map f.toFun)).map g.toFun) := by
              rw [hys]
              rfl
            rw [hstep, ih]
    rw [← heq s]
    exact h2

/-- Inclusion of a subcomplex `L ⊆ K` on the same vertex set. -/
def subIncl {n : Nat} (L K : SimplicialComplex n)
    (hsub : ∀ s, L.mem s = true → K.mem s = true) : SimplicialMap L K where
  toFun := fun x => x
  mono := fun _ _ h => h
  map_mem := fun s hs => by
    have hid := (SimplicialMap.id L).map_mem s hs
    exact hsub _ hid

/-- Empty simplicial complex on `Fin n`. -/
def emptyComplex (n : Nat) : SimplicialComplex n where
  mem := fun _ => false
  valid := fun _ h => Bool.noConfusion h
  downward := fun _ _ h => Bool.noConfusion h

/-- Union of two simplicial complexes on `Fin n`. -/
def union {n : Nat} (K₁ K₂ : SimplicialComplex n) : SimplicialComplex n where
  mem := fun s => K₁.mem s || K₂.mem s
  valid := fun s h => by
    cases h1 : K₁.mem s
    · simp [h1] at h; exact K₂.valid s h
    · exact K₁.valid s h1
  downward := fun s t ht hne hsort hsub => by
    cases h1 : K₁.mem t
    · simp [h1] at ht; simp [K₂.downward s t ht hne hsort hsub]
    · simp [K₁.downward s t h1 hne hsort hsub]

/-- Intersection of two simplicial complexes on `Fin n`. -/
def inter {n : Nat} (K₁ K₂ : SimplicialComplex n) : SimplicialComplex n where
  mem := fun s => K₁.mem s && K₂.mem s
  valid := fun s h => by
    simp only [Bool.and_eq_true] at h
    exact K₁.valid s h.1
  downward := fun s t ht hne hsort hsub => by
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨K₁.downward s t ht.1 hne hsort hsub, K₂.downward s t ht.2 hne hsort hsub⟩

/-- Left inclusion `K₁ ↪ K₁ ∪ K₂`. -/
def unionInl {n : Nat} (K₁ K₂ : SimplicialComplex n) : SimplicialMap K₁ (union K₁ K₂) :=
  subIncl K₁ (union K₁ K₂) (fun s h => by simp [union, h])

/-- Right inclusion `K₂ ↪ K₁ ∪ K₂`. -/
def unionInr {n : Nat} (K₁ K₂ : SimplicialComplex n) : SimplicialMap K₂ (union K₁ K₂) :=
  subIncl K₂ (union K₁ K₂) (fun s h => by simp [union, h])

/-- Left inclusion `K₁ ∩ K₂ ↪ K₁`. -/
def interLeft {n : Nat} (K₁ K₂ : SimplicialComplex n) : SimplicialMap (inter K₁ K₂) K₁ :=
  subIncl (inter K₁ K₂) K₁ (fun s h => by simp only [inter, Bool.and_eq_true] at h; exact h.1)

/-- Right inclusion `K₁ ∩ K₂ ↪ K₂`. -/
def interRight {n : Nat} (K₁ K₂ : SimplicialComplex n) : SimplicialMap (inter K₁ K₂) K₂ :=
  subIncl (inter K₁ K₂) K₂ (fun s h => by simp only [inter, Bool.and_eq_true] at h; exact h.2)

/-- Standard `d`-simplex `Δ^d` on vertices `Fin (d + 1)`. -/
def stdSimplex (d : Nat) : SimplicialComplex (d + 1) where
  mem := fun s => !s.isEmpty && strictlySorted s
  valid := fun s h => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    exact h
  downward := fun s _ _ hne hsort _ => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    exact ⟨hne, hsort⟩

/-- The `k`-th horn `Λ^d_k ⊆ Δ^d`, obtained by removing the top `d`-simplex and
its `k`-th `(d - 1)`-face. -/
def horn (d : Nat) (k : Fin (d + 1)) : SimplicialComplex (d + 1) where
  mem := fun s =>
    !s.isEmpty && strictlySorted s &&
    !(s.length == d + 1) && !(s.length == d && !s.contains k)
  valid := fun s h => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  downward := fun s t ht hne hsort hsub => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      beq_eq_false_iff_ne, Bool.and_eq_false_iff, Bool.not_eq_false'] at ht ⊢
    have hlt_all : ∀ {x : Fin (d + 1)} {xs : List (Fin (d + 1))},
        strictlySorted (x :: xs) = true → ∀ y, y ∈ xs → x.val < y.val := by
      intro x xs
      induction xs generalizing x with
      | nil => intro _ _ hy; exact absurd hy (by simp)
      | cons z zs ihx =>
        intro hxs y hy
        simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hxs
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hxs.1
        · exact Nat.lt_trans hxs.1 (ihx hxs.2 y hy')
    have htail_sort : ∀ {x : Fin (d + 1)} {xs : List (Fin (d + 1))},
        strictlySorted (x :: xs) = true → strictlySorted xs = true := by
      intro x xs hxs
      cases xs with
      | nil => rfl
      | cons _ _ =>
        simp only [strictlySorted, Bool.and_eq_true] at hxs
        exact hxs.2
    have hlen : ∀ (l₁ l₂ : List (Fin (d + 1))),
        strictlySorted l₁ = true → strictlySorted l₂ = true →
        (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length ∧ (l₁.length = l₂.length → l₁ = l₂) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _ _ _
        exact ⟨Nat.zero_le _, fun h => by cases l₂ with | nil => rfl | cons _ _ => exact absurd h (by simp)⟩
      | cons a as ih =>
        intro l₂ hs₁ hs₂ hinc
        induction l₂ with
        | nil =>
          exact absurd (hinc a (List.mem_cons_self ..)) (by simp)
        | cons b bs ih₂ =>
          have ha_in : a ∈ b :: bs := hinc a (List.mem_cons_self ..)
          rcases List.mem_cons.mp ha_in with rfl | ha_bs
          · have hsub_tl : ∀ x, x ∈ as → x ∈ bs := by
              intro x hx
              have hx' := hinc x (List.mem_cons_of_mem a hx)
              rcases List.mem_cons.mp hx' with rfl | hx_bs
              · exact absurd (hlt_all hs₁ x hx) (Nat.lt_irrefl _)
              · exact hx_bs
            have hrec := ih bs (htail_sort hs₁) (htail_sort hs₂) hsub_tl
            exact ⟨Nat.succ_le_succ hrec.1, fun heq => congrArg (a :: ·) (hrec.2 (Nat.succ.inj heq))⟩
          · have hba : b.val < a.val := hlt_all hs₂ a ha_bs
            have hsub_bs : ∀ x, x ∈ a :: as → x ∈ bs := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ha_bs
              · have hx_in := hinc x (List.mem_cons_of_mem a hx')
                rcases List.mem_cons.mp hx_in with rfl | hx_bs
                · exact absurd (Nat.lt_trans hba (hlt_all hs₁ x hx')) (Nat.lt_irrefl _)
                · exact hx_bs
            have hrec := ih₂ (htail_sort hs₂) hsub_bs
            exact ⟨Nat.le_succ_of_le hrec.1, fun heq => absurd heq (Nat.ne_of_lt (Nat.lt_succ_of_le hrec.1))⟩
    have hst := hlen s t hsort ht.1.1.2 hsub
    have ht_le : t.length ≤ d := by
      have hmax : ∀ (l : List (Fin (d + 1))) (bound : Nat),
          bound ≤ d + 1 → strictlySorted l = true →
          (∀ x, x ∈ l → bound ≤ x.val) → l.length + bound ≤ d + 1 := by
        intro l
        induction l with
        | nil =>
          intro bound hbd _ _
          simp only [List.length_nil, Nat.zero_add]
          exact hbd
        | cons x xs ih =>
          intro bound _ hxs hge
          have hge_x : bound ≤ x.val := hge x (List.mem_cons_self ..)
          have hxlt : x.val < d + 1 := x.isLt
          have hrec := ih (x.val + 1) (by omega) (htail_sort hxs) (fun y hy => hlt_all hxs y hy)
          simp only [List.length_cons]
          omega
      have hle_d1 : t.length ≤ d + 1 := by
        have := hmax t 0 (Nat.zero_le _) ht.1.1.2 (fun _ _ => Nat.zero_le _)
        omega
      have hne_d1 : t.length ≠ d + 1 := ht.1.2
      omega
    refine ⟨⟨⟨hne, hsort⟩, by omega⟩, ?_⟩
    by_cases hslen : s.length = d
    · have htlen : t.length = d := by omega
      have hseqt : s = t := hst.2 (by omega)
      rw [hseqt]
      exact ht.2
    · exact Or.inl hslen

/-- Inclusion of the `k`-th horn `Λ^d_k ↪ Δ^d`. -/
def hornIncl (d : Nat) (k : Fin (d + 1)) : SimplicialMap (horn d k) (stdSimplex d) :=
  subIncl (horn d k) (stdSimplex d) (fun s h => by
    simp only [horn, stdSimplex, Bool.and_eq_true] at h ⊢
    exact h.1.1)

/-- Constant simplicial map `Δ¹ → Δ⁰`. -/
def constToPoint : SimplicialMap (stdSimplex 1) (stdSimplex 0) where
  toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
  mono := fun _ _ _ => Nat.le_refl 0
  map_mem := fun s hs => by
    have hne : s ≠ [] := ((stdSimplex 1).valid s hs).1
    cases s with
    | nil => exact absurd rfl hne
    | cons a tl =>
      cases tl with
      | nil => rfl
      | cons b rest =>
        cases rest with
        | nil => rfl
        | cons c rest' =>
          have hsort := ((stdSimplex 1).valid _ hs).2
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
          have ha := a.isLt
          have hb := b.isLt
          have hc := c.isLt
          omega

/-- Edge inclusion `01 : Δ¹ ↪ Δ²`. -/
def edge01 : SimplicialMap (stdSimplex 1) (stdSimplex 2) where
  toFun := fun i => ⟨i.val, by omega⟩
  mono := fun _ _ h => h
  map_mem := fun s hs => by
    have hvalid := (stdSimplex 1).valid s hs
    cases s with
    | nil => exact absurd rfl hvalid.1
    | cons a tl =>
      cases tl with
      | nil => rfl
      | cons b rest =>
        cases rest with
        | nil =>
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hvalid
          have hab : a.val ≠ b.val := Nat.ne_of_lt hvalid.2.1
          simp [List.map, dedupAdj, stdSimplex, strictlySorted, hab, hvalid.2.1]
        | cons c rest' =>
          have hsort := hvalid.2
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
          omega

/-- Edge inclusion `12 : Δ¹ ↪ Δ²`. -/
def edge12 : SimplicialMap (stdSimplex 1) (stdSimplex 2) where
  toFun := fun i => ⟨i.val + 1, by omega⟩
  mono := fun _ _ h => Nat.add_le_add_right h 1
  map_mem := fun s hs => by
    have hvalid := (stdSimplex 1).valid s hs
    cases s with
    | nil => exact absurd rfl hvalid.1
    | cons a tl =>
      cases tl with
      | nil => rfl
      | cons b rest =>
        cases rest with
        | nil =>
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hvalid
          have hab : a.val ≠ b.val := Nat.ne_of_lt hvalid.2.1
          simp [List.map, dedupAdj, stdSimplex, strictlySorted, hab, hvalid.2.1]
        | cons c rest' =>
          have hsort := hvalid.2
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
          omega

/-- Edge inclusion `02 : Δ¹ ↪ Δ²`. -/
def edge02 : SimplicialMap (stdSimplex 1) (stdSimplex 2) where
  toFun := fun i => ⟨2 * i.val, by omega⟩
  mono := fun _ _ h => Nat.mul_le_mul_left 2 h
  map_mem := fun s hs => by
    have hvalid := (stdSimplex 1).valid s hs
    cases s with
    | nil => exact absurd rfl hvalid.1
    | cons a tl =>
      cases tl with
      | nil => rfl
      | cons b rest =>
        cases rest with
        | nil =>
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hvalid
          have hne : 2 * a.val ≠ 2 * b.val := by omega
          have hlt : 2 * a.val < 2 * b.val := by omega
          simp [List.map, dedupAdj, stdSimplex, strictlySorted, hne, hlt]
        | cons c rest' =>
          have hsort := hvalid.2
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
          omega

/-- Raw contravariant presheaf data on finite ordered simplicial complexes. -/
structure SimplicialData where
  sec : {n : Nat} → SimplicialComplex n → Type
  map : {n m : Nat} → {K : SimplicialComplex n} → {L : SimplicialComplex m} →
    SimplicialMap K L → sec L → sec K

/-- Grothendieck's / Tao's definition of a group as a set-valued sheaf on
finite ordered simplicial complexes: functorial, normalized on `∅` and `Δ⁰`,
satisfying finite subcomplex gluing, with bijective collapses for all `d > 1`. -/
structure IsGroupSheaf (F : SimplicialData) : Prop where
  map_id : ∀ {n : Nat} {K : SimplicialComplex n} (s : F.sec K),
    F.map (SimplicialMap.id K) s = s
  map_comp : ∀ {n m k : Nat} {K : SimplicialComplex n} {L : SimplicialComplex m}
    {M : SimplicialComplex k} (g : SimplicialMap L M) (f : SimplicialMap K L) (s : F.sec M),
    F.map (SimplicialMap.comp g f) s = F.map f (F.map g s)
  map_congr : ∀ {n m : Nat} {K : SimplicialComplex n} {L : SimplicialComplex m}
    (f g : SimplicialMap K L),
    (∀ x : Fin n, K.mem [x] = true → f.toFun x = g.toFun x) →
    ∀ s : F.sec L, F.map f s = F.map g s
  empty_unique : ∀ n : Nat,
    Nonempty (F.sec (emptyComplex n)) ∧ ∀ a b : F.sec (emptyComplex n), a = b
  point_unique :
    Nonempty (F.sec (stdSimplex 0)) ∧ ∀ a b : F.sec (stdSimplex 0), a = b
  glue : ∀ {n : Nat} (K₁ K₂ : SimplicialComplex n),
    Function.Bijective (fun s : F.sec (union K₁ K₂) =>
      (⟨(F.map (unionInl K₁ K₂) s, F.map (unionInr K₁ K₂) s), by
        rw [← map_comp, ← map_comp]
        rfl⟩ :
        { p : F.sec K₁ × F.sec K₂ //
          F.map (interLeft K₁ K₂) p.1 = F.map (interRight K₁ K₂) p.2 }))
  collapse_bij : ∀ (d : Nat), 2 ≤ d → ∀ (k : Fin (d + 1)),
    Function.Bijective (F.map (hornIncl d k))

/-- Natural transformation (sheaf morphism) between two `SimplicialData`. -/
structure SheafHom (F₁ F₂ : SimplicialData) where
  app : ∀ {n : Nat} (K : SimplicialComplex n), F₁.sec K → F₂.sec K
  natural : ∀ {n m : Nat} {K : SimplicialComplex n} {L : SimplicialComplex m}
    (f : SimplicialMap K L) (s : F₁.sec L),
    app K (F₁.map f s) = F₂.map f (app L s)

/-- `K` is obtained from subcomplex `L` by attaching a `d`-simplex along its `k`-th horn
(equivalently, `K ↘ L` is an elementary collapse of a `d`-simplex). -/
def IsElementaryCollapse {n : Nat} (d : Nat) (k : Fin (d + 1))
    (K L : SimplicialComplex n) (f : SimplicialMap (stdSimplex d) K) : Prop :=
  (∀ s, L.mem s = true → K.mem s = true) ∧
  (∀ i j : Fin (d + 1), i.val < j.val → (f.toFun i).val < (f.toFun j).val) ∧
  (∀ s, K.mem s = true ↔ L.mem s = true ∨
    ∃ t, (stdSimplex d).mem t = true ∧ t.map f.toFun = s) ∧
  (∀ s, (L.mem s = true ∧ ∃ t, (stdSimplex d).mem t = true ∧ t.map f.toFun = s) ↔
    ∃ t, (horn d k).mem t = true ∧ t.map f.toFun = s)

/-- A `G`-valued 1-cocycle on a finite ordered simplicial complex `K`
(sections of the nerve sheaf `BG`). -/
structure Cocycle (G : Type) [Group G] {n : Nat} (K : SimplicialComplex n) where
  val : (u v : Fin n) → u.val < v.val → K.mem [u, v] = true → G
  cocycle : ∀ (u v w : Fin n) (huv : u.val < v.val) (hvw : v.val < w.val)
    (h : K.mem [u, v, w] = true),
    val u v huv (K.downward [u, v] [u, v, w] h (by simp)
      (by simp [strictlySorted, huv]) (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)) *
    val v w hvw (K.downward [v, w] [u, v, w] h (by simp)
      (by simp [strictlySorted, hvw]) (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)) =
    val u w (Nat.lt_trans huv hvw) (K.downward [u, w] [u, v, w] h (by simp)
      (by simp [strictlySorted, Nat.lt_trans huv hvw]) (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp))

/-- Pullback of a `G`-valued 1-cocycle along a weakly monotone simplicial map. -/
def cocyclePullback {G : Type} [Group G] {n m : Nat} {K : SimplicialComplex n}
    {L : SimplicialComplex m} (f : SimplicialMap K L) (c : Cocycle G L) : Cocycle G K where
  val := fun u v huv hmem =>
    if hlt : (f.toFun u).val < (f.toFun v).val then
      c.val (f.toFun u) (f.toFun v) hlt (by
        have hmap := f.map_mem [u, v] hmem
        have hne : f.toFun u ≠ f.toFun v := fun heq => Nat.lt_irrefl _ (heq ▸ hlt)
        simp only [List.map, dedupAdj, if_neg hne] at hmap
        exact hmap)
    else
      1
  cocycle := fun u v w huv hvw hmem => by
    have hfu_fv : (f.toFun u).val ≤ (f.toFun v).val := f.mono u v (Nat.le_of_lt huv)
    have hfv_fw : (f.toFun v).val ≤ (f.toFun w).val := f.mono v w (Nat.le_of_lt hvw)
    by_cases h1 : (f.toFun u).val < (f.toFun v).val
    · by_cases h2 : (f.toFun v).val < (f.toFun w).val
      · have h3 : (f.toFun u).val < (f.toFun w).val := Nat.lt_trans h1 h2
        rw [dif_pos h1, dif_pos h2, dif_pos h3]
        have hmap := f.map_mem [u, v, w] hmem
        have hne1 : f.toFun u ≠ f.toFun v := fun heq => Nat.lt_irrefl _ (heq ▸ h1)
        have hne2 : f.toFun v ≠ f.toFun w := fun heq => Nat.lt_irrefl _ (heq ▸ h2)
        simp only [List.map, dedupAdj, if_neg hne1, if_neg hne2] at hmap
        exact c.cocycle (f.toFun u) (f.toFun v) (f.toFun w) h1 h2 hmap
      · have heq : f.toFun v = f.toFun w := Fin.ext (Nat.le_antisymm hfv_fw (Nat.not_lt.mp h2))
        have h3 : (f.toFun u).val < (f.toFun w).val := heq ▸ h1
        rw [dif_pos h1, dif_neg h2, dif_pos h3, mul_one]
        simp only [heq]
    · have heq : f.toFun u = f.toFun v := Fin.ext (Nat.le_antisymm hfu_fv (Nat.not_lt.mp h1))
      by_cases h2 : (f.toFun v).val < (f.toFun w).val
      · have h3 : (f.toFun u).val < (f.toFun w).val := heq ▸ h2
        rw [dif_neg h1, dif_pos h2, dif_pos h3, one_mul]
        simp only [heq]
      · have h3 : ¬ (f.toFun u).val < (f.toFun w).val := by omega
        rw [dif_neg h1, dif_neg h2, dif_neg h3, mul_one]

/-- The nerve presheaf `BG` of a group `G`. -/
def nerveData (G : Type) [Group G] : SimplicialData where
  sec := fun K => Cocycle G K
  map := fun f c => cocyclePullback f c

/-- Evaluation of a section of `BG` on `Δ¹` at the unique edge `[0, 1]`. -/
def nerveEdgeEval (G : Type) [Group G] (c : Cocycle G (stdSimplex 1)) : G :=
  c.val ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) (by decide)

/-- The canonical sheaf morphism `Bφ : BG → BH` induced by a group homomorphism `φ : G →* H`. -/
def homToSheafHom {G H : Type} [Group G] [Group H] (φ : G →* H) :
    SheafHom (nerveData G) (nerveData H) where
  app := fun K c =>
    ({ val := fun u v huv hmem => φ (c.val u v huv hmem)
       cocycle := fun u v w huv hvw hmem => by
         rw [← map_mul, c.cocycle u v w huv hvw hmem] } : Cocycle H K)
  natural := fun f c => by
    cases c
    dsimp [nerveData, cocyclePullback]
    congr 1
    funext u v huv hmem
    split
    · rfl
    · exact map_one φ

/-- Weakly monotone predicate for a list of vertices in `Fin n`. -/
def weaklySorted {n : Nat} : List (Fin n) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.val ≤ b.val) && weaklySorted (b :: rest)

/-- Project a prism vertex in `Fin (2 * n)` back to `Fin n`. -/
def prismProj {n : Nat} (x : Fin (2 * n)) : Fin n :=
  if h : x.val < n then ⟨x.val, h⟩ else ⟨x.val - n, by omega⟩

/-- The simplicial prism `K × Δ¹` on `2 * n` vertices (standard shuffle triangulation). -/
def prism {n : Nat} (K : SimplicialComplex n) : SimplicialComplex (2 * n) where
  mem := fun s =>
    !s.isEmpty && strictlySorted s &&
    weaklySorted (s.map prismProj) &&
    K.mem (dedupAdj (s.map prismProj))
  valid := fun s h => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    exact ⟨h.1.1.1, h.1.1.2⟩
  downward := fun s t ht hne hsort hsub => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at ht ⊢
    have hweak : ∀ (l₁ l₂ : List (Fin (2 * n))),
        strictlySorted l₁ = true → strictlySorted l₂ = true →
        weaklySorted (l₂.map prismProj) = true →
        (∀ x, x ∈ l₁ → x ∈ l₂) → weaklySorted (l₁.map prismProj) = true := by
      have hweak_mem : ∀ (l : List (Fin (2 * n))) (a : Fin (2 * n)),
          weaklySorted ((a :: l).map prismProj) = true →
          ∀ y, y ∈ l → (prismProj a).val ≤ (prismProj y).val := by
        intro l
        induction l with
        | nil => intro _ _ _ hy; exact absurd hy (by simp)
        | cons b bs ih =>
          intro a hw y hy
          simp only [List.map, weaklySorted, Bool.and_eq_true, decide_eq_true_eq] at hw
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hw.1
          · exact Nat.le_trans hw.1 (ih b hw.2 y hy')
      have hlt_all : ∀ {x : Fin (2 * n)} {xs : List (Fin (2 * n))},
          strictlySorted (x :: xs) = true → ∀ y, y ∈ xs → x.val < y.val := by
        intro x xs hxs
        induction xs generalizing x with
        | nil => intro _ hy; exact absurd hy (by simp)
        | cons b bs ihx =>
          intro y hy
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hxs
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hxs.1
          · exact Nat.lt_trans hxs.1 (ihx hxs.2 y hy')
      have htail_s : ∀ {x : Fin (2 * n)} {xs : List (Fin (2 * n))},
          strictlySorted (x :: xs) = true → strictlySorted xs = true := by
        intro x xs hxs
        cases xs with
        | nil => rfl
        | cons _ _ => simp only [strictlySorted, Bool.and_eq_true] at hxs; exact hxs.2
      have htail_w : ∀ {x : Fin (2 * n)} {xs : List (Fin (2 * n))},
          weaklySorted ((x :: xs).map prismProj) = true → weaklySorted (xs.map prismProj) = true := by
        intro x xs hxw
        cases xs with
        | nil => rfl
        | cons _ _ => simp only [List.map, weaklySorted, Bool.and_eq_true] at hxw; exact hxw.2
      have hpair : ∀ (l₂ : List (Fin (2 * n))) (a b : Fin (2 * n)),
          strictlySorted l₂ = true → weaklySorted (l₂.map prismProj) = true →
          a ∈ l₂ → b ∈ l₂ → a.val < b.val → (prismProj a).val ≤ (prismProj b).val := by
        intro l₂
        induction l₂ with
        | nil => intro _ _ _ _ ha; exact absurd ha (by simp)
        | cons x xs ih =>
          intro a b hs hw ha hb hab
          rcases List.mem_cons.mp ha with rfl | ha'
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact absurd hab (Nat.lt_irrefl _)
            · exact hweak_mem xs a hw b hb'
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact absurd (Nat.lt_trans (hlt_all hs a ha') hab) (Nat.lt_irrefl _)
            · exact ih a b (htail_s hs) (htail_w hw) ha' hb' hab
      intro l₁ l₂ hs₁ hs₂ hw₂ hinc
      induction l₁ with
      | nil => rfl
      | cons a as ih =>
        cases as with
        | nil => rfl
        | cons b bs =>
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs₁
          simp only [List.map, weaklySorted, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hpair l₂ a b hs₂ hw₂ (hinc a (List.mem_cons_self ..))
            (hinc b (List.mem_cons_of_mem a (List.mem_cons_self ..))) hs₁.1,
            ih hs₁.2 (fun x hx => hinc x (List.mem_cons_of_mem a hx))⟩
    have hws : weaklySorted (s.map prismProj) = true := hweak s t hsort ht.1.1.2 ht.1.2 hsub
    have hdedup_ne : ∀ l : List (Fin n), l ≠ [] → dedupAdj l ≠ [] := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a tl ih =>
        cases tl with
        | nil => intro _; simp [dedupAdj]
        | cons b rest =>
          intro _
          simp only [dedupAdj]
          by_cases hab : a = b
          · rw [if_pos hab]; exact ih (by simp)
          · rw [if_neg hab]; simp
    have hdedup_sort : ∀ l : List (Fin n), weaklySorted l = true → strictlySorted (dedupAdj l) = true := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        cases tl with
        | nil => intro _; rfl
        | cons b rest =>
          intro hw
          simp only [weaklySorted, Bool.and_eq_true, decide_eq_true_eq] at hw
          simp only [dedupAdj]
          by_cases hab : a = b
          · rw [if_pos hab]; exact ih hw.2
          · rw [if_neg hab]
            have hhd : ∀ (x : Fin n) (xs : List (Fin n)),
                ∃ ys, dedupAdj (x :: xs) = x :: ys := by
              intro x xs
              induction xs generalizing x with
              | nil => exact ⟨[], rfl⟩
              | cons y ys ihxs =>
                simp only [dedupAdj]
                by_cases hxy : x = y
                · rw [if_pos hxy, hxy]; exact ihxs y
                · rw [if_neg hxy]; exact ⟨dedupAdj (y :: ys), rfl⟩
            rcases hhd b rest with ⟨ys, hys⟩
            have hrec := ih hw.2
            rw [hys] at hrec ⊢
            have hlt : a.val < b.val := Nat.lt_of_le_of_ne hw.1 (fun heq => hab (Fin.ext heq))
            simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hlt, hrec⟩
    have hdedup_mem : ∀ (l : List (Fin n)) (x : Fin n), x ∈ dedupAdj l ↔ x ∈ l := by
      intro l x
      induction l with
      | nil => simp [dedupAdj]
      | cons a tl ih =>
        cases tl with
        | nil => simp [dedupAdj]
        | cons b rest =>
          simp only [dedupAdj]
          by_cases hab : a = b
          · rw [if_pos hab, ih]
            constructor
            · intro h; exact List.mem_cons_of_mem a h
            · intro h
              rcases List.mem_cons.mp h with rfl | h'
              · rw [hab]; exact List.mem_cons_self ..
              · exact h'
          · rw [if_neg hab, List.mem_cons, ih]
            simp only [List.mem_cons]
    refine ⟨⟨⟨hne, hsort⟩, hws⟩, K.downward (dedupAdj (s.map prismProj)) (dedupAdj (t.map prismProj)) ht.2
      (hdedup_ne _ (by cases s with | nil => exact absurd rfl hne | cons _ _ => simp))
      (hdedup_sort _ hws) ?_⟩
    intro x hx
    rw [hdedup_mem] at hx ⊢
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact List.mem_map.mpr ⟨y, hsub y hy, rfl⟩

/-- Bottom inclusion `K × {0} ↪ K × Δ¹`. -/
def prismBot {n : Nat} (K : SimplicialComplex n) : SimplicialMap K (prism K) where
  toFun := fun i => ⟨i.val, by omega⟩
  mono := fun _ _ h => h
  map_mem := fun s hs => by
    have hvalid := K.valid s hs
    have hdedup : ∀ l : List (Fin n), strictlySorted l = true →
        dedupAdj (l.map (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (2 * n)))) =
        l.map (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (2 * n))) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        cases tl with
        | nil => intro _; rfl
        | cons b rest =>
          intro h
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
          have hne : (⟨a.val, by omega⟩ : Fin (2 * n)) ≠ ⟨b.val, by omega⟩ := fun heq =>
            Nat.lt_irrefl a.val (congrArg Fin.val heq ▸ h.1)
          simp only [List.map, dedupAdj, if_neg hne]
          exact congrArg _ (ih h.2)
    have hproj : ∀ l : List (Fin n),
        (l.map (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (2 * n)))).map prismProj = l := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.map, prismProj, dif_pos a.isLt]
        exact congrArg (a :: ·) ih
    have hsort_bot : ∀ l : List (Fin n), strictlySorted l = true →
        strictlySorted (l.map (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (2 * n)))) = true := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        cases tl with
        | nil => intro _; rfl
        | cons b rest =>
          intro h
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [List.map, strictlySorted, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨h.1, ih h.2⟩
    have hweak_of_strict : ∀ l : List (Fin n), strictlySorted l = true → weaklySorted l = true := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        cases tl with
        | nil => intro _; rfl
        | cons b rest =>
          intro h
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [weaklySorted, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.le_of_lt h.1, ih h.2⟩
    have hdedup_id : ∀ l : List (Fin n), strictlySorted l = true → dedupAdj l = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        cases tl with
        | nil => intro _; rfl
        | cons b rest =>
          intro h
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
          have hne : a ≠ b := fun heq => Nat.lt_irrefl a.val (heq ▸ h.1)
          simp only [dedupAdj, if_neg hne]
          exact congrArg (a :: ·) (ih h.2)
    rw [hdedup s hvalid.2]
    simp only [prism, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, hproj s,
      hdedup_id s hvalid.2]
    exact ⟨⟨⟨by cases s with | nil => exact absurd rfl hvalid.1 | cons _ _ => simp,
      hsort_bot s hvalid.2⟩, hweak_of_strict s hvalid.2⟩, hs⟩

/-- Top inclusion `K × {1} ↪ K × Δ¹`. -/
def prismTop {n : Nat} (K : SimplicialComplex n) : SimplicialMap K (prism K) where
  toFun := fun i => ⟨n + i.val, by omega⟩
  mono := fun _ _ h => Nat.add_le_add_left h n
  map_mem := fun s hs => by
    have hvalid := K.valid s hs
    have hdedup : ∀ l : List (Fin n), strictlySorted l = true →
        dedupAdj (l.map (fun i : Fin n => (⟨n + i.val, by omega⟩ : Fin (2 * n)))) =
        l.map (fun i : Fin n => (⟨n + i.val, by omega⟩ : Fin (2 * n))) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        cases tl with
        | nil => intro _; rfl
        | cons b rest =>
          intro h
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
          have hne : (⟨n + a.val, by omega⟩ : Fin (2 * n)) ≠ ⟨n + b.val, by omega⟩ := fun heq => by
            have hv : n + a.val = n + b.val := congrArg Fin.val heq
            omega
          simp only [List.map, dedupAdj, if_neg hne]
          exact congrArg _ (ih h.2)
    have hproj : ∀ l : List (Fin n),
        (l.map (fun i : Fin n => (⟨n + i.val, by omega⟩ : Fin (2 * n)))).map prismProj = l := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih =>
        have hnot : ¬ (n + a.val < n) := by omega
        have heq : (⟨n + a.val - n, by omega⟩ : Fin n) = a := Fin.ext (by simp)
        simp only [List.map, prismProj, dif_neg hnot, heq]
        exact congrArg (a :: ·) ih
    have hsort_top : ∀ l : List (Fin n), strictlySorted l = true →
        strictlySorted (l.map (fun i : Fin n => (⟨n + i.val, by omega⟩ : Fin (2 * n)))) = true := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        cases tl with
        | nil => intro _; rfl
        | cons b rest =>
          intro h
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [List.map, strictlySorted, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by omega, ih h.2⟩
    have hweak_of_strict : ∀ l : List (Fin n), strictlySorted l = true → weaklySorted l = true := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        cases tl with
        | nil => intro _; rfl
        | cons b rest =>
          intro h
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [weaklySorted, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.le_of_lt h.1, ih h.2⟩
    have hdedup_id : ∀ l : List (Fin n), strictlySorted l = true → dedupAdj l = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        cases tl with
        | nil => intro _; rfl
        | cons b rest =>
          intro h
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
          have hne : a ≠ b := fun heq => Nat.lt_irrefl a.val (heq ▸ h.1)
          simp only [dedupAdj, if_neg hne]
          exact congrArg (a :: ·) (ih h.2)
    rw [hdedup s hvalid.2]
    simp only [prism, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, hproj s,
      hdedup_id s hvalid.2]
    exact ⟨⟨⟨by cases s with | nil => exact absurd rfl hvalid.1 | cons _ _ => simp,
      hsort_top s hvalid.2⟩, hweak_of_strict s hvalid.2⟩, hs⟩

/-- Two 1-cocycles on `K` are prism-homotopic if they extend to a cocycle on `K × Δ¹`. -/
def PrismHomotopic {G : Type} [Group G] {n : Nat} {K : SimplicialComplex n}
    (s t : Cocycle G K) : Prop :=
  ∃ P : Cocycle G (prism K),
    cocyclePullback (prismBot K) P = s ∧ cocyclePullback (prismTop K) P = t

/-- Two 1-cocycles on `K` are gauge-equivalent if they differ by a 0-cochain `h : Fin n → G`. -/
def GaugeEquivalent {G : Type} [Group G] {n : Nat} {K : SimplicialComplex n}
    (s t : Cocycle G K) : Prop :=
  ∃ h : Fin n → G, ∀ (u v : Fin n) (huv : u.val < v.val) (hmem : K.mem [u, v] = true),
    t.val u v huv hmem = (h u)⁻¹ * s.val u v huv hmem * h v

/-- The triangulated square `Δ¹ × Δ¹` has a `BG`-section with boundary `(a, b, a, b)`. -/
def SquareFillable {G : Type} [Group G] (a b : G) : Prop :=
  ∃ P : Cocycle G (prism (stdSimplex 1)),
    P.val ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) (by decide) = a ∧
    P.val ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) = a ∧
    P.val ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide) = b ∧
    P.val ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) = b

/-- The triangulated square `Δ¹ × Δ¹` admits a cylinder homotopy from `a` to `b`
(bottom edge `a`, top edge `b`, and equal vertical edges). -/
def CylinderHomotopic {G : Type} [Group G] (a b : G) : Prop :=
  ∃ P : Cocycle G (prism (stdSimplex 1)),
    P.val ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) (by decide) = a ∧
    P.val ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) = b ∧
    P.val ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide) =
      P.val ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide)

theorem main :
    -- (1) Nerve sheaf of any group G is a GroupSheaf recovering G on Δ¹ with d ≤ 1 collapse surjectivity
    (∀ (G : Type) [Group G],
      IsGroupSheaf (nerveData G) ∧
      Function.Bijective (nerveEdgeEval G) ∧
      (∀ (d : Nat), d ≤ 1 → ∀ (k : Fin (d + 1)),
        Function.Surjective ((nerveData G).map (hornIncl d k)))) ∧
    -- (2) Elementary collapse invariance for any GroupSheaf and any d-simplex collapse (d ≥ 2)
    (∀ (F : SimplicialData), IsGroupSheaf F →
      ∀ (n d : Nat), 2 ≤ d → ∀ (k : Fin (d + 1)) (K L : SimplicialComplex n)
        (f : SimplicialMap (stdSimplex d) K) (h : IsElementaryCollapse d k K L f),
        Function.Bijective (F.map (subIncl L K h.1))) ∧
    -- (3) Reconstruction & Natural Equivalence: every GroupSheaf F induces a canonical
    --     Group structure on F(Δ¹) and is naturally isomorphic to nerveData (F(Δ¹))
    (∀ (F : SimplicialData), IsGroupSheaf F →
      ∃ (inst : Group (F.sec (stdSimplex 1))),
        (∀ (pt : F.sec (stdSimplex 0)),
          @One.one _ inst.toOne = F.map constToPoint pt) ∧
        (∀ (σ : F.sec (stdSimplex 2)),
          F.map edge02 σ = @HMul.hMul _ _ _ (@instHMul _ inst.toMul)
            (F.map edge01 σ) (F.map edge12 σ)) ∧
        (∃ (η : SheafHom F (@nerveData (F.sec (stdSimplex 1)) inst)),
          ∀ {n : Nat} (K : SimplicialComplex n), Function.Bijective (η.app K))) ∧
    -- (4) Geometric manifestations of basic group theory
    (∀ (G H : Type) [Group G] [Group H],
      Function.Bijective (homToSheafHom (G := G) (H := H))) ∧
    (∀ (G : Type) [Group G] (n : Nat) (K : SimplicialComplex n) (s t : Cocycle G K),
      PrismHomotopic s t ↔ GaugeEquivalent s t) ∧
    (∀ (G : Type) [Group G] (a b : G),
      a * b = b * a ↔ SquareFillable a b) ∧
    (∀ (G : Type) [Group G] (a b : G),
      (∃ h : G, b = h⁻¹ * a * h) ↔ CylinderHomotopic a b) := by
  sorry

end OMA.S_mo_225332
