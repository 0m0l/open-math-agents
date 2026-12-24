import OMAStatements.S_mo_488761

namespace OMA.P_mo_488761

open OMA.S_mo_488761

/-! ### Part 1: Polynomial Algebra & Splits Formula -/

private theorem length_pos_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact False.elim (h rfl)
  | cons _ _ => simp

private theorem coeff_nil (w : Word) : coeff [] w = 0 := rfl

private theorem coeff_cons (p : Word × Int) (rest : Poly) (w : Word) :
    coeff (p :: rest) w = (if p.1 = w then p.2 else 0) + coeff rest w := rfl

private theorem coeff_add (P Q : Poly) (w : Word) :
    coeff (polyAdd P Q) w = coeff P w + coeff Q w := by
  induction P with
  | nil => simp [polyAdd, coeff]
  | cons p rest ih =>
    simp only [polyAdd] at ih ⊢
    simp only [List.cons_append, coeff_cons, ih]
    omega

private theorem coeff_scale (c : Int) (P : Poly) (w : Word) :
    coeff (polyScale c P) w = c * coeff P w := by
  induction P with
  | nil => simp [polyScale, coeff]
  | cons p rest ih =>
    simp only [polyScale] at ih ⊢
    simp only [List.map_cons, coeff_cons, ih]
    split
    · rw [Int.mul_add]
    · rw [Int.zero_add, Int.zero_add]

private theorem coeff_neg (P : Poly) (w : Word) :
    coeff (polyNeg P) w = -coeff P w := by
  simp only [polyNeg, coeff_scale]
  omega

private theorem polyEq_refl (P : Poly) : PolyEq P P := fun _ => rfl

private theorem polyEq_symm {P Q : Poly} (h : PolyEq P Q) : PolyEq Q P :=
  fun w => (h w).symm

private theorem polyEq_trans {P Q R : Poly} (h1 : PolyEq P Q) (h2 : PolyEq Q R) : PolyEq P R :=
  fun w => (h1 w).trans (h2 w)

private theorem coeff_single (u w : Word) (c : Int) :
    coeff [(u, c)] w = if u = w then c else 0 := by
  simp [coeff]

private def splits : Word → List (Word × Word)
  | [] => [([], [])]
  | a :: t => ([], a :: t) :: (splits t).map (fun uv => (a :: uv.1, uv.2))

private def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

private theorem sumInt_append (l₁ l₂ : List Int) :
    sumInt (l₁ ++ l₂) = sumInt l₁ + sumInt l₂ := by
  induction l₁ with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [List.cons_append, sumInt, ih]; omega

private theorem sumInt_map_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt (l.map (fun x => f x + g x)) = sumInt (l.map f) + sumInt (l.map g) := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [List.map_cons, sumInt, ih]; omega

private theorem sumInt_map_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumInt (l.map (fun x => c * f x)) = c * sumInt (l.map f) := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [List.map_cons, sumInt, ih, Int.mul_add]

private theorem sumInt_map_mul_right {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumInt (l.map (fun x => f x * c)) = sumInt (l.map f) * c := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [List.map_cons, sumInt, ih, Int.add_mul]

private theorem sumInt_map_zero {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x ∈ l, f x = 0) : sumInt (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumInt]
    rw [hf x (List.mem_cons_self ..), ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))]
    rfl

private theorem splits_append_eq (w : Word) :
    ∀ uv ∈ splits w, uv.1 ++ uv.2 = w := by
  induction w with
  | nil =>
    intro uv huv
    simp only [splits, List.mem_singleton] at huv
    rw [huv]; rfl
  | cons a t ih =>
    intro uv huv
    simp only [splits, List.mem_cons, List.mem_map] at huv
    rcases huv with rfl | ⟨uv', huv', rfl⟩
    · rfl
    · simp only [List.cons_append, ih uv' huv']

private theorem mem_splits_iff (u v w : Word) :
    (u, v) ∈ splits w ↔ u ++ v = w := by
  constructor
  · exact splits_append_eq w (u, v)
  · intro huv
    induction u generalizing w with
    | nil =>
      simp only [List.nil_append] at huv
      subst huv
      cases v with
      | nil => simp [splits]
      | cons a t => simp [splits]
    | cons a us ih =>
      simp only [List.cons_append] at huv
      subst huv
      simp only [splits, List.mem_cons, List.mem_map]
      right
      exact ⟨(us, v), ih (us ++ v) rfl, rfl⟩

private theorem splits_nodup (w : Word) : (splits w).Nodup := by
  induction w with
  | nil => simp [splits]
  | cons a t ih =>
    simp only [splits, List.nodup_cons, List.mem_map]
    constructor
    · intro ⟨uv, _, h⟩
      have h1 : a :: uv.1 = [] := congrArg Prod.fst h
      cases h1
    · exact List.pairwise_map.mpr (ih.imp (fun {x y} (hne : x ≠ y) (heq : (a :: x.1, x.2) = (a :: y.1, y.2)) => hne (Prod.ext (List.cons.inj (Prod.mk.inj heq).1).2 (Prod.mk.inj heq).2)))

private theorem sumInt_map_ite_unique {α : Type} [DecidableEq α] (l : List α) (x₀ : α)
    (hnd : l.Nodup) (f : α → Int) :
    sumInt (l.map (fun x => if x = x₀ then f x else 0)) = if x₀ ∈ l then f x₀ else 0 := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, sumInt, List.mem_cons]
    refine Or.elim (Decidable.em (x = x₀)) (fun hx => ?_) (fun hx => ?_)
    · subst hx
      have hrest : sumInt (xs.map (fun y => if y = x then f y else 0)) = 0 := by
        apply sumInt_map_zero
        intro y hy
        split
        · rename_i h; subst h; exact False.elim (hnd.1 hy)
        · rfl
      rw [if_pos rfl, hrest, if_pos (Or.inl rfl)]
      omega
    · rw [if_neg hx, ih hnd.2]
      have hiff : (x₀ = x ∨ x₀ ∈ xs) ↔ x₀ ∈ xs :=
        ⟨fun h => h.elim (fun heq => False.elim (hx heq.symm)) id, Or.inr⟩
      simp only [hiff, Int.zero_add]

private theorem coeff_polyMul_single_single (u v w : Word) (c d : Int) :
    coeff (polyMul [(u, c)] [(v, d)]) w =
      sumInt ((splits w).map (fun xy => coeff [(u, c)] xy.1 * coeff [(v, d)] xy.2)) := by
  have hL : coeff (polyMul [(u, c)] [(v, d)]) w = if u ++ v = w then c * d else 0 := by
    simp [polyMul, coeff]
  have hR : sumInt ((splits w).map (fun xy => coeff [(u, c)] xy.1 * coeff [(v, d)] xy.2)) =
      sumInt ((splits w).map (fun xy => if xy = (u, v) then c * d else 0)) := by
    congr 1
    apply List.map_congr_left
    intro xy _
    simp only [coeff_single]
    refine Or.elim (Decidable.em (xy = (u, v))) (fun h1 => ?_) (fun h1 => ?_)
    · subst h1; simp
    · simp only [if_neg h1]
      refine Or.elim (Decidable.em (u = xy.1)) (fun hu => ?_) (fun hu => ?_)
      · refine Or.elim (Decidable.em (v = xy.2)) (fun hv => ?_) (fun hv => ?_)
        · exfalso; apply h1; exact Prod.ext hu.symm hv.symm
        · simp [hu, hv]
      · simp [hu]
  rw [hL, hR, sumInt_map_ite_unique (splits w) (u, v) (splits_nodup w) (fun _ => c * d)]
  refine Or.elim (Decidable.em (u ++ v = w)) (fun huv => ?_) (fun huv => ?_)
  · rw [if_pos huv, if_pos ((mem_splits_iff u v w).mpr huv)]
  · rw [if_neg huv, if_neg (fun h => huv ((mem_splits_iff u v w).mp h))]

private theorem coeff_polyMul_cons_left (p : Word × Int) (P Q : Poly) (w : Word) :
    coeff (polyMul (p :: P) Q) w = coeff (polyMul [p] Q) w + coeff (polyMul P Q) w := by
  simp only [polyMul, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact coeff_add _ _ w

private theorem coeff_polyMul_single_cons (p q : Word × Int) (Q : Poly) (w : Word) :
    coeff (polyMul [p] (q :: Q)) w = coeff (polyMul [p] [q]) w + coeff (polyMul [p] Q) w := by
  simp only [polyMul, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
    List.map_nil, coeff_cons, coeff_nil]
  omega

private theorem coeff_polyMul (P Q : Poly) (w : Word) :
    coeff (polyMul P Q) w = sumInt ((splits w).map (fun xy => coeff P xy.1 * coeff Q xy.2)) := by
  induction P with
  | nil =>
    simp only [polyMul, List.flatMap_nil, coeff_nil]
    symm
    apply sumInt_map_zero
    intro xy _; simp
  | cons p rest ihP =>
    rw [coeff_polyMul_cons_left, ihP]
    have hsingle : coeff (polyMul [p] Q) w =
        sumInt ((splits w).map (fun xy => coeff [p] xy.1 * coeff Q xy.2)) := by
      clear ihP
      induction Q with
      | nil =>
        simp only [polyMul, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          coeff_nil]
        symm
        apply sumInt_map_zero
        intro xy _; simp
      | cons q qrest ihQ =>
        rw [coeff_polyMul_single_cons, ihQ, coeff_polyMul_single_single p.1 q.1 w p.2 q.2]
        rw [← sumInt_map_add]
        congr 1
        apply List.map_congr_left
        intro xy _
        simp only [coeff_cons, coeff_nil, Int.add_zero]
        rw [Int.mul_add]
    rw [hsingle, ← sumInt_map_add]
    congr 1
    apply List.map_congr_left
    intro xy _
    simp only [coeff_cons, coeff_nil, Int.add_zero]
    rw [Int.add_mul]

private theorem polyMul_congr {P₁ P₂ Q₁ Q₂ : Poly} (hP : PolyEq P₁ P₂) (hQ : PolyEq Q₁ Q₂) :
    PolyEq (polyMul P₁ Q₁) (polyMul P₂ Q₂) := by
  intro w
  rw [coeff_polyMul, coeff_polyMul]
  congr 1
  apply List.map_congr_left
  intro xy _
  rw [hP xy.1, hQ xy.2]

private theorem polyMul_add_left (P₁ P₂ Q : Poly) :
    PolyEq (polyMul (polyAdd P₁ P₂) Q) (polyAdd (polyMul P₁ Q) (polyMul P₂ Q)) := by
  intro w
  rw [coeff_add, coeff_polyMul, coeff_polyMul, coeff_polyMul, ← sumInt_map_add]
  congr 1
  apply List.map_congr_left
  intro xy _
  rw [coeff_add, Int.add_mul]

private theorem polyMul_add_right (P Q₁ Q₂ : Poly) :
    PolyEq (polyMul P (polyAdd Q₁ Q₂)) (polyAdd (polyMul P Q₁) (polyMul P Q₂)) := by
  intro w
  rw [coeff_add, coeff_polyMul, coeff_polyMul, coeff_polyMul, ← sumInt_map_add]
  congr 1
  apply List.map_congr_left
  intro xy _
  rw [coeff_add, Int.mul_add]

private theorem polyMul_scale_left (c : Int) (P Q : Poly) :
    PolyEq (polyMul (polyScale c P) Q) (polyScale c (polyMul P Q)) := by
  intro w
  rw [coeff_scale, coeff_polyMul, coeff_polyMul, ← sumInt_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro xy _
  rw [coeff_scale, Int.mul_assoc]

private theorem polyMul_scale_right (c : Int) (P Q : Poly) :
    PolyEq (polyMul P (polyScale c Q)) (polyScale c (polyMul P Q)) := by
  intro w
  rw [coeff_scale, coeff_polyMul, coeff_polyMul, ← sumInt_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro xy _
  rw [coeff_scale]
  rw [← Int.mul_assoc, Int.mul_comm (coeff P xy.1) c, Int.mul_assoc]

private theorem polyMul_nil_left (Q : Poly) : PolyEq (polyMul [] Q) [] :=
  fun _ => rfl

private theorem polyMul_nil_right (P : Poly) : PolyEq (polyMul P []) [] := by
  intro w
  rw [coeff_polyMul, coeff_nil]
  apply sumInt_map_zero
  intro xy _; simp [coeff_nil]

private theorem polyMul_assoc (P Q R : Poly) :
    PolyEq (polyMul (polyMul P Q) R) (polyMul P (polyMul Q R)) := by
  induction P with
  | nil => intro w; rfl
  | cons p restP ihP =>
    intro w
    have hcons : PolyEq (p :: restP) (polyAdd [p] restP) := fun _ => by
      simp [polyAdd, coeff_cons]
    have hL := polyMul_congr (polyMul_congr hcons (polyEq_refl Q)) (polyEq_refl R) w
    have hR := polyMul_congr hcons (polyEq_refl (polyMul Q R)) w
    rw [hL, hR, polyMul_add_left [p] restP Q |> fun h => polyMul_congr h (polyEq_refl R) w,
      polyMul_add_left, coeff_add, polyMul_add_left, coeff_add, ihP w]
    congr 1
    clear ihP hcons hL hR restP
    induction Q with
    | nil =>
      rw [polyMul_congr (polyMul_nil_right [p]) (polyEq_refl R) w,
          polyMul_congr (polyEq_refl [p]) (polyMul_nil_left R) w,
          polyMul_nil_left R w, polyMul_nil_right [p] w]
    | cons q restQ ihQ =>
      have hq : PolyEq (q :: restQ) (polyAdd [q] restQ) := fun _ => by
        simp [polyAdd, coeff_cons]
      have h1 := polyMul_congr (polyMul_congr (polyEq_refl [p]) hq) (polyEq_refl R) w
      have h2 := polyMul_congr (polyEq_refl [p]) (polyMul_congr hq (polyEq_refl R)) w
      rw [h1, h2, polyMul_add_right [p] [q] restQ |> fun h => polyMul_congr h (polyEq_refl R) w,
        polyMul_add_left, coeff_add,
        polyMul_add_left [q] restQ R |> fun h => polyMul_congr (polyEq_refl [p]) h w,
        polyMul_add_right, coeff_add, ihQ]
      congr 1
      clear ihQ hq h1 h2 restQ
      induction R with
      | nil =>
        rw [polyMul_nil_right, polyMul_nil_right [q] |> fun h => polyMul_congr (polyEq_refl [p]) h w,
          polyMul_nil_right]
      | cons r restR ihR =>
        have hr : PolyEq (r :: restR) (polyAdd [r] restR) := fun _ => by
          simp [polyAdd, coeff_cons]
        have h1 := polyMul_congr (polyEq_refl (polyMul [p] [q])) hr w
        have h2 := polyMul_congr (polyEq_refl [p]) (polyMul_congr (polyEq_refl [q]) hr) w
        rw [h1, h2, polyMul_add_right, coeff_add,
          polyMul_add_right [q] [r] restR |> fun h => polyMul_congr (polyEq_refl [p]) h w,
          polyMul_add_right, coeff_add, ihR]
        congr 1
        simp only [polyMul, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, coeff_single, List.append_assoc, Int.mul_assoc]

private theorem bracket_congr {P₁ P₂ Q₁ Q₂ : Poly} (hP : PolyEq P₁ P₂) (hQ : PolyEq Q₁ Q₂) :
    PolyEq (bracket P₁ Q₁) (bracket P₂ Q₂) := by
  intro w
  simp only [bracket, coeff_add, coeff_neg]
  rw [polyMul_congr hP hQ w, polyMul_congr hQ hP w]

private theorem bracket_nil_right (P : Poly) : PolyEq (bracket P []) [] := by
  intro w
  simp only [bracket, coeff_add, coeff_neg, polyMul_nil_right P w, polyMul_nil_left P w, coeff_nil]
  rfl

private theorem bracket_self (P : Poly) : PolyEq (bracket P P) [] := by
  intro w
  simp only [bracket, coeff_add, coeff_neg, coeff_nil]
  omega

private theorem bracket_antisymm (P Q : Poly) :
    PolyEq (bracket P Q) (polyNeg (bracket Q P)) := by
  intro w
  simp only [bracket, coeff_add, coeff_neg]
  omega

private theorem bracket_add_left (P₁ P₂ Q : Poly) :
    PolyEq (bracket (polyAdd P₁ P₂) Q) (polyAdd (bracket P₁ Q) (bracket P₂ Q)) := by
  intro w
  simp only [bracket, coeff_add, coeff_neg]
  rw [polyMul_add_left P₁ P₂ Q w, polyMul_add_right Q P₁ P₂ w, coeff_add, coeff_add]
  omega

private theorem bracket_add_right (P Q₁ Q₂ : Poly) :
    PolyEq (bracket P (polyAdd Q₁ Q₂)) (polyAdd (bracket P Q₁) (bracket P Q₂)) := by
  intro w
  simp only [bracket, coeff_add, coeff_neg]
  rw [polyMul_add_right P Q₁ Q₂ w, polyMul_add_left Q₁ Q₂ P w, coeff_add, coeff_add]
  omega

private theorem bracket_scale_left (c : Int) (P Q : Poly) :
    PolyEq (bracket (polyScale c P) Q) (polyScale c (bracket P Q)) := by
  intro w
  simp only [bracket, coeff_add, coeff_neg, coeff_scale]
  rw [polyMul_scale_left c P Q w, polyMul_scale_right c Q P w, coeff_scale, coeff_scale,
      Int.mul_add, Int.mul_neg]

private theorem bracket_scale_right (c : Int) (P Q : Poly) :
    PolyEq (bracket P (polyScale c Q)) (polyScale c (bracket P Q)) := by
  intro w
  simp only [bracket, coeff_add, coeff_neg, coeff_scale]
  rw [polyMul_scale_right c P Q w, polyMul_scale_left c Q P w, coeff_scale, coeff_scale,
      Int.mul_add, Int.mul_neg]

private theorem jacobi (A B C : Poly) :
    PolyEq (bracket (bracket A B) C)
      (polyAdd (bracket A (bracket B C)) (polyNeg (bracket B (bracket A C)))) := by
  intro w
  simp only [bracket, coeff_add, coeff_neg]
  rw [polyMul_add_left, polyMul_add_right, polyMul_add_right, polyMul_add_left,
      polyMul_add_right, polyMul_add_left]
  simp only [coeff_add, polyNeg]
  rw [polyMul_scale_left (-1) (polyMul B A) C w,
      polyMul_scale_right (-1) C (polyMul B A) w,
      polyMul_scale_right (-1) A (polyMul C B) w,
      polyMul_scale_left (-1) (polyMul C B) A w,
      polyMul_scale_right (-1) B (polyMul C A) w,
      polyMul_scale_left (-1) (polyMul C A) B w]
  simp only [coeff_scale]
  rw [polyMul_assoc A B C w, polyMul_assoc B A C w, polyMul_assoc C A B w,
      polyMul_assoc C B A w, polyMul_assoc A C B w, polyMul_assoc B C A w]
  omega

/-! ### Part 2: Lexicographic Order & Base-B Encoding -/

private def lexLe (u v : Word) : Prop := u = v ∨ lexLt u v

private theorem lexLt_irrefl (w : Word) : ¬ lexLt w w := by
  induction w with
  | nil => intro h; exact h
  | cons a t ih =>
    intro h
    rcases h with hlt | ⟨_, ht⟩
    · exact Nat.lt_irrefl a hlt
    · exact ih ht

private theorem lexLt_trans {u v w : Word} (h1 : lexLt u v) (h2 : lexLt v w) : lexLt u w := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => exact False.elim h1
    | cons b bs =>
      cases w with
      | nil => exact False.elim h2
      | cons c cs => trivial
  | cons a as ih =>
    cases v with
    | nil => exact False.elim h1
    | cons b bs =>
      cases w with
      | nil => exact False.elim h2
      | cons c cs =>
        rcases h1 with hab | ⟨rfl, h1'⟩
        · rcases h2 with hbc | ⟨rfl, _⟩
          · exact Or.inl (Nat.lt_trans hab hbc)
          · exact Or.inl hab
        · rcases h2 with hbc | ⟨rfl, h2'⟩
          · exact Or.inl hbc
          · exact Or.inr ⟨rfl, ih h1' h2'⟩

private theorem lexLt_asymm {u v : Word} (h1 : lexLt u v) (h2 : lexLt v u) : False :=
  lexLt_irrefl u (lexLt_trans h1 h2)

private theorem lexLe_trans {u v w : Word} (h1 : lexLe u v) (h2 : lexLe v w) : lexLe u w := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (lexLt_trans h1 h2)

private theorem lexLt_of_lexLe_of_lexLt {u v w : Word} (h1 : lexLe u v) (h2 : lexLt v w) :
    lexLt u w := by
  rcases h1 with rfl | h1
  · exact h2
  · exact lexLt_trans h1 h2

private theorem lexLt_of_lexLt_of_lexLe {u v w : Word} (h1 : lexLt u v) (h2 : lexLe v w) :
    lexLt u w := by
  rcases h2 with rfl | h2
  · exact h1
  · exact lexLt_trans h1 h2

private def lexLtDec : (u v : Word) → Decidable (lexLt u v)
  | [], [] => isFalse id
  | [], _ :: _ => isTrue trivial
  | _ :: _, [] => isFalse id
  | a :: as, b :: bs =>
    if hlt : a < b then
      isTrue (Or.inl hlt)
    else if heq : a = b then
      match lexLtDec as bs with
      | isTrue h => isTrue (Or.inr ⟨heq, h⟩)
      | isFalse h => isFalse (fun h' => h'.elim hlt (fun ⟨_, hr⟩ => h hr))
    else
      isFalse (fun h' => h'.elim hlt (fun ⟨hl, _⟩ => heq hl))

private theorem lexLt_trichotomy (u v : Word) : lexLt u v ∨ u = v ∨ lexLt v u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl trivial
  | cons a as ih =>
    cases v with
    | nil => exact Or.inr (Or.inr trivial)
    | cons b bs =>
      if hlt : a < b then
        exact Or.inl (Or.inl hlt)
      else if heq : a = b then
        subst heq
        rcases ih bs with h1 | h2 | h3
        · exact Or.inl (Or.inr ⟨rfl, h1⟩)
        · exact Or.inr (Or.inl (congrArg (List.cons a) h2))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h3⟩))
      else
        have hgt : b < a := by omega
        exact Or.inr (Or.inr (Or.inl hgt))

private theorem lexLe_of_not_lexLt {u v : Word} (h : ¬ lexLt v u) : lexLe u v := by
  rcases lexLt_trichotomy u v with h1 | h2 | h3
  · exact Or.inr h1
  · exact Or.inl h2
  · exact False.elim (h h3)

private theorem lexLt_append_left (p u v : Word) :
    lexLt (p ++ u) (p ++ v) ↔ lexLt u v := by
  induction p with
  | nil => exact Iff.rfl
  | cons a ps ih =>
    simp only [List.cons_append, lexLt]
    constructor
    · intro h
      rcases h with hlt | ⟨_, h'⟩
      · exact False.elim (Nat.lt_irrefl a hlt)
      · exact ih.mp h'
    · intro h
      exact Or.inr ⟨trivial, ih.mpr h⟩

private theorem lexLt_self_append (u v : Word) (hv : v ≠ []) : lexLt u (u ++ v) := by
  induction u with
  | nil =>
    cases v with
    | nil => exact False.elim (hv rfl)
    | cons _ _ => trivial
  | cons a us ih =>
    exact Or.inr ⟨rfl, ih⟩

private theorem lexLt_append_right_of_same_len {u v : Word}
    (hlen : u.length = v.length) (huv : lexLt u v) (x y : Word) :
    lexLt (u ++ x) (v ++ y) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact False.elim huv
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      rcases huv with hab | ⟨rfl, h'⟩
      · exact Or.inl hab
      · exact Or.inr ⟨rfl, ih (by simp at hlen; exact hlen) h'⟩

private theorem lexLt_append_right_of_not_prefix {u v : Word}
    (huv : lexLt u v) (hnp : ∀ r : Word, u ++ r ≠ v) (x y : Word) :
    lexLt (u ++ x) (v ++ y) := by
  induction u generalizing v with
  | nil =>
    exact False.elim (hnp v rfl)
  | cons a as ih =>
    cases v with
    | nil => exact False.elim huv
    | cons b bs =>
      rcases huv with hab | ⟨rfl, h'⟩
      · exact Or.inl hab
      · refine Or.inr ⟨rfl, ih h' (fun r hr => hnp r ?_)⟩
        simp [hr]

private theorem lexLt_append_right_of_gt_len {u v : Word}
    (hlen : v.length < u.length) (huv : lexLt u v) (x y : Word) :
    lexLt (u ++ x) (v ++ y) := by
  apply lexLt_append_right_of_not_prefix huv
  intro r hr
  have h1 := congrArg List.length hr
  simp only [List.length_append] at h1
  omega

private theorem lexLt_append_of_lexLe {v s : Word} (hvs : lexLe v s) (hs : s ≠ []) :
    lexLt v (s ++ v) := by
  rcases hvs with rfl | hlt
  · exact lexLt_self_append v v hs
  · refine Or.elim (Decidable.em (v = s.take v.length)) (fun hp => ?_) (fun hp => ?_)
    · have hcat : v ++ s.drop v.length = s :=
        (congrArg (· ++ s.drop v.length) hp).trans (List.take_append_drop v.length s)
      have hne : s.drop v.length ++ v ≠ [] := by
        intro h0
        have h1 := List.append_eq_nil_iff.mp h0
        rw [h1.1, List.append_nil] at hcat
        rw [hcat] at hlt
        exact lexLt_irrefl _ hlt
      rw [← hcat, List.append_assoc]
      exact lexLt_self_append v (s.drop v.length ++ v) hne
    · have hnp : ∀ r, v ++ r ≠ s := fun r hr => hp (by rw [← hr, List.take_left])
      simpa only [List.append_nil] using lexLt_append_right_of_not_prefix hlt hnp [] v

private def wordVal (B : Nat) : Word → Nat
  | [] => 0
  | a :: t => a * B ^ t.length + wordVal B t

private theorem wordVal_lt (B : Nat) (_hB : 0 < B) (w : Word) (hw : ∀ a ∈ w, a < B) :
    wordVal B w < B ^ w.length := by
  induction w with
  | nil => simp [wordVal]
  | cons a t ih =>
    simp only [wordVal, List.length_cons, Nat.pow_succ]
    have ha : a < B := hw a (List.mem_cons_self ..)
    have ht : wordVal B t < B ^ t.length := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have hmul : (a + 1) * B ^ t.length ≤ B * B ^ t.length :=
      Nat.mul_le_mul_right (B ^ t.length) ha
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.mul_comm (B ^ t.length) B]
    omega

private theorem lexLt_iff_wordVal_lt (B : Nat) (hB : 0 < B) (u v : Word)
    (hlen : u.length = v.length) (hu : ∀ a ∈ u, a < B) (hv : ∀ a ∈ v, a < B) :
    lexLt u v ↔ wordVal B u < wordVal B v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [lexLt, wordVal]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simp at hlen; exact hlen
      have ha : a < B := hu a (List.mem_cons_self ..)
      have hb : b < B := hv b (List.mem_cons_self ..)
      have has := wordVal_lt B hB as (fun x hx => hu x (List.mem_cons_of_mem _ hx))
      have hbs := wordVal_lt B hB bs (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      simp only [lexLt, wordVal, hlen']
      constructor
      · intro h
        rcases h with hab | ⟨rfl, h'⟩
        · have hle : (a + 1) * B ^ bs.length ≤ b * B ^ bs.length :=
            Nat.mul_le_mul_right _ hab
          rw [Nat.add_mul, Nat.one_mul] at hle
          rw [hlen'] at has
          omega
        · have hlt := (ih bs hlen' (fun x hx => hu x (List.mem_cons_of_mem _ hx))
            (fun x hx => hv x (List.mem_cons_of_mem _ hx))).mp h'
          omega
      · intro h
        if hab : a < b then
          exact Or.inl hab
        else if heq : a = b then
          subst heq
          refine Or.inr ⟨rfl, (ih bs hlen' (fun x hx => hu x (List.mem_cons_of_mem _ hx))
            (fun x hx => hv x (List.mem_cons_of_mem _ hx))).mpr ?_⟩
          omega
        else
          exfalso
          have hba : b + 1 ≤ a := by omega
          have hle : (b + 1) * B ^ bs.length ≤ a * B ^ bs.length :=
            Nat.mul_le_mul_right _ hba
          rw [Nat.add_mul, Nat.one_mul] at hle
          omega

/-! ### Part 3: Lyndon Words, Standard Factorization, and Leading-Word Theorem -/

private theorem isLyndon_singleton (a : Nat) : IsLyndon [a] := by
  refine ⟨(by intro h; cases h), ?_⟩
  intro u v hu hv huv
  cases u with
  | nil => exact False.elim (hu rfl)
  | cons x xs =>
    cases xs with
    | nil =>
      cases v with
      | nil => exact False.elim (hv rfl)
      | cons _ _ => simp at huv
    | cons _ _ => simp at huv

private theorem lexLt_append_right_of_lyndon {u v : Word} (hu : u ≠ [])
    (hv : IsLyndon v) (huv : lexLt u v) : lexLt (u ++ v) v := by
  cases u with
  | nil => exact False.elim (hu rfl)
  | cons a as =>
    have hsplit : (∃ t, t ≠ [] ∧ (a :: as) ++ t = v) ∨ (∀ r, (a :: as) ++ r ≠ v) := by
      have hdrop : (a :: as) = v.take (a :: as).length →
          (a :: as) ++ v.drop (a :: as).length = v := fun h =>
        (congrArg (· ++ v.drop (a :: as).length) h).trans (List.take_append_drop _ v)
      refine Or.elim (Decidable.em ((a :: as) = v.take (a :: as).length)) (fun hp => ?_) (fun hp => ?_)
      · have hcat := hdrop hp
        cases ht : v.drop (a :: as).length with
        | nil =>
          rw [ht, List.append_nil] at hcat
          subst hcat
          exact False.elim (lexLt_irrefl _ huv)
        | cons c cs =>
          rw [ht] at hcat
          exact Or.inl ⟨c :: cs, (by intro h; cases h), hcat⟩
      · refine Or.inr (fun r hr => hp ?_)
        rw [← hr, List.take_left]
    rcases hsplit with ⟨t, ht, hcat⟩ | hnp
    · rw [← hcat, lexLt_append_left]
      rw [hcat]
      exact hv.2 (a :: as) t (by intro h; cases h) ht hcat
    · simpa only [List.append_nil] using lexLt_append_right_of_not_prefix huv hnp v []

private theorem isLyndon_append {u v : Word} (hu : IsLyndon u) (hv : IsLyndon v)
    (huv : lexLt u v) : IsLyndon (u ++ v) := by
  refine ⟨by intro h; exact hu.1 (List.append_eq_nil_iff.mp h).1, ?_⟩
  intro x y hx hy hxy
  have hlen_sum : x.length + y.length = u.length + v.length := by
    rw [← List.length_append, hxy, List.length_append]
  if hylt : y.length < v.length then
    have hdrop_eq : (u ++ v).drop x.length = y := by rw [← hxy, List.drop_left]
    have hge : u.length < x.length := by omega
    have hy_suf : v.take (x.length - u.length) ++ y = v := by
      have hle : u.length ≤ x.length := by omega
      have h1 : (u ++ v).drop x.length = v.drop (x.length - u.length) := by
        rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]
      rw [← hdrop_eq, h1, List.take_append_drop]
    have hpre_ne : v.take (x.length - u.length) ≠ [] := by
      intro h0
      have hlen0 := congrArg List.length h0
      simp only [List.length_take, List.length_nil] at hlen0
      omega
    have hvy : lexLt v y := hv.2 _ y hpre_ne hy hy_suf
    exact lexLt_trans (lexLt_append_right_of_lyndon hu.1 hv huv) hvy
  else if hyeq : y.length = v.length then
    have hy_eq : y = v := by
      have h1 : (u ++ v).drop x.length = y := by rw [← hxy, List.drop_left]
      have h2 : x.length = u.length := by omega
      rw [h2, List.drop_left] at h1
      exact h1.symm
    rw [hy_eq]
    exact lexLt_append_right_of_lyndon hu.1 hv huv
  else
    have hxl : x.length < u.length := by omega
    have hs_eq : x ++ u.drop x.length = u := by
      have h1 : (x ++ y).take x.length = x := List.take_left
      rw [hxy, List.take_append_of_le_length (by omega)] at h1
      exact (congrArg (· ++ u.drop x.length) h1.symm).trans (List.take_append_drop x.length u)
    have hy_eq : y = u.drop x.length ++ v := by
      have h1 : (x ++ y).drop x.length = y := List.drop_left
      rw [hxy, List.drop_append_of_le_length (by omega)] at h1
      exact h1.symm
    have hs_ne : u.drop x.length ≠ [] := by
      intro h0
      have hlen0 := congrArg List.length h0
      simp only [List.length_drop, List.length_nil] at hlen0
      omega
    have hus : lexLt u (u.drop x.length) := hu.2 x (u.drop x.length) hx hs_ne hs_eq
    have hslt : (u.drop x.length).length < u.length := by
      simp only [List.length_drop]
      have hxpos : 0 < x.length := length_pos_of_ne_nil hx
      omega
    rw [hy_eq]
    exact lexLt_append_right_of_gt_len hslt hus v v

-- Proper nonempty suffixes of a word
private def suffixes : Word → List Word
  | [] => []
  | a :: t => (a :: t) :: suffixes t

private theorem mem_suffixes_iff (w s : Word) :
    s ∈ suffixes w ↔ s ≠ [] ∧ ∃ u : Word, u ++ s = w := by
  induction w generalizing s with
  | nil =>
    simp only [suffixes, List.not_mem_nil, false_iff, not_and]
    intro hs ⟨u, hu⟩
    exact hs (List.append_eq_nil_iff.mp hu).2
  | cons a t ih =>
    simp only [suffixes, List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | h
      · exact ⟨(by intro h0; cases h0), [], rfl⟩
      · rcases (ih s).mp h with ⟨hs, u, hu⟩
        exact ⟨hs, a :: u, by simp [hu]⟩
    · intro ⟨hs, u, hu⟩
      cases u with
      | nil => simp only [List.nil_append] at hu; exact Or.inl hu
      | cons b us =>
        have h1 := List.cons.inj hu
        exact Or.inr ((ih s).mpr ⟨hs, us, h1.2⟩)

private def minLexWord : (l : List Word) → l ≠ [] → Word
  | [x], _ => x
  | x :: y :: rest, _ =>
    let m := minLexWord (y :: rest) (by intro h; cases h)
    match lexLtDec x m with
    | isTrue _ => x
    | isFalse _ => m

private theorem minLexWord_mem (l : List Word) (hl : l ≠ []) : minLexWord l hl ∈ l := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons x rest ih =>
    cases rest with
    | nil => exact List.mem_cons_self ..
    | cons y ys =>
      simp only [minLexWord]
      cases lexLtDec x (minLexWord (y :: ys) (by intro h; cases h)) with
      | isTrue _ => exact List.mem_cons_self ..
      | isFalse _ => exact List.mem_cons_of_mem _ (ih (by intro h; cases h))

private theorem minLexWord_le (l : List Word) (hl : l ≠ []) :
    ∀ x ∈ l, lexLe (minLexWord l hl) x := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro z hz
      simp only [List.mem_singleton] at hz
      exact Or.inl hz.symm
    | cons y ys =>
      intro z hz
      simp only [minLexWord]
      have ihm := ih (by intro h; cases h)
      cases hdec : lexLtDec x (minLexWord (y :: ys) (by intro h; cases h)) with
      | isTrue hlt =>
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact Or.inl rfl
        · exact Or.inr (lexLt_of_lexLt_of_lexLe hlt (ihm z hzr))
      | isFalse hge =>
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact lexLe_of_not_lexLt hge
        · exact ihm z hzr

private theorem standardFactor_exists (w : Word) (hw : IsLyndon w) (hlen : 2 ≤ w.length) :
    ∃ u v : Word, IsStandardFactor w u v := by
  cases w with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b bs =>
      let props := suffixes (b :: bs)
      have hne : props ≠ [] := List.cons_ne_nil _ _
      let v := minLexWord props hne
      have hv_mem : v ∈ props := minLexWord_mem props hne
      have hv_le : ∀ s ∈ props, lexLe v s := minLexWord_le props hne
      rcases (mem_suffixes_iff (b :: bs) v).mp hv_mem with ⟨hv_ne, u', hu'⟩
      let u := a :: u'
      have hu_ne : u ≠ [] := List.cons_ne_nil _ _
      have huv : u ++ v = a :: b :: bs := by simp [u, hu']
      have hv_lyndon : IsLyndon v := by
        refine ⟨hv_ne, ?_⟩
        intro x y hx hy hxy
        have hy_mem : y ∈ props := (mem_suffixes_iff (b :: bs) y).mpr
          ⟨hy, u' ++ x, by rw [List.append_assoc, hxy, hu']⟩
        rcases hv_le y hy_mem with heq | hlt
        · exfalso
          have h1 := congrArg List.length hxy
          rw [← heq, List.length_append] at h1
          have hxpos : 0 < x.length := length_pos_of_ne_nil hx
          omega
        · exact hlt
      have hv_max : ∀ u₁ v₁ : Word, u₁ ≠ [] → v₁ ≠ [] → u₁ ++ v₁ = a :: b :: bs →
          IsLyndon v₁ → v₁.length ≤ v.length := by
        intro u₁ v₁ hu₁ hv₁ h12 hv₁_lyn
        if hgt : v.length < v₁.length then
          exfalso
          -- v is a proper suffix of v₁
          have hv_suf : v₁.take (v₁.length - v.length) ++ v = v₁ := by
            have hdrop : (a :: b :: bs).drop u.length = v := by rw [← huv, List.drop_left]
            have hlen_eq : u₁.length + v₁.length = u.length + v.length := by
              rw [← List.length_append, h12, ← huv, List.length_append]
            have hu1_le : u₁.length ≤ u.length := by omega
            have hdrop1 : (a :: b :: bs).drop u.length = v₁.drop (v₁.length - v.length) := by
              rw [← h12, List.drop_append, List.drop_eq_nil_of_le hu1_le, List.nil_append]
              have : u.length - u₁.length = v₁.length - v.length := by omega
              rw [this]
            rw [hdrop] at hdrop1
            exact (congrArg (v₁.take (v₁.length - v.length) ++ ·) hdrop1).trans
              (List.take_append_drop (v₁.length - v.length) v₁)
          have hpre_ne : v₁.take (v₁.length - v.length) ≠ [] := by
            intro h0
            have hl0 := congrArg List.length h0
            simp only [List.length_take, List.length_nil] at hl0
            omega
          have hv1_lt_v : lexLt v₁ v := hv₁_lyn.2 _ v hpre_ne hv_ne hv_suf
          have hv1_mem : v₁ ∈ props := by
            cases u₁ with
            | nil => exact False.elim (hu₁ rfl)
            | cons c cs =>
              exact (mem_suffixes_iff (b :: bs) v₁).mpr ⟨hv₁, cs, (List.cons.inj h12).2⟩
          rcases hv_le v₁ hv1_mem with heq | hlt
          · rw [heq] at hv1_lt_v; exact lexLt_irrefl _ hv1_lt_v
          · exact lexLt_asymm hlt hv1_lt_v
        else
          omega
      have hu_lyndon : IsLyndon u := by
        refine ⟨hu_ne, ?_⟩
        intro x s hx hs hxs
        rcases lexLt_trichotomy u s with hlt | heq | hgt
        · exact hlt
        · exfalso
          have h1 := congrArg List.length hxs
          rw [heq, List.length_append] at h1
          have hxpos : 0 < x.length := length_pos_of_ne_nil hx
          omega
        · exfalso
          -- s < u and |s| < |u|. Either s is a prefix of u or not.
          refine Or.elim (Decidable.em (s = u.take s.length)) (fun hp => ?_) (fun hp => ?_)
          · let r := u.drop s.length
            have hur : s ++ r = u := by rw [hp, List.take_append_drop]
            have hr_ne : r ≠ [] := by
              intro h0
              rw [h0, List.append_nil] at hur
              rw [hur] at hgt
              exact lexLt_irrefl _ hgt
            have hw_lt : lexLt (a :: b :: bs) (s ++ v) :=
              hw.2 x (s ++ v) hx (by intro h; exact hs (List.append_eq_nil_iff.mp h).1)
                (by rw [← List.append_assoc, hxs, huv])
            rw [← huv, ← hur, List.append_assoc, lexLt_append_left] at hw_lt
            have hrv_mem : r ++ v ∈ props := by
              have hcat : s ++ (r ++ v) = a :: b :: bs := by rw [← List.append_assoc, hur, huv]
              cases s with
              | nil => exact False.elim (hs rfl)
              | cons c cs =>
                exact (mem_suffixes_iff (b :: bs) (r ++ v)).mpr
                  ⟨by intro h; exact hr_ne (List.append_eq_nil_iff.mp h).1, cs, (List.cons.inj hcat).2⟩
            rcases hv_le (r ++ v) hrv_mem with heq | hlt
            · rw [← heq] at hw_lt; exact lexLt_irrefl _ hw_lt
            · exact lexLt_asymm hlt hw_lt
          · have hnp : ∀ r, s ++ r ≠ u := fun r hr => hp (by rw [← hr, List.take_left])
            have hsv_lt_w : lexLt (s ++ v) (a :: b :: bs) := by
              rw [← huv]
              exact lexLt_append_right_of_not_prefix hgt hnp v v
            have hw_lt_sv : lexLt (a :: b :: bs) (s ++ v) :=
              hw.2 x (s ++ v) hx (by intro h; exact hs (List.append_eq_nil_iff.mp h).1)
                (by rw [← List.append_assoc, hxs, huv])
            exact lexLt_asymm hsv_lt_w hw_lt_sv
      exact ⟨u, v, hu_ne, hv_ne, huv, hu_lyndon, hv_lyndon, hv_max⟩

private theorem standardFactor_unique {w u₁ v₁ u₂ v₂ : Word}
    (h1 : IsStandardFactor w u₁ v₁) (h2 : IsStandardFactor w u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hle1 : v₂.length ≤ v₁.length := h1.2.2.2.2.2 u₂ v₂ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.2.1
  have hle2 : v₁.length ≤ v₂.length := h2.2.2.2.2.2 u₁ v₁ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.2.1
  have hvlen : v₁.length = v₂.length := Nat.le_antisymm hle2 hle1
  have hulen : u₁.length = u₂.length := by
    have hsum : u₁.length + v₁.length = u₂.length + v₂.length := by
      rw [← List.length_append, h1.2.2.1, ← h2.2.2.1, List.length_append]
    omega
  have heq : u₁ ++ v₁ = u₂ ++ v₂ := h1.2.2.1.trans h2.2.2.1.symm
  have hu : u₁ = u₂ := by
    have ht := congrArg (List.take u₁.length) heq
    rw [List.take_left, hulen, List.take_left] at ht
    exact ht
  have hv : v₁ = v₂ := by
    have hd := congrArg (List.drop u₁.length) heq
    rw [List.drop_left, hulen, List.drop_left] at hd
    exact hd
  exact ⟨hu, hv⟩

private theorem lyndonBracket_exists (w : Word) (hw : IsLyndon w) :
    ∃ P : Poly, IsLyndonBracket w P := by
  suffices ∀ n (w : Word), w.length ≤ n → IsLyndon w → ∃ P : Poly, IsLyndonBracket w P from
    this w.length w (Nat.le_refl _) hw
  intro n
  induction n with
  | zero =>
    intro w hlen hw
    cases w with
    | nil => exact False.elim (hw.1 rfl)
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro w hlen hw
    cases w with
    | nil => exact False.elim (hw.1 rfl)
    | cons a t =>
      cases t with
      | nil => exact ⟨[([a], 1)], IsLyndonBracket.letter a⟩
      | cons b bs =>
        rcases standardFactor_exists (a :: b :: bs) hw (by simp) with ⟨u, v, hsf⟩
        have hsum : u.length + v.length = (a :: b :: bs).length := by
          rw [← List.length_append, hsf.2.2.1]
        have hupos : 0 < u.length := length_pos_of_ne_nil hsf.1
        have hvpos : 0 < v.length := length_pos_of_ne_nil hsf.2.1
        rcases ih u (by omega) hsf.2.2.2.1 with ⟨Pu, hPu⟩
        rcases ih v (by omega) hsf.2.2.2.2.1 with ⟨Pv, hPv⟩
        exact ⟨bracket Pu Pv, IsLyndonBracket.node _ u v Pu Pv hw hsf hPu hPv⟩

private theorem lyndonBracket_unique {w : Word} {P₁ P₂ : Poly}
    (h1 : IsLyndonBracket w P₁) (h2 : IsLyndonBracket w P₂) : PolyEq P₁ P₂ := by
  induction h1 generalizing P₂ with
  | letter a =>
    cases h2 with
    | letter _ => exact polyEq_refl _
    | node _ u v _ _ _ hsf _ _ =>
      exfalso
      have hlen : u.length + v.length = 1 := by
        rw [← List.length_append, hsf.2.2.1]; rfl
      have h1 := length_pos_of_ne_nil hsf.1
      have h2 := length_pos_of_ne_nil hsf.2.1
      omega
  | node w u v Pu Pv hw hsf hPu hPv ihu ihv =>
    cases h2 with
    | letter a =>
      exfalso
      have hlen : u.length + v.length = 1 := by
        rw [← List.length_append, hsf.2.2.1]; rfl
      have h1 := length_pos_of_ne_nil hsf.1
      have h2 := length_pos_of_ne_nil hsf.2.1
      omega
    | node _ u' v' Pu' Pv' _ hsf' hPu' hPv' =>
      rcases standardFactor_unique hsf hsf' with ⟨rfl, rfl⟩
      exact bracket_congr (ihu hPu') (ihv hPv')

-- Leading-word unitriangularity and multiset homogeneity of Lyndon brackets
private theorem lyndonBracket_props {w : Word} {P : Poly} (h : IsLyndonBracket w P) :
    coeff P w = 1 ∧
    (∀ u : Word, coeff P u ≠ 0 → u = w ∨ lexLt w u) ∧
    (∀ u : Word, coeff P u ≠ 0 → ∀ a : Nat, u.count a = w.count a) ∧
    (∀ u : Word, coeff P u ≠ 0 → u.length = w.length) := by
  induction h with
  | letter a =>
    refine ⟨by simp [coeff], ?_, ?_, ?_⟩
    · intro u hu
      simp only [coeff_single] at hu
      refine Or.elim (Decidable.em ([a] = u)) (fun heq => ?_) (fun heq => ?_)
      · exact Or.inl heq.symm
      · rw [if_neg heq] at hu; exact False.elim (hu rfl)
    · intro u hu b
      simp only [coeff_single] at hu
      refine Or.elim (Decidable.em ([a] = u)) (fun heq => ?_) (fun heq => ?_)
      · rw [← heq]
      · rw [if_neg heq] at hu; exact False.elim (hu rfl)
    · intro u hu
      simp only [coeff_single] at hu
      refine Or.elim (Decidable.em ([a] = u)) (fun heq => ?_) (fun heq => ?_)
      · rw [← heq]
      · rw [if_neg heq] at hu; exact False.elim (hu rfl)
  | node w u v Pu Pv hw hsf hPu hPv ihu ihv =>
    rcases ihu with ⟨hu1, hu_ge, hu_cnt, hu_len⟩
    rcases ihv with ⟨hv1, hv_ge, hv_cnt, hv_len⟩
    have huv_eq : u ++ v = w := hsf.2.2.1
    have hw_lt_v : lexLt w v := hw.2 u v hsf.1 hsf.2.1 huv_eq
    have hw_lt_vu : lexLt w (v ++ u) := by
      have hvlt : v.length < w.length := by
        rw [← huv_eq, List.length_append]
        have := length_pos_of_ne_nil hsf.1
        omega
      simpa only [List.append_nil] using lexLt_append_right_of_gt_len hvlt hw_lt_v [] u
    -- Support of polyMul Pu Pv
    have hmul_uv_supp : ∀ z : Word, coeff (polyMul Pu Pv) z ≠ 0 →
        (z = w ∨ lexLt w z) ∧ (∀ a, z.count a = w.count a) ∧ z.length = w.length := by
      intro z hz
      rw [coeff_polyMul] at hz
      -- Find a split (x, y) with coeff Pu x * coeff Pv y ≠ 0
      have hex : ∃ xy ∈ splits z, coeff Pu xy.1 * coeff Pv xy.2 ≠ 0 := by
        suffices ∀ (l : List (Word × Word)),
            sumInt (l.map (fun xy => coeff Pu xy.1 * coeff Pv xy.2)) ≠ 0 →
            ∃ xy ∈ l, coeff Pu xy.1 * coeff Pv xy.2 ≠ 0 from this (splits z) hz
        intro l hl
        induction l with
        | nil => exact False.elim (hl rfl)
        | cons xy rest ih =>
          simp only [List.map_cons, sumInt] at hl
          refine Or.elim (Decidable.em (coeff Pu xy.1 * coeff Pv xy.2 = 0)) (fun hxy => ?_) (fun hxy => ?_)
          · rw [hxy, Int.zero_add] at hl
            rcases ih hl with ⟨ab, hab, hne⟩
            exact ⟨ab, List.mem_cons_of_mem _ hab, hne⟩
          · exact ⟨xy, List.mem_cons_self .., hxy⟩
      rcases hex with ⟨⟨x, y⟩, hxy_mem, hxy_ne⟩
      have hx_ne : coeff Pu x ≠ 0 := fun h0 => hxy_ne (by simp [h0])
      have hy_ne : coeff Pv y ≠ 0 := fun h0 => hxy_ne (by simp [h0])
      have hcat : x ++ y = z := splits_append_eq z (x, y) hxy_mem
      have hxlen : x.length = u.length := hu_len x hx_ne
      have hylen : y.length = v.length := hv_len y hy_ne
      refine ⟨?_, ?_, ?_⟩
      · rw [← hcat, ← huv_eq]
        rcases hu_ge x hx_ne with rfl | hux
        · rcases hv_ge y hy_ne with rfl | hvy
          · exact Or.inl rfl
          · exact Or.inr ((lexLt_append_left x v y).mpr hvy)
        · exact Or.inr (lexLt_append_right_of_same_len hxlen.symm hux v y)
      · intro a
        rw [← hcat, ← huv_eq, List.count_append, List.count_append, hu_cnt x hx_ne a, hv_cnt y hy_ne a]
      · rw [← hcat, ← huv_eq, List.length_append, List.length_append, hxlen, hylen]
    -- Support of polyMul Pv Pu (strictly greater than w!)
    have hmul_vu_supp : ∀ z : Word, coeff (polyMul Pv Pu) z ≠ 0 →
        lexLt w z ∧ (∀ a, z.count a = w.count a) ∧ z.length = w.length := by
      intro z hz
      rw [coeff_polyMul] at hz
      have hex : ∃ xy ∈ splits z, coeff Pv xy.1 * coeff Pu xy.2 ≠ 0 := by
        suffices ∀ (l : List (Word × Word)),
            sumInt (l.map (fun xy => coeff Pv xy.1 * coeff Pu xy.2)) ≠ 0 →
            ∃ xy ∈ l, coeff Pv xy.1 * coeff Pu xy.2 ≠ 0 from this (splits z) hz
        intro l hl
        induction l with
        | nil => exact False.elim (hl rfl)
        | cons xy rest ih =>
          simp only [List.map_cons, sumInt] at hl
          refine Or.elim (Decidable.em (coeff Pv xy.1 * coeff Pu xy.2 = 0)) (fun hxy => ?_) (fun hxy => ?_)
          · rw [hxy, Int.zero_add] at hl
            rcases ih hl with ⟨ab, hab, hne⟩
            exact ⟨ab, List.mem_cons_of_mem _ hab, hne⟩
          · exact ⟨xy, List.mem_cons_self .., hxy⟩
      rcases hex with ⟨⟨y, x⟩, hyx_mem, hyx_ne⟩
      have hy_ne : coeff Pv y ≠ 0 := fun h0 => hyx_ne (by simp [h0])
      have hx_ne : coeff Pu x ≠ 0 := fun h0 => hyx_ne (by simp [h0])
      have hcat : y ++ x = z := splits_append_eq z (y, x) hyx_mem
      have hxlen : x.length = u.length := hu_len x hx_ne
      have hylen : y.length = v.length := hv_len y hy_ne
      have hvu_le : lexLe (v ++ u) z := by
        rw [← hcat]
        rcases hv_ge y hy_ne with rfl | hvy
        · rcases hu_ge x hx_ne with rfl | hux
          · exact Or.inl rfl
          · exact Or.inr ((lexLt_append_left y u x).mpr hux)
        · exact Or.inr (lexLt_append_right_of_same_len hylen.symm hvy u x)
      refine ⟨lexLt_of_lexLt_of_lexLe hw_lt_vu hvu_le, ?_, ?_⟩
      · intro a
        rw [← hcat, ← huv_eq, List.count_append, List.count_append, hv_cnt y hy_ne a,
          hu_cnt x hx_ne a, Nat.add_comm]
      · rw [← hcat, ← huv_eq, List.length_append, List.length_append, hxlen, hylen, Nat.add_comm]
    -- coeff (polyMul Pu Pv) w = 1
    have hcoeff_uv : coeff (polyMul Pu Pv) w = 1 := by
      rw [coeff_polyMul]
      have heq : (splits w).map (fun xy => coeff Pu xy.1 * coeff Pv xy.2) =
          (splits w).map (fun xy => if xy = (u, v) then 1 else 0) := by
        apply List.map_congr_left
        intro xy hxy
        refine Or.elim (Decidable.em (xy = (u, v))) (fun h1 => ?_) (fun h1 => ?_)
        · subst h1; simp [hu1, hv1]
        · rw [if_neg h1]
          refine Or.elim (Decidable.em (coeff Pu xy.1 = 0)) (fun hx => ?_) (fun hx => ?_)
          · simp [hx]
          · exfalso
            have hxlen : xy.1.length = u.length := hu_len xy.1 hx
            have hcat : xy.1 ++ xy.2 = u ++ v := (splits_append_eq w xy hxy).trans huv_eq.symm
            have h1' : xy.1 = u := by
              have ht := congrArg (List.take xy.1.length) hcat
              rw [List.take_left, hxlen, List.take_left] at ht
              exact ht
            have h2' : xy.2 = v := by
              have hd := congrArg (List.drop xy.1.length) hcat
              rw [List.drop_left, hxlen, List.drop_left] at hd
              exact hd
            exact h1 (Prod.ext h1' h2')
      rw [heq, sumInt_map_ite_unique (splits w) (u, v) (splits_nodup w) (fun _ => 1),
        if_pos ((mem_splits_iff u v w).mpr huv_eq)]
    -- coeff (polyMul Pv Pu) w = 0
    have hcoeff_vu : coeff (polyMul Pv Pu) w = 0 := by
      refine Or.elim (Decidable.em (coeff (polyMul Pv Pu) w = 0)) (fun h0 => ?_) (fun h0 => ?_)
      · exact h0
      · exact False.elim (lexLt_irrefl w (hmul_vu_supp w h0).1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [bracket, coeff_add, coeff_neg, hcoeff_uv, hcoeff_vu]
      rfl
    · intro z hz
      simp only [bracket, coeff_add, coeff_neg] at hz
      refine Or.elim (Decidable.em (coeff (polyMul Pu Pv) z = 0)) (fun h1 => ?_) (fun h1 => ?_)
      · have h2 : coeff (polyMul Pv Pu) z ≠ 0 := fun h2 => hz (by omega)
        exact Or.inr (hmul_vu_supp z h2).1
      · exact (hmul_uv_supp z h1).1
    · intro z hz a
      simp only [bracket, coeff_add, coeff_neg] at hz
      refine Or.elim (Decidable.em (coeff (polyMul Pu Pv) z = 0)) (fun h1 => ?_) (fun h1 => ?_)
      · have h2 : coeff (polyMul Pv Pu) z ≠ 0 := fun h2 => hz (by omega)
        exact (hmul_vu_supp z h2).2.1 a
      · exact (hmul_uv_supp z h1).2.1 a
    · intro z hz
      simp only [bracket, coeff_add, coeff_neg] at hz
      refine Or.elim (Decidable.em (coeff (polyMul Pu Pv) z = 0)) (fun h1 => ?_) (fun h1 => ?_)
      · have h2 : coeff (polyMul Pv Pu) z ≠ 0 := fun h2 => hz (by omega)
        exact (hmul_vu_supp z h2).2.2
      · exact (hmul_uv_supp z h1).2.2

/-! ### Part 4: Merging Terms & Uniqueness (Linear Independence) -/

private def insertTerm (w : Word) (c : Int) : List (Word × Int) → List (Word × Int)
  | [] => if c = 0 then [] else [(w, c)]
  | (u, d) :: rest =>
    if u = w then
      if c + d = 0 then rest else (u, c + d) :: rest
    else
      (u, d) :: insertTerm w c rest

private theorem coeff_insertTerm (w : Word) (c : Int) (ts : List (Word × Int)) (x : Word) :
    coeff (insertTerm w c ts) x = (if w = x then c else 0) + coeff ts x := by
  induction ts with
  | nil =>
    simp only [insertTerm, coeff_nil, Int.add_zero]
    split
    · rename_i hc; subst hc; split <;> rfl
    · simp [coeff]
  | cons p rest ih =>
    rcases p with ⟨u, d⟩
    simp only [insertTerm, coeff_cons]
    refine Or.elim (Decidable.em (u = w)) (fun huw => ?_) (fun huw => ?_)
    · subst huw
      refine Or.elim (Decidable.em (c + d = 0)) (fun hcd => ?_) (fun hcd => ?_)
      · refine Or.elim (Decidable.em (u = x)) (fun hux => ?_) (fun hux => ?_) <;> simp [hcd, hux] <;> omega
      · refine Or.elim (Decidable.em (u = x)) (fun hux => ?_) (fun hux => ?_) <;> simp [hcd, hux, coeff_cons] <;> omega
    · rw [if_neg huw, coeff_cons, ih]
      refine Or.elim (Decidable.em (u = x)) (fun hux => ?_) (fun hux => ?_) <;> refine Or.elim (Decidable.em (w = x)) (fun hwx => ?_) (fun hwx => ?_) <;> simp [hux, hwx] <;> omega

private theorem insertTerm_mem {w : Word} {c : Int} {ts : List (Word × Int)} {t : Word × Int}
    (ht : t ∈ insertTerm w c ts) : t.1 = w ∨ ∃ t' ∈ ts, t'.1 = t.1 := by
  induction ts with
  | nil =>
    simp only [insertTerm] at ht
    split at ht
    · cases ht
    · simp only [List.mem_singleton] at ht
      rw [ht]; exact Or.inl rfl
  | cons p rest ih =>
    rcases p with ⟨u, d⟩
    simp only [insertTerm] at ht
    refine Or.elim (Decidable.em (u = w)) (fun huw => ?_) (fun huw => ?_)
    · rw [if_pos huw] at ht
      split at ht
      · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, rfl⟩
      · rcases List.mem_cons.mp ht with rfl | htr
        · exact Or.inl huw
        · exact Or.inr ⟨t, List.mem_cons_of_mem _ htr, rfl⟩
    · rw [if_neg huw] at ht
      rcases List.mem_cons.mp ht with rfl | htr
      · exact Or.inr ⟨(u, d), List.mem_cons_self .., rfl⟩
      · rcases ih htr with h1 | ⟨t', ht', heq⟩
        · exact Or.inl h1
        · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', heq⟩

private theorem insertTerm_nodup (w : Word) (c : Int) (ts : List (Word × Int))
    (hnd : (ts.map Prod.fst).Nodup) : ((insertTerm w c ts).map Prod.fst).Nodup := by
  induction ts with
  | nil =>
    simp only [insertTerm]
    split <;> simp
  | cons p rest ih =>
    rcases p with ⟨u, d⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [insertTerm]
    refine Or.elim (Decidable.em (u = w)) (fun huw => ?_) (fun huw => ?_)
    · rw [if_pos huw]
      split
      · exact hnd.2
      · simp only [List.map_cons, List.nodup_cons]
        exact hnd
    · rw [if_neg huw]
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨t, ht, htu⟩
      rcases insertTerm_mem ht with h1 | ⟨t', ht', heq⟩
      · exact huw (htu.symm.trans h1)
      · exact hnd.1 (List.mem_map.mpr ⟨t', ht', heq.trans htu⟩)

private theorem insertTerm_nonzero (w : Word) (c : Int) (ts : List (Word × Int))
    (hnz : ∀ t ∈ ts, t.2 ≠ 0) : ∀ t ∈ insertTerm w c ts, t.2 ≠ 0 := by
  induction ts with
  | nil =>
    simp only [insertTerm]
    split
    · intro t ht; cases ht
    · intro t ht; simp only [List.mem_singleton] at ht; rw [ht]; assumption
  | cons p rest ih =>
    rcases p with ⟨u, d⟩
    simp only [insertTerm]
    refine Or.elim (Decidable.em (u = w)) (fun huw => ?_) (fun huw => ?_)
    · rw [if_pos huw]
      split
      · intro t ht; exact hnz t (List.mem_cons_of_mem _ ht)
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | htr
        · assumption
        · exact hnz t (List.mem_cons_of_mem _ htr)
    · rw [if_neg huw]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | htr
      · exact hnz (u, d) (List.mem_cons_self ..)
      · exact ih (fun x hx => hnz x (List.mem_cons_of_mem _ hx)) t htr

private def mergeTerms : List (Word × Int) → List (Word × Int)
  | [] => []
  | (w, c) :: rest => insertTerm w c (mergeTerms rest)

private theorem coeff_mergeTerms (ts : List (Word × Int)) (x : Word) :
    coeff (mergeTerms ts) x = coeff ts x := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    simp only [mergeTerms, coeff_insertTerm, ih, coeff_cons]

private theorem mergeTerms_nodup (ts : List (Word × Int)) :
    ((mergeTerms ts).map Prod.fst).Nodup := by
  induction ts with
  | nil => simp [mergeTerms]
  | cons p rest ih => exact insertTerm_nodup p.1 p.2 (mergeTerms rest) ih

private theorem mergeTerms_nonzero (ts : List (Word × Int)) :
    ∀ t ∈ mergeTerms ts, t.2 ≠ 0 := by
  induction ts with
  | nil => intro t ht; cases ht
  | cons p rest ih => exact insertTerm_nonzero p.1 p.2 (mergeTerms rest) ih

private theorem mergeTerms_mem {ts : List (Word × Int)} {t : Word × Int}
    (ht : t ∈ mergeTerms ts) : ∃ t' ∈ ts, t'.1 = t.1 := by
  induction ts generalizing t with
  | nil => cases ht
  | cons p rest ih =>
    rcases insertTerm_mem ht with h1 | ⟨t', ht', heq⟩
    · exact ⟨p, List.mem_cons_self .., h1.symm⟩
    · rcases ih ht' with ⟨t'', ht'', heq2⟩
      exact ⟨t'', List.mem_cons_of_mem _ ht'', heq2.trans heq⟩

private theorem coeff_of_not_mem {ts : List (Word × Int)} {w : Word}
    (hnm : w ∉ ts.map Prod.fst) : coeff ts w = 0 := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    simp only [coeff_cons, if_neg (Ne.symm hnm.1), ih hnm.2]
    rfl

private theorem coeff_of_nodup_mem {ts : List (Word × Int)} (hnd : (ts.map Prod.fst).Nodup)
    {w : Word} {c : Int} (hm : (w, c) ∈ ts) : coeff ts w = c := by
  induction ts with
  | nil => cases hm
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [coeff_cons]
    rcases List.mem_cons.mp hm with rfl | hmr
    · rw [if_pos rfl, coeff_of_not_mem hnd.1]
      omega
    · have hne : p.1 ≠ w := fun heq => hnd.1 (List.mem_map.mpr ⟨(w, c), hmr, heq.symm⟩)
      rw [if_neg hne, ih hnd.2 hmr]
      omega

private def evalBracketed (bs : List (Word × Int × Poly)) : Poly :=
  bs.foldr (fun t acc => polyAdd (polyScale t.2.1 t.2.2) acc) []

private theorem evalBracketed_nil : evalBracketed [] = [] := rfl

private theorem evalBracketed_cons (t : Word × Int × Poly) (rest : List (Word × Int × Poly)) :
    evalBracketed (t :: rest) = polyAdd (polyScale t.2.1 t.2.2) (evalBracketed rest) := rfl

private theorem evalBracketed_append (bs₁ bs₂ : List (Word × Int × Poly)) :
    PolyEq (evalBracketed (bs₁ ++ bs₂)) (polyAdd (evalBracketed bs₁) (evalBracketed bs₂)) := by
  induction bs₁ with
  | nil => intro w; simp [evalBracketed, polyAdd]
  | cons t rest ih =>
    intro w
    simp only [evalBracketed, List.cons_append, List.foldr_cons, coeff_add]
    have h := ih w
    simp only [evalBracketed, coeff_add] at h
    omega

private theorem evalBracketed_scale (c : Int) (bs : List (Word × Int × Poly)) :
    PolyEq (evalBracketed (bs.map (fun t => (t.1, c * t.2.1, t.2.2))))
      (polyScale c (evalBracketed bs)) := by
  induction bs with
  | nil => intro w; simp [evalBracketed, polyScale, coeff_nil]
  | cons t rest ih =>
    intro w
    simp only [evalBracketed, List.map_cons, List.foldr_cons, coeff_add, coeff_scale]
    have h := ih w
    simp only [evalBracketed, coeff_scale] at h
    rw [h, Int.mul_add, Int.mul_assoc]

-- Re-pack any bracketed list into a canonical Nodup/nonzero IsLyndonExpansion
private theorem attachBrackets (terms : List (Word × Int))
    (hlyn : ∀ t ∈ terms, IsLyndon t.1) :
    ∃ bs : List (Word × Int × Poly),
      bs.map (fun t => (t.1, t.2.1)) = terms ∧
      (∀ t ∈ bs, IsLyndonBracket t.1 t.2.2) := by
  induction terms with
  | nil => exact ⟨[], rfl, (fun _ h => by cases h)⟩
  | cons t rest ih =>
    rcases lyndonBracket_exists t.1 (hlyn t (List.mem_cons_self ..)) with ⟨Pt, hPt⟩
    rcases ih (fun x hx => hlyn x (List.mem_cons_of_mem _ hx)) with ⟨bs, hmap, hbs⟩
    refine ⟨(t.1, t.2, Pt) :: bs, by simp [hmap], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact hPt
    · exact hbs x hxr

private theorem evalBracketed_eq_of_map_eq :
    ∀ (bs₁ bs₂ : List (Word × Int × Poly)),
      bs₁.map (fun q => (q.1, q.2.1)) = bs₂.map (fun q => (q.1, q.2.1)) →
      (∀ q ∈ bs₁, IsLyndonBracket q.1 q.2.2) →
      (∀ q ∈ bs₂, IsLyndonBracket q.1 q.2.2) →
      PolyEq (evalBracketed bs₁) (evalBracketed bs₂)
  | [], [], _, _, _ => polyEq_refl _
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: as, b :: bs, h, ha, hb => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    have hab : PolyEq a.2.2 b.2.2 :=
      lyndonBracket_unique (ha a (List.mem_cons_self ..))
        (by rw [h.1.1]; exact hb b (List.mem_cons_self ..))
    have hrest := evalBracketed_eq_of_map_eq as bs h.2
      (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    intro w
    rw [evalBracketed_cons, evalBracketed_cons, coeff_add, coeff_add, coeff_scale, coeff_scale,
      h.1.2, hab w, hrest w]

private theorem evalBracketed_eq_of_same_coeff
    (bs₁ bs₂ : List (Word × Int × Poly))
    (h1 : ∀ t ∈ bs₁, IsLyndonBracket t.1 t.2.2)
    (h2 : ∀ t ∈ bs₂, IsLyndonBracket t.1 t.2.2)
    (hc : ∀ w : Word, coeff (bs₁.map (fun t => (t.1, t.2.1))) w =
                      coeff (bs₂.map (fun t => (t.1, t.2.1))) w) :
    PolyEq (evalBracketed bs₁) (evalBracketed bs₂) := by
  -- Prove by strong induction on (bs₁.length + bs₂.length) or via insertBracketed!
  -- Actually even simpler: prove for any w0, coeff (evalBracketed bs) w0 depends only on
  -- the merged terms of bs!
  have hsingle : ∀ (bs : List (Word × Int × Poly)),
      (∀ t ∈ bs, IsLyndonBracket t.1 t.2.2) →
      ∀ (ms : List (Word × Int × Poly)),
        ms.map (fun t => (t.1, t.2.1)) = mergeTerms (bs.map (fun t => (t.1, t.2.1))) →
        (∀ t ∈ ms, IsLyndonBracket t.1 t.2.2) →
        PolyEq (evalBracketed bs) (evalBracketed ms) := by
    intro bs hbs
    -- Induction on bs!
    induction bs with
    | nil =>
      intro ms hmap _
      cases ms with
      | nil => exact polyEq_refl _
      | cons _ _ => simp [mergeTerms] at hmap
    | cons t rest ih =>
      intro ms hmap hms
      -- Attach brackets to mergeTerms (rest.map ...)
      have hrest_lyn : ∀ x ∈ mergeTerms (rest.map (fun q => (q.1, q.2.1))), IsLyndon x.1 := by
        intro x hx
        rcases mergeTerms_mem hx with ⟨t', ht', heq⟩
        rw [List.mem_map] at ht'
        rcases ht' with ⟨b, hb, rfl⟩
        rw [← heq]
        have hbr := hbs b (List.mem_cons_of_mem _ hb)
        have hlyn_of : ∀ {w : Word} {P : Poly}, IsLyndonBracket w P → IsLyndon w := by
          intro w P h
          cases h with
          | letter a => exact isLyndon_singleton a
          | node _ _ _ _ _ hlyn _ _ _ => exact hlyn
        exact hlyn_of hbr
      rcases attachBrackets (mergeTerms (rest.map (fun q => (q.1, q.2.1)))) hrest_lyn with
        ⟨ms_rest, hmap_rest, hbr_rest⟩
      have ih_eq := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) ms_rest hmap_rest hbr_rest
      -- Now compare evalBracketed (t :: ms_rest) with evalBracketed ms!
      -- Both have the exact same coefficient on every word, and ms_rest has Nodup words!
      -- Prove helper: inserting (w, c, Pw) into a Nodup bracketed list preserves evalBracketed.
      have hstep : ∀ (ts_b : List (Word × Int × Poly)) (ms_b : List (Word × Int × Poly)),
          ((ts_b.map (fun q => (q.1, q.2.1))).map Prod.fst).Nodup →
          ms_b.map (fun q => (q.1, q.2.1)) = insertTerm t.1 t.2.1 (ts_b.map (fun q => (q.1, q.2.1))) →
          (∀ q ∈ ts_b, IsLyndonBracket q.1 q.2.2) →
          (∀ q ∈ ms_b, IsLyndonBracket q.1 q.2.2) →
          PolyEq (polyAdd (polyScale t.2.1 t.2.2) (evalBracketed ts_b)) (evalBracketed ms_b) := by
        intro ts_b
        induction ts_b with
        | nil =>
          intro ms_b _ hmb _ hms_b
          simp only [List.map_nil, insertTerm] at hmb
          refine Or.elim (Decidable.em (t.2.1 = 0)) (fun hc0 => ?_) (fun hc0 => ?_)
          · rw [if_pos hc0] at hmb
            cases ms_b with
            | nil => intro w; simp [evalBracketed, polyAdd, coeff_scale, coeff_nil, hc0]
            | cons _ _ => simp at hmb
          · rw [if_neg hc0] at hmb
            cases ms_b with
            | nil => simp at hmb
            | cons m mrest =>
              cases mrest with
              | cons _ _ => simp at hmb
              | nil =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
                  and_true] at hmb
                have hPt : PolyEq t.2.2 m.2.2 :=
                  lyndonBracket_unique (hbs t (List.mem_cons_self ..))
                    (by rw [← hmb.1]; exact hms_b m (List.mem_cons_self ..))
                intro w
                simp only [evalBracketed, List.foldr_nil, List.foldr_cons, coeff_add, coeff_scale,
                  coeff_nil, hmb.2, hPt w]
        | cons q qrest ihq =>
          intro ms_b hnd_q hmb hqb hms_b
          simp only [List.map_cons, List.nodup_cons] at hnd_q
          simp only [List.map_cons, insertTerm] at hmb
          refine Or.elim (Decidable.em (q.1 = t.1)) (fun hqu => ?_) (fun hqu => ?_)
          · rw [if_pos hqu] at hmb
            have hPq : PolyEq t.2.2 q.2.2 :=
              lyndonBracket_unique (hbs t (List.mem_cons_self ..))
                (by rw [← hqu]; exact hqb q (List.mem_cons_self ..))
            refine Or.elim (Decidable.em (t.2.1 + q.2.1 = 0)) (fun hsum0 => ?_) (fun hsum0 => ?_)
            · rw [if_pos hsum0] at hmb
              have hsame : PolyEq (evalBracketed qrest) (evalBracketed ms_b) :=
                evalBracketed_eq_of_map_eq qrest ms_b hmb.symm
                  (fun x hx => hqb x (List.mem_cons_of_mem _ hx)) hms_b
              intro w
              rw [coeff_add, coeff_scale, evalBracketed_cons, coeff_add, coeff_scale, hPq w, hsame w]
              have : t.2.1 * coeff q.2.2 w + q.2.1 * coeff q.2.2 w = 0 := by
                rw [← Int.add_mul, hsum0, Int.zero_mul]
              omega
            · rw [if_neg hsum0] at hmb
              cases ms_b with
              | nil => simp at hmb
              | cons m mrest =>
                simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmb
                have hPm : PolyEq q.2.2 m.2.2 :=
                  lyndonBracket_unique (hqb q (List.mem_cons_self ..))
                    (by rw [← hmb.1.1]; exact hms_b m (List.mem_cons_self ..))
                have hsame : PolyEq (evalBracketed qrest) (evalBracketed mrest) :=
                  evalBracketed_eq_of_map_eq qrest mrest hmb.2.symm
                    (fun x hx => hqb x (List.mem_cons_of_mem _ hx))
                    (fun x hx => hms_b x (List.mem_cons_of_mem _ hx))
                intro w
                rw [coeff_add, coeff_scale, evalBracketed_cons, evalBracketed_cons,
                  coeff_add, coeff_add, coeff_scale, coeff_scale, hPq w, hPm w, hmb.1.2,
                  hsame w, Int.add_mul]
                omega
          · rw [if_neg hqu] at hmb
            cases ms_b with
            | nil => simp at hmb
            | cons m mrest =>
              simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmb
              have hPm : PolyEq q.2.2 m.2.2 :=
                lyndonBracket_unique (hqb q (List.mem_cons_self ..))
                  (by rw [← hmb.1.1]; exact hms_b m (List.mem_cons_self ..))
              have ih_step := ihq mrest hnd_q.2 hmb.2
                (fun x hx => hqb x (List.mem_cons_of_mem _ hx))
                (fun x hx => hms_b x (List.mem_cons_of_mem _ hx))
              intro w
              simp only [evalBracketed, List.foldr_cons, coeff_add, coeff_scale, hPm w, hmb.1.2]
              have h := ih_step w
              simp only [evalBracketed, coeff_add, coeff_scale] at h
              omega
      have hfinal := hstep ms_rest ms (by rw [hmap_rest]; exact mergeTerms_nodup _)
        (by rw [hmap_rest]; exact hmap) hbr_rest hms
      intro w
      simp only [evalBracketed, List.foldr_cons, coeff_add, coeff_scale]
      have h1' := ih_eq w
      have h2' := hfinal w
      simp only [evalBracketed, coeff_add, coeff_scale] at h1' h2'
      omega
  -- Now reduce both bs₁ and bs₂ to their merged forms, which have identical terms up to permutation!
  -- Actually even simpler: compare evalBracketed bs₁ and evalBracketed bs₂ by proving
  -- evalBracketed (bs₁ ++ neg bs₂) = 0!
  have hneg_zero : ∀ (bs : List (Word × Int × Poly)),
      (∀ t ∈ bs, IsLyndonBracket t.1 t.2.2) →
      (∀ w : Word, coeff (bs.map (fun t => (t.1, t.2.1))) w = 0) →
      PolyEq (evalBracketed bs) [] := by
    intro bs hbs hzero
    have hmerge_nil : mergeTerms (bs.map (fun t => (t.1, t.2.1))) = [] := by
      cases hm : mergeTerms (bs.map (fun t => (t.1, t.2.1))) with
      | nil => rfl
      | cons p rest =>
        exfalso
        have hnd := mergeTerms_nodup (bs.map (fun t => (t.1, t.2.1)))
        have hnz := mergeTerms_nonzero (bs.map (fun t => (t.1, t.2.1)))
        rw [hm] at hnd hnz
        have hcp : coeff (p :: rest) p.1 = p.2 :=
          coeff_of_nodup_mem hnd (List.mem_cons_self ..)
        have hcp0 : coeff (p :: rest) p.1 = 0 := by
          rw [← hm, coeff_mergeTerms, hzero p.1]
        exact hnz p (List.mem_cons_self ..) (hcp.symm.trans hcp0)
    exact hsingle bs hbs [] hmerge_nil.symm ((fun _ h => by cases h))
  let negBs₂ := bs₂.map (fun t => (t.1, (-1) * t.2.1, t.2.2))
  have hzero_comb : ∀ w : Word, coeff ((bs₁ ++ negBs₂).map (fun t => (t.1, t.2.1))) w = 0 := by
    intro w
    rw [List.map_append]
    change coeff (polyAdd (bs₁.map (fun t => (t.1, t.2.1))) (negBs₂.map (fun t => (t.1, t.2.1)))) w = 0
    rw [coeff_add]
    have hneg_map : negBs₂.map (fun t => (t.1, t.2.1)) =
        polyScale (-1) (bs₂.map (fun t => (t.1, t.2.1))) := by
      simp [negBs₂, polyScale, List.map_map]
    rw [hneg_map, coeff_scale, hc w]
    omega
  have hcomb_br : ∀ t ∈ bs₁ ++ negBs₂, IsLyndonBracket t.1 t.2.2 := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact h1 t h
    · rw [List.mem_map] at h
      rcases h with ⟨q, hq, rfl⟩
      exact h2 q hq
  have hcomb0 := hneg_zero (bs₁ ++ negBs₂) hcomb_br hzero_comb
  intro w
  have h0 := hcomb0 w
  rw [evalBracketed_append bs₁ negBs₂ w, coeff_add, evalBracketed_scale (-1) bs₂ w, coeff_scale,
    coeff_nil] at h0
  omega

-- Linear independence: if a Nodup nonzero Lyndon combination evaluates to 0, it must be empty!
private theorem lyndon_linear_indep (bs : List (Word × Int × Poly))
    (hbr : ∀ t ∈ bs, IsLyndonBracket t.1 t.2.2)
    (hnd : ((bs.map (fun t => (t.1, t.2.1))).map Prod.fst).Nodup)
    (hnz : ∀ t ∈ bs, t.2.1 ≠ 0)
    (hzero : PolyEq (evalBracketed bs) []) : bs = [] := by
  cases bs with
  | nil => rfl
  | cons t rest =>
    exfalso
    let words := (t :: rest).map Prod.fst
    have hne : words ≠ [] := List.cons_ne_nil _ _
    let w0 := minLexWord words hne
    have hw0_mem : w0 ∈ words := minLexWord_mem words hne
    have hw0_le : ∀ w ∈ words, lexLe w0 w := minLexWord_le words hne
    -- For any list of bracketed terms whose words are ≥ w0, eval at w0 equals coeff of w0!
    have heval_w0 : ∀ (l : List (Word × Int × Poly)),
        (∀ q ∈ l, IsLyndonBracket q.1 q.2.2) →
        (∀ q ∈ l, lexLe w0 q.1) →
        coeff (evalBracketed l) w0 = coeff (l.map (fun q => (q.1, q.2.1))) w0 := by
      intro l hl hle
      induction l with
      | nil => rfl
      | cons q qs ih =>
        rw [evalBracketed_cons, coeff_add, coeff_scale, List.map_cons, coeff_cons]
        rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
               (fun x hx => hle x (List.mem_cons_of_mem _ hx))]
        have hqp := lyndonBracket_props (hl q (List.mem_cons_self ..))
        refine Or.elim (Decidable.em (q.1 = w0)) (fun hqw => ?_) (fun hqw => ?_)
        · rw [if_pos hqw, ← hqw, hqp.1, Int.mul_one]
        · rw [if_neg hqw]
          have h0 : coeff q.2.2 w0 = 0 := by
            refine Or.elim (Decidable.em (coeff q.2.2 w0 = 0)) (fun hc => ?_) (fun hc => ?_)
            · exact hc
            · exfalso
              rcases hqp.2.1 w0 hc with heq | hlt
              · exact hqw heq.symm
              · rcases hle q (List.mem_cons_self ..) with heq2 | hlt2
                · exact hqw heq2.symm
                · exact lexLt_asymm hlt hlt2
          rw [h0, Int.mul_zero]
    have h1 := heval_w0 (t :: rest) hbr (fun q hq => hw0_le q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩))
    rw [hzero w0, coeff_nil] at h1
    rw [List.mem_map] at hw0_mem
    rcases hw0_mem with ⟨q, hq, hqw0⟩
    have hmem_pair : (q.1, q.2.1) ∈ (t :: rest).map (fun x => (x.1, x.2.1)) :=
      List.mem_map.mpr ⟨q, hq, rfl⟩
    have hcoeff_q := coeff_of_nodup_mem hnd hmem_pair
    rw [← hqw0, hcoeff_q] at h1
    exact hnz q hq h1.symm

private theorem lyndonExpansion_unique {P : Poly} {terms₁ terms₂ : List (Word × Int)}
    (h1 : IsLyndonExpansion P terms₁) (h2 : IsLyndonExpansion P terms₂) :
    ∀ w : Word, coeff terms₁ w = coeff terms₂ w := by
  rcases h1 with ⟨hlyn₁, hnd₁, bs₁, hmap₁, hbr₁, heq₁⟩
  rcases h2 with ⟨hlyn₂, hnd₂, bs₂, hmap₂, hbr₂, heq₂⟩
  let diffTerms := mergeTerms (polyAdd terms₁ (polyNeg terms₂))
  have hdiff_lyn : ∀ t ∈ diffTerms, IsLyndon t.1 := by
    intro t ht
    rcases mergeTerms_mem ht with ⟨t', ht', heq⟩
    rw [← heq]
    simp only [polyAdd, polyNeg, polyScale, List.mem_append, List.mem_map] at ht'
    rcases ht' with h | ⟨q, hq, rfl⟩
    · exact (hlyn₁ t' h).1
    · exact (hlyn₂ q hq).1
  rcases attachBrackets diffTerms hdiff_lyn with ⟨bsDiff, hmapDiff, hbrDiff⟩
  let negBs₂ := bs₂.map (fun t => (t.1, (-1) * t.2.1, t.2.2))
  have hdiff_eval : PolyEq (evalBracketed bsDiff) [] := by
    have hsame_coeff : ∀ w : Word,
        coeff (bsDiff.map (fun t => (t.1, t.2.1))) w =
        coeff ((bs₁ ++ negBs₂).map (fun t => (t.1, t.2.1))) w := by
      intro w
      rw [hmapDiff, coeff_mergeTerms, coeff_add, coeff_neg]
      rw [List.map_append]
      change _ = coeff (polyAdd (bs₁.map (fun t => (t.1, t.2.1)))
                                (negBs₂.map (fun t => (t.1, t.2.1)))) w
      have hneg_map : negBs₂.map (fun t => (t.1, t.2.1)) =
          polyScale (-1) (bs₂.map (fun t => (t.1, t.2.1))) := by
        simp [negBs₂, polyScale, List.map_map]
      rw [coeff_add, hneg_map, coeff_scale, hmap₁, hmap₂]
      omega
    have hcomb_br : ∀ t ∈ bs₁ ++ negBs₂, IsLyndonBracket t.1 t.2.2 := by
      intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hbr₁ t h
      · rw [List.mem_map] at h
        rcases h with ⟨q, hq, rfl⟩
        exact hbr₂ q hq
    have h12 := evalBracketed_eq_of_same_coeff bsDiff (bs₁ ++ negBs₂) hbrDiff hcomb_br hsame_coeff
    intro w
    rw [h12 w, evalBracketed_append bs₁ negBs₂ w, coeff_add, evalBracketed_scale (-1) bs₂ w,
      coeff_scale]
    change coeff (bs₁.foldr (fun t acc => polyAdd (polyScale t.2.1 t.2.2) acc) []) w +
      (-1) * coeff (bs₂.foldr (fun t acc => polyAdd (polyScale t.2.1 t.2.2) acc) []) w = coeff [] w
    rw [← heq₁ w, ← heq₂ w, coeff_nil]
    omega
  have hbsDiff_nil : bsDiff = [] := by
    apply lyndon_linear_indep bsDiff hbrDiff
    · rw [hmapDiff]; exact mergeTerms_nodup _
    · intro t ht
      have hmem : (t.1, t.2.1) ∈ diffTerms := by
        rw [← hmapDiff]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
      exact mergeTerms_nonzero _ (t.1, t.2.1) hmem
    · exact hdiff_eval
  have hdiff_nil : diffTerms = [] := by rw [← hmapDiff, hbsDiff_nil]; rfl
  intro w
  have h0 : coeff diffTerms w = 0 := by rw [hdiff_nil]; rfl
  rw [coeff_mergeTerms, coeff_add, coeff_neg] at h0
  omega

/-! ### Part 5: Reutenauer's Jacobi Induction (Existence of Lyndon Expansion) -/

-- Standard-factorization criterion: if u < v are Lyndon and either |u| = 1 or u₂ ≥ v,
-- then (u, v) is the standard factorization of u ++ v.
private theorem standardFactor_of_append {u v : Word}
    (hu : IsLyndon u) (hv : IsLyndon v) (_huv : lexLt u v)
    (hcrit : u.length = 1 ∨ ∃ u₁ u₂ : Word, IsStandardFactor u u₁ u₂ ∧ lexLe v u₂) :
    IsStandardFactor (u ++ v) u v := by
  refine ⟨hu.1, hv.1, rfl, hu, hv, ?_⟩
  intro x y hx hy hxy hy_lyn
  if hgt : v.length < y.length then
    exfalso
    have hlen_sum : x.length + y.length = u.length + v.length := by
      rw [← List.length_append, hxy, List.length_append]
    have hxl : x.length < u.length := by omega
    let s := u.drop x.length
    have hs_ne : s ≠ [] := by
      intro h0
      have hl0 := congrArg List.length h0
      simp only [s, List.length_drop, List.length_nil] at hl0
      omega
    have hxs : x ++ s = u := by
      have h1 : (x ++ y).take x.length = x := List.take_left
      rw [hxy, List.take_append_of_le_length (by omega)] at h1
      rw [← h1, List.take_append_drop]
    have hy_eq : y = s ++ v := by
      have h1 : (x ++ y).drop x.length = y := List.drop_left
      rw [hxy] at h1
      have h2 : (u ++ v).drop x.length = s ++ v := by
        rw [List.drop_append]
        have hz : x.length - u.length = 0 := by omega
        rw [hz, List.drop_zero]
      rw [h2] at h1
      exact h1.symm
    rcases hcrit with hu1 | ⟨u₁, u₂, hsf, hvu₂⟩
    · have hxpos : 0 < x.length := length_pos_of_ne_nil hx
      omega
    · -- Pick lex-smallest nonempty suffix t* of s!
      have hs_suf_ne : suffixes s ≠ [] := by
        cases hs' : s with
        | nil => exact False.elim (hs_ne hs')
        | cons _ _ => intro h; cases h
      let tstar := minLexWord (suffixes s) hs_suf_ne
      have ht_mem := minLexWord_mem (suffixes s) hs_suf_ne
      have ht_le := minLexWord_le (suffixes s) hs_suf_ne
      rcases (mem_suffixes_iff s tstar).mp ht_mem with ⟨ht_ne, r, hrt⟩
      have ht_lyn : IsLyndon tstar := by
        refine ⟨ht_ne, ?_⟩
        intro a b ha hb hab
        have hb_mem : b ∈ suffixes s := (mem_suffixes_iff s b).mpr
          ⟨hb, r ++ a, by rw [List.append_assoc, hab, hrt]⟩
        rcases ht_le b hb_mem with heq | hlt
        · exfalso
          change tstar = b at heq
          have h1 := congrArg List.length hab
          rw [← heq, List.length_append] at h1
          have hapos : 0 < a.length := length_pos_of_ne_nil ha
          omega
        · exact hlt
      have ht_le_u2 : tstar.length ≤ u₂.length :=
        hsf.2.2.2.2.2 (x ++ r) tstar
          (by intro h; exact hx (List.append_eq_nil_iff.mp h).1)
          ht_ne (by rw [List.append_assoc, hrt, hxs]) ht_lyn
      -- Therefore tstar is a (possibly improper) suffix of u₂, so u₂ ≤ tstar
      have hu2_le_t : lexLe u₂ tstar := by
        if heq_len : tstar.length = u₂.length then
          have hcat1 : (x ++ r) ++ tstar = u := by rw [List.append_assoc, hrt, hxs]
          have hcat2 : u₁ ++ u₂ = u := hsf.2.2.1
          have hsum : (x ++ r).length + tstar.length = u₁.length + u₂.length := by
            rw [← List.length_append, hcat1, ← hcat2, List.length_append]
          have hpre_len : (x ++ r).length = u₁.length := by omega
          have ht_eq : tstar = u₂ := by
            have hd := congrArg (List.drop u₁.length) (hcat1.trans hcat2.symm)
            rw [← hpre_len, List.drop_left, hpre_len, List.drop_left] at hd
            exact hd
          exact Or.inl ht_eq.symm
        else
          have ht_lt_u2 : tstar.length < u₂.length := by omega
          have hcat1 : (x ++ r) ++ tstar = u := by rw [List.append_assoc, hrt, hxs]
          have hcat2 : u₁ ++ u₂ = u := hsf.2.2.1
          have hsum : (x ++ r).length + tstar.length = u₁.length + u₂.length := by
            rw [← List.length_append, hcat1, ← hcat2, List.length_append]
          have hu1_le : u₁.length ≤ (x ++ r).length := by omega
          have hd : u₂.drop ((x ++ r).length - u₁.length) = tstar := by
            have h1 : ((x ++ r) ++ tstar).drop (x ++ r).length = tstar := List.drop_left
            rw [hcat1, ← hcat2, List.drop_append, List.drop_eq_nil_of_le hu1_le, List.nil_append] at h1
            exact h1
          have hpre_ne : u₂.take ((x ++ r).length - u₁.length) ≠ [] := by
            intro h0
            have hl0 := congrArg List.length h0
            simp only [List.length_take, List.length_nil] at hl0
            omega
          exact Or.inr (hsf.2.2.2.2.1.2 _ tstar hpre_ne ht_ne (by rw [← hd, List.take_append_drop]))
      have hs_mem : s ∈ suffixes s := (mem_suffixes_iff s s).mpr ⟨hs_ne, [], rfl⟩
      have hv_le_s : lexLe v s := lexLe_trans (lexLe_trans hvu₂ hu2_le_t) (ht_le s hs_mem)
      have hv_lt_y : lexLt v y := by rw [hy_eq]; exact lexLt_append_of_lexLe hv_le_s hs_ne
      have hy_lt_v : lexLt y v := hy_lyn.2 s v hs_ne hv.1 hy_eq.symm
      exact lexLt_asymm hv_lt_y hy_lt_v
  else
    omega

private theorem count_mem_lt {B : Nat} {u v : Word}
    (hcnt : ∀ a, u.count a = v.count a) (hv : ∀ a ∈ v, a < B) : ∀ a ∈ u, a < B := by
  intro a ha
  have hpos : 0 < u.count a := List.count_pos_iff.mpr ha
  rw [hcnt a] at hpos
  exact hv a (List.count_pos_iff.mp hpos)

private theorem length_eq_of_count_eq {u v : Word} (hcnt : ∀ a, u.count a = v.count a) :
    u.length = v.length := by
  -- Prove by induction on u, erasing head from v!
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b bs =>
      have hb := hcnt b
      simp only [List.count_nil, List.count_cons_self] at hb
      omega
  | cons a as ih =>
    have ha_mem : a ∈ v := List.count_pos_iff.mp (by rw [← hcnt a]; simp)
    have herase_len : (v.erase a).length + 1 = v.length := by
      have h := List.length_erase_of_mem ha_mem
      have hvpos : 0 < v.length := length_pos_of_ne_nil (by intro h0; rw [h0] at ha_mem; cases ha_mem)
      omega
    have hcnt' : ∀ b, as.count b = (v.erase a).count b := by
      intro b
      refine Or.elim (Decidable.em (b = a)) (fun hab => ?_) (fun hab => ?_)
      · subst hab
        rw [List.count_erase_self]
        have h := hcnt b
        simp only [List.count_cons_self] at h
        omega
      · rw [List.count_erase_of_ne hab]
        have h := hcnt b
        rw [List.count_cons_of_ne (Ne.symm hab)] at h
        exact h
    have hrec := ih hcnt'
    simp only [List.length_cons]
    omega

-- Reutenauer's core theorem: [b(u), b(v)] expands into Lyndon brackets with words ≥ u ++ v
private theorem bracket_lyndon_expand (B : Nat) (hB : 0 < B) :
    ∀ (n : Nat) (rev : Nat) (ulen : Nat) (u v : Word) (Pu Pv : Poly),
      IsLyndon u → IsLyndon v → lexLt u v →
      u.length + v.length = n →
      B ^ n - wordVal B (u ++ v) ≤ rev →
      u.length ≤ ulen →
      (∀ a ∈ u, a < B) → (∀ a ∈ v, a < B) →
      IsLyndonBracket u Pu → IsLyndonBracket v Pv →
      ∃ bs : List (Word × Int × Poly),
        (∀ t ∈ bs, IsLyndon t.1 ∧ IsLyndonBracket t.1 t.2.2 ∧
          (∀ a, t.1.count a = (u ++ v).count a) ∧ lexLe (u ++ v) t.1) ∧
        PolyEq (bracket Pu Pv) (evalBracketed bs) := by
  intro n
  -- Strong induction on n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    intro rev
    induction rev using Nat.strongRecOn with
    | ind rev ihrev =>
      intro ulen
      induction ulen using Nat.strongRecOn with
      | ind ulen ihulen =>
        intro u v Pu Pv hu hv huv hlen hrev hulen huB hvB hPu hPv
        have huvB : ∀ a ∈ u ++ v, a < B := fun a ha =>
          (List.mem_append.mp ha).elim (huB a) (hvB a)
        -- Split on whether u has length 1 or ≥ 2
        if hu1 : u.length = 1 then
          have hsf := standardFactor_of_append hu hv huv (Or.inl hu1)
          have hw_lyn := isLyndon_append hu hv huv
          refine ⟨[(u ++ v, 1, bracket Pu Pv)], ?_, ?_⟩
          · intro t ht
            simp only [List.mem_singleton] at ht
            rw [ht]
            exact ⟨hw_lyn, IsLyndonBracket.node (u ++ v) u v Pu Pv hw_lyn hsf hPu hPv,
              fun _ => rfl, Or.inl rfl⟩
          · intro w; simp [evalBracketed, polyAdd, coeff_scale]
        else
          have hu2 : 2 ≤ u.length := by
            have := length_pos_of_ne_nil hu.1
            omega
          rcases standardFactor_exists u hu hu2 with ⟨u₁, u₂, hsf⟩
          match lexLtDec u₂ v with
          | isFalse hnotlt =>
            have hcrit : lexLe v u₂ := lexLe_of_not_lexLt hnotlt
            have hsf_uv := standardFactor_of_append hu hv huv (Or.inr ⟨u₁, u₂, hsf, hcrit⟩)
            have hw_lyn := isLyndon_append hu hv huv
            refine ⟨[(u ++ v, 1, bracket Pu Pv)], ?_, ?_⟩
            · intro t ht
              simp only [List.mem_singleton] at ht
              rw [ht]
              exact ⟨hw_lyn, IsLyndonBracket.node (u ++ v) u v Pu Pv hw_lyn hsf_uv hPu hPv,
                fun _ => rfl, Or.inl rfl⟩
            · intro w; simp [evalBracketed, polyAdd, coeff_scale]
          | isTrue hu2_lt_v =>
            -- Case B: u₂ < v! Apply Jacobi: [[b(u₁), b(u₂)], b(v)] = [b(u₁), [b(u₂), b(v)]] - [b(u₂), [b(u₁), b(v)]]
            have hu1_lt_u2 : lexLt u₁ u₂ :=
              lexLt_trans (lexLt_self_append u₁ u₂ hsf.2.1)
                (by rw [hsf.2.2.1]; exact hu.2 u₁ u₂ hsf.1 hsf.2.1 hsf.2.2.1)
            have hu1_lt_v : lexLt u₁ v := lexLt_trans hu1_lt_u2 hu2_lt_v
            have hu1B : ∀ a ∈ u₁, a < B := fun a ha =>
              huB a (by rw [← hsf.2.2.1]; exact List.mem_append_left _ ha)
            have hu2B : ∀ a ∈ u₂, a < B := fun a ha =>
              huB a (by rw [← hsf.2.2.1]; exact List.mem_append_right _ ha)
            rcases lyndonBracket_exists u₁ hsf.2.2.2.1 with ⟨Pu₁, hPu₁⟩
            rcases lyndonBracket_exists u₂ hsf.2.2.2.2.1 with ⟨Pu₂, hPu₂⟩
            have hPu_eq : PolyEq Pu (bracket Pu₁ Pu₂) :=
              lyndonBracket_unique hPu (IsLyndonBracket.node u u₁ u₂ Pu₁ Pu₂ hu hsf hPu₁ hPu₂)
            have hu_len_sum : u₁.length + u₂.length = u.length := by
              rw [← List.length_append, hsf.2.2.1]
            have hu1_pos : 0 < u₁.length := length_pos_of_ne_nil hsf.1
            have hu2_pos : 0 < u₂.length := length_pos_of_ne_nil hsf.2.1
            -- Step 1: Expand [b(u₂), b(v)] by ihn (strictly smaller total length)
            let n2v := u₂.length + v.length
            rcases ihn n2v (by omega) (B ^ n2v - wordVal B (u₂ ++ v)) u₂.length u₂ v Pu₂ Pv
              hsf.2.2.2.2.1 hv hu2_lt_v rfl (Nat.le_refl _) (Nat.le_refl _) hu2B hvB hPu₂ hPv with
              ⟨bs2v, hbs2v_prop, hbs2v_eq⟩
            -- Step 2: Expand [b(u₁), b(v)] by ihn (strictly smaller total length)
            let n1v := u₁.length + v.length
            rcases ihn n1v (by omega) (B ^ n1v - wordVal B (u₁ ++ v)) u₁.length u₁ v Pu₁ Pv
              hsf.2.2.2.1 hv hu1_lt_v rfl (Nat.le_refl _) (Nat.le_refl _) hu1B hvB hPu₁ hPv with
              ⟨bs1v, hbs1v_prop, hbs1v_eq⟩
            -- Step 3: For each (w, c, Pw) ∈ bs2v, expand [b(u₁), b(w)]
            have hterm1 : ∀ (l : List (Word × Int × Poly)),
                (∀ t ∈ l, IsLyndon t.1 ∧ IsLyndonBracket t.1 t.2.2 ∧
                  (∀ a, t.1.count a = (u₂ ++ v).count a) ∧ lexLe (u₂ ++ v) t.1) →
                ∃ bs : List (Word × Int × Poly),
                  (∀ t ∈ bs, IsLyndon t.1 ∧ IsLyndonBracket t.1 t.2.2 ∧
                    (∀ a, t.1.count a = (u ++ v).count a) ∧ lexLe (u ++ v) t.1) ∧
                  PolyEq (bracket Pu₁ (evalBracketed l)) (evalBracketed bs) := by
              intro l
              induction l with
              | nil =>
                intro _
                exact ⟨[], (fun _ h => by cases h), bracket_nil_right _⟩
              | cons t rest ih =>
                intro hl
                rcases hl t (List.mem_cons_self ..) with ⟨ht_lyn, ht_br, ht_cnt, ht_le⟩
                rcases ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) with ⟨bsR, hbsR_p, hbsR_eq⟩
                have ht_len : t.1.length = u₂.length + v.length := by
                  rw [length_eq_of_count_eq ht_cnt, List.length_append]
                have htB : ∀ a ∈ t.1, a < B := count_mem_lt ht_cnt (fun a ha =>
                  (List.mem_append.mp ha).elim (hu2B a) (hvB a))
                have hu1_lt_t : lexLt u₁ t.1 :=
                  lexLt_of_lexLt_of_lexLe
                    (lexLt_trans hu1_lt_u2 (lexLt_self_append u₂ v hv.1)) ht_le
                have huv_le_u1t : lexLe (u ++ v) (u₁ ++ t.1) := by
                  rw [← hsf.2.2.1, List.append_assoc]
                  rcases ht_le with heq | hlt
                  · exact Or.inl (by rw [heq])
                  · exact Or.inr ((lexLt_append_left u₁ (u₂ ++ v) t.1).mpr hlt)
                have hlen_u1t : u₁.length + t.1.length = n := by omega
                have hval_lt : wordVal B (u ++ v) < B ^ n := by
                  have h := wordVal_lt B hB (u ++ v) huvB
                  rw [List.length_append, hlen] at h
                  exact h
                have hrec_t : ∃ bsT : List (Word × Int × Poly),
                    (∀ q ∈ bsT, IsLyndon q.1 ∧ IsLyndonBracket q.1 q.2.2 ∧
                      (∀ a, q.1.count a = (u₁ ++ t.1).count a) ∧ lexLe (u₁ ++ t.1) q.1) ∧
                    PolyEq (bracket Pu₁ t.2.2) (evalBracketed bsT) := by
                  rcases huv_le_u1t with heq | hlt
                  · -- Same word u₁ ++ t.1 = u ++ v, strictly smaller left length u₁.length < u.length!
                    exact ihulen u₁.length (by omega) u₁ t.1 Pu₁ t.2.2 hsf.2.2.2.1 ht_lyn hu1_lt_t
                      hlen_u1t (by rw [← heq]; exact hrev) (Nat.le_refl _) hu1B htB hPu₁ ht_br
                  · -- Strictly larger word u ++ v < u₁ ++ t.1, so rev strictly decreases!
                    have hval_gt : wordVal B (u ++ v) < wordVal B (u₁ ++ t.1) :=
                      (lexLt_iff_wordVal_lt B hB (u ++ v) (u₁ ++ t.1)
                        (by simp [hlen, hlen_u1t]) huvB
                        (fun a ha => (List.mem_append.mp ha).elim (hu1B a) (htB a))).mp hlt
                    have hrev_lt : B ^ n - wordVal B (u₁ ++ t.1) < rev := by omega
                    exact ihrev (B ^ n - wordVal B (u₁ ++ t.1)) hrev_lt u₁.length u₁ t.1 Pu₁ t.2.2
                      hsf.2.2.2.1 ht_lyn hu1_lt_t hlen_u1t (Nat.le_refl _) (Nat.le_refl _)
                      hu1B htB hPu₁ ht_br
                rcases hrec_t with ⟨bsT, hbsT_p, hbsT_eq⟩
                let scaledT := bsT.map (fun q => (q.1, t.2.1 * q.2.1, q.2.2))
                refine ⟨scaledT ++ bsR, ?_, ?_⟩
                · intro q hq
                  rcases List.mem_append.mp hq with h1 | h2
                  · rw [List.mem_map] at h1
                    rcases h1 with ⟨x, hx, rfl⟩
                    rcases hbsT_p x hx with ⟨h1, h2, h3, h4⟩
                    refine ⟨h1, h2, ?_, lexLe_trans huv_le_u1t h4⟩
                    intro a
                    rw [h3 a, List.count_append, ht_cnt a, List.count_append,
                      ← hsf.2.2.1, List.count_append, List.count_append, Nat.add_assoc]
                  · exact hbsR_p q h2
                · intro w
                  rw [evalBracketed_cons]
                  rw [bracket_add_right Pu₁ (polyScale t.2.1 t.2.2) (evalBracketed rest) w,
                    coeff_add, bracket_scale_right t.2.1 Pu₁ t.2.2 w, coeff_scale, hbsT_eq w,
                    hbsR_eq w, evalBracketed_append scaledT bsR w, coeff_add,
                    evalBracketed_scale t.2.1 bsT w, coeff_scale]
            -- Step 4: For each (w', d, Pw') ∈ bs1v, expand [b(u₂), b(w')]
            have hterm2 : ∀ (l : List (Word × Int × Poly)),
                (∀ t ∈ l, IsLyndon t.1 ∧ IsLyndonBracket t.1 t.2.2 ∧
                  (∀ a, t.1.count a = (u₁ ++ v).count a) ∧ lexLe (u₁ ++ v) t.1) →
                ∃ bs : List (Word × Int × Poly),
                  (∀ t ∈ bs, IsLyndon t.1 ∧ IsLyndonBracket t.1 t.2.2 ∧
                    (∀ a, t.1.count a = (u ++ v).count a) ∧ lexLe (u ++ v) t.1) ∧
                  PolyEq (bracket Pu₂ (evalBracketed l)) (evalBracketed bs) := by
              intro l
              induction l with
              | nil =>
                intro _
                exact ⟨[], (fun _ h => by cases h), bracket_nil_right _⟩
              | cons t rest ih =>
                intro hl
                rcases hl t (List.mem_cons_self ..) with ⟨ht_lyn, ht_br, ht_cnt, ht_le⟩
                rcases ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) with ⟨bsR, hbsR_p, hbsR_eq⟩
                have ht_len : t.1.length = u₁.length + v.length := by
                  rw [length_eq_of_count_eq ht_cnt, List.length_append]
                have htB : ∀ a ∈ t.1, a < B := count_mem_lt ht_cnt (fun a ha =>
                  (List.mem_append.mp ha).elim (hu1B a) (hvB a))
                have hval_lt : wordVal B (u ++ v) < B ^ n := by
                  have h := wordVal_lt B hB (u ++ v) huvB
                  rw [List.length_append, hlen] at h
                  exact h
                -- Trichotomy on u₂ vs t.1
                rcases lexLt_trichotomy u₂ t.1 with hu2_lt_t | hu2_eq_t | ht_lt_u2
                · -- u₂ < t.1: u ++ v < u₂ ++ t.1 strictly!
                  have huv_lt_u2t : lexLt (u ++ v) (u₂ ++ t.1) := by
                    have hu_lt_u2 : lexLt u u₂ := hu.2 u₁ u₂ hsf.1 hsf.2.1 hsf.2.2.1
                    exact lexLt_append_right_of_gt_len (by omega) hu_lt_u2 v t.1
                  have hlen_u2t : u₂.length + t.1.length = n := by omega
                  have hval_gt : wordVal B (u ++ v) < wordVal B (u₂ ++ t.1) :=
                    (lexLt_iff_wordVal_lt B hB (u ++ v) (u₂ ++ t.1)
                      (by simp [hlen, hlen_u2t]) huvB
                      (fun a ha => (List.mem_append.mp ha).elim (hu2B a) (htB a))).mp huv_lt_u2t
                  have hrev_lt : B ^ n - wordVal B (u₂ ++ t.1) < rev := by omega
                  rcases ihrev (B ^ n - wordVal B (u₂ ++ t.1)) hrev_lt u₂.length u₂ t.1 Pu₂ t.2.2
                    hsf.2.2.2.2.1 ht_lyn hu2_lt_t hlen_u2t (Nat.le_refl _) (Nat.le_refl _)
                    hu2B htB hPu₂ ht_br with ⟨bsT, hbsT_p, hbsT_eq⟩
                  let scaledT := bsT.map (fun q => (q.1, t.2.1 * q.2.1, q.2.2))
                  refine ⟨scaledT ++ bsR, ?_, ?_⟩
                  · intro q hq
                    rcases List.mem_append.mp hq with h1 | h2
                    · rw [List.mem_map] at h1
                      rcases h1 with ⟨x, hx, rfl⟩
                      rcases hbsT_p x hx with ⟨h1, h2, h3, h4⟩
                      refine ⟨h1, h2, ?_, lexLe_trans (Or.inr huv_lt_u2t) h4⟩
                      intro a
                      rw [h3 a, List.count_append, ht_cnt a, List.count_append,
                        ← hsf.2.2.1, List.count_append, List.count_append]
                      omega
                    · exact hbsR_p q h2
                  · intro w
                    rw [evalBracketed_cons]
                    rw [bracket_add_right Pu₂ (polyScale t.2.1 t.2.2) (evalBracketed rest) w,
                      coeff_add, bracket_scale_right t.2.1 Pu₂ t.2.2 w, coeff_scale, hbsT_eq w,
                      hbsR_eq w, evalBracketed_append scaledT bsR w, coeff_add,
                      evalBracketed_scale t.2.1 bsT w, coeff_scale]
                · -- u₂ = t.1: [b(u₂), b(t.1)] = 0!
                  have hPt_eq : PolyEq Pu₂ t.2.2 :=
                    lyndonBracket_unique hPu₂ (by rw [hu2_eq_t]; exact ht_br)
                  refine ⟨bsR, hbsR_p, ?_⟩
                  intro w
                  rw [evalBracketed_cons]
                  rw [bracket_add_right Pu₂ (polyScale t.2.1 t.2.2) (evalBracketed rest) w,
                    coeff_add, bracket_scale_right t.2.1 Pu₂ t.2.2 w, coeff_scale,
                    bracket_congr (polyEq_refl Pu₂) (polyEq_symm hPt_eq) w, bracket_self Pu₂ w,
                    coeff_nil, Int.mul_zero, Int.zero_add, hbsR_eq w]
                · -- t.1 < u₂: [b(u₂), b(t.1)] = -[b(t.1), b(u₂)] and u ++ v < t.1 ++ u₂ strictly!
                  have huv_lt_tu2 : lexLt (u ++ v) (t.1 ++ u₂) := by
                    have h1 : lexLt (u₂ ++ v) v := lexLt_append_right_of_lyndon hsf.2.1 hv hu2_lt_v
                    have h2 : lexLt (u ++ v) (u₁ ++ v) := by
                      rw [← hsf.2.2.1, List.append_assoc, lexLt_append_left]
                      exact h1
                    have h3 : lexLt (u ++ v) t.1 := lexLt_of_lexLt_of_lexLe h2 ht_le
                    exact lexLt_trans h3 (lexLt_self_append t.1 u₂ hsf.2.1)
                  have hlen_tu2 : t.1.length + u₂.length = n := by omega
                  have hval_gt : wordVal B (u ++ v) < wordVal B (t.1 ++ u₂) :=
                    (lexLt_iff_wordVal_lt B hB (u ++ v) (t.1 ++ u₂)
                      (by simp [hlen, hlen_tu2]) huvB
                      (fun a ha => (List.mem_append.mp ha).elim (htB a) (hu2B a))).mp huv_lt_tu2
                  have hrev_lt : B ^ n - wordVal B (t.1 ++ u₂) < rev := by omega
                  rcases ihrev (B ^ n - wordVal B (t.1 ++ u₂)) hrev_lt t.1.length t.1 u₂ t.2.2 Pu₂
                    ht_lyn hsf.2.2.2.2.1 ht_lt_u2 hlen_tu2 (Nat.le_refl _) (Nat.le_refl _)
                    htB hu2B ht_br hPu₂ with ⟨bsT, hbsT_p, hbsT_eq⟩
                  let scaledT := bsT.map (fun q => (q.1, (-t.2.1) * q.2.1, q.2.2))
                  refine ⟨scaledT ++ bsR, ?_, ?_⟩
                  · intro q hq
                    rcases List.mem_append.mp hq with h1 | h2
                    · rw [List.mem_map] at h1
                      rcases h1 with ⟨x, hx, rfl⟩
                      rcases hbsT_p x hx with ⟨h1, h2, h3, h4⟩
                      refine ⟨h1, h2, ?_, lexLe_trans (Or.inr huv_lt_tu2) h4⟩
                      intro a
                      rw [h3 a, List.count_append, ht_cnt a, List.count_append,
                        ← hsf.2.2.1, List.count_append, List.count_append]
                      omega
                    · exact hbsR_p q h2
                  · intro w
                    rw [evalBracketed_cons]
                    rw [bracket_add_right Pu₂ (polyScale t.2.1 t.2.2) (evalBracketed rest) w,
                      coeff_add, bracket_scale_right t.2.1 Pu₂ t.2.2 w, coeff_scale,
                      bracket_antisymm Pu₂ t.2.2 w, coeff_neg, hbsT_eq w,
                      hbsR_eq w, evalBracketed_append scaledT bsR w, coeff_add,
                      evalBracketed_scale (-t.2.1) bsT w, coeff_scale]
                    rw [Int.neg_mul, Int.mul_neg]
            -- Combine Step 3 and Step 4 via Jacobi!
            rcases hterm1 bs2v hbs2v_prop with ⟨bsA, hbsA_p, hbsA_eq⟩
            rcases hterm2 bs1v hbs1v_prop with ⟨bsB, hbsB_p, hbsB_eq⟩
            let negBsB := bsB.map (fun q => (q.1, (-1) * q.2.1, q.2.2))
            refine ⟨bsA ++ negBsB, ?_, ?_⟩
            · intro q hq
              rcases List.mem_append.mp hq with h1 | h2
              · exact hbsA_p q h1
              · rw [List.mem_map] at h2
                rcases h2 with ⟨x, hx, rfl⟩
                exact hbsB_p x hx
            · intro w
              rw [bracket_congr hPu_eq (polyEq_refl Pv) w, jacobi Pu₁ Pu₂ Pv w, coeff_add, coeff_neg,
                bracket_congr (polyEq_refl Pu₁) hbs2v_eq w,
                bracket_congr (polyEq_refl Pu₂) hbs1v_eq w,
                hbsA_eq w, hbsB_eq w, evalBracketed_append bsA negBsB w, coeff_add,
                evalBracketed_scale (-1) bsB w, coeff_scale]
              omega

private def maxLetter : Word → Nat
  | [] => 0
  | a :: t => max a (maxLetter t)

private theorem lt_maxLetter_succ (w : Word) : ∀ a ∈ w, a < maxLetter w + 1 := by
  induction w with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    intro a ha
    simp only [maxLetter]
    rcases List.mem_cons.mp ha with rfl | hxs
    · omega
    · have := ih a hxs; omega

private theorem bracket_lyndon_expand_any (u v : Word) (Pu Pv : Poly)
    (hu : IsLyndon u) (hv : IsLyndon v)
    (hPu : IsLyndonBracket u Pu) (hPv : IsLyndonBracket v Pv) :
    ∃ bs : List (Word × Int × Poly),
      (∀ t ∈ bs, IsLyndon t.1 ∧ IsLyndonBracket t.1 t.2.2 ∧
        (∀ a, t.1.count a = (u ++ v).count a)) ∧
      PolyEq (bracket Pu Pv) (evalBracketed bs) := by
  let B := max (maxLetter u) (maxLetter v) + 1
  have hB : 0 < B := by omega
  have huB : ∀ a ∈ u, a < B := fun a ha => by have := lt_maxLetter_succ u a ha; omega
  have hvB : ∀ a ∈ v, a < B := fun a ha => by have := lt_maxLetter_succ v a ha; omega
  rcases lexLt_trichotomy u v with hlt | heq | hgt
  · rcases bracket_lyndon_expand B hB (u.length + v.length)
      (B ^ (u.length + v.length) - wordVal B (u ++ v)) u.length u v Pu Pv
      hu hv hlt rfl (Nat.le_refl _) (Nat.le_refl _) huB hvB hPu hPv with ⟨bs, hbp, hbeq⟩
    exact ⟨bs, fun t ht => ⟨(hbp t ht).1, (hbp t ht).2.1, (hbp t ht).2.2.1⟩, hbeq⟩
  · subst heq
    have hPe := lyndonBracket_unique hPu hPv
    refine ⟨[], (fun _ h => by cases h), fun w => ?_⟩
    rw [bracket_congr (polyEq_refl Pu) (polyEq_symm hPe) w, bracket_self Pu w]; rfl
  · rcases bracket_lyndon_expand B hB (v.length + u.length)
      (B ^ (v.length + u.length) - wordVal B (v ++ u)) v.length v u Pv Pu
      hv hu hgt rfl (Nat.le_refl _) (Nat.le_refl _) hvB huB hPv hPu with ⟨bs, hbp, hbeq⟩
    refine ⟨bs.map (fun t => (t.1, (-1) * t.2.1, t.2.2)), ?_, ?_⟩
    · intro t ht
      rw [List.mem_map] at ht
      rcases ht with ⟨x, hx, rfl⟩
      refine ⟨(hbp x hx).1, (hbp x hx).2.1, fun a => ?_⟩
      rw [(hbp x hx).2.2.1 a, List.count_append, List.count_append, Nat.add_comm]
    · intro w
      rw [bracket_antisymm Pu Pv w, coeff_neg, hbeq w, evalBracketed_scale (-1) bs w, coeff_scale]
      omega

private theorem rightBracket_expand_raw (w : Word) :
    ∃ bs : List (Word × Int × Poly),
      (∀ t ∈ bs, IsLyndon t.1 ∧ IsLyndonBracket t.1 t.2.2 ∧
        (∀ a, t.1.count a = w.count a)) ∧
      PolyEq (rightBracket w) (evalBracketed bs) := by
  induction w with
  | nil =>
    exact ⟨[], (fun _ h => by cases h), polyEq_refl []⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨[([a], 1, [([a], 1)])], ?_, ?_⟩
      · intro t ht
        simp only [List.mem_singleton] at ht; rw [ht]
        exact ⟨isLyndon_singleton a, IsLyndonBracket.letter a, fun _ => rfl⟩
      · intro u; simp [rightBracket, evalBracketed, polyAdd, coeff_scale]
    | cons b bs' =>
      rcases ih with ⟨bsR, hbsR_p, hbsR_eq⟩
      -- Expand bracket [([a], 1)] (evalBracketed bsR)
      have hstep : ∀ (l : List (Word × Int × Poly)),
          (∀ t ∈ l, IsLyndon t.1 ∧ IsLyndonBracket t.1 t.2.2 ∧
            (∀ x, t.1.count x = (b :: bs').count x)) →
          ∃ bs : List (Word × Int × Poly),
            (∀ t ∈ bs, IsLyndon t.1 ∧ IsLyndonBracket t.1 t.2.2 ∧
              (∀ x, t.1.count x = (a :: b :: bs').count x)) ∧
            PolyEq (bracket [([a], 1)] (evalBracketed l)) (evalBracketed bs) := by
        intro l
        induction l with
        | nil =>
          intro _
          exact ⟨[], (fun _ h => by cases h), bracket_nil_right _⟩
        | cons t restL ihL =>
          intro hl
          rcases hl t (List.mem_cons_self ..) with ⟨ht_lyn, ht_br, ht_cnt⟩
          rcases ihL (fun x hx => hl x (List.mem_cons_of_mem _ hx)) with ⟨bsRest, hRest_p, hRest_eq⟩
          rcases bracket_lyndon_expand_any [a] t.1 [([a], 1)] t.2.2
            (isLyndon_singleton a) ht_lyn (IsLyndonBracket.letter a) ht_br with
            ⟨bsT, hbsT_p, hbsT_eq⟩
          let scaledT := bsT.map (fun q => (q.1, t.2.1 * q.2.1, q.2.2))
          refine ⟨scaledT ++ bsRest, ?_, ?_⟩
          · intro q hq
            rcases List.mem_append.mp hq with h1 | h2
            · rw [List.mem_map] at h1
              rcases h1 with ⟨x, hx, rfl⟩
              refine ⟨(hbsT_p x hx).1, (hbsT_p x hx).2.1, fun z => ?_⟩
              rw [(hbsT_p x hx).2.2 z, List.count_append, ht_cnt z]
              change [a].count z + (b :: bs').count z = ([a] ++ (b :: bs')).count z
              rw [List.count_append]
            · exact hRest_p q h2
          · intro u
            rw [evalBracketed_cons]
            rw [bracket_add_right [([a], 1)] (polyScale t.2.1 t.2.2) (evalBracketed restL) u,
              coeff_add, bracket_scale_right t.2.1 [([a], 1)] t.2.2 u, coeff_scale, hbsT_eq u,
              hRest_eq u, evalBracketed_append scaledT bsRest u, coeff_add,
              evalBracketed_scale t.2.1 bsT u, coeff_scale]
      rcases hstep bsR hbsR_p with ⟨bsAll, hbsAll_p, hbsAll_eq⟩
      refine ⟨bsAll, hbsAll_p, ?_⟩
      intro u
      simp only [rightBracket]
      rw [bracket_congr (polyEq_refl [([a], 1)]) hbsR_eq u, hbsAll_eq u]

private theorem rightBracketCombo_cons (p : Word × Int) (rest : List (Word × Int)) :
    rightBracketCombo (p :: rest) = polyAdd (polyScale p.2 (rightBracket p.1)) (rightBracketCombo rest) := rfl

private theorem rightBracketCombo_expand_raw (input : List (Word × Int)) :
    ∃ bs : List (Word × Int × Poly),
      (∀ t ∈ bs, IsLyndon t.1 ∧ IsLyndonBracket t.1 t.2.2 ∧
        ∃ inp ∈ input, ∀ a, t.1.count a = inp.1.count a) ∧
      PolyEq (rightBracketCombo input) (evalBracketed bs) := by
  induction input with
  | nil =>
    exact ⟨[], (fun _ h => by cases h), polyEq_refl []⟩
  | cons p rest ih =>
    rcases rightBracket_expand_raw p.1 with ⟨bsP, hbsP_p, hbsP_eq⟩
    rcases ih with ⟨bsR, hbsR_p, hbsR_eq⟩
    let scaledP := bsP.map (fun q => (q.1, p.2 * q.2.1, q.2.2))
    refine ⟨scaledP ++ bsR, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · rw [List.mem_map] at h1
        rcases h1 with ⟨x, hx, rfl⟩
        exact ⟨(hbsP_p x hx).1, (hbsP_p x hx).2.1, p, List.mem_cons_self .., (hbsP_p x hx).2.2⟩
      · rcases hbsR_p q h2 with ⟨h1, h2, inp, hinp, hcnt⟩
        exact ⟨h1, h2, inp, List.mem_cons_of_mem _ hinp, hcnt⟩
    · intro u
      rw [rightBracketCombo_cons, coeff_add, coeff_scale]
      rw [hbsP_eq u, hbsR_eq u, evalBracketed_append scaledP bsR u, coeff_add,
        evalBracketed_scale p.2 bsP u, coeff_scale]

private theorem rightBracketCombo_expand (input : List (Word × Int)) :
    ∃ terms : List (Word × Int),
      IsLyndonExpansion (rightBracketCombo input) terms ∧
      (∀ t ∈ terms, ∃ inp ∈ input, ∀ a, t.1.count a = inp.1.count a) := by
  rcases rightBracketCombo_expand_raw input with ⟨bs, hbs_p, hbs_eq⟩
  let terms := mergeTerms (bs.map (fun t => (t.1, t.2.1)))
  have hterms_meta : ∀ t ∈ terms, IsLyndon t.1 ∧ ∃ inp ∈ input, ∀ a, t.1.count a = inp.1.count a := by
    intro t ht
    rcases mergeTerms_mem ht with ⟨t', ht', heq⟩
    rw [List.mem_map] at ht'
    rcases ht' with ⟨b, hb, rfl⟩
    rw [← heq]
    exact ⟨(hbs_p b hb).1, (hbs_p b hb).2.2⟩
  rcases attachBrackets terms (fun t ht => (hterms_meta t ht).1) with ⟨ms, hmap, hms_br⟩
  have heval_eq : PolyEq (evalBracketed bs) (evalBracketed ms) :=
    evalBracketed_eq_of_same_coeff bs ms (fun t ht => (hbs_p t ht).2.1) hms_br (fun w => by
      rw [hmap, coeff_mergeTerms])
  refine ⟨terms, ⟨?_, mergeTerms_nodup _, ms, hmap, hms_br, polyEq_trans hbs_eq heval_eq⟩,
    fun t ht => (hterms_meta t ht).2⟩
  intro t ht
  exact ⟨(hterms_meta t ht).1, mergeTerms_nonzero _ t ht⟩

private theorem homogeneity (input : List (Word × Int)) (mult : Nat → Nat)
    (hmult : ∀ t ∈ input, ∀ a : Nat, t.1.count a = mult a)
    (terms : List (Word × Int)) (hexp : IsLyndonExpansion (rightBracketCombo input) terms) :
    ∀ t ∈ terms, ∀ a : Nat, t.1.count a = mult a := by
  rcases rightBracketCombo_expand input with ⟨terms₀, hexp₀, hcnt₀⟩
  have huniq := lyndonExpansion_unique hexp hexp₀
  intro t ht a
  have hct_nz : coeff terms t.1 ≠ 0 := by
    rw [coeff_of_nodup_mem hexp.2.1 ht]
    exact (hexp.1 t ht).2
  rw [huniq t.1] at hct_nz
  have ht_in_0 : t.1 ∈ terms₀.map Prod.fst := by
    refine Or.elim (Decidable.em (t.1 ∈ terms₀.map Prod.fst)) (fun hm => ?_) (fun hm => ?_)
    · exact hm
    · exact False.elim (hct_nz (coeff_of_not_mem hm))
  rw [List.mem_map] at ht_in_0
  rcases ht_in_0 with ⟨t₀, ht₀, heq⟩
  rcases hcnt₀ t₀ ht₀ with ⟨inp, hinp, hcnt⟩
  rw [← heq, hcnt a, hmult inp hinp a]

/-! ### Part 6: Explicit Non-Degenerate Witnesses -/

private theorem witness_cancel : IsLyndonExpansion (rightBracket [0, 0]) [] := by
  refine ⟨(fun _ h => by cases h), by simp, [], rfl, (fun _ h => by cases h), ?_⟩
  intro w
  simp only [rightBracket, bracket, polyAdd, polyScale, polyNeg, polyMul,
    List.foldr_nil, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, coeff_cons, coeff_nil]
  split <;> omega

private theorem isLyndon_01 : IsLyndon [0, 1] :=
  isLyndon_append (isLyndon_singleton 0) (isLyndon_singleton 1) (Or.inl (by decide))

private theorem isLyndon_12 : IsLyndon [1, 2] :=
  isLyndon_append (isLyndon_singleton 1) (isLyndon_singleton 2) (Or.inl (by decide))

private theorem isLyndon_02 : IsLyndon [0, 2] :=
  isLyndon_append (isLyndon_singleton 0) (isLyndon_singleton 2) (Or.inl (by decide))

private theorem isLyndon_012 : IsLyndon [0, 1, 2] :=
  isLyndon_append (isLyndon_singleton 0) isLyndon_12 (Or.inl (by decide))

private theorem isLyndon_021 : IsLyndon [0, 2, 1] :=
  isLyndon_append isLyndon_02 (isLyndon_singleton 1) (Or.inl (by decide))

private theorem sf_12 : IsStandardFactor [1, 2] [1] [2] :=
  standardFactor_of_append (isLyndon_singleton 1) (isLyndon_singleton 2)
    (Or.inl (by decide)) (Or.inl rfl)

private theorem sf_02 : IsStandardFactor [0, 2] [0] [2] :=
  standardFactor_of_append (isLyndon_singleton 0) (isLyndon_singleton 2)
    (Or.inl (by decide)) (Or.inl rfl)

private theorem sf_012 : IsStandardFactor [0, 1, 2] [0] [1, 2] :=
  standardFactor_of_append (isLyndon_singleton 0) isLyndon_12
    (Or.inl (by decide)) (Or.inl rfl)

private theorem sf_021 : IsStandardFactor [0, 2, 1] [0, 2] [1] :=
  standardFactor_of_append isLyndon_02 (isLyndon_singleton 1)
    (Or.inl (by decide)) (Or.inr ⟨[0], [2], sf_02, Or.inr (Or.inl (by decide))⟩)

private theorem witness_nontrivial :
    IsLyndonExpansion (rightBracket [2, 0, 1]) [([0, 1, 2], -1), ([0, 2, 1], -1)] := by
  let b012 : Poly := bracket [([0], 1)] (bracket [([1], 1)] [([2], 1)])
  let b021 : Poly := bracket (bracket [([0], 1)] [([2], 1)]) [([1], 1)]
  have hb012 : IsLyndonBracket [0, 1, 2] b012 :=
    IsLyndonBracket.node [0, 1, 2] [0] [1, 2] _ _ isLyndon_012 sf_012
      (IsLyndonBracket.letter 0)
      (IsLyndonBracket.node [1, 2] [1] [2] _ _ isLyndon_12 sf_12
        (IsLyndonBracket.letter 1) (IsLyndonBracket.letter 2))
  have hb021 : IsLyndonBracket [0, 2, 1] b021 :=
    IsLyndonBracket.node [0, 2, 1] [0, 2] [1] _ _ isLyndon_021 sf_021
      (IsLyndonBracket.node [0, 2] [0] [2] _ _ isLyndon_02 sf_02
        (IsLyndonBracket.letter 0) (IsLyndonBracket.letter 2))
      (IsLyndonBracket.letter 1)
  refine ⟨?_, by decide, [([0, 1, 2], -1, b012), ([0, 2, 1], -1, b021)], rfl, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨isLyndon_012, by decide⟩
    · simp only [List.mem_singleton] at ht'; rw [ht']
      exact ⟨isLyndon_021, by decide⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hb012
    · simp only [List.mem_singleton] at ht'; rw [ht']
      exact hb021
  · -- By Jacobi: [2, [0, 1]] = -[[0, 1], 2] = -([0, [1, 2]] - [1, [0, 2]]) = -b012 - b021!
    intro w
    have h1 := bracket_antisymm [([2], 1)] (bracket [([0], 1)] [([1], 1)]) w
    have h2 := jacobi [([0], 1)] [([1], 1)] [([2], 1)] w
    have h3 := bracket_antisymm [([1], 1)] (bracket [([0], 1)] [([2], 1)]) w
    simp only [rightBracket, List.foldr_cons, List.foldr_nil, b012, b021,
      coeff_add, coeff_scale, coeff_neg, coeff_nil] at h1 h2 h3 ⊢
    omega

end OMA.P_mo_488761

theorem OMA.solution : type_of% @OMA.S_mo_488761.main :=
  ⟨fun _ _ h => ⟨(OMA.P_mo_488761.lyndonBracket_props h).1,
                 (OMA.P_mo_488761.lyndonBracket_props h).2.1⟩,
   fun input =>
     ⟨let ⟨terms, hexp, _⟩ := OMA.P_mo_488761.rightBracketCombo_expand input
      ⟨terms, hexp⟩,
      fun _ _ h1 h2 => OMA.P_mo_488761.lyndonExpansion_unique h1 h2⟩,
   OMA.P_mo_488761.homogeneity,
   ⟨OMA.P_mo_488761.witness_cancel, OMA.P_mo_488761.witness_nontrivial⟩⟩
