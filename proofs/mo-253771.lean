import OMAStatements.S_mo_253771

/-!
# Proof of MathOverflow 253771: Classifying Spaces (`BG` Finite vs. Finite Type)

Self-contained proof (zero extra imports beyond `OMAStatements.S_mo_253771`) of all six
parts of `OMA.S_mo_253771.main`:
1. Finite-type `BG` implies `G` is finitely generated (via the subgroup-indicator functional).
2. Finite `BG` implies `G` is torsion-free (via coset-transversal restriction and comparison
   with the periodic free resolution of a finite cyclic subgroup `ℤ/mℤ`).
3. Finite `EG` iff `G` is trivial (combining (2) with pigeonhole on finite groups).
4. Finite groups always admit a finite-type `BG` (via the bar resolution `E_bar G`) and
   admit a finite `BG` iff trivial.
5. Closure of Type `F` and Type `F_∞` under direct products (via the cellular tensor product
   `EG₁ ⊗ EG₂`).
6. Sharp separating witnesses: `B(ℤ/2ℤ)` is finite-type but not finite, while `Bℤ = S¹`
   and `B(ℤ²) = T²` are finite.
-/

namespace OMA.P_mo_253771

open OMA.S_mo_253771

/-! ## Section 1: Chain Algebra & Universal Linearity Lemma -/

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a), Int.add_assoc]

private theorem foldl_add_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    (l₁ ++ l₂).foldl (fun acc x => acc + f x) 0 =
    l₁.foldl (fun acc x => acc + f x) 0 + l₂.foldl (fun acc x => acc + f x) 0 := by
  rw [List.foldl_append, foldl_add_shift]

private theorem foldl_add_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    (l.map g).foldl (fun acc x => acc + f x) 0 =
    l.foldl (fun acc x => acc + f (g x)) 0 := by
  rw [List.foldl_map]

private theorem foldl_add_flatMap {α β : Type} (l : List α) (F : α → List β) (f : β → Int) :
    (l.flatMap F).foldl (fun acc x => acc + f x) 0 =
    l.foldl (fun acc x => acc + (F x).foldl (fun acc' y => acc' + f y) 0) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.foldl_cons, Int.zero_add]
    rw [foldl_add_append, ih]
    exact (foldl_add_shift _ _ _).symm

private theorem foldl_add_mul_left {α : Type} (l : List α) (k : Int) (f : α → Int) :
    l.foldl (fun acc x => acc + k * f x) 0 = k * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift, foldl_add_shift (init := f a), ih, Int.mul_add]

private theorem foldl_add_congr {α : Type} (l : List α) (f₁ f₂ : α → Int)
    (h : ∀ x ∈ l, f₁ x = f₂ x) :
    l.foldl (fun acc x => acc + f₁ x) 0 = l.foldl (fun acc x => acc + f₂ x) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift, foldl_add_shift (init := f₂ a),
        h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

private theorem foldl_add_zero {α : Type} (l : List α) :
    l.foldl (fun acc (_ : α) => acc + (0 : Int)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp only [List.foldl_cons, Int.zero_add]; exact ih

private theorem foldl_add_add {α : Type} (l : List α) (f₁ f₂ : α → Int) :
    l.foldl (fun acc x => acc + (f₁ x + f₂ x)) 0 =
    l.foldl (fun acc x => acc + f₁ x) 0 + l.foldl (fun acc x => acc + f₂ x) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift, foldl_add_shift (init := f₁ a), foldl_add_shift (init := f₂ a), ih]
    omega

/-- Linear functional on `Chain G I` induced by `φ : G → I → Int`. -/
private def evalLin {G I : Type} (φ : G → I → Int) (c : Chain G I) : Int :=
  c.foldl (fun acc t => acc + t.1 * φ t.2.1 t.2.2) 0

private theorem evalLin_nil {G I : Type} (φ : G → I → Int) :
    evalLin φ ([] : Chain G I) = 0 := rfl

private theorem evalLin_cons {G I : Type} (φ : G → I → Int) (t : Int × G × I) (c : Chain G I) :
    evalLin φ (t :: c) = t.1 * φ t.2.1 t.2.2 + evalLin φ c := by
  unfold evalLin
  simp only [List.foldl_cons, Int.zero_add]
  exact foldl_add_shift c _ _

private theorem evalLin_append {G I : Type} (φ : G → I → Int) (c₁ c₂ : Chain G I) :
    evalLin φ (c₁ ++ c₂) = evalLin φ c₁ + evalLin φ c₂ :=
  foldl_add_append c₁ c₂ _

private theorem evalLin_congr {G I : Type} (c : Chain G I) (φ ψ : G → I → Int)
    (h : ∀ t ∈ c, φ t.2.1 t.2.2 = ψ t.2.1 t.2.2) :
    evalLin φ c = evalLin ψ c :=
  foldl_add_congr c _ _ (fun t ht => by rw [h t ht])

private theorem evalLin_add {G I : Type} (c : Chain G I) (φ ψ : G → I → Int) :
    evalLin (fun g i => φ g i + ψ g i) c = evalLin φ c + evalLin ψ c := by
  unfold evalLin
  rw [← foldl_add_add]
  exact foldl_add_congr c _ _ (fun t _ => Int.mul_add t.1 _ _)

private theorem evalLin_scale {G I : Type} (φ : G → I → Int) (k : Int) (c : Chain G I) :
    evalLin φ (chainScale k c) = k * evalLin φ c := by
  unfold evalLin chainScale
  rw [foldl_add_map]
  have h1 : c.foldl (fun acc t => acc + k * t.1 * φ t.2.1 t.2.2) 0 =
      c.foldl (fun acc t => acc + k * (t.1 * φ t.2.1 t.2.2)) 0 :=
    foldl_add_congr c _ _ (fun t _ => Int.mul_assoc k t.1 _)
  rw [h1, foldl_add_mul_left]

private theorem evalLin_gAct (G : Grp) {I : Type} (φ : G.carrier → I → Int)
    (h : G.carrier) (c : Chain G.carrier I) :
    evalLin φ (gAct G h c) = evalLin (fun x i => φ (G.mul h x) i) c := by
  unfold evalLin gAct
  exact foldl_add_map c _ _

private theorem evalLin_extendG (G : Grp) {I J : Type} (f : I → Chain G.carrier J)
    (φ : G.carrier → J → Int) (c : Chain G.carrier I) :
    evalLin φ (extendG G f c) =
    evalLin (fun x i => evalLin (fun y j => φ (G.mul x y) j) (f i)) c := by
  unfold evalLin extendG
  rw [foldl_add_flatMap]
  refine foldl_add_congr c _ _ (fun t _ => ?_)
  rw [foldl_add_map]
  have h1 : (f t.2.2).foldl (fun acc u => acc + t.1 * u.1 * φ (G.mul t.2.1 u.2.1) u.2.2) 0 =
      (f t.2.2).foldl (fun acc u => acc + t.1 * (u.1 * φ (G.mul t.2.1 u.2.1) u.2.2)) 0 :=
    foldl_add_congr (f t.2.2) _ _ (fun u _ => Int.mul_assoc t.1 u.1 _)
  rw [h1, foldl_add_mul_left]

private theorem evalLin_extendZ {G I J : Type} (f : G → I → Chain G J)
    (φ : G → J → Int) (c : Chain G I) :
    evalLin φ (extendZ f c) = evalLin (fun x i => evalLin φ (f x i)) c := by
  unfold evalLin extendZ
  rw [foldl_add_flatMap]
  refine foldl_add_congr c _ _ (fun t _ => ?_)
  exact evalLin_scale φ t.1 (f t.2.1 t.2.2)

private theorem coeff_eq_evalLin {G I : Type} [DecidableEq G] [DecidableEq I]
    (c : Chain G I) (g : G) (i : I) :
    coeff c g i = evalLin (fun x j => if x = g ∧ j = i then 1 else 0) c := by
  unfold coeff evalLin
  suffices ∀ init, c.foldl (fun acc t => if t.2.1 = g ∧ t.2.2 = i then acc + t.1 else acc) init =
      c.foldl (fun acc t => acc + t.1 * if t.2.1 = g ∧ t.2.2 = i then 1 else 0) init from
    this 0
  induction c with
  | nil => intro _; rfl
  | cons t c ih =>
    intro init
    simp only [List.foldl_cons]
    by_cases h : t.2.1 = g ∧ t.2.2 = i
    · rw [if_pos h, if_pos h, Int.mul_one]; exact ih _
    · rw [if_neg h, if_neg h, Int.mul_zero, Int.add_zero]; exact ih _

private theorem augment_eq_evalLin {G I : Type} (c : Chain G I) :
    augment c = evalLin (fun _ _ => 1) c := by
  unfold augment evalLin
  exact foldl_add_congr c _ _ (fun t _ => (Int.mul_one t.1).symm)

private theorem evalLin_split_key {G I : Type} [DecidableEq G] [DecidableEq I]
    (φ : G → I → Int) (c : Chain G I) (g₀ : G) (i₀ : I) :
    evalLin φ c =
      coeff c g₀ i₀ * φ g₀ i₀ +
      evalLin φ (c.filter fun t => !(decide (t.2.1 = g₀ ∧ t.2.2 = i₀))) := by
  induction c with
  | nil => simp [evalLin, coeff]
  | cons t c ih =>
    rw [evalLin_cons, List.filter_cons]
    have hcoeff : coeff (t :: c) g₀ i₀ =
        (if t.2.1 = g₀ ∧ t.2.2 = i₀ then t.1 else 0) + coeff c g₀ i₀ := by
      rw [coeff_eq_evalLin, evalLin_cons, ← coeff_eq_evalLin]
      by_cases h : t.2.1 = g₀ ∧ t.2.2 = i₀ <;> simp [h]
    rw [hcoeff]
    by_cases h : t.2.1 = g₀ ∧ t.2.2 = i₀
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ite_true, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [ih, Int.add_mul, Int.add_assoc]
    · simp only [h, ite_false, decide_false, Bool.not_false, ite_true, Int.zero_add]
      rw [evalLin_cons, ih]
      omega

private theorem coeff_filter_ne {G I : Type} [DecidableEq G] [DecidableEq I]
    (c : Chain G I) (g₀ g : G) (i₀ i : I) :
    coeff (c.filter fun t => !(decide (t.2.1 = g₀ ∧ t.2.2 = i₀))) g i =
    if g = g₀ ∧ i = i₀ then 0 else coeff c g i := by
  induction c with
  | nil => simp [coeff]
  | cons t c ih =>
    rw [List.filter_cons]
    have hcons : coeff (t :: c) g i = (if t.2.1 = g ∧ t.2.2 = i then t.1 else 0) + coeff c g i := by
      rw [coeff_eq_evalLin, evalLin_cons, ← coeff_eq_evalLin]
      by_cases h : t.2.1 = g ∧ t.2.2 = i <;> simp [h]
    by_cases h0 : t.2.1 = g₀ ∧ t.2.2 = i₀
    · rcases h0 with ⟨h01, h02⟩
      simp only [h01, h02, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [ih, hcons]
      by_cases h : g = g₀ ∧ i = i₀
      · simp [h]
      · have hne : ¬(t.2.1 = g ∧ t.2.2 = i) := fun ⟨h1, h2⟩ => h ⟨h1.symm.trans h01, h2.symm.trans h02⟩
        simp [h, hne]
    · simp only [h0, decide_false, Bool.not_false, ite_true]
      have hcons' : coeff (t :: c.filter fun t => !decide (t.2.1 = g₀ ∧ t.2.2 = i₀)) g i =
          (if t.2.1 = g ∧ t.2.2 = i then t.1 else 0) +
          coeff (c.filter fun t => !decide (t.2.1 = g₀ ∧ t.2.2 = i₀)) g i := by
        rw [coeff_eq_evalLin, evalLin_cons, ← coeff_eq_evalLin]
        by_cases h : t.2.1 = g ∧ t.2.2 = i <;> simp [h]
      rw [hcons', ih, hcons]
      by_cases h : g = g₀ ∧ i = i₀
      · have hne : ¬(t.2.1 = g ∧ t.2.2 = i) := fun ⟨h1, h2⟩ => h0 ⟨h1.trans h.1, h2.trans h.2⟩
        rw [if_pos h, if_neg hne, Int.zero_add, if_pos h]
      · simp [h]

private theorem length_filter_lt_of_mem {α : Type} (l : List α) (p : α → Bool)
    {x : α} (hx : x ∈ l) (hpx : p x = false) :
    (l.filter p).length < l.length := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hpx]; exact Nat.lt_succ_of_le (List.length_filter_le p l)
    · have hlt := ih hx'
      cases p a <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons] <;> omega

/-- Universal linearity theorem: two chains representing the same element of `ℤ[G]^(I)`
have the same value under every `ℤ`-linear functional `evalLin φ`. -/
private theorem evalLin_eq_of_chainEq {G I : Type} [DecidableEq G] [DecidableEq I]
    (φ : G → I → Int) {c₁ c₂ : Chain G I} (h : chainEq c₁ c₂) :
    evalLin φ c₁ = evalLin φ c₂ := by
  suffices ∀ (n : Nat) (a b : Chain G I), a.length + b.length ≤ n → chainEq a b →
      evalLin φ a = evalLin φ b from this (c₁.length + c₂.length) c₁ c₂ (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro a b hlen _
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro a b hlen hab
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons t b' =>
        let g₀ := t.2.1
        let i₀ := t.2.2
        have hb' := evalLin_split_key φ (t :: b') g₀ i₀
        have hc0 : coeff (t :: b') g₀ i₀ = 0 := (hab g₀ i₀).symm
        rw [hc0, Int.zero_mul, Int.zero_add] at hb'
        rw [hb']
        have hlt : ((t :: b').filter fun u => !decide (u.2.1 = g₀ ∧ u.2.2 = i₀)).length < (t :: b').length :=
          length_filter_lt_of_mem (t :: b') _ (List.Mem.head _) (by simp [g₀, i₀])
        have heq' : chainEq [] ((t :: b').filter fun u => !decide (u.2.1 = g₀ ∧ u.2.2 = i₀)) := by
          intro g i
          rw [coeff_filter_ne]
          by_cases hgi : g = g₀ ∧ i = i₀
          · simp [hgi, coeff]
          · simp only [hgi, if_false]; exact hab g i
        exact ih [] _ (by rw [List.length_nil, Nat.zero_add] at hlen ⊢; omega) heq'
    | cons t a' =>
      let g₀ := t.2.1
      let i₀ := t.2.2
      rw [evalLin_split_key φ (t :: a') g₀ i₀, evalLin_split_key φ b g₀ i₀, hab g₀ i₀]
      congr 1
      have hlt_a : ((t :: a').filter fun u => !decide (u.2.1 = g₀ ∧ u.2.2 = i₀)).length < (t :: a').length :=
        length_filter_lt_of_mem (t :: a') _ (List.Mem.head _) (by simp [g₀, i₀])
      have hle_b : (b.filter fun u => !decide (u.2.1 = g₀ ∧ u.2.2 = i₀)).length ≤ b.length :=
        List.length_filter_le _ b
      have heq' : chainEq ((t :: a').filter fun u => !decide (u.2.1 = g₀ ∧ u.2.2 = i₀))
          (b.filter fun u => !decide (u.2.1 = g₀ ∧ u.2.2 = i₀)) := by
        intro g i
        rw [coeff_filter_ne, coeff_filter_ne]
        by_cases hgi : g = g₀ ∧ i = i₀
        · simp [hgi]
        · simp only [hgi, if_false]; exact hab g i
      exact ih _ _ (by omega) heq'

private theorem chainEq_refl {G I : Type} [DecidableEq G] [DecidableEq I] (c : Chain G I) :
    chainEq c c := fun _ _ => rfl

private theorem chainEq_symm {G I : Type} [DecidableEq G] [DecidableEq I] {c₁ c₂ : Chain G I}
    (h : chainEq c₁ c₂) : chainEq c₂ c₁ := fun g i => (h g i).symm

private theorem chainEq_trans {G I : Type} [DecidableEq G] [DecidableEq I] {c₁ c₂ c₃ : Chain G I}
    (h₁ : chainEq c₁ c₂) (h₂ : chainEq c₂ c₃) : chainEq c₁ c₃ :=
  fun g i => (h₁ g i).trans (h₂ g i)

private theorem coeff_add {G I : Type} [DecidableEq G] [DecidableEq I]
    (c₁ c₂ : Chain G I) (g : G) (i : I) :
    coeff (chainAdd c₁ c₂) g i = coeff c₁ g i + coeff c₂ g i := by
  rw [coeff_eq_evalLin, coeff_eq_evalLin, coeff_eq_evalLin]
  exact evalLin_append _ c₁ c₂

private theorem coeff_scale {G I : Type} [DecidableEq G] [DecidableEq I]
    (k : Int) (c : Chain G I) (g : G) (i : I) :
    coeff (chainScale k c) g i = k * coeff c g i := by
  rw [coeff_eq_evalLin, coeff_eq_evalLin]
  exact evalLin_scale _ k c

private theorem chainEq_add {G I : Type} [DecidableEq G] [DecidableEq I]
    {a₁ a₂ b₁ b₂ : Chain G I} (ha : chainEq a₁ a₂) (hb : chainEq b₁ b₂) :
    chainEq (chainAdd a₁ b₁) (chainAdd a₂ b₂) := fun g i => by
  rw [coeff_add, coeff_add, ha g i, hb g i]

private theorem chainEq_scale {G I : Type} [DecidableEq G] [DecidableEq I]
    (k : Int) {c₁ c₂ : Chain G I} (h : chainEq c₁ c₂) :
    chainEq (chainScale k c₁) (chainScale k c₂) := fun g i => by
  rw [coeff_scale, coeff_scale, h g i]

private theorem augment_eq_of_chainEq {G I : Type} [DecidableEq G] [DecidableEq I]
    {c₁ c₂ : Chain G I} (h : chainEq c₁ c₂) : augment c₁ = augment c₂ := by
  rw [augment_eq_evalLin, augment_eq_evalLin]
  exact evalLin_eq_of_chainEq _ h

private theorem extendG_congr (G : Grp) {I J : Type} [DecidableEq I] [DecidableEq J]
    (f : I → Chain G.carrier J) {c₁ c₂ : Chain G.carrier I}
    (h : @chainEq G.carrier I G.decEq _ c₁ c₂) :
    @chainEq G.carrier J G.decEq _ (extendG G f c₁) (extendG G f c₂) := by
  intro g j
  let _ := G.decEq
  rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendG, evalLin_extendG]
  exact evalLin_eq_of_chainEq _ h

private theorem extendZ_congr {G I J : Type} [DecidableEq G] [DecidableEq I] [DecidableEq J]
    (f : G → I → Chain G J) {c₁ c₂ : Chain G I} (h : chainEq c₁ c₂) :
    chainEq (extendZ f c₁) (extendZ f c₂) := by
  intro g j
  rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendZ, evalLin_extendZ]
  exact evalLin_eq_of_chainEq _ h

private theorem extendG_gAct (G : Grp) {I J : Type} [DecidableEq J]
    (f : I → Chain G.carrier J) (h : G.carrier) (c : Chain G.carrier I) :
    @chainEq G.carrier J G.decEq _ (extendG G f (gAct G h c)) (gAct G h (extendG G f c)) := by
  intro g j
  let _ := G.decEq
  rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendG, evalLin_gAct, evalLin_gAct, evalLin_extendG]
  unfold evalLin
  refine foldl_add_congr c _ _ (fun t _ => ?_)
  congr 1
  refine foldl_add_congr (f t.2.2) _ _ (fun u _ => ?_)
  dsimp only; rw [G.mul_assoc]

private theorem extendG_append (G : Grp) {I J : Type} (f : I → Chain G.carrier J)
    (c₁ c₂ : Chain G.carrier I) :
    extendG G f (chainAdd c₁ c₂) = chainAdd (extendG G f c₁) (extendG G f c₂) :=
  List.flatMap_append

private theorem extendZ_append {G I J : Type} (f : G → I → Chain G J)
    (c₁ c₂ : Chain G I) :
    extendZ f (chainAdd c₁ c₂) = chainAdd (extendZ f c₁) (extendZ f c₂) :=
  List.flatMap_append

private theorem extendG_scale (G : Grp) {I J : Type} [DecidableEq J]
    (f : I → Chain G.carrier J) (k : Int) (c : Chain G.carrier I) :
    @chainEq G.carrier J G.decEq _ (extendG G f (chainScale k c)) (chainScale k (extendG G f c)) := by
  intro g j
  let _ := G.decEq
  rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendG, evalLin_scale, evalLin_scale, evalLin_extendG]

private theorem extendZ_scale {G I J : Type} [DecidableEq G] [DecidableEq J]
    (f : G → I → Chain G J) (k : Int) (c : Chain G I) :
    chainEq (extendZ f (chainScale k c)) (chainScale k (extendZ f c)) := by
  intro g j
  rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendZ, evalLin_scale, evalLin_scale, evalLin_extendZ]

private theorem augment_add {G I : Type} (c₁ c₂ : Chain G I) :
    augment (chainAdd c₁ c₂) = augment c₁ + augment c₂ :=
  foldl_add_append c₁ c₂ _

private theorem augment_scale {G I : Type} (k : Int) (c : Chain G I) :
    augment (chainScale k c) = k * augment c := by
  rw [augment_eq_evalLin, augment_eq_evalLin, evalLin_scale]

private theorem augment_gAct (G : Grp) {I : Type} (h : G.carrier) (c : Chain G.carrier I) :
    augment (gAct G h c) = augment c := by
  rw [augment_eq_evalLin, augment_eq_evalLin, evalLin_gAct]

private theorem augment_extendG (G : Grp) {I J : Type} (f : I → Chain G.carrier J)
    (c : Chain G.carrier I) :
    augment (extendG G f c) = evalLin (fun _ i => augment (f i)) c := by
  rw [augment_eq_evalLin, evalLin_extendG]
  unfold evalLin
  refine foldl_add_congr c _ _ (fun t _ => ?_)
  dsimp only; rw [augment_eq_evalLin]; rfl

private theorem extendG_bdry_bdry {G : Grp} (E : FreeGCW G) (n : Nat)
    (c : Chain G.carrier (E.cells (n + 2))) :
    @chainEq G.carrier (E.cells n) G.decEq (E.cellDec n)
      (extendG G (E.bdry n) (extendG G (E.bdry (n + 1)) c)) [] := by
  intro g j
  let _ := G.decEq
  let _ := E.cellDec n
  rw [coeff_eq_evalLin, evalLin_extendG, evalLin_extendG]
  change evalLin (fun x i =>
    evalLin (fun y e => evalLin (fun z u => if G.mul (G.mul x y) z = g ∧ u = j then 1 else 0) (E.bdry n e))
      (E.bdry (n + 1) i)) c = 0
  have hzero : ∀ x i,
      evalLin (fun y e => evalLin (fun z u => if G.mul (G.mul x y) z = g ∧ u = j then 1 else 0) (E.bdry n e))
        (E.bdry (n + 1) i) = 0 := by
    intro x i
    have h1 : evalLin (fun y e => evalLin (fun z u => if G.mul (G.mul x y) z = g ∧ u = j then 1 else 0) (E.bdry n e))
        (E.bdry (n + 1) i) =
        evalLin (fun w u => if G.mul x w = g ∧ u = j then 1 else 0) (extendG G (E.bdry n) (E.bdry (n + 1) i)) := by
      rw [evalLin_extendG]
      unfold evalLin
      refine foldl_add_congr _ _ _ (fun t _ => ?_)
      congr 1
      refine foldl_add_congr _ _ _ (fun u _ => ?_)
      dsimp only; rw [G.mul_assoc]
    rw [h1, evalLin_eq_of_chainEq _ (E.bdry_bdry n i)]
    rfl
  change c.foldl (fun acc t => acc + t.1 * evalLin (fun y e => evalLin (fun z u => if G.mul (G.mul t.2.1 y) z = g ∧ u = j then 1 else 0) (E.bdry n e)) (E.bdry (n + 1) t.2.2)) 0 = 0
  rw [foldl_add_congr c _ (fun _ => 0) (fun t _ => by rw [hzero, Int.mul_zero]), foldl_add_zero]

private theorem homotopy_zero_chain {G : Grp} (E : FreeGCW G) (c : Chain G.carrier (E.cells 0)) :
    @chainEq G.carrier (E.cells 0) G.decEq (E.cellDec 0)
      (chainAdd (extendG G (E.bdry 0) (extendZ (E.homotopy 0) c)) (chainScale (augment c) E.eta)) c := by
  let _ := G.decEq
  let _ := E.cellDec 0
  induction c with
  | nil => intro g i; rw [coeff_add, coeff_scale]; simp [coeff, extendG, extendZ, augment]
  | cons t c ih =>
    intro g i
    rw [coeff_add, coeff_scale]
    have h1 : extendZ (E.homotopy 0) (t :: c) = chainAdd (chainScale t.1 (E.homotopy 0 t.2.1 t.2.2))
        (extendZ (E.homotopy 0) c) := rfl
    rw [h1, extendG_append, coeff_add, extendG_scale G (E.bdry 0) t.1 _ g i, coeff_scale]
    have haug : augment (t :: c) = t.1 + augment c := by
      rw [augment_eq_evalLin, evalLin_cons, Int.mul_one, ← augment_eq_evalLin]
    rw [haug, Int.add_mul]
    have hbase := E.homotopy_zero t.2.1 t.2.2 g i
    rw [coeff_add] at hbase
    have hcons : coeff (t :: c) g i = t.1 * coeff [(1, t.2.1, t.2.2)] g i + coeff c g i := by
      rw [coeff_eq_evalLin, evalLin_cons, ← coeff_eq_evalLin]
      rw [coeff_eq_evalLin (c := [(1, t.2.1, t.2.2)]), evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
    have hih := ih g i
    rw [coeff_add, coeff_scale] at hih
    rw [hcons, ← hbase, Int.mul_add]
    omega

private theorem homotopy_succ_chain {G : Grp} (E : FreeGCW G) (n : Nat)
    (c : Chain G.carrier (E.cells (n + 1))) :
    @chainEq G.carrier (E.cells (n + 1)) G.decEq (E.cellDec (n + 1))
      (chainAdd (extendG G (E.bdry (n + 1)) (extendZ (E.homotopy (n + 1)) c))
        (extendZ (E.homotopy n) (extendG G (E.bdry n) c))) c := by
  let _ := G.decEq
  let _ := E.cellDec (n + 1)
  induction c with
  | nil => intro g i; simp [coeff, chainAdd, extendG, extendZ]
  | cons t c ih =>
    intro g i
    rw [coeff_add]
    have h1 : extendZ (E.homotopy (n + 1)) (t :: c) =
        chainAdd (chainScale t.1 (E.homotopy (n + 1) t.2.1 t.2.2))
          (extendZ (E.homotopy (n + 1)) c) := rfl
    have h2 : extendG G (E.bdry n) (t :: c) =
        chainAdd (chainScale t.1 (gAct G t.2.1 (E.bdry n t.2.2)))
          (extendG G (E.bdry n) c) := by
      unfold extendG chainAdd chainScale gAct
      simp only [List.flatMap_cons, List.map_map]
      rfl
    rw [h1, h2, extendG_append, extendZ_append, coeff_add, coeff_add,
        extendG_scale G (E.bdry (n + 1)) t.1 _ g i, extendZ_scale (E.homotopy n) t.1 _ g i,
        coeff_scale, coeff_scale]
    have hbase := E.homotopy_succ n t.2.1 t.2.2 g i
    rw [coeff_add] at hbase
    have hcons : coeff (t :: c) g i = t.1 * coeff [(1, t.2.1, t.2.2)] g i + coeff c g i := by
      rw [coeff_eq_evalLin, evalLin_cons, ← coeff_eq_evalLin]
      rw [coeff_eq_evalLin (c := [(1, t.2.1, t.2.2)]), evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
    have hih := ih g i
    rw [coeff_add] at hih
    rw [hcons, ← hbase, Int.mul_add]
    omega

/-! ## Section 2: Part 1 — Finite-Type `BG` Implies `G` Is Finitely Generated -/

private theorem inSubgrpGen_mul_iff {G : Grp} {S : List G.carrier} {x h : G.carrier}
    (hh : InSubgrpGen G S h) :
    InSubgrpGen G S (G.mul x h) ↔ InSubgrpGen G S x := by
  constructor
  · intro hxh
    have h1 := InSubgrpGen.mul (G.mul x h) (G.inv h) hxh (InSubgrpGen.inv h hh)
    rw [G.mul_assoc, G.mul_right_inv, G.mul_one] at h1
    exact h1
  · intro hx
    exact InSubgrpGen.mul x h hx hh

private theorem part1_finGen (G : Grp) (hFT : HasFiniteTypeBG G) : IsFinGen G := by
  rcases hFT with ⟨E, hfin⟩
  rcases hfin 1 with ⟨L₁, hL₁⟩
  let S : List G.carrier :=
    (E.eta.map fun t => t.2.1) ++ L₁.flatMap (fun e => (E.bdry 0 e).map fun t => t.2.1)
  refine ⟨S, fun g => ?_⟩
  let _ := G.decEq
  let _ := E.cellDec 0
  let χ : G.carrier → Int := fun x => @ite Int (InSubgrpGen G S x) (Classical.propDecidable _) 1 0
  have hmem_eta : ∀ t ∈ E.eta, InSubgrpGen G S t.2.1 := fun t ht =>
    InSubgrpGen.gen t.2.1 (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨t, ht, rfl⟩)))
  have hmem_bdry : ∀ (e : E.cells 1) (t : Int × G.carrier × E.cells 0),
      t ∈ E.bdry 0 e → InSubgrpGen G S t.2.1 := fun e t ht =>
    InSubgrpGen.gen t.2.1 (List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨e, hL₁ e, List.mem_map.mpr ⟨t, ht, rfl⟩⟩)))
  let c₀ : Chain G.carrier (E.cells 0) := chainAdd (gAct G g E.eta) (chainScale (-1) E.eta)
  have haug0 : augment c₀ = 0 := by
    rw [augment_add, augment_gAct, augment_scale, E.aug_eta]; omega
  have hhom := homotopy_zero_chain E c₀
  rw [haug0] at hhom
  have hchain : @chainEq G.carrier (E.cells 0) G.decEq (E.cellDec 0)
      (extendG G (E.bdry 0) (extendZ (E.homotopy 0) c₀)) c₀ := by
    intro x i
    have := hhom x i
    rw [coeff_add, coeff_scale, Int.zero_mul, Int.add_zero] at this
    exact this
  have hlhs : evalLin (fun x _ => χ x) (extendG G (E.bdry 0) (extendZ (E.homotopy 0) c₀)) = 0 := by
    rw [evalLin_extendG]
    unfold evalLin
    have hinner : ∀ x (e : E.cells 1),
        (E.bdry 0 e).foldl (fun acc u => acc + u.1 * χ (G.mul x u.2.1)) 0 = 0 := by
      intro x e
      have hc : (E.bdry 0 e).foldl (fun acc u => acc + u.1 * χ (G.mul x u.2.1)) 0 =
          (E.bdry 0 e).foldl (fun acc u => acc + χ x * u.1) 0 := by
        refine foldl_add_congr (E.bdry 0 e) _ _ (fun u hu => ?_)
        have hiff := inSubgrpGen_mul_iff (x := x) (hmem_bdry e u hu)
        have hχ : χ (G.mul x u.2.1) = χ x := by
          dsimp only [χ]
          by_cases hx : InSubgrpGen G S x
          · rw [if_pos (hiff.mpr hx), if_pos hx]
          · rw [if_neg (fun h => hx (hiff.mp h)), if_neg hx]
        rw [hχ, Int.mul_comm]
      rw [hc, foldl_add_mul_left]
      have haug : (E.bdry 0 e).foldl (fun acc u => acc + u.1) 0 = 0 := E.aug_bdry0 e
      rw [haug, Int.mul_zero]
    have h0 := foldl_add_congr (extendZ (E.homotopy 0) c₀)
      (fun t => t.1 * (E.bdry 0 t.2.2).foldl (fun acc u => acc + u.1 * χ (G.mul t.2.1 u.2.1)) 0)
      (fun _ => 0) (fun t _ => by rw [hinner, Int.mul_zero])
    rw [h0, foldl_add_zero]
  have hrhs_g : evalLin (fun x _ => χ x) (gAct G g E.eta) = χ g := by
    rw [evalLin_gAct]
    unfold evalLin
    have hc : E.eta.foldl (fun acc t => acc + t.1 * χ (G.mul g t.2.1)) 0 =
        E.eta.foldl (fun acc t => acc + χ g * t.1) 0 := by
      refine foldl_add_congr E.eta _ _ (fun t ht => ?_)
      have hiff := inSubgrpGen_mul_iff (x := g) (hmem_eta t ht)
      have hχ : χ (G.mul g t.2.1) = χ g := by
        dsimp only [χ]
        by_cases hg : InSubgrpGen G S g
        · rw [if_pos (hiff.mpr hg), if_pos hg]
        · rw [if_neg (fun h => hg (hiff.mp h)), if_neg hg]
      rw [hχ, Int.mul_comm]
    rw [hc, foldl_add_mul_left]
    have haug : E.eta.foldl (fun acc t => acc + t.1) 0 = 1 := E.aug_eta
    rw [haug, Int.mul_one]
  have hrhs_1 : evalLin (fun x _ => χ x) E.eta = 1 := by
    unfold evalLin
    have hc : E.eta.foldl (fun acc t => acc + t.1 * χ t.2.1) 0 =
        E.eta.foldl (fun acc t => acc + t.1) 0 := by
      refine foldl_add_congr E.eta _ _ (fun t ht => ?_)
      have hχ : χ t.2.1 = 1 := if_pos (hmem_eta t ht)
      rw [hχ, Int.mul_one]
    rw [hc]
    exact E.aug_eta
  have heq := evalLin_eq_of_chainEq (fun x _ => χ x) hchain
  rw [hlhs] at heq
  have hrhs : evalLin (fun x _ => χ x) c₀ = χ g - 1 := by
    dsimp only [c₀, chainAdd]; rw [evalLin_append, evalLin_scale, hrhs_g, hrhs_1]; omega
  rw [hrhs] at heq
  have hχg : χ g = 1 := by omega
  by_cases hmem : InSubgrpGen G S g
  · exact hmem
  · dsimp only [χ] at hχg; rw [if_neg hmem] at hχg; omega

/-! ## Section 3: Part 2 — Finite `BG` Implies `G` Is Torsion-Free -/

private theorem gPow_add (G : Grp) (g : G.carrier) (a b : Nat) :
    gPow G g (a + b) = G.mul (gPow G g a) (gPow G g b) := by
  induction a with
  | zero => simp [gPow, G.one_mul]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [gPow]
    rw [ih, G.mul_assoc]

private theorem gPow_mul_mod (G : Grp) (g : G.carrier) {m : Nat} (hm : gPow G g m = G.one) (k : Nat) :
    gPow G g k = gPow G g (k % m) := by
  have hpow_mul : ∀ q, gPow G g (m * q) = G.one := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, gPow_add, ih, hm, G.one_mul]
  calc gPow G g k = gPow G g (m * (k / m) + k % m) := by rw [Nat.div_add_mod]
    _ = G.mul (gPow G g (m * (k / m))) (gPow G g (k % m)) := gPow_add G g _ _
    _ = gPow G g (k % m) := by rw [hpow_mul, G.one_mul]

private theorem gPow_inv_eq (G : Grp) (g : G.carrier) {m : Nat} (hm : gPow G g m = G.one)
    {r : Nat} (hr : r ≤ m) :
    G.inv (gPow G g r) = gPow G g (m - r) := by
  have h1 : G.mul (gPow G g r) (gPow G g (m - r)) = G.one := by
    rw [← gPow_add, Nat.add_sub_of_le hr, hm]
  have h2 := congrArg (G.mul (G.inv (gPow G g r))) h1
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h2
  exact h2.symm

/-- Cyclic group `ℤ/mℤ` on `Fin m` for `m ≥ 1`. -/
private abbrev cycGrp (m : Nat) (hm : 0 < m) : Grp where
  carrier := Fin m
  mul a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  one := ⟨0, hm⟩
  inv a := ⟨(m - a.val) % m, Nat.mod_lt _ hm⟩
  mul_assoc a b c := by
    apply Fin.ext
    simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  one_mul a := by
    apply Fin.ext
    simp only [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  mul_one a := by
    apply Fin.ext
    simp only [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  mul_left_inv a := by
    apply Fin.ext
    have hlt := a.isLt
    simp only [Nat.mod_add_mod]
    have h1 : m - a.val + a.val = m := Nat.sub_add_cancel (Nat.le_of_lt hlt)
    rw [h1, Nat.mod_self]
  mul_right_inv a := by
    apply Fin.ext
    have hlt := a.isLt
    simp only [Nat.add_mod_mod]
    have h1 : a.val + (m - a.val) = m := by omega
    rw [h1, Nat.mod_self]
  decEq := inferInstance

/-- Periodic resolution boundary `bdryQ` of `ℤ` over `ℤ[ℤ/mℤ]` (rank 1 in every degree). -/
private def normChain (m : Nat) (_hm : 0 < m) : Chain (Fin m) Unit :=
  (List.finRange m).map fun r => (1, r, ())

private def bdryQ (m : Nat) (hm : 0 < m) (k : Nat) : Chain (Fin m) Unit :=
  if k % 2 = 0 then
    [(1, ⟨1 % m, Nat.mod_lt _ hm⟩, ()), (-1, ⟨0, hm⟩, ())]
  else
    normChain m hm

/-- Contracting homotopy `sQ` for the periodic resolution `Q_*` of `ℤ` over `ℤ[ℤ/mℤ]`. -/
private def sQ (m : Nat) (hm : 0 < m) (k : Nat) (r : Fin m) (_ : Unit) : Chain (Fin m) Unit :=
  if k % 2 = 0 then
    (List.range r.val).map fun j => (1, ⟨j % m, Nat.mod_lt _ hm⟩, ())
  else
    if r.val = m - 1 then [(1, ⟨0, hm⟩, ())] else []

private theorem augment_bdryQ_even (m : Nat) (hm : 0 < m) {k : Nat} (hk : k % 2 = 0) :
    augment (bdryQ m hm k) = 0 := by
  simp [bdryQ, hk, augment]

private theorem augment_bdryQ_odd (m : Nat) (hm : 0 < m) {k : Nat} (hk : k % 2 = 1) :
    augment (bdryQ m hm k) = (m : Int) := by
  have hne : k % 2 ≠ 0 := by omega
  simp only [bdryQ, hne, if_false, normChain]
  rw [augment_eq_evalLin]
  unfold evalLin
  rw [foldl_add_map]
  suffices ∀ (l : List (Fin m)), l.foldl (fun acc (_ : Fin m) => acc + (1 : Int) * 1) 0 = (l.length : Int) by
    rw [this, List.length_finRange]
  intro l
  induction l with
  | nil => rfl
  | cons _ l ih =>
    simp only [List.foldl_cons, Int.zero_add, List.length_cons]
    rw [foldl_add_shift, ih]; omega

private theorem coeff_normChain (m : Nat) (hm : 0 < m) (r : Fin m) :
    coeff (normChain m hm) r () = 1 := by
  unfold normChain
  rw [coeff_eq_evalLin]
  unfold evalLin
  rw [foldl_add_map]
  have hsimp : (List.finRange m).foldl (fun acc x => acc + (1 : Int) * if x = r ∧ () = () then 1 else 0) 0 =
      (List.finRange m).foldl (fun acc x => acc + if x = r then (1 : Int) else 0) 0 :=
    foldl_add_congr _ _ _ (fun x _ => by by_cases h : x = r <;> simp [h])
  rw [hsimp]
  suffices ∀ (l : List (Fin m)), l.Nodup → r ∈ l →
      l.foldl (fun acc x => acc + if x = r then (1 : Int) else 0) 0 = 1 from
    this (List.finRange m) (List.nodup_finRange m) (List.mem_finRange r)
  intro l
  induction l with
  | nil => intro _ hr; cases hr
  | cons a l ih =>
    intro hnd hr
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift]
    by_cases har : a = r
    · subst har
      have h0 : l.foldl (fun acc x => acc + if x = a then (1 : Int) else 0) 0 = 0 := by
        have hc := foldl_add_congr l (fun x => if x = a then (1 : Int) else 0) (fun _ => 0) (fun x hx => by
          have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx)
          rw [if_neg hne])
        rw [hc, foldl_add_zero]
      rw [h0, if_pos rfl, Int.add_zero]
    · have hr' : r ∈ l := by
        rcases List.mem_cons.mp hr with rfl | h
        · exact absurd rfl har
        · exact h
      rw [if_neg har, Int.zero_add]
      exact ih hnd'.2 hr'

private theorem coeff_sQ_even (m : Nat) (hm : 0 < m) {k : Nat} (hk : k % 2 = 0) (r x : Fin m) :
    coeff (sQ m hm k r ()) x () = if x.val < r.val then 1 else 0 := by
  simp only [sQ, hk, if_true]
  rw [coeff_eq_evalLin]
  unfold evalLin
  rw [foldl_add_map]
  suffices ∀ (n : Nat), n ≤ m →
      (List.range n).foldl (fun acc j => acc + (1 : Int) * if (⟨j % m, Nat.mod_lt _ hm⟩ : Fin m) = x ∧ () = () then 1 else 0) 0 =
      if x.val < n then 1 else 0 from this r.val (Nat.le_of_lt r.isLt)
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hle
    rw [List.range_succ, foldl_add_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, Int.zero_add, Int.one_mul]
    have hmod : n % m = n := Nat.mod_eq_of_lt (by omega)
    by_cases hxn : x.val < n
    · have hxn' : x.val < n + 1 := by omega
      have hne : (⟨n % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ x := fun h => by
        have := congrArg Fin.val h; simp [hmod] at this; omega
      simp [hxn, hxn', hne]
    · by_cases hxeq : x.val = n
      · have hxn' : x.val < n + 1 := by omega
        have heq : (⟨n % m, Nat.mod_lt _ hm⟩ : Fin m) = x := Fin.ext (by simp [hmod, hxeq])
        simp [hxn, hxn', heq]
      · have hxn' : ¬(x.val < n + 1) := by omega
        have hne : (⟨n % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ x := fun h => by
          have := congrArg Fin.val h; simp [hmod] at this; omega
        simp [hxn, hxn', hne]

private theorem gAct_normChain (m : Nat) (hm : 0 < m) (r : Fin m) :
    @chainEq (Fin m) Unit _ _ (gAct (cycGrp m hm) r (normChain m hm)) (normChain m hm) := by
  intro x u; cases u
  rw [coeff_normChain, coeff_eq_evalLin, evalLin_gAct (G := cycGrp m hm)]
  unfold normChain evalLin
  rw [foldl_add_map]
  let y : Fin m := (cycGrp m hm).mul ((cycGrp m hm).inv r) x
  have hiff : ∀ z : Fin m, (cycGrp m hm).mul r z = x ↔ z = y := by
    intro z
    constructor
    · intro h
      have h1 := congrArg ((cycGrp m hm).mul ((cycGrp m hm).inv r)) h
      rw [← (cycGrp m hm).mul_assoc, (cycGrp m hm).mul_left_inv, (cycGrp m hm).one_mul] at h1
      exact h1
    · intro h
      rw [h, ← (cycGrp m hm).mul_assoc, (cycGrp m hm).mul_right_inv, (cycGrp m hm).one_mul]
  have hc := foldl_add_congr (List.finRange m)
    (fun z => (1 : Int) * if (cycGrp m hm).mul r z = x ∧ () = () then 1 else 0)
    (fun z => (1 : Int) * if z = y ∧ () = () then 1 else 0)
    (fun z _ => by simp only [hiff])
  rw [hc]
  have hnorm := coeff_normChain m hm y
  rw [coeff_eq_evalLin] at hnorm
  unfold normChain evalLin at hnorm
  rw [foldl_add_map] at hnorm
  exact hnorm

private theorem periodic_homotopy_zero (m : Nat) (hm : 0 < m) (r : Fin m) :
    @chainEq (Fin m) Unit _ _ (chainAdd (extendG (cycGrp m hm) (fun _ => bdryQ m hm 0) (sQ m hm 0 r ()))
      [(1, ⟨0, hm⟩, ())]) [(1, r, ())] := by
  intro x u; cases u
  have hm1 : 1 ≤ m := hm
  rw [coeff_add, coeff_eq_evalLin, evalLin_extendG (G := cycGrp m hm)]
  dsimp only [bdryQ]; rw [if_pos (Nat.zero_mod 2)]
  -- Evaluate `evalLin` on `sQ m hm 0 r ()`
  have hinner : ∀ (y : Fin m) (_ : Unit),
      evalLin (fun z u => if (cycGrp m hm).mul y z = x ∧ u = () then 1 else 0)
        [(1, ⟨1 % m, Nat.mod_lt _ hm⟩, ()), (-1, ⟨0, hm⟩, ())] =
      (if (cycGrp m hm).mul y ⟨1 % m, Nat.mod_lt _ hm⟩ = x then 1 else 0) -
      (if y = x then 1 else 0) := by
    intro y _
    rw [evalLin_cons, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul,
        (cycGrp m hm).mul_one]
    by_cases h1 : (cycGrp m hm).mul y ⟨1 % m, Nat.mod_lt _ hm⟩ = x <;>
      by_cases h2 : y = x <;> simp only [h1, h2, and_true, ite_true, ite_false] <;> omega
  have hsum : evalLin (fun y i =>
      evalLin (fun z u => if (cycGrp m hm).mul y z = x ∧ u = () then 1 else 0)
        [(1, ⟨1 % m, Nat.mod_lt _ hm⟩, ()), (-1, ⟨0, hm⟩, ())]) (sQ m hm 0 r ()) =
      (if x.val < r.val + 1 ∧ 0 < x.val then 1 else 0) - (if x.val < r.val then 1 else 0) := by
    have h1 : evalLin (fun y i =>
        evalLin (fun z u => if (cycGrp m hm).mul y z = x ∧ u = () then 1 else 0)
          [(1, ⟨1 % m, Nat.mod_lt _ hm⟩, ()), (-1, ⟨0, hm⟩, ())]) (sQ m hm 0 r ()) =
        evalLin (fun y _ => (if (cycGrp m hm).mul y ⟨1 % m, Nat.mod_lt _ hm⟩ = x then 1 else 0) -
          (if y = x then 1 else 0)) (sQ m hm 0 r ()) := by
      unfold evalLin; exact foldl_add_congr _ _ _ (fun t _ => by congr 1; exact hinner t.2.1 t.2.2)
    rw [h1]
    simp only [sQ, Nat.zero_mod, if_true]
    unfold evalLin
    rw [foldl_add_map]
    suffices ∀ (n : Nat), n < m →
        (List.range n).foldl (fun acc j => acc + (1 : Int) *
          ((if (cycGrp m hm).mul ⟨j % m, Nat.mod_lt _ hm⟩ ⟨1 % m, Nat.mod_lt _ hm⟩ = x then 1 else 0) -
           (if (⟨j % m, Nat.mod_lt _ hm⟩ : Fin m) = x then 1 else 0))) 0 =
        (if x.val < n + 1 ∧ 0 < x.val then 1 else 0) - (if x.val < n then 1 else 0) from
      this r.val r.isLt
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hlt
      rw [List.range_succ, foldl_add_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, Int.zero_add, Int.one_mul]
      have hmod1 : (n % m + 1 % m) % m = n + 1 := by
        rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_eq_of_lt hlt]
      have hmod0 : n % m = n := Nat.mod_eq_of_lt (by omega)
      have hmul_eq : ((cycGrp m hm).mul ⟨n % m, Nat.mod_lt _ hm⟩ ⟨1 % m, Nat.mod_lt _ hm⟩ = x) ↔
          x.val = n + 1 := by
        constructor
        · intro h; have := congrArg Fin.val h; simp [hmod1] at this; exact this.symm
        · intro h; apply Fin.ext; simp [hmod1, h]
      have heq0 : ((⟨n % m, Nat.mod_lt _ hm⟩ : Fin m) = x) ↔ x.val = n := by
        constructor
        · intro h; have := congrArg Fin.val h; simp [hmod0] at this; exact this.symm
        · intro h; apply Fin.ext; simp [hmod0, h]
      simp only [hmul_eq, heq0]
      repeat first | split | omega
  rw [hsum]
  have hc0 : coeff [(1, (⟨0, hm⟩ : Fin m), ())] x () = if x.val = 0 then 1 else 0 := by
    rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
    have : ((⟨0, hm⟩ : Fin m) = x) ↔ x.val = 0 := ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩
    simp [this]
  have hcr : coeff [(1, r, ())] x () = if x.val = r.val then 1 else 0 := by
    rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
    have : (r = x) ↔ x.val = r.val := ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩
    simp [this]
  rw [hc0, hcr]
  repeat first | split | omega

private theorem periodic_homotopy_succ (m : Nat) (hm : 2 ≤ m) (k : Nat) (r : Fin m) :
    @chainEq (Fin m) Unit _ _ (chainAdd
        (extendG (cycGrp m (by omega)) (fun _ => bdryQ m (by omega) (k + 1)) (sQ m (by omega) (k + 1) r ()))
        (extendZ (sQ m (by omega) k) (gAct (cycGrp m (by omega)) r (bdryQ m (by omega) k))))
      [(1, r, ())] := by
  have hpos : 0 < m := by omega
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with hk | hk
  · -- `k` even: `bdryQ k = g - 1`, `bdryQ (k+1) = normChain`, `sQ (k+1) r = if r = m-1 then [0] else []`
    have hk1 : (k + 1) % 2 = 1 := by omega
    have hk1ne : (k + 1) % 2 ≠ 0 := by omega
    intro x u; cases u
    rw [coeff_add]
    have hbdry_k : gAct (cycGrp m hpos) r (bdryQ m hpos k) =
        [(1, (cycGrp m hpos).mul r ⟨1 % m, Nat.mod_lt _ hpos⟩, ()), (-1, r, ())] := by
      simp [bdryQ, hk, gAct]; exact Fin.ext (by simp [Nat.mod_eq_of_lt r.isLt])
    rw [hbdry_k]
    have hright : coeff (extendZ (sQ m hpos k)
        [(1, (cycGrp m hpos).mul r ⟨1 % m, Nat.mod_lt _ hpos⟩, ()), (-1, r, ())]) x () =
        (if x.val < (r.val + 1) % m then 1 else 0) - (if x.val < r.val then 1 else 0) := by
      rw [coeff_eq_evalLin, evalLin_extendZ, evalLin_cons, evalLin_cons, evalLin_nil, Int.add_zero,
          Int.one_mul, ← coeff_eq_evalLin, ← coeff_eq_evalLin,
          coeff_sQ_even m hpos hk, coeff_sQ_even m hpos hk]
      have hval : ((cycGrp m hpos).mul r ⟨1 % m, Nat.mod_lt _ hpos⟩).val = (r.val + 1) % m := by
        simp [Nat.add_mod_mod]
      rw [hval]
      by_cases h1 : x.val < (r.val + 1) % m <;> by_cases h2 : x.val < r.val <;> simp [h1, h2]
    rw [hright]
    have hcr : coeff [(1, r, ())] x () = if x.val = r.val then 1 else 0 := by
      rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
      have : (r = x) ↔ x.val = r.val := ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩
      simp [this]
    rw [hcr]
    by_cases hrm : r.val = m - 1
    · have hleft : coeff (extendG (cycGrp m hpos) (fun _ => bdryQ m hpos (k + 1))
          (sQ m hpos (k + 1) r ())) x () = 1 := by
        simp only [sQ, hk1ne, if_false, hrm, if_true]
        have heq : extendG (cycGrp m hpos) (fun _ => bdryQ m hpos (k + 1)) [(1, ⟨0, hpos⟩, ())] =
            (normChain m hpos).map (fun u => (1 * u.1, (cycGrp m hpos).mul ⟨0, hpos⟩ u.2.1, u.2.2)) := by
          simp [extendG, bdryQ, hk1ne]
        rw [heq]
        have hmap : (normChain m hpos).map (fun u => (1 * u.1, (cycGrp m hpos).mul ⟨0, hpos⟩ u.2.1, u.2.2)) =
            normChain m hpos := by
          unfold normChain
          rw [List.map_map]
          congr 1; funext u
          simp; exact Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
        rw [hmap, coeff_normChain]
      rw [hleft]
      have hmod0 : (r.val + 1) % m = 0 := by rw [hrm, Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [hmod0]
      have hxlt := x.isLt
      by_cases hxr : x.val = r.val <;> simp [hxr] <;> omega
    · have hleft : coeff (extendG (cycGrp m hpos) (fun _ => bdryQ m hpos (k + 1))
          (sQ m hpos (k + 1) r ())) x () = 0 := by
        simp [sQ, hk1ne, hrm, extendG, coeff]
      rw [hleft, Int.zero_add]
      have hmod1 : (r.val + 1) % m = r.val + 1 := Nat.mod_eq_of_lt (by have := r.isLt; omega)
      rw [hmod1]
      by_cases hxr : x.val = r.val
      · simp [hxr]
      · by_cases hlt : x.val < r.val
        · have : x.val < r.val + 1 := by omega
          simp [hxr, hlt, this]
        · have : ¬(x.val < r.val + 1) := by omega
          simp [hxr, hlt, this]
  · -- `k` odd: `bdryQ k = normChain`, `bdryQ (k+1) = g - 1`, `sQ (k+1) = sQ 0`
    have hk1 : (k + 1) % 2 = 0 := by omega
    have hkne : k % 2 ≠ 0 := by omega
    have h1 : extendG (cycGrp m hpos) (fun _ => bdryQ m hpos (k + 1)) (sQ m hpos (k + 1) r ()) =
        extendG (cycGrp m hpos) (fun _ => bdryQ m hpos 0) (sQ m hpos 0 r ()) := by
      simp [bdryQ, sQ, hk1]
    have h2 : chainEq (extendZ (sQ m hpos k) (gAct (cycGrp m hpos) r (bdryQ m hpos k)))
        [(1, ⟨0, hpos⟩, ())] := by
      simp only [bdryQ, hkne, if_false]
      have h3 := extendZ_congr (sQ m hpos k) (gAct_normChain m hpos r)
      refine chainEq_trans h3 ?_
      intro x _
      rw [coeff_eq_evalLin, evalLin_extendZ]
      unfold normChain evalLin
      rw [foldl_add_map]
      have hterm : ∀ y : Fin m,
          (1 : Int) * (sQ m hpos k y ()).foldl (fun acc t => acc + t.1 * if t.2.1 = x ∧ t.2.2 = () then 1 else 0) 0 =
          if y.val = m - 1 then (if (⟨0, hpos⟩ : Fin m) = x then 1 else 0) else 0 := by
        intro y
        simp only [sQ, hkne, if_false, Int.one_mul]
        by_cases hym : y.val = m - 1
        · simp [hym]
        · simp [hym]
      rw [foldl_add_congr (List.finRange m) _ _ (fun y _ => hterm y)]
      have hm1_lt : m - 1 < m := by omega
      have hsingle : ∀ (val : Int) (l : List (Fin m)), l.Nodup → (⟨m - 1, hm1_lt⟩ : Fin m) ∈ l →
          l.foldl (fun acc y => acc + if y.val = m - 1 then val else 0) 0 = val := by
        intro val l
        induction l with
        | nil => intro _ hmem; cases hmem
        | cons a l ih =>
          intro hnd hmem
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.foldl_cons]
          rw [foldl_add_shift l (fun y => if y.val = m - 1 then val else 0), Int.zero_add]
          by_cases ham : a.val = m - 1
          · have ha_eq : a = ⟨m - 1, hm1_lt⟩ := Fin.ext ham
            subst ha_eq
            have h0 : l.foldl (fun acc y => acc + if y.val = m - 1 then val else 0) 0 = 0 := by
              rw [foldl_add_congr l (fun y => if y.val = m - 1 then val else 0) (fun _ => 0) (fun y hy => by
                have hne : y.val ≠ m - 1 := fun h => hnd'.1 (Fin.ext (b := (⟨m - 1, hm1_lt⟩ : Fin m)) h ▸ hy)
                rw [if_neg hne]), foldl_add_zero]
            rw [if_pos rfl, h0, Int.add_zero]
          · have hmem' : (⟨m - 1, hm1_lt⟩ : Fin m) ∈ l := by
              rcases List.mem_cons.mp hmem with h | h
              · exact absurd (congrArg Fin.val h).symm ham
              · exact h
            rw [if_neg ham, Int.zero_add]
            exact ih hnd'.2 hmem'
      rw [hsingle (if (⟨0, hpos⟩ : Fin m) = x then (1 : Int) else 0) (List.finRange m) (List.nodup_finRange m) (List.mem_finRange _)]
      symm; rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]; simp
    rw [h1]
    exact chainEq_trans (chainEq_add (chainEq_refl _) h2) (periodic_homotopy_zero m hpos r)

/-- Action of a chain in `ℤ[ℤ/mℤ]` on a chain in `ℤ[G]^(I)` via `r ↦ g^r`. -/
private def actHOnP (G : Grp) (g : G.carrier) {m : Nat} {I : Type}
    (a : Chain (Fin m) Unit) (c : Chain G.carrier I) : Chain G.carrier I :=
  a.flatMap fun t => chainScale t.1 (gAct G (gPow G g t.2.1.val) c)

private theorem extendG_actHOnP (G : Grp) (g : G.carrier) {m : Nat} {I J : Type} [DecidableEq J]
    (f : I → Chain G.carrier J) (a : Chain (Fin m) Unit) (c : Chain G.carrier I) :
    @chainEq G.carrier J G.decEq _
      (extendG G f (actHOnP G g a c)) (actHOnP G g a (extendG G f c)) := by
  let _ := G.decEq
  induction a with
  | nil => intro x j; rfl
  | cons t a ih =>
    unfold actHOnP
    simp only [List.flatMap_cons]
    change chainEq (extendG G f (chainAdd _ _)) (chainAdd _ _)
    rw [extendG_append]
    refine chainEq_add ?_ ih
    exact chainEq_trans (extendG_scale G f t.1 _) (chainEq_scale t.1 (extendG_gAct G f _ c))

private theorem actHOnP_congr_right (G : Grp) (g : G.carrier) {m : Nat} {I : Type} [DecidableEq I]
    (a : Chain (Fin m) Unit) {c₁ c₂ : Chain G.carrier I}
    (h : @chainEq G.carrier I G.decEq _ c₁ c₂) :
    @chainEq G.carrier I G.decEq _ (actHOnP G g a c₁) (actHOnP G g a c₂) := by
  let _ := G.decEq
  induction a with
  | nil => intro x i; rfl
  | cons t a ih =>
    unfold actHOnP
    simp only [List.flatMap_cons]
    refine chainEq_add (chainEq_scale t.1 ?_) ih
    intro x i
    rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_gAct, evalLin_gAct]
    exact evalLin_eq_of_chainEq _ h

private theorem actHOnP_assoc (G : Grp) (g : G.carrier) {m : Nat} (hm : 0 < m)
    (hgm : gPow G g m = G.one) {I : Type} [DecidableEq I]
    (a b : Chain (Fin m) Unit) (c : Chain G.carrier I) :
    @chainEq G.carrier I G.decEq _
      (actHOnP G g a (actHOnP G g b c))
      (actHOnP G g (extendG (cycGrp m hm) (fun _ => b) a) c) := by
  let _ := G.decEq
  intro x i
  rw [coeff_eq_evalLin, coeff_eq_evalLin]
  have heval_act : ∀ (u : Chain (Fin m) Unit) (v : Chain G.carrier I) (φ : G.carrier → I → Int),
      evalLin φ (actHOnP G g u v) = evalLin (fun r _ => evalLin (fun y j => φ (G.mul (gPow G g r.val) y) j) v) u := by
    intro u v φ
    unfold actHOnP
    change (u.flatMap _).foldl (fun acc (y : Int × G.carrier × I) => acc + y.1 * φ y.2.1 y.2.2) 0 = _
    rw [foldl_add_flatMap]
    unfold evalLin
    refine foldl_add_congr u _ _ (fun t _ => ?_)
    change evalLin φ (chainScale t.1 (gAct G (gPow G g t.2.1.val) v)) = t.1 * evalLin (fun y j => φ (G.mul (gPow G g t.2.1.val) y) j) v
    rw [evalLin_scale, evalLin_gAct]
  rw [heval_act, heval_act, evalLin_extendG (G := cycGrp m hm)]
  refine evalLin_congr a _ _ (fun t _ => ?_)
  rw [heval_act]
  refine evalLin_congr b _ _ (fun u _ => ?_)
  refine evalLin_congr c _ _ (fun v _ => ?_)
  have hpow : G.mul (gPow G g t.2.1.val) (G.mul (gPow G g u.2.1.val) v.2.1) =
      G.mul (gPow G g ((cycGrp m hm).mul t.2.1 u.2.1).val) v.2.1 := by
    rw [← G.mul_assoc, ← gPow_add, gPow_mul_mod G g hgm]
  simp only [hpow]

private theorem bdryQ_bdryQ (m : Nat) (hm : 2 ≤ m) (k : Nat) :
    @chainEq (Fin m) Unit _ _ (extendG (cycGrp m (by omega)) (fun _ => bdryQ m (by omega) k) (bdryQ m (by omega) (k + 1))) [] := by
  have hpos : 0 < m := by omega
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with hk | hk
  · have hk1 : (k + 1) % 2 = 1 := by omega
    have hk1ne : (k + 1) % 2 ≠ 0 := by omega
    intro x u; cases u
    simp only [bdryQ, hk, hk1ne, if_true, if_false]
    -- `(g - 1) * N_H = g * N_H - N_H = 0`!
    have hcomm : chainEq (extendG (cycGrp m hpos) (fun _ => [(1, ⟨1 % m, Nat.mod_lt _ hpos⟩, ()), (-1, ⟨0, hpos⟩, ())])
        (normChain m hpos))
        (chainAdd (gAct (cycGrp m hpos) ⟨1 % m, Nat.mod_lt _ hpos⟩ (normChain m hpos))
          (chainScale (-1) (normChain m hpos))) := by
      intro y _
      rw [coeff_add, coeff_scale, coeff_eq_evalLin, evalLin_extendG (G := cycGrp m hpos), coeff_eq_evalLin, evalLin_gAct (G := cycGrp m hpos), coeff_eq_evalLin]
      have hsplit : evalLin (fun y_1 _ => if (cycGrp m hpos).mul ⟨1 % m, Nat.mod_lt _ hpos⟩ y_1 = y ∧ () = () then 1 else 0) (normChain m hpos) +
          (-1) * evalLin (fun x _ => if x = y ∧ () = () then 1 else 0) (normChain m hpos) =
          (normChain m hpos).foldl (fun acc t => acc + (t.1 * (if (cycGrp m hpos).mul ⟨1 % m, Nat.mod_lt _ hpos⟩ t.2.1 = y ∧ t.2.2 = () then 1 else 0) + (-1) * (t.1 * if t.2.1 = y ∧ t.2.2 = () then 1 else 0))) 0 := by
        unfold evalLin; rw [← foldl_add_mul_left, ← foldl_add_add]
      rw [hsplit]
      change (normChain m hpos).foldl (fun acc t => acc + t.1 * evalLin (fun z u => if (cycGrp m hpos).mul t.2.1 z = y ∧ u = () then 1 else 0) [(1, ⟨1 % m, Nat.mod_lt _ hpos⟩, ()), (-1, ⟨0, hpos⟩, ())]) 0 = _
      refine foldl_add_congr (normChain m hpos) _ _ (fun t _ => ?_)
      rw [evalLin_cons, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul, (cycGrp m hpos).mul_one]
      have hcomm_mul : (cycGrp m hpos).mul t.2.1 ⟨1 % m, Nat.mod_lt _ hpos⟩ =
          (cycGrp m hpos).mul ⟨1 % m, Nat.mod_lt _ hpos⟩ t.2.1 := by
        apply Fin.ext; simp [Nat.add_comm]
      rw [hcomm_mul]
      rcases t with ⟨ta, tb, ⟨⟩⟩
      simp only [and_true]
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm ta (-1), Int.mul_assoc]
    rw [hcomm x (), coeff_add, coeff_scale, gAct_normChain m hpos _ x (), coeff_normChain]
    rfl
  · have hk1 : (k + 1) % 2 = 0 := by omega
    have hkne : k % 2 ≠ 0 := by omega
    intro x u; cases u
    simp only [bdryQ, hk1, hkne, if_true, if_false]
    rw [coeff_eq_evalLin, evalLin_extendG (G := cycGrp m hpos), evalLin_cons, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
    have h1 := gAct_normChain m hpos ⟨1 % m, Nat.mod_lt _ hpos⟩ x ()
    have h2 := gAct_normChain m hpos ⟨0, hpos⟩ x ()
    rw [coeff_eq_evalLin, evalLin_gAct (G := cycGrp m hpos)] at h1 h2
    rw [h1, h2, show coeff ([] : Chain (Fin m) Unit) x () = 0 from rfl]
    omega

private theorem exists_min_order (G : Grp) {g : G.carrier} {m : Nat}
    (hm : 2 ≤ m) (hgne : g ≠ G.one) (hgm : gPow G g m = G.one) :
    ∃ m₀ : Nat, 2 ≤ m₀ ∧ gPow G g m₀ = G.one ∧ ∀ r : Nat, 0 < r → r < m₀ → gPow G g r ≠ G.one := by
  suffices ∀ n, 2 ≤ n → gPow G g n = G.one →
      ∃ m₀, 2 ≤ m₀ ∧ gPow G g m₀ = G.one ∧ ∀ r, 0 < r → r < m₀ → gPow G g r ≠ G.one from
    this m hm hgm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hgn
    by_cases hmin : ∀ r, 0 < r → r < n → gPow G g r ≠ G.one
    · exact ⟨n, hn, hgn, hmin⟩
    · have hex : ∃ r, 0 < r ∧ r < n ∧ gPow G g r = G.one := by
        apply Classical.byContradiction
        intro hno
        apply hmin
        intro r hr1 hr2 hr3
        exact hno ⟨r, hr1, hr2, hr3⟩
      rcases hex with ⟨r, hr1, hr2, hr3⟩
      have hr_ge2 : 2 ≤ r := by
        by_cases h1 : r = 1
        · subst h1; simp [gPow, G.mul_one] at hr3; exact absurd hr3 hgne
        · omega
      exact ih r hr2 hr_ge2 hr3

private theorem part2_torsionFree (G : Grp) (hFB : HasFiniteBG G) : IsTorsionFree G := by
  rcases hFB with ⟨E, _, N, hdim⟩
  intro g m hm hgm
  apply Classical.byContradiction
  intro hgne
  rcases exists_min_order G hm hgne hgm with ⟨m₀, hm₀, hgm₀, hmin⟩
  have hpos : 0 < m₀ := by omega
  let H := cycGrp m₀ hpos
  let _ : DecidableEq H.carrier := H.decEq
  let _ := G.decEq
  -- Coset equivalence relation `x ~ y ↔ ∃ r : Fin m₀, g^r * y = x`
  let rel : G.carrier → G.carrier → Prop := fun x y => ∃ r : Fin m₀, G.mul (gPow G g r.val) y = x
  let hsetoid : Setoid G.carrier := {
    r := rel
    iseqv := {
      refl := fun x => ⟨⟨0, hpos⟩, G.one_mul x⟩
      symm := fun {x y} ⟨r, hr⟩ => by
        refine ⟨H.inv r, ?_⟩
        have h1 : gPow G g (H.inv r).val = G.inv (gPow G g r.val) := by
          simp only [H]
          rw [← gPow_mul_mod G g hgm₀ (m₀ - r.val), gPow_inv_eq G g hgm₀ (Nat.le_of_lt r.isLt)]
        rw [h1, ← hr, ← G.mul_assoc, G.mul_left_inv, G.one_mul]
      trans := fun {x y z} ⟨r, hr⟩ ⟨s, hs⟩ => by
        refine ⟨H.mul r s, ?_⟩
        simp only [H]
        rw [← gPow_mul_mod G g hgm₀ (r.val + s.val), gPow_add, G.mul_assoc, hs, hr]
    }
  }
  let qOut : Quotient hsetoid → G.carrier := fun q => Classical.choose (Quotient.exists_rep q)
  have hqOut : ∀ q, @Quotient.mk _ hsetoid (qOut q) = q := fun q => Classical.choose_spec (Quotient.exists_rep q)
  let rep : G.carrier → G.carrier := fun x => qOut (@Quotient.mk _ hsetoid x)
  have hrel_rep : ∀ x, rel x (rep x) := fun x =>
    show rel x (rep x) from @Quotient.exact _ hsetoid x (rep x) (hqOut (@Quotient.mk _ hsetoid x)).symm
  let coord : G.carrier → Fin m₀ := fun x => Classical.choose (hrel_rep x)
  have hdecomp : ∀ x, G.mul (gPow G g (coord x).val) (rep x) = x := fun x =>
    Classical.choose_spec (hrel_rep x)
  have hrep_eq : ∀ (r : Fin m₀) (x : G.carrier), rep (G.mul (gPow G g r.val) x) = rep x := by
    intro r x
    have hq : @Quotient.mk _ hsetoid (G.mul (gPow G g r.val) x) = @Quotient.mk _ hsetoid x :=
      @Quotient.sound _ hsetoid _ _ (show @Setoid.r _ hsetoid _ _ from ⟨r, rfl⟩)
    change qOut _ = qOut _
    rw [hq]
  have hcoord_eq : ∀ (r : Fin m₀) (x : G.carrier),
      coord (G.mul (gPow G g r.val) x) = H.mul r (coord x) := by
    intro r x
    have h1 := hdecomp (G.mul (gPow G g r.val) x)
    rw [hrep_eq r x] at h1
    have h2 : G.mul (gPow G g (H.mul r (coord x)).val) (rep x) = G.mul (gPow G g r.val) x := by
      simp only [H]
      rw [← gPow_mul_mod G g hgm₀, gPow_add, G.mul_assoc, hdecomp x]
    have h3 : gPow G g (coord (G.mul (gPow G g r.val) x)).val = gPow G g (H.mul r (coord x)).val := by
      have hmul := h1.trans h2.symm
      have := congrArg (fun z => G.mul z (G.inv (rep x))) hmul
      simp only [G.mul_assoc, G.mul_right_inv, G.mul_one] at this
      exact this
    apply Fin.ext
    let a := (coord (G.mul (gPow G g r.val) x)).val
    let b := (H.mul r (coord x)).val
    change a = b
    have ha : a < m₀ := (coord _).isLt
    have hb : b < m₀ := (H.mul r (coord x)).isLt
    by_cases hab : a = b
    · exact hab
    · exfalso
      by_cases hlt : a < b
      · have hdiff : gPow G g (b - a) = G.one := by
          have := congrArg (G.mul (G.inv (gPow G g a))) h3
          rw [G.mul_left_inv, gPow_inv_eq G g hgm₀ (Nat.le_of_lt ha), ← gPow_add] at this
          rw [gPow_mul_mod G g hgm₀] at this
          have hmod : (m₀ - a + b) % m₀ = b - a := by
            have hsum : m₀ - a + b = m₀ + (b - a) := by omega
            rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at this; exact this.symm
        exact hmin (b - a) (by omega) (by omega) hdiff
      · have hdiff : gPow G g (a - b) = G.one := by
          have := congrArg (G.mul (G.inv (gPow G g b))) h3.symm
          rw [G.mul_left_inv, gPow_inv_eq G g hgm₀ (Nat.le_of_lt hb), ← gPow_add] at this
          rw [gPow_mul_mod G g hgm₀] at this
          have hmod : (m₀ - b + a) % m₀ = a - b := by
            have hsum : m₀ - b + a = m₀ + (a - b) := by omega
            rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at this; exact this.symm
        exact hmin (a - b) (by omega) (by omega) hdiff

  -- 1. Construct `φ : (k : Nat) → Chain G.carrier (E.cells k)` with `d_P (φ (k+1)) ≈ bdryQ k · φ k`
  let phi : (k : Nat) → Chain G.carrier (E.cells k) :=
    Nat.rec E.eta (fun k ih => extendZ (E.homotopy k) (actHOnP G g (bdryQ m₀ hpos k) ih))
  have hphi0 : phi 0 = E.eta := rfl
  have hphi_succ : ∀ k, phi (k + 1) = extendZ (E.homotopy k) (actHOnP G g (bdryQ m₀ hpos k) (phi k)) := fun _ => rfl

  have hphi_bdry : ∀ k, @chainEq G.carrier (E.cells k) G.decEq (E.cellDec k)
      (extendG G (E.bdry k) (phi (k + 1))) (actHOnP G g (bdryQ m₀ hpos k) (phi k)) := by
    intro k
    induction k with
    | zero =>
      let _ := E.cellDec 0
      have haug : augment (actHOnP G g (bdryQ m₀ hpos 0) E.eta) = 0 := by
        simp only [bdryQ, Nat.zero_mod, if_true, actHOnP, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        change augment (chainAdd _ _) = 0
        rw [augment_add, augment_scale, augment_scale, augment_gAct, augment_gAct, E.aug_eta]; omega
      have hhom := homotopy_zero_chain E (actHOnP G g (bdryQ m₀ hpos 0) E.eta)
      rw [haug] at hhom
      rw [hphi_succ 0, hphi0]
      intro x i
      have := hhom x i
      rw [coeff_add, coeff_scale, Int.zero_mul, Int.add_zero] at this
      exact this
    | succ k ih =>
      let _ := E.cellDec (k + 1)
      let _ := E.cellDec k
      have hhom := homotopy_succ_chain E k (actHOnP G g (bdryQ m₀ hpos (k + 1)) (phi (k + 1)))
      have hvanish : @chainEq G.carrier (E.cells k) G.decEq (E.cellDec k)
          (extendG G (E.bdry k) (actHOnP G g (bdryQ m₀ hpos (k + 1)) (phi (k + 1)))) [] := by
        have h1 := extendG_actHOnP G g (E.bdry k) (bdryQ m₀ hpos (k + 1)) (phi (k + 1))
        have h2 := actHOnP_congr_right G g (bdryQ m₀ hpos (k + 1)) ih
        have h3 := actHOnP_assoc G g hpos hgm₀ (bdryQ m₀ hpos (k + 1)) (bdryQ m₀ hpos k) (phi k)
        have h4 : @chainEq G.carrier (E.cells k) G.decEq (E.cellDec k)
            (actHOnP G g (extendG H (fun _ => bdryQ m₀ hpos k) (bdryQ m₀ hpos (k + 1))) (phi k)) [] := by
          intro x i
          rw [coeff_eq_evalLin]
          have heval : ∀ (u : Chain (Fin m₀) Unit),
              evalLin (fun y j => if y = x ∧ j = i then 1 else 0) (actHOnP G g u (phi k)) =
              evalLin (fun r _ => evalLin (fun y j => if G.mul (gPow G g r.val) y = x ∧ j = i then 1 else 0) (phi k)) u := by
            intro u
            unfold actHOnP
            change (u.flatMap _).foldl (fun acc (y : Int × G.carrier × E.cells k) => acc + y.1 * if y.2.1 = x ∧ y.2.2 = i then 1 else 0) 0 = _
            rw [foldl_add_flatMap]
            unfold evalLin
            refine foldl_add_congr u _ _ (fun t _ => ?_)
            have hsc : (chainScale t.1 (gAct G (gPow G g t.2.1.val) (phi k))).foldl (fun acc' y => acc' + y.1 * if y.2.1 = x ∧ y.2.2 = i then 1 else 0) 0 =
                evalLin (fun y j => if y = x ∧ j = i then 1 else 0) (chainScale t.1 (gAct G (gPow G g t.2.1.val) (phi k))) := rfl
            rw [hsc, evalLin_scale, evalLin_gAct]; rfl
          rw [heval, evalLin_eq_of_chainEq _ (bdryQ_bdryQ m₀ hm₀ k)]
          rfl
        exact chainEq_trans (chainEq_trans (chainEq_trans h1 h2) h3) h4
      have hzero : @chainEq G.carrier (E.cells (k + 1)) G.decEq (E.cellDec (k + 1))
          (extendZ (E.homotopy k) (extendG G (E.bdry k) (actHOnP G g (bdryQ m₀ hpos (k + 1)) (phi (k + 1))))) [] :=
        extendZ_congr (E.homotopy k) hvanish
      rw [hphi_succ (k + 1)]
      intro x i
      have := hhom x i
      rw [coeff_add, hzero x i] at this
      simp only [coeff, List.foldl_nil, Int.add_zero] at this
      exact this

  -- 2. Construct `H`-equivariant chain map `ψ_k : C_k(EG) → Q_k`
  let psi : (k : Nat) → G.carrier → E.cells k → Chain (Fin m₀) Unit :=
    Nat.rec (fun x _ => [(1, coord x, ())])
      (fun k ih x e => gAct H (coord x) (extendZ (sQ m₀ hpos k)
        ((gAct G (rep x) (E.bdry k e)).flatMap fun t => chainScale t.1 (ih t.2.1 t.2.2))))

  let psiChain (k : Nat) (c : Chain G.carrier (E.cells k)) : Chain (Fin m₀) Unit :=
    c.flatMap fun t => chainScale t.1 (psi k t.2.1 t.2.2)
  have hpsi0 : ∀ x e, psi 0 x e = [(1, coord x, ())] := fun _ _ => rfl
  have hpsi_succ : ∀ k x e, psi (k + 1) x e =
      gAct H (coord x) (extendZ (sQ m₀ hpos k) (psiChain k (gAct G (rep x) (E.bdry k e)))) := fun _ _ _ => rfl

  have hpsi_equiv : ∀ (k : Nat) (r : Fin m₀) (x : G.carrier) (e : E.cells k),
      chainEq (psi k (G.mul (gPow G g r.val) x) e) (gAct H r (psi k x e)) := by
    intro k r x e
    cases k with
    | zero =>
      rw [hpsi0, hpsi0]
      simp only [gAct, List.map_cons, List.map_nil, hcoord_eq r x]
      exact chainEq_refl _
    | succ k =>
      rw [hpsi_succ, hpsi_succ, hrep_eq r x, hcoord_eq r x]
      intro y u
      rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_gAct (G := H), evalLin_gAct (G := H), evalLin_gAct (G := H)]
      refine evalLin_congr _ _ _ (fun t _ => ?_)
      rw [H.mul_assoc]

  have hpsiChain_congr : ∀ (k : Nat) {c₁ c₂ : Chain G.carrier (E.cells k)},
      @chainEq G.carrier (E.cells k) G.decEq (E.cellDec k) c₁ c₂ →
      chainEq (psiChain k c₁) (psiChain k c₂) := by
    intro k c₁ c₂ h y u
    let _ := E.cellDec k
    rw [coeff_eq_evalLin, coeff_eq_evalLin]
    have hev : ∀ c, evalLin (fun z v => if z = y ∧ v = u then 1 else 0) (psiChain k c) =
        evalLin (fun x e => evalLin (fun z v => if z = y ∧ v = u then 1 else 0) (psi k x e)) c := by
      intro c; unfold psiChain
      change (c.flatMap _).foldl (fun acc (w : Int × Fin m₀ × Unit) => acc + w.1 * if w.2.1 = y ∧ w.2.2 = u then 1 else 0) 0 = _
      rw [foldl_add_flatMap]; unfold evalLin
      refine foldl_add_congr c _ _ (fun t _ => by
        have hsc : (chainScale t.1 (psi k t.2.1 t.2.2)).foldl (fun acc' y_1 => acc' + y_1.1 * if y_1.2.1 = y ∧ y_1.2.2 = u then 1 else 0) 0 =
            evalLin (fun z v => if z = y ∧ v = u then 1 else 0) (chainScale t.1 (psi k t.2.1 t.2.2)) := rfl
        rw [hsc, evalLin_scale]; rfl)
    rw [hev, hev]
    exact evalLin_eq_of_chainEq _ h

  have hpsiChain_gAct : ∀ (k : Nat) (r : Fin m₀) (c : Chain G.carrier (E.cells k)),
      chainEq (psiChain k (gAct G (gPow G g r.val) c)) (gAct H r (psiChain k c)) := by
    intro k r c y u
    rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_gAct (G := H)]
    unfold psiChain gAct evalLin
    rw [foldl_add_flatMap, foldl_add_flatMap, foldl_add_map]
    refine foldl_add_congr c _ _ (fun t _ => ?_)
    have hsc1 : (chainScale t.1 (psi k (G.mul (gPow G g r.val) t.2.1) t.2.2)).foldl (fun acc' w => acc' + w.1 * if w.2.1 = y ∧ w.2.2 = u then 1 else 0) 0 =
        evalLin (fun z v => if z = y ∧ v = u then 1 else 0) (chainScale t.1 (psi k (G.mul (gPow G g r.val) t.2.1) t.2.2)) := rfl
    have hsc2 : (chainScale t.1 (psi k t.2.1 t.2.2)).foldl (fun acc' w => acc' + w.1 * if H.mul r w.2.1 = y ∧ w.2.2 = u then 1 else 0) 0 =
        evalLin (fun z v => if H.mul r z = y ∧ v = u then 1 else 0) (chainScale t.1 (psi k t.2.1 t.2.2)) := rfl
    rw [hsc1, hsc2, evalLin_scale, evalLin_scale]
    congr 1
    have h1 := evalLin_eq_of_chainEq (fun z v => if z = y ∧ v = u then 1 else 0) (hpsi_equiv k r t.2.1 t.2.2)
    rw [evalLin_gAct (G := H)] at h1
    exact h1

  have hpsiChain_actH : ∀ (k : Nat) (a : Chain (Fin m₀) Unit) (c : Chain G.carrier (E.cells k)),
      chainEq (psiChain k (actHOnP G g a c)) (extendG H (fun _ => psiChain k c) a) := by
    intro k a c
    induction a with
    | nil => exact chainEq_refl _
    | cons t a ih =>
      unfold actHOnP
      simp only [List.flatMap_cons]
      have hl : psiChain k (chainAdd (chainScale t.1 (gAct G (gPow G g t.2.1.val) c)) (actHOnP G g a c)) =
          chainAdd (psiChain k (chainScale t.1 (gAct G (gPow G g t.2.1.val) c))) (psiChain k (actHOnP G g a c)) :=
        List.flatMap_append
      change chainEq (psiChain k (chainAdd (chainScale t.1 (gAct G (gPow G g t.2.1.val) c)) (actHOnP G g a c))) _
      rw [hl]
      have hsc : chainEq (psiChain k (chainScale t.1 (gAct G (gPow G g t.2.1.val) c)))
          (chainScale t.1 (gAct H t.2.1 (psiChain k c))) := by
        intro y u
        rw [coeff_eq_evalLin, coeff_scale, coeff_eq_evalLin]
        have h1 : evalLin (fun z v => if z = y ∧ v = u then 1 else 0)
            (psiChain k (chainScale t.1 (gAct G (gPow G g t.2.1.val) c))) =
            t.1 * evalLin (fun z v => if z = y ∧ v = u then 1 else 0)
              (psiChain k (gAct G (gPow G g t.2.1.val) c)) := by
          unfold psiChain evalLin
          rw [foldl_add_flatMap, foldl_add_flatMap, ← foldl_add_mul_left]
          unfold chainScale
          rw [foldl_add_map]
          refine foldl_add_congr (gAct G (gPow G g t.2.1.val) c) _ _ (fun s _ => ?_)
          have hsc1 : (List.map (fun w => ((t.1 * s.1) * w.1, w.2.1, w.2.2)) (psi k s.2.1 s.2.2)).foldl (fun acc' w => acc' + w.1 * if w.2.1 = y ∧ w.2.2 = u then 1 else 0) 0 =
              evalLin (fun z v => if z = y ∧ v = u then 1 else 0) (chainScale (t.1 * s.1) (psi k s.2.1 s.2.2)) := rfl
          have hsc2 : (List.map (fun w => (s.1 * w.1, w.2.1, w.2.2)) (psi k s.2.1 s.2.2)).foldl (fun acc' w => acc' + w.1 * if w.2.1 = y ∧ w.2.2 = u then 1 else 0) 0 =
              evalLin (fun z v => if z = y ∧ v = u then 1 else 0) (chainScale s.1 (psi k s.2.1 s.2.2)) := rfl
          rw [hsc1, hsc2, evalLin_scale, evalLin_scale, Int.mul_assoc]
        rw [h1, ← coeff_eq_evalLin, hpsiChain_gAct k t.2.1 c y u, coeff_eq_evalLin]
      have hr : extendG H (fun _ => psiChain k c) (t :: a) =
          chainAdd (chainScale t.1 (gAct H t.2.1 (psiChain k c))) (extendG H (fun _ => psiChain k c) a) := by
        unfold extendG chainAdd chainScale gAct
        simp only [List.flatMap_cons, List.map_map]; rfl
      rw [hr]
      exact chainEq_add hsc ih

  have hpsi_aug0 : ∀ c : Chain G.carrier (E.cells 0), augment (psiChain 0 c) = augment c := by
    intro c
    rw [augment_eq_evalLin, augment_eq_evalLin]
    unfold psiChain evalLin
    rw [foldl_add_flatMap]
    refine foldl_add_congr c _ _ (fun t _ => ?_)
    rw [hpsi0]; simp [chainScale]

  have hpsi_bdry : ∀ (k : Nat) (c : Chain G.carrier (E.cells (k + 1))),
      chainEq (extendG H (fun _ => bdryQ m₀ hpos k) (psiChain (k + 1) c))
        (psiChain k (extendG G (E.bdry k) c)) := by
    intro k
    induction k with
    | zero =>
      -- On generator `(x, e)` of `C_1(EG)`:
      have hgen : ∀ (x : G.carrier) (e : E.cells 1),
          chainEq (extendG H (fun _ => bdryQ m₀ hpos 0) (psi 1 x e))
            (psiChain 0 (gAct G x (E.bdry 0 e))) := by
        intro x e
        change chainEq (extendG H (fun _ => bdryQ m₀ hpos 0) (psi (0 + 1) x e)) _
        rw [hpsi_succ 0]
        have h1 := extendG_gAct H (fun _ => bdryQ m₀ hpos 0) (coord x)
          (extendZ (sQ m₀ hpos 0) (psiChain 0 (gAct G (rep x) (E.bdry 0 e))))
        have haug : augment (psiChain 0 (gAct G (rep x) (E.bdry 0 e))) = 0 := by
          rw [hpsi_aug0, augment_gAct, E.aug_bdry0]
        -- Apply `periodic_homotopy_zero` summed over `c := psiChain 0 (gAct G (rep x) (E.bdry 0 e))`!
        have hhomQ : ∀ (q : Chain (Fin m₀) Unit),
            chainEq (chainAdd (extendG H (fun _ => bdryQ m₀ hpos 0) (extendZ (sQ m₀ hpos 0) q))
              (chainScale (augment q) [(1, ⟨0, hpos⟩, ())])) q := by
          intro q
          induction q with
          | nil => intro y u; simp [chainAdd, extendG, extendZ, chainScale, augment, coeff]
          | cons t q ihq =>
            intro y u
            rw [coeff_add, coeff_scale]
            have hz : extendZ (sQ m₀ hpos 0) (t :: q) =
                chainAdd (chainScale t.1 (sQ m₀ hpos 0 t.2.1 ())) (extendZ (sQ m₀ hpos 0) q) := rfl
            rw [hz, extendG_append, coeff_add, extendG_scale H _ t.1 _ y u, coeff_scale]
            have ha : augment (t :: q) = t.1 + augment q := by
              rw [augment_eq_evalLin, evalLin_cons, Int.mul_one, ← augment_eq_evalLin]
            rw [ha, Int.add_mul]
            have hbase := periodic_homotopy_zero m₀ hpos t.2.1 y u
            rw [coeff_add] at hbase
            have hcons : coeff (t :: q) y u = t.1 * coeff [(1, t.2.1, ())] y u + coeff q y u := by
              have h1 : coeff [(1, t.2.1, ())] y u = if t.2.1 = y ∧ () = u then 1 else 0 := by
                rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
              rw [h1, coeff_eq_evalLin, evalLin_cons, ← coeff_eq_evalLin]
            have hihq := ihq y u
            rw [coeff_add, coeff_scale] at hihq
            dsimp only [H] at *
            rw [hcons, ← hbase, Int.mul_add]; omega
        have hq0 := hhomQ (psiChain 0 (gAct G (rep x) (E.bdry 0 e)))
        rw [haug] at hq0
        have hq0' : chainEq (extendG H (fun _ => bdryQ m₀ hpos 0)
            (extendZ (sQ m₀ hpos 0) (psiChain 0 (gAct G (rep x) (E.bdry 0 e)))))
            (psiChain 0 (gAct G (rep x) (E.bdry 0 e))) := by
          intro y u
          have := hq0 y u
          rw [coeff_add, coeff_scale, Int.zero_mul, Int.add_zero] at this
          exact this
        have h2 : chainEq (gAct H (coord x) (extendG H (fun _ => bdryQ m₀ hpos 0)
            (extendZ (sQ m₀ hpos 0) (psiChain 0 (gAct G (rep x) (E.bdry 0 e))))))
            (gAct H (coord x) (psiChain 0 (gAct G (rep x) (E.bdry 0 e)))) := by
          intro y u
          rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_gAct (G := H), evalLin_gAct (G := H)]
          exact evalLin_eq_of_chainEq _ hq0'
        have h3 := chainEq_symm (hpsiChain_gAct 0 (coord x) (gAct G (rep x) (E.bdry 0 e)))
        have h4 : gAct G (gPow G g (coord x).val) (gAct G (rep x) (E.bdry 0 e)) = gAct G x (E.bdry 0 e) := by
          unfold gAct
          rw [List.map_map]
          congr 1; funext t
          simp only [Function.comp, ← G.mul_assoc, hdecomp x]
        rw [h4] at h3
        exact chainEq_trans (chainEq_trans h1 h2) h3
      intro c
      induction c with
      | nil => exact chainEq_refl _
      | cons t c ihc =>
        have hl : psiChain (0 + 1) (t :: c) = chainAdd (chainScale t.1 (psi 1 t.2.1 t.2.2)) (psiChain (0 + 1) c) := rfl
        have hr : extendG G (E.bdry 0) (t :: c) =
            chainAdd (chainScale t.1 (gAct G t.2.1 (E.bdry 0 t.2.2))) (extendG G (E.bdry 0) c) := by
          unfold extendG chainAdd chainScale gAct; simp only [List.flatMap_cons, List.map_map]; rfl
        rw [hl, extendG_append, hr]
        have hr2 : psiChain 0 (chainAdd (chainScale t.1 (gAct G t.2.1 (E.bdry 0 t.2.2))) (extendG G (E.bdry 0) c)) =
            chainAdd (psiChain 0 (chainScale t.1 (gAct G t.2.1 (E.bdry 0 t.2.2)))) (psiChain 0 (extendG G (E.bdry 0) c)) :=
          List.flatMap_append
        rw [hr2]
        refine chainEq_add ?_ ihc
        refine chainEq_trans (extendG_scale H _ t.1 _) ?_
        refine chainEq_trans (chainEq_scale t.1 (hgen t.2.1 t.2.2)) ?_
        intro y u
        rw [coeff_scale, coeff_eq_evalLin, coeff_eq_evalLin]
        unfold psiChain evalLin
        rw [foldl_add_flatMap, foldl_add_flatMap, ← foldl_add_mul_left]
        unfold chainScale
        rw [foldl_add_map]
        refine foldl_add_congr _ _ _ (fun s _ => by
          have hsc1 : (List.map (fun (w : Int × Fin m₀ × Unit) => (s.1 * w.1, w.2.1, w.2.2)) (psi 0 s.2.1 s.2.2)).foldl (fun acc' w => acc' + w.1 * if w.2.1 = y ∧ w.2.2 = u then 1 else 0) 0 =
              evalLin (fun z v => if z = y ∧ v = u then 1 else 0) (chainScale s.1 (psi 0 s.2.1 s.2.2)) := rfl
          have hsc2 : (List.map (fun (w : Int × Fin m₀ × Unit) => ((t.1 * s.1) * w.1, w.2.1, w.2.2)) (psi 0 s.2.1 s.2.2)).foldl (fun acc' w => acc' + w.1 * if w.2.1 = y ∧ w.2.2 = u then 1 else 0) 0 =
              evalLin (fun z v => if z = y ∧ v = u then 1 else 0) (chainScale (t.1 * s.1) (psi 0 s.2.1 s.2.2)) := rfl
          rw [hsc1, hsc2, evalLin_scale, evalLin_scale, Int.mul_assoc])
    | succ k ih =>
      have hgen : ∀ (x : G.carrier) (e : E.cells (k + 2)),
          chainEq (extendG H (fun _ => bdryQ m₀ hpos (k + 1)) (psi (k + 2) x e))
            (psiChain (k + 1) (gAct G x (E.bdry (k + 1) e))) := by
        intro x e
        rw [hpsi_succ]
        have h1 := extendG_gAct H (fun _ => bdryQ m₀ hpos (k + 1)) (coord x)
          (extendZ (sQ m₀ hpos (k + 1)) (psiChain (k + 1) (gAct G (rep x) (E.bdry (k + 1) e))))
        have hhomQ : ∀ (q : Chain (Fin m₀) Unit),
            chainEq (chainAdd
              (extendG H (fun _ => bdryQ m₀ hpos (k + 1)) (extendZ (sQ m₀ hpos (k + 1)) q))
              (extendZ (sQ m₀ hpos k) (extendG H (fun _ => bdryQ m₀ hpos k) q))) q := by
          intro q
          induction q with
          | nil => exact chainEq_refl _
          | cons t q ihq =>
            intro y u
            rw [coeff_add]
            have hz : extendZ (sQ m₀ hpos (k + 1)) (t :: q) =
                chainAdd (chainScale t.1 (sQ m₀ hpos (k + 1) t.2.1 ())) (extendZ (sQ m₀ hpos (k + 1)) q) := rfl
            have hg : extendG H (fun _ => bdryQ m₀ hpos k) (t :: q) =
                chainAdd (chainScale t.1 (gAct H t.2.1 (bdryQ m₀ hpos k)))
                  (extendG H (fun _ => bdryQ m₀ hpos k) q) := by
              unfold extendG chainAdd chainScale gAct; simp only [List.flatMap_cons, List.map_map]; rfl
            rw [hz, hg, extendG_append, extendZ_append, coeff_add, coeff_add,
                extendG_scale H _ t.1 _ y u, extendZ_scale _ t.1 _ y u, coeff_scale, coeff_scale]
            have hbase := periodic_homotopy_succ m₀ hm₀ k t.2.1 y u
            rw [coeff_add] at hbase
            have hcons : coeff (t :: q) y u = t.1 * coeff [(1, t.2.1, ())] y u + coeff q y u := by
              have h1 : coeff [(1, t.2.1, ())] y u = if t.2.1 = y ∧ () = u then 1 else 0 := by
                rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
              rw [h1, coeff_eq_evalLin, evalLin_cons, ← coeff_eq_evalLin]
            have hihq := ihq y u
            rw [coeff_add] at hihq
            change _ at hbase
            dsimp only [H] at *
            rw [hcons, ← hbase, Int.mul_add]; omega
        let q := psiChain (k + 1) (gAct G (rep x) (E.bdry (k + 1) e))
        have hdq0 : chainEq (extendG H (fun _ => bdryQ m₀ hpos k) q) [] := by
          have ha := ih (gAct G (rep x) (E.bdry (k + 1) e))
          have hb : @chainEq G.carrier (E.cells k) G.decEq (E.cellDec k)
              (extendG G (E.bdry k) (gAct G (rep x) (E.bdry (k + 1) e))) [] := by
            let _ := E.cellDec k
            have hba := extendG_gAct G (E.bdry k) (rep x) (E.bdry (k + 1) e)
            refine chainEq_trans hba ?_
            intro y i
            rw [coeff_eq_evalLin, evalLin_gAct, evalLin_eq_of_chainEq _ (E.bdry_bdry k e)]
            rfl
          exact chainEq_trans ha (hpsiChain_congr k hb)
        have hsz0 : chainEq (extendZ (sQ m₀ hpos k) (extendG H (fun _ => bdryQ m₀ hpos k) q)) [] :=
          extendZ_congr (sQ m₀ hpos k) hdq0
        have hq' : chainEq (extendG H (fun _ => bdryQ m₀ hpos (k + 1)) (extendZ (sQ m₀ hpos (k + 1)) q)) q := by
          intro y u
          have := hhomQ q y u
          rw [coeff_add, hsz0 y u, show coeff ([] : Chain (Fin m₀) Unit) y u = 0 from rfl, Int.add_zero] at this
          exact this
        have h2 : chainEq (gAct H (coord x) (extendG H (fun _ => bdryQ m₀ hpos (k + 1))
            (extendZ (sQ m₀ hpos (k + 1)) q))) (gAct H (coord x) q) := by
          intro y u
          rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_gAct (G := H), evalLin_gAct (G := H)]
          exact evalLin_eq_of_chainEq _ hq'
        have h3 := chainEq_symm (hpsiChain_gAct (k + 1) (coord x) (gAct G (rep x) (E.bdry (k + 1) e)))
        have h4 : gAct G (gPow G g (coord x).val) (gAct G (rep x) (E.bdry (k + 1) e)) =
            gAct G x (E.bdry (k + 1) e) := by
          unfold gAct; rw [List.map_map]; congr 1; funext t
          simp only [Function.comp, ← G.mul_assoc, hdecomp x]
        rw [h4] at h3
        exact chainEq_trans (chainEq_trans h1 h2) h3
      intro c
      induction c with
      | nil => exact chainEq_refl _
      | cons t c ihc =>
        have hl : psiChain (k + 2) (t :: c) =
            chainAdd (chainScale t.1 (psi (k + 2) t.2.1 t.2.2)) (psiChain (k + 2) c) := rfl
        have hr : extendG G (E.bdry (k + 1)) (t :: c) =
            chainAdd (chainScale t.1 (gAct G t.2.1 (E.bdry (k + 1) t.2.2))) (extendG G (E.bdry (k + 1)) c) := by
          unfold extendG chainAdd chainScale gAct; simp only [List.flatMap_cons, List.map_map]; rfl
        rw [hl, extendG_append, hr]
        have hr2 : psiChain (k + 1) (chainAdd (chainScale t.1 (gAct G t.2.1 (E.bdry (k + 1) t.2.2)))
            (extendG G (E.bdry (k + 1)) c)) =
            chainAdd (psiChain (k + 1) (chainScale t.1 (gAct G t.2.1 (E.bdry (k + 1) t.2.2))))
              (psiChain (k + 1) (extendG G (E.bdry (k + 1)) c)) := List.flatMap_append
        rw [hr2]
        refine chainEq_add ?_ ihc
        refine chainEq_trans (extendG_scale H _ t.1 _) ?_
        refine chainEq_trans (chainEq_scale t.1 (hgen t.2.1 t.2.2)) ?_
        intro y u
        rw [coeff_scale, coeff_eq_evalLin, coeff_eq_evalLin]
        unfold psiChain evalLin
        rw [foldl_add_flatMap, foldl_add_flatMap, ← foldl_add_mul_left]
        unfold chainScale
        rw [foldl_add_map]
        refine foldl_add_congr _ _ _ (fun s _ => by
          have hsc1 : (List.map (fun (w : Int × Fin m₀ × Unit) => (s.1 * w.1, w.2.1, w.2.2)) (psi (k + 1) s.2.1 s.2.2)).foldl (fun acc' w => acc' + w.1 * if w.2.1 = y ∧ w.2.2 = u then 1 else 0) 0 =
              evalLin (fun z v => if z = y ∧ v = u then 1 else 0) (chainScale s.1 (psi (k + 1) s.2.1 s.2.2)) := rfl
          have hsc2 : (List.map (fun (w : Int × Fin m₀ × Unit) => ((t.1 * s.1) * w.1, w.2.1, w.2.2)) (psi (k + 1) s.2.1 s.2.2)).foldl (fun acc' w => acc' + w.1 * if w.2.1 = y ∧ w.2.2 = u then 1 else 0) 0 =
              evalLin (fun z v => if z = y ∧ v = u then 1 else 0) (chainScale (t.1 * s.1) (psi (k + 1) s.2.1 s.2.2)) := rfl
          rw [hsc1, hsc2, evalLin_scale, evalLin_scale, Int.mul_assoc])

  -- 3. Construct `H`-equivariant chain homotopy `htp k : Q_k → Q_{k+1}` between `ψ ∘ φ` and `id`
  let htp : Nat → Chain (Fin m₀) Unit :=
    Nat.rec (extendZ (sQ m₀ hpos 0) (chainAdd (psiChain 0 (phi 0)) [(-1, ⟨0, hpos⟩, ())]))
      (fun k ih =>
        extendZ (sQ m₀ hpos (k + 1))
          (chainAdd (chainAdd (psiChain (k + 1) (phi (k + 1))) [(-1, ⟨0, hpos⟩, ())])
            (chainScale (-1) (extendG H (fun _ => ih) (bdryQ m₀ hpos k)))))
  have hhtp0 : htp 0 = extendZ (sQ m₀ hpos 0) (chainAdd (psiChain 0 (phi 0)) [(-1, ⟨0, hpos⟩, ())]) := rfl
  have hhtp_succ_eq : ∀ k, htp (k + 1) = extendZ (sQ m₀ hpos (k + 1))
      (chainAdd (chainAdd (psiChain (k + 1) (phi (k + 1))) [(-1, ⟨0, hpos⟩, ())])
        (chainScale (-1) (extendG H (fun _ => htp k) (bdryQ m₀ hpos k)))) := fun _ => rfl

  have hhtp_zero : chainEq (extendG H (fun _ => bdryQ m₀ hpos 0) (htp 0))
      (chainAdd (psiChain 0 (phi 0)) [(-1, ⟨0, hpos⟩, ())]) := by
    have haug : augment (chainAdd (psiChain 0 (phi 0)) [(-1, ⟨0, hpos⟩, ())]) = 0 := by
      rw [augment_add, hpsi_aug0, hphi0, E.aug_eta]; rfl
    have hhomQ : ∀ (q : Chain (Fin m₀) Unit),
        chainEq (chainAdd (extendG H (fun _ => bdryQ m₀ hpos 0) (extendZ (sQ m₀ hpos 0) q))
          (chainScale (augment q) [(1, ⟨0, hpos⟩, ())])) q := by
      intro q
      induction q with
      | nil => intro y u; simp [chainAdd, extendG, extendZ, chainScale, augment, coeff]
      | cons t q ihq =>
        intro y u
        rw [coeff_add, coeff_scale]
        have hz : extendZ (sQ m₀ hpos 0) (t :: q) =
            chainAdd (chainScale t.1 (sQ m₀ hpos 0 t.2.1 ())) (extendZ (sQ m₀ hpos 0) q) := rfl
        rw [hz, extendG_append, coeff_add, extendG_scale H _ t.1 _ y u, coeff_scale]
        have ha : augment (t :: q) = t.1 + augment q := by
          rw [augment_eq_evalLin, evalLin_cons, Int.mul_one, ← augment_eq_evalLin]
        rw [ha, Int.add_mul]
        have hbase := periodic_homotopy_zero m₀ hpos t.2.1 y u
        rw [coeff_add] at hbase
        have hcons : coeff (t :: q) y u = t.1 * coeff [(1, t.2.1, ())] y u + coeff q y u := by
          have h1 : coeff [(1, t.2.1, ())] y u = if t.2.1 = y ∧ () = u then 1 else 0 := by
            rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
          rw [h1, coeff_eq_evalLin, evalLin_cons, ← coeff_eq_evalLin]
        have hihq := ihq y u
        rw [coeff_add, coeff_scale] at hihq
        dsimp only [H] at *
        rw [hcons, ← hbase, Int.mul_add]; omega
    rw [hhtp0]
    intro y u
    have := hhomQ (chainAdd (psiChain 0 (phi 0)) [(-1, ⟨0, hpos⟩, ())]) y u
    rw [haug, coeff_add, coeff_scale, Int.zero_mul, Int.add_zero] at this
    exact this

  -- Helper: `extendG H (fun _ => f) (extendG H (fun _ => g) a) ≈ extendG H (fun _ => extendG H (fun _ => f) g) a`
  have hextH_assoc : ∀ (f₁ f₂ a : Chain (Fin m₀) Unit),
      chainEq (extendG H (fun _ => f₁) (extendG H (fun _ => f₂) a))
        (extendG H (fun _ => extendG H (fun _ => f₁) f₂) a) := by
    intro f₁ f₂ a y u
    rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendG (G := H), evalLin_extendG (G := H), evalLin_extendG (G := H)]
    refine evalLin_congr a _ _ (fun t _ => ?_)
    rw [evalLin_extendG (G := H)]
    refine evalLin_congr f₂ _ _ (fun s _ => ?_)
    refine evalLin_congr f₁ _ _ (fun w _ => ?_)
    rw [H.mul_assoc]

  have hhtp_succ : ∀ k,
      chainEq (chainAdd (extendG H (fun _ => bdryQ m₀ hpos (k + 1)) (htp (k + 1)))
          (extendG H (fun _ => htp k) (bdryQ m₀ hpos k)))
        (chainAdd (psiChain (k + 1) (phi (k + 1))) [(-1, ⟨0, hpos⟩, ())]) := by
    intro k
    induction k with
    | zero =>
      let rhs := chainAdd (chainAdd (psiChain 1 (phi 1)) [(-1, ⟨0, hpos⟩, ())])
        (chainScale (-1) (extendG H (fun _ => htp 0) (bdryQ m₀ hpos 0)))
      have hdrhs0 : chainEq (extendG H (fun _ => bdryQ m₀ hpos 0) rhs) [] := by
        have h1 : chainEq (extendG H (fun _ => bdryQ m₀ hpos 0) (psiChain 1 (phi 1)))
            (extendG H (fun _ => psiChain 0 (phi 0)) (bdryQ m₀ hpos 0)) :=
          chainEq_trans (hpsi_bdry 0 (phi 1))
            (chainEq_trans (hpsiChain_congr 0 (hphi_bdry 0)) (hpsiChain_actH 0 (bdryQ m₀ hpos 0) (phi 0)))
        have h2 : chainEq (extendG H (fun _ => bdryQ m₀ hpos 0) [(-1, ⟨0, hpos⟩, ())])
            (extendG H (fun _ => [(-1, ⟨0, hpos⟩, ())]) (bdryQ m₀ hpos 0)) := by
          intro y u
          rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendG (G := H), evalLin_extendG (G := H)]
          rw [evalLin_cons, evalLin_nil, Int.add_zero]
          have hmul_eval : ∀ (k : Int) (φ : Fin m₀ → Unit → Int) (c : Chain (Fin m₀) Unit),
              k * evalLin φ c = evalLin (fun g i => k * φ g i) c := by
            intro k φ c; unfold evalLin; rw [← foldl_add_mul_left]
            exact foldl_add_congr c _ _ (fun t _ => by rw [← Int.mul_assoc, Int.mul_comm k t.1, Int.mul_assoc])
          rw [hmul_eval]
          refine evalLin_congr _ _ _ (fun t _ => ?_)
          dsimp only
          rw [evalLin_cons, evalLin_nil, Int.add_zero, H.one_mul, H.mul_one]
        have h3 : chainEq (extendG H (fun _ => bdryQ m₀ hpos 0)
            (chainScale (-1) (extendG H (fun _ => htp 0) (bdryQ m₀ hpos 0))))
            (chainScale (-1) (extendG H (fun _ => chainAdd (psiChain 0 (phi 0)) [(-1, ⟨0, hpos⟩, ())])
              (bdryQ m₀ hpos 0))) := by
          refine chainEq_trans (extendG_scale H _ (-1) _) (chainEq_scale (-1) ?_)
          refine chainEq_trans (hextH_assoc _ _ _) ?_
          intro y u
          rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendG (G := H), evalLin_extendG (G := H)]
          refine evalLin_congr _ _ _ (fun t _ => ?_)
          exact evalLin_eq_of_chainEq _ hhtp_zero
        intro y u
        dsimp only [rhs]
        rw [extendG_append, extendG_append, coeff_add, coeff_add, h1 y u, h2 y u, h3 y u, coeff_scale]
        have hadd_ext : ∀ (a b c : Chain (Fin m₀) Unit),
            coeff (extendG H (fun _ => chainAdd a b) c) y u =
            coeff (extendG H (fun _ => a) c) y u + coeff (extendG H (fun _ => b) c) y u := by
          intro a b c
          rw [coeff_eq_evalLin, coeff_eq_evalLin, coeff_eq_evalLin,
              evalLin_extendG (G := H), evalLin_extendG (G := H), evalLin_extendG (G := H),
              ← evalLin_add]
          refine evalLin_congr c _ _ (fun t _ => evalLin_append _ a b)
        rw [hadd_ext]; simp [coeff]; omega
      have hhomQ : ∀ (q : Chain (Fin m₀) Unit),
          chainEq (chainAdd
            (extendG H (fun _ => bdryQ m₀ hpos 1) (extendZ (sQ m₀ hpos 1) q))
            (extendZ (sQ m₀ hpos 0) (extendG H (fun _ => bdryQ m₀ hpos 0) q))) q := by
        intro q
        induction q with
        | nil => exact chainEq_refl _
        | cons t q ihq =>
          intro y u
          rw [coeff_add]
          have hz : extendZ (sQ m₀ hpos 1) (t :: q) =
              chainAdd (chainScale t.1 (sQ m₀ hpos 1 t.2.1 ())) (extendZ (sQ m₀ hpos 1) q) := rfl
          have hg : extendG H (fun _ => bdryQ m₀ hpos 0) (t :: q) =
              chainAdd (chainScale t.1 (gAct H t.2.1 (bdryQ m₀ hpos 0)))
                (extendG H (fun _ => bdryQ m₀ hpos 0) q) := by
            unfold extendG chainAdd chainScale gAct; simp only [List.flatMap_cons, List.map_map]; rfl
          rw [hz, hg, extendG_append, extendZ_append, coeff_add, coeff_add,
              extendG_scale H _ t.1 _ y u, extendZ_scale _ t.1 _ y u, coeff_scale, coeff_scale]
          have hbase := periodic_homotopy_succ m₀ hm₀ 0 t.2.1 y u
          rw [coeff_add] at hbase
          change coeff (extendG (cycGrp m₀ hpos) (fun _ => bdryQ m₀ hpos 1) (sQ m₀ hpos 1 t.2.1 ())) y u +
            coeff (extendZ (sQ m₀ hpos 0) (gAct (cycGrp m₀ hpos) t.2.1 (bdryQ m₀ hpos 0))) y u = _ at hbase
          have hcons : coeff (t :: q) y u = t.1 * coeff [(1, t.2.1, ())] y u + coeff q y u := by
            have h1 : coeff [(1, t.2.1, ())] y u = if t.2.1 = y ∧ () = u then 1 else 0 := by
              rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
            rw [h1, coeff_eq_evalLin, evalLin_cons, ← coeff_eq_evalLin]
          have hihq := ihq y u
          rw [coeff_add] at hihq
          dsimp only [H] at *
          rw [hcons, ← hbase, Int.mul_add]; omega
      intro y u
      have hq := hhomQ rhs y u
      have hz := extendZ_congr (sQ m₀ hpos 0) hdrhs0 y u
      rw [coeff_add, hz, show coeff (extendZ (sQ m₀ hpos 0) []) y u = 0 from rfl, Int.add_zero] at hq
      rw [coeff_add, hhtp_succ_eq 0]
      change coeff (extendG H (fun _ => bdryQ m₀ hpos 1) (extendZ (sQ m₀ hpos 1) rhs)) y u +
        coeff (extendG H (fun _ => htp 0) (bdryQ m₀ hpos 0)) y u =
        coeff (chainAdd (psiChain 1 (phi 1)) [(-1, ⟨0, hpos⟩, ())]) y u
      rw [hq]
      dsimp only [rhs]
      rw [coeff_add, coeff_scale]; omega
    | succ k ih =>
      let rhs := chainAdd (chainAdd (psiChain (k + 2) (phi (k + 2))) [(-1, ⟨0, hpos⟩, ())])
        (chainScale (-1) (extendG H (fun _ => htp (k + 1)) (bdryQ m₀ hpos (k + 1))))
      have hdrhs0 : chainEq (extendG H (fun _ => bdryQ m₀ hpos (k + 1)) rhs) [] := by
        have h1 : chainEq (extendG H (fun _ => bdryQ m₀ hpos (k + 1)) (psiChain (k + 2) (phi (k + 2))))
            (extendG H (fun _ => psiChain (k + 1) (phi (k + 1))) (bdryQ m₀ hpos (k + 1))) :=
          chainEq_trans (hpsi_bdry (k + 1) (phi (k + 2)))
            (chainEq_trans (hpsiChain_congr (k + 1) (hphi_bdry (k + 1)))
              (hpsiChain_actH (k + 1) (bdryQ m₀ hpos (k + 1)) (phi (k + 1))))
        have h2 : chainEq (extendG H (fun _ => bdryQ m₀ hpos (k + 1)) [(-1, ⟨0, hpos⟩, ())])
            (extendG H (fun _ => [(-1, ⟨0, hpos⟩, ())]) (bdryQ m₀ hpos (k + 1))) := by
          intro y u
          rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendG (G := H), evalLin_extendG (G := H)]
          rw [evalLin_cons, evalLin_nil, Int.add_zero]
          have hmul_eval : ∀ (k : Int) (φ : Fin m₀ → Unit → Int) (c : Chain (Fin m₀) Unit),
              k * evalLin φ c = evalLin (fun g i => k * φ g i) c := by
            intro k φ c; unfold evalLin; rw [← foldl_add_mul_left]
            exact foldl_add_congr c _ _ (fun t _ => by rw [← Int.mul_assoc, Int.mul_comm k t.1, Int.mul_assoc])
          rw [hmul_eval]
          refine evalLin_congr _ _ _ (fun t _ => ?_)
          dsimp only
          rw [evalLin_cons, evalLin_nil, Int.add_zero, H.one_mul, H.mul_one]
        have h3 : chainEq (extendG H (fun _ => bdryQ m₀ hpos (k + 1))
            (extendG H (fun _ => htp (k + 1)) (bdryQ m₀ hpos (k + 1))))
            (extendG H (fun _ => chainAdd (psiChain (k + 1) (phi (k + 1))) [(-1, ⟨0, hpos⟩, ())])
              (bdryQ m₀ hpos (k + 1))) := by
          -- Use `ih` + `bdryQ_bdryQ`!
          have h3a := hextH_assoc (bdryQ m₀ hpos (k + 1)) (htp (k + 1)) (bdryQ m₀ hpos (k + 1))
          have h3b : chainEq (extendG H (fun _ => extendG H (fun _ => htp k) (bdryQ m₀ hpos k))
              (bdryQ m₀ hpos (k + 1))) [] := by
            refine chainEq_trans (chainEq_symm (hextH_assoc (htp k) (bdryQ m₀ hpos k) (bdryQ m₀ hpos (k + 1)))) ?_
            exact extendG_congr H (fun _ => htp k) (bdryQ_bdryQ m₀ hm₀ k)
          intro y u
          rw [h3a y u]
          have hdiff : coeff (extendG H (fun _ => chainAdd (extendG H (fun _ => bdryQ m₀ hpos (k + 1)) (htp (k + 1)))
              (extendG H (fun _ => htp k) (bdryQ m₀ hpos k))) (bdryQ m₀ hpos (k + 1))) y u =
              coeff (extendG H (fun _ => chainAdd (psiChain (k + 1) (phi (k + 1))) [(-1, ⟨0, hpos⟩, ())])
                (bdryQ m₀ hpos (k + 1))) y u := by
            rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendG (G := H), evalLin_extendG (G := H)]
            refine evalLin_congr _ _ _ (fun t _ => ?_)
            exact evalLin_eq_of_chainEq _ ih
          have hadd_ext : ∀ (a b c : Chain (Fin m₀) Unit),
              coeff (extendG H (fun _ => chainAdd a b) c) y u =
              coeff (extendG H (fun _ => a) c) y u + coeff (extendG H (fun _ => b) c) y u := by
            intro a b c
            rw [coeff_eq_evalLin, coeff_eq_evalLin, coeff_eq_evalLin,
                evalLin_extendG (G := H), evalLin_extendG (G := H), evalLin_extendG (G := H),
                ← evalLin_add]
            refine evalLin_congr c _ _ (fun t _ => evalLin_append _ a b)
          rw [hadd_ext, h3b y u, show coeff ([] : Chain (Fin m₀) Unit) y u = 0 from rfl, Int.add_zero] at hdiff
          exact hdiff
        intro y u
        dsimp only [rhs]
        rw [extendG_append, extendG_append, coeff_add, coeff_add, h1 y u, h2 y u,
            extendG_scale H _ (-1) _ y u, coeff_scale, h3 y u]
        have hadd_ext : ∀ (a b c : Chain (Fin m₀) Unit),
            coeff (extendG H (fun _ => chainAdd a b) c) y u =
            coeff (extendG H (fun _ => a) c) y u + coeff (extendG H (fun _ => b) c) y u := by
          intro a b c
          rw [coeff_eq_evalLin, coeff_eq_evalLin, coeff_eq_evalLin,
              evalLin_extendG (G := H), evalLin_extendG (G := H), evalLin_extendG (G := H),
              ← evalLin_add]
          refine evalLin_congr c _ _ (fun t _ => evalLin_append _ a b)
        rw [hadd_ext]; simp [coeff]; omega
      have hhomQ : ∀ (q : Chain (Fin m₀) Unit),
          chainEq (chainAdd
            (extendG H (fun _ => bdryQ m₀ hpos (k + 2)) (extendZ (sQ m₀ hpos (k + 2)) q))
            (extendZ (sQ m₀ hpos (k + 1)) (extendG H (fun _ => bdryQ m₀ hpos (k + 1)) q))) q := by
        intro q
        induction q with
        | nil => exact chainEq_refl _
        | cons t q ihq =>
          intro y u
          rw [coeff_add]
          have hz : extendZ (sQ m₀ hpos (k + 2)) (t :: q) =
              chainAdd (chainScale t.1 (sQ m₀ hpos (k + 2) t.2.1 ()))
                (extendZ (sQ m₀ hpos (k + 2)) q) := rfl
          have hg : extendG H (fun _ => bdryQ m₀ hpos (k + 1)) (t :: q) =
              chainAdd (chainScale t.1 (gAct H t.2.1 (bdryQ m₀ hpos (k + 1))))
                (extendG H (fun _ => bdryQ m₀ hpos (k + 1)) q) := by
            unfold extendG chainAdd chainScale gAct; simp only [List.flatMap_cons, List.map_map]; rfl
          rw [hz, hg, extendG_append, extendZ_append, coeff_add, coeff_add,
              extendG_scale H _ t.1 _ y u, extendZ_scale _ t.1 _ y u, coeff_scale, coeff_scale]
          have hbase := periodic_homotopy_succ m₀ hm₀ (k + 1) t.2.1 y u
          rw [coeff_add] at hbase
          change coeff (extendG (cycGrp m₀ hpos) (fun _ => bdryQ m₀ hpos (k + 2)) (sQ m₀ hpos (k + 2) t.2.1 ())) y u +
            coeff (extendZ (sQ m₀ hpos (k + 1)) (gAct (cycGrp m₀ hpos) t.2.1 (bdryQ m₀ hpos (k + 1)))) y u = _ at hbase
          have hcons : coeff (t :: q) y u = t.1 * coeff [(1, t.2.1, ())] y u + coeff q y u := by
            have h1 : coeff [(1, t.2.1, ())] y u = if t.2.1 = y ∧ () = u then 1 else 0 := by
              rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
            rw [h1, coeff_eq_evalLin, evalLin_cons, ← coeff_eq_evalLin]
          have hihq := ihq y u
          rw [coeff_add] at hihq
          dsimp only [H] at *
          rw [hcons, ← hbase, Int.mul_add]; omega
      intro y u
      have hq := hhomQ rhs y u
      have hz := extendZ_congr (sQ m₀ hpos (k + 1)) hdrhs0 y u
      rw [coeff_add, hz, show coeff (extendZ (sQ m₀ hpos (k + 1)) []) y u = 0 from rfl, Int.add_zero] at hq
      rw [coeff_add, hhtp_succ_eq (k + 1)]
      change coeff (extendG H (fun _ => bdryQ m₀ hpos (k + 2)) (extendZ (sQ m₀ hpos (k + 2)) rhs)) y u +
        coeff (extendG H (fun _ => htp (k + 1)) (bdryQ m₀ hpos (k + 1))) y u =
        coeff (chainAdd (psiChain (k + 2) (phi (k + 2))) [(-1, ⟨0, hpos⟩, ())]) y u
      rw [hq]
      dsimp only [rhs]
      rw [coeff_add, coeff_scale]; omega

  -- 4. Evaluate `hhtp_succ` at odd `k := 2 * N + 1` (so `k + 1 = 2 * N + 2 > N`, `phi (k + 1) = []`)!
  let k := 2 * N + 1
  have hphi_nil : phi (k + 1) = [] := by
    cases h : phi (k + 1) with
    | nil => rfl
    | cons t _ => exact False.elim (hdim (k + 1) (by omega) t.2.2)
  have hmain := hhtp_succ k
  rw [hphi_nil] at hmain
  have haug_eq := augment_eq_of_chainEq hmain
  rw [augment_add, augment_add, augment_extendG, augment_extendG] at haug_eq
  have heven : (k + 1) % 2 = 0 := by omega
  have hodd : k % 2 = 1 := by omega
  have haug1 : evalLin (fun _ _ => augment (bdryQ m₀ hpos (k + 1))) (htp (k + 1)) = 0 := by
    rw [augment_bdryQ_even m₀ hpos heven]
    unfold evalLin
    rw [foldl_add_congr _ _ (fun _ => 0) (fun t _ => Int.mul_zero t.1), foldl_add_zero]
  have haug2 : evalLin (fun _ _ => augment (htp k)) (bdryQ m₀ hpos k) =
      (m₀ : Int) * augment (htp k) := by
    unfold evalLin
    have hmul : (bdryQ m₀ hpos k).foldl (fun acc t => acc + t.1 * augment (htp k)) 0 =
        (bdryQ m₀ hpos k).foldl (fun acc t => acc + augment (htp k) * t.1) 0 :=
      foldl_add_congr _ _ _ (fun t _ => Int.mul_comm t.1 _)
    rw [hmul, foldl_add_mul_left]
    have ha : (bdryQ m₀ hpos k).foldl (fun acc t => acc + t.1) 0 = (m₀ : Int) :=
      augment_bdryQ_odd m₀ hpos hodd
    rw [ha, Int.mul_comm]
  rw [haug1, haug2] at haug_eq
  have hpsi_nil : augment (psiChain (k + 1) []) = 0 := rfl
  have hm1_aug : augment [((-1 : Int), (⟨0, hpos⟩ : Fin m₀), ())] = -1 := rfl
  rw [hpsi_nil, hm1_aug] at haug_eq
  -- Now `0 + m₀ * augment (htp k) = 0 + (-1)`, impossible since `m₀ ≥ 2`!
  have hdiv : (m₀ : Int) * augment (htp k) = -1 := by omega
  have hmod_eq : ((m₀ : Int) * augment (htp k)) % (m₀ : Int) = (-1 : Int) % (m₀ : Int) :=
    congrArg (· % (m₀ : Int)) hdiv
  rw [Int.mul_emod_right] at hmod_eq
  have hm₀_pos : (0 : Int) < (m₀ : Int) := by omega
  have hneg1 : (-1 : Int) % (m₀ : Int) = (m₀ : Int) - 1 := by
    calc (-1 : Int) % (m₀ : Int) = ((m₀ : Int) * (-1) + ((m₀ : Int) - 1)) % (m₀ : Int) := by
          congr 1; omega
      _ = ((m₀ : Int) - 1) % (m₀ : Int) := Int.mul_add_emod_self_left _ _ _
      _ = (m₀ : Int) - 1 := Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-! ## Section 4: Parts 3 & 4 — Trivial Group, Finite Groups & Bar Resolution -/

/-- One-point free `G`-CW-complex for a trivial group `G`. -/
private def trivialCW (G : Grp) (htriv : IsTrivialGrp G) : FreeGCW G where
  cells := fun n => match n with | 0 => Unit | _ + 1 => Empty
  cellDec := fun n => match n with | 0 => inferInstance | _ + 1 => inferInstance
  bdry := fun n e => match n, e with | _, e => Empty.elim e
  eta := [(1, G.one, ())]
  homotopy := fun _ _ _ => []
  aug_eta := rfl
  aug_bdry0 := fun e => Empty.elim e
  bdry_bdry := fun _ e => Empty.elim e
  homotopy_zero := fun g _ => by
    let _ := G.decEq
    have hg : g = G.one := htriv g G.one
    subst hg; exact chainEq_refl _
  homotopy_succ := fun _ _ e => Empty.elim e

private theorem hasFiniteEG_of_trivial (G : Grp) (htriv : IsTrivialGrp G) : HasFiniteEG G := by
  refine ⟨trivialCW G htriv, ⟨⟨fun n => ?_, ⟨0, fun n hn e => ?_⟩⟩, ⟨[G.one], fun x => ?_⟩⟩⟩
  · cases n with
    | zero => exact ⟨[()], fun _ => List.Mem.head _⟩
    | succ _ => exact ⟨[], fun e => Empty.elim e⟩
  · cases n with
    | zero => omega
    | succ _ => exact Empty.elim e
  · rw [htriv x G.one]; exact List.Mem.head _

private theorem trivial_of_finite_torsionFree (G : Grp) (hfin : IsFiniteType G.carrier)
    (htf : IsTorsionFree G) : IsTrivialGrp G := by
  rcases hfin with ⟨L, hL⟩
  have h1 : ∀ g : G.carrier, g = G.one := by
    intro g
    let _ := G.decEq
    -- Pigeonhole on `[g^0, g^1, ..., g^L.length]` of length `L.length + 1`!
    let seq : List G.carrier := (List.range (L.length + 1)).map (gPow G g)
    have hnotnd : ¬ seq.Nodup := by
      intro hnd
      have hle : ∀ (a b : List G.carrier), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
        intro a
        induction a with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons x xs ih =>
          intro b hnd_a hsub
          have hnd' := List.nodup_cons.mp hnd_a
          have hx : x ∈ b := hsub x (List.Mem.head _)
          have hpos : 0 < b.length := List.length_pos_of_mem hx
          have hberase : (b.erase x).length + 1 = b.length := by
            have := List.length_erase_of_mem hx; omega
          have hsub' : ∀ y ∈ xs, y ∈ b.erase x := fun y hy =>
            (List.mem_erase_of_ne (fun h => hnd'.1 (by rw [← h]; exact hy))).mpr (hsub y (List.Mem.tail _ hy))
          have := ih (b.erase x) hnd'.2 hsub'
          simp; omega
      have := hle seq L hnd (fun x _ => hL x)
      simp only [seq, List.length_map, List.length_range] at this
      omega
    have hex : ∃ i j : Nat, i < j ∧ j < L.length + 1 ∧ gPow G g i = gPow G g j := by
      apply Classical.byContradiction
      intro hno
      apply hnotnd
      have hinj : ∀ i j, i < L.length + 1 → j < L.length + 1 → gPow G g i = gPow G g j → i = j := by
        intro i j hi hj heq
        by_cases hij : i = j
        · exact hij
        · exfalso
          by_cases hlt : i < j
          · exact hno ⟨i, j, hlt, hj, heq⟩
          · exact hno ⟨j, i, by omega, hi, heq.symm⟩
      have hnd_map : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < L.length + 1) →
          (l.map (gPow G g)).Nodup := by
        intro l
        induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons a l ih =>
          intro hnd_l hlt_l
          have hnd' := List.nodup_cons.mp hnd_l
          refine List.nodup_cons.mpr ⟨?_, ih hnd'.2 (fun x hx => hlt_l x (List.Mem.tail _ hx))⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
          have hab := hinj b a (hlt_l b (List.Mem.tail _ hb)) (hlt_l a (List.Mem.head _)) hba
          exact hnd'.1 (hab ▸ hb)
      exact hnd_map (List.range (L.length + 1)) List.nodup_range (fun x hx => List.mem_range.mp hx)
    rcases hex with ⟨i, j, hij, _, heq⟩
    have hpow_eq : gPow G g (j - i) = G.one := by
      have hji : i + (j - i) = j := by omega
      rw [← hji, gPow_add] at heq
      have h2 := congrArg (G.mul (G.inv (gPow G g i))) heq
      rw [G.mul_left_inv, ← G.mul_assoc, G.mul_left_inv, G.one_mul] at h2
      exact h2.symm
    by_cases h1 : j - i = 1
    · rw [h1] at hpow_eq; simpa [gPow, G.mul_one] using hpow_eq
    · exact htf g (j - i) (by omega) hpow_eq
  intro x y
  rw [h1 x, h1 y]

private theorem part3_finiteEG_iff (G : Grp) : HasFiniteEG G ↔ IsTrivialGrp G := by
  constructor
  · rintro ⟨E, hFB, hfin⟩
    exact trivial_of_finite_torsionFree G hfin (part2_torsionFree G ⟨E, hFB⟩)
  · exact hasFiniteEG_of_trivial G

/-- Bar resolution `E_bar G` constructed recursively via the canonical contracting homotopy
`s_n(g, l) = (1, 1_G, g :: l)`. -/
private def barCell (G : Grp) (n : Nat) : Type :=
  { l : List G.carrier // l.length = n }

private def barHomotopy (G : Grp) (n : Nat) (g : G.carrier) (e : barCell G n) :
    Chain G.carrier (barCell G (n + 1)) :=
  [(1, G.one, ⟨g :: e.val, by simp [e.property]⟩)]

private def barBdry (G : Grp) : (n : Nat) → barCell G (n + 1) → Chain G.carrier (barCell G n)
  | 0, ⟨g :: _, _⟩ => [(1, g, ⟨[], rfl⟩), (-1, G.one, ⟨[], rfl⟩)]
  | 0, ⟨[], h⟩ => absurd h (by simp)
  | n + 1, ⟨g :: l, h⟩ =>
    let e' : barCell G (n + 1) := ⟨l, by simp at h; exact h⟩
    chainAdd [(1, g, e')] (chainScale (-1) (extendZ (barHomotopy G n) (gAct G g (barBdry G n e'))))
  | _ + 1, ⟨[], h⟩ => absurd h (by simp)

private def barCellDec (G : Grp) (n : Nat) : DecidableEq (barCell G n) := fun ⟨a, _⟩ ⟨b, _⟩ =>
  let _ := G.decEq
  match decEq a b with
  | isTrue h => isTrue (Subtype.ext h)
  | isFalse h => isFalse (fun h' => h (congrArg Subtype.val h'))

private theorem bar_homotopy_succ (G : Grp) (n : Nat) (g : G.carrier) (e : barCell G (n + 1)) :
    @chainEq G.carrier (barCell G (n + 1)) G.decEq (barCellDec G (n + 1))
      (chainAdd (extendG G (barBdry G (n + 1)) (barHomotopy G (n + 1) g e))
        (extendZ (barHomotopy G n) (gAct G g (barBdry G n e))))
      [(1, g, e)] := by
  let _ := G.decEq
  let _ := barCellDec G (n + 1)
  rcases e with ⟨l, hl⟩
  intro x i
  rw [coeff_add]
  have h1 : extendG G (barBdry G (n + 1)) (barHomotopy G (n + 1) g ⟨l, hl⟩) =
      (barBdry G (n + 1) ⟨g :: l, by simp [hl]⟩).map (fun u => (1 * u.1, G.mul G.one u.2.1, u.2.2)) := by
    simp [extendG, barHomotopy]
  rw [h1]
  have hmap : ∀ c : Chain G.carrier (barCell G (n + 1)),
      c.map (fun u => (1 * u.1, G.mul G.one u.2.1, u.2.2)) = c := by
    intro c
    induction c with
    | nil => rfl
    | cons t c ih =>
      rcases t with ⟨a, b, d⟩
      rw [List.map_cons, Int.one_mul, G.one_mul, ih]
  rw [hmap]
  simp only [barBdry]
  rw [coeff_add, coeff_scale]; omega

private theorem bar_bdry_bdry (G : Grp) (n : Nat) (e : barCell G (n + 2)) :
    @chainEq G.carrier (barCell G n) G.decEq (barCellDec G n)
      (extendG G (barBdry G n) (barBdry G (n + 1) e)) [] := by
  let _ := G.decEq
  induction n with
  | zero =>
    rcases e with ⟨l, hl⟩
    cases l with
    | nil => simp at hl
    | cons g₁ rest =>
      cases rest with
      | nil => simp at hl
      | cons g₂ rest' =>
        cases rest' with
        | cons _ _ => simp at hl
        | nil =>
          let _ := barCellDec G 0
          intro x i
          simp only [barBdry, gAct, extendZ, barHomotopy, chainAdd, chainScale, extendG,
            List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.cons_append, List.nil_append,
            G.one_mul, G.mul_one, Int.one_mul, Int.mul_one]
          rw [coeff_eq_evalLin]
          simp only [evalLin_cons, evalLin_nil, Int.add_zero]
          by_cases h1 : G.mul g₁ g₂ = x <;> by_cases h2 : g₁ = x <;> by_cases h3 : G.one = x <;>
            by_cases hi : (⟨[], rfl⟩ : barCell G 0) = i <;>
            simp [h1, h2, h3, hi, coeff] <;> omega
  | succ n ih =>
    rcases e with ⟨l, hl⟩
    cases l with
    | nil => simp at hl
    | cons g rest =>
      let e' : barCell G (n + 2) := ⟨rest, by simp at hl; exact hl⟩
      have hbd : barBdry G (n + 2) ⟨g :: rest, hl⟩ =
          chainAdd [(1, g, e')] (chainScale (-1) (extendZ (barHomotopy G (n + 1)) (gAct G g (barBdry G (n + 1) e')))) := rfl
      rw [hbd, extendG_append]
      -- Use `bar_homotopy_succ` summed over `c := gAct G g (barBdry G (n + 1) e')`!
      let _ := barCellDec G n
      let _ := barCellDec G (n + 1)
      have hhom_sum : ∀ (c : Chain G.carrier (barCell G (n + 1))),
          @chainEq G.carrier (barCell G (n + 1)) G.decEq (barCellDec G (n + 1))
            (chainAdd (extendG G (barBdry G (n + 1)) (extendZ (barHomotopy G (n + 1)) c))
              (extendZ (barHomotopy G n) (extendG G (barBdry G n) c))) c := by
        intro c
        induction c with
        | nil => exact chainEq_refl _
        | cons t c ihc =>
          intro x i
          rw [coeff_add]
          have hz : extendZ (barHomotopy G (n + 1)) (t :: c) =
              chainAdd (chainScale t.1 (barHomotopy G (n + 1) t.2.1 t.2.2))
                (extendZ (barHomotopy G (n + 1)) c) := rfl
          have hg : extendG G (barBdry G n) (t :: c) =
              chainAdd (chainScale t.1 (gAct G t.2.1 (barBdry G n t.2.2)))
                (extendG G (barBdry G n) c) := by
            unfold extendG chainAdd chainScale gAct; simp only [List.flatMap_cons, List.map_map]; rfl
          rw [hz, hg, extendG_append, extendZ_append, coeff_add, coeff_add,
              extendG_scale G _ t.1 _ x i, extendZ_scale _ t.1 _ x i, coeff_scale, coeff_scale]
          have hbase := bar_homotopy_succ G n t.2.1 t.2.2 x i
          rw [coeff_add] at hbase
          have hcons : coeff (t :: c) x i = t.1 * coeff [(1, t.2.1, t.2.2)] x i + coeff c x i := by
            rw [coeff_eq_evalLin, evalLin_cons, ← coeff_eq_evalLin]
            rw [coeff_eq_evalLin (c := [(1, t.2.1, t.2.2)]), evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
          have hihc := ihc x i
          rw [coeff_add] at hihc
          rw [hcons, ← hbase, Int.mul_add]; omega
      have hzero_c : @chainEq G.carrier (barCell G n) G.decEq (barCellDec G n)
          (extendG G (barBdry G n) (gAct G g (barBdry G (n + 1) e'))) [] := by
        have h1 := extendG_gAct G (barBdry G n) g (barBdry G (n + 1) e')
        refine chainEq_trans h1 ?_
        intro x i
        rw [coeff_eq_evalLin, evalLin_gAct, evalLin_eq_of_chainEq _ (ih e')]
        rfl
      have hsz0 := extendZ_congr (barHomotopy G n) hzero_c
      have hmid := hhom_sum (gAct G g (barBdry G (n + 1) e'))
      intro x i
      rw [coeff_add, extendG_scale G _ (-1) _ x i, coeff_scale]
      have hm := hmid x i
      rw [coeff_add, hsz0 x i] at hm
      change coeff (extendG G (barBdry G (n + 1)) (extendZ (barHomotopy G (n + 1)) (gAct G g (barBdry G (n + 1) e')))) x i + 0 = _ at hm
      rw [Int.add_zero] at hm
      rw [hm]
      have hleft : extendG G (barBdry G (n + 1)) [(1, g, e')] =
          (gAct G g (barBdry G (n + 1) e')).map (fun u => (1 * u.1, u.2.1, u.2.2)) := by
        unfold extendG gAct; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]; rfl
      have hmap1 : ∀ c : Chain G.carrier (barCell G (n + 1)),
          c.map (fun u => (1 * u.1, u.2.1, u.2.2)) = c := by
        intro c; induction c with | nil => rfl | cons t c ih => rcases t with ⟨a, b, d⟩; rw [List.map_cons, Int.one_mul, ih]
      rw [hleft, hmap1]; simp [coeff]; omega

private def barCW (G : Grp) : FreeGCW G where
  cells := barCell G
  cellDec := barCellDec G
  bdry := barBdry G
  eta := [(1, G.one, ⟨[], rfl⟩)]
  homotopy := barHomotopy G
  aug_eta := rfl
  aug_bdry0 := fun ⟨l, hl⟩ => by
    cases l with
    | nil => simp at hl
    | cons _ _ => rfl
  bdry_bdry := bar_bdry_bdry G
  homotopy_zero := fun g ⟨l, hl⟩ => by
    cases l with
    | cons _ _ => simp at hl
    | nil =>
      let _ := G.decEq
      let _ := barCellDec G 0
      intro x i
      simp only [barHomotopy, barBdry, extendG, chainAdd, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        G.one_mul, Int.one_mul]
      rw [coeff_eq_evalLin, coeff_eq_evalLin]
      simp only [evalLin_cons, evalLin_nil, Int.add_zero]
      by_cases h1 : g = x <;> by_cases h2 : G.one = x <;> by_cases hi : (⟨[], rfl⟩ : barCell G 0) = i <;>
        simp [h1, h2, hi] <;> omega
  homotopy_succ := bar_homotopy_succ G

private theorem part4_finite_hasFiniteTypeBG (G : Grp) (hfin : IsFiniteType G.carrier) :
    HasFiniteTypeBG G := by
  rcases hfin with ⟨L, hL⟩
  refine ⟨barCW G, fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨[⟨[], rfl⟩], fun ⟨l, hl⟩ => ?_⟩
    cases l with
    | nil => exact List.Mem.head _
    | cons _ _ => simp at hl
  | succ n ih =>
    rcases ih with ⟨Ln, hLn⟩
    refine ⟨L.flatMap (fun g => Ln.map (fun e : barCell G n => (⟨g :: e.val, by simp [e.property]⟩ : barCell G (n + 1)))), fun ⟨l, hl⟩ => ?_⟩
    cases l with
    | nil => simp at hl
    | cons g rest =>
      have hrest : rest.length = n := by simp at hl; exact hl
      exact List.mem_flatMap.mpr ⟨g, hL g, List.mem_map.mpr ⟨⟨rest, hrest⟩, hLn ⟨rest, hrest⟩, rfl⟩⟩

private theorem part4_finite_hasFiniteBG_iff (G : Grp) (hfin : IsFiniteType G.carrier) :
    HasFiniteBG G ↔ IsTrivialGrp G := by
  constructor
  · intro hFB
    exact (part3_finiteEG_iff G).mp (let ⟨E, hE⟩ := hFB; ⟨E, hE, hfin⟩)
  · intro htriv
    exact let ⟨E, hFB, _⟩ := hasFiniteEG_of_trivial G htriv; ⟨E, hFB⟩

/-! ## Section 5: Part 5 — Product Closure (`EG₁ ⊗ EG₂`) -/

private abbrev prodCell {G₁ G₂ : Grp} (E₁ : FreeGCW G₁) (E₂ : FreeGCW G₂) (n : Nat) : Type :=
  Σ p : Fin (n + 1), E₁.cells p.val × E₂.cells (n - p.val)

private def prodCellDec {G₁ G₂ : Grp} (E₁ : FreeGCW G₁) (E₂ : FreeGCW G₂) (n : Nat) :
    DecidableEq (prodCell E₁ E₂ n) := fun ⟨p₁, a₁, b₁⟩ ⟨p₂, a₂, b₂⟩ =>
  if hp : p₁ = p₂ then by
    subst hp
    cases E₁.cellDec p₁.val a₁ a₂ with
    | isFalse ha => exact isFalse (fun h => ha (by cases h; rfl))
    | isTrue ha =>
      cases E₂.cellDec (n - p₁.val) b₁ b₂ with
      | isFalse hb => exact isFalse (fun h => hb (by cases h; rfl))
      | isTrue hb => exact isTrue (by subst ha; subst hb; rfl)
  else isFalse (fun h => hp (by cases h; rfl))

private def signPow (p : Nat) : Int :=
  if p % 2 = 0 then 1 else -1

private theorem signPow_succ (p : Nat) : signPow (p + 1) = -signPow p := by
  unfold signPow; have : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases this with h | h <;> simp [Nat.add_mod, h]

private def tensorChain {G₁ G₂ I₁ I₂ : Type} (c₁ : Chain G₁ I₁) (c₂ : Chain G₂ I₂) :
    Chain (G₁ × G₂) (I₁ × I₂) :=
  c₁.flatMap fun t₁ => c₂.map fun t₂ => (t₁.1 * t₂.1, (t₁.2.1, t₂.2.1), (t₁.2.2, t₂.2.2))

private def liftProd {G₁ G₂ : Grp} {E₁ : FreeGCW G₁} {E₂ : FreeGCW G₂} {n : Nat}
    (p : Fin (n + 1)) (c : Chain (G₁.carrier × G₂.carrier) (E₁.cells p.val × E₂.cells (n - p.val))) :
    Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n) :=
  c.map fun t => (t.1, t.2.1, ⟨p, t.2.2⟩)

private def prodBdry {G₁ G₂ : Grp} (E₁ : FreeGCW G₁) (E₂ : FreeGCW G₂) (n : Nat)
    (e : prodCell E₁ E₂ (n + 1)) : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n) :=
  match e with
  | ⟨p, (a, b)⟩ =>
    let leftTerm : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n) :=
      match hp : p.val with
      | 0 => []
      | p' + 1 =>
        let pFin : Fin (n + 1) := ⟨p', by omega⟩
        let a' : E₁.cells (p' + 1) := (by omega : p.val = p' + 1) ▸ a
        let b' : E₂.cells (n - p') := (by omega : n + 1 - p.val = n - p') ▸ b
        liftProd pFin (tensorChain (E₁.bdry p' a') [(1, G₂.one, b')])
    let rightTerm : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n) :=
      if hq : p.val ≤ n then
        let pFin : Fin (n + 1) := ⟨p.val, by omega⟩
        let b' : E₂.cells ((n - p.val) + 1) := (by omega : n + 1 - p.val = (n - p.val) + 1) ▸ b
        chainScale (signPow p.val)
          (liftProd pFin (tensorChain [(1, G₁.one, a)] (E₂.bdry (n - p.val) b')))
      else []
    chainAdd leftTerm rightTerm

private def prodEta {G₁ G₂ : Grp} (E₁ : FreeGCW G₁) (E₂ : FreeGCW G₂) :
    Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ 0) :=
  liftProd ⟨0, Nat.zero_lt_one⟩ (tensorChain E₁.eta E₂.eta)

private def prodHomotopy {G₁ G₂ : Grp} (E₁ : FreeGCW G₁) (E₂ : FreeGCW G₂) (n : Nat)
    (g : (prodGrp G₁ G₂).carrier) (e : prodCell E₁ E₂ n) :
    Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ (n + 1)) :=
  match e with
  | ⟨p, (a, b)⟩ =>
    let pSucc : Fin (n + 2) := ⟨p.val + 1, by omega⟩
    let b' : E₂.cells (n + 1 - (p.val + 1)) := (by omega : n - p.val = n + 1 - (p.val + 1)) ▸ b
    let term1 := liftProd pSucc (tensorChain (E₁.homotopy p.val g.1 a) [(1, g.2, b')])
    let term2 :=
      match hp : p.val with
      | 0 =>
        let p0 : Fin (n + 2) := ⟨0, Nat.zero_lt_succ _⟩
        let b0 : E₂.cells n := (by omega : n - p.val = n) ▸ b
        liftProd p0 (tensorChain E₁.eta (E₂.homotopy n g.2 b0))
      | _ + 1 => []
    chainAdd term1 term2

private theorem sigma_fst_eq {α : Type} {β : α → Type} {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂}
    (h : (⟨a₁, b₁⟩ : Sigma β) = ⟨a₂, b₂⟩) : a₁ = a₂ :=
  congrArg Sigma.fst h

private theorem sigma_snd_eq {α : Type} {β : α → Type} {a : α} {b₁ b₂ : β a}
    (h : (⟨a, b₁⟩ : Sigma β) = ⟨a, b₂⟩) : b₁ = b₂ := by
  cases h; rfl

private theorem coeff_liftProd {G₁ G₂ : Grp} {E₁ : FreeGCW G₁} {E₂ : FreeGCW G₂} {n : Nat}
    (p q : Fin (n + 1)) (c : Chain (G₁.carrier × G₂.carrier) (E₁.cells p.val × E₂.cells (n - p.val)))
    (g : (prodGrp G₁ G₂).carrier) (a : E₁.cells q.val) (b : E₂.cells (n - q.val)) :
    @coeff (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n)
      (prodGrp G₁ G₂).decEq (prodCellDec E₁ E₂ n)
      (liftProd p c) g ⟨q, (a, b)⟩ =
    if hpq : p = q then
      @coeff (G₁.carrier × G₂.carrier) (E₁.cells p.val × E₂.cells (n - p.val))
        (@instDecidableEqProd _ _ G₁.decEq G₂.decEq)
        (@instDecidableEqProd _ _ (E₁.cellDec p.val) (E₂.cellDec (n - p.val)))
        c (g.1, g.2) (hpq ▸ a, hpq ▸ b)
    else 0 := by
  let _ : DecidableEq (prodGrp G₁ G₂).carrier := (prodGrp G₁ G₂).decEq
  let _ := G₁.decEq
  let _ := G₂.decEq
  let _ := prodCellDec E₁ E₂ n
  rw [@coeff_eq_evalLin (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n) (prodGrp G₁ G₂).decEq (prodCellDec E₁ E₂ n)]
  unfold liftProd evalLin
  rw [foldl_add_map]
  by_cases hpq : p = q
  · subst hpq
    let _ := E₁.cellDec p.val
    let _ := E₂.cellDec (n - p.val)
    simp only [dite_true]
    have hcrhs := @coeff_eq_evalLin (G₁.carrier × G₂.carrier) (E₁.cells p.val × E₂.cells (n - p.val))
      (@instDecidableEqProd _ _ G₁.decEq G₂.decEq) (@instDecidableEqProd _ _ (E₁.cellDec p.val) (E₂.cellDec (n - p.val)))
      c (g.1, g.2) (a, b)
    refine Eq.trans ?_ hcrhs.symm
    unfold evalLin
    refine foldl_add_congr c _ _ (fun t _ => ?_)
    have hiff : (⟨p, t.2.2⟩ : prodCell E₁ E₂ n) = ⟨p, (a, b)⟩ ↔ t.2.2 = (a, b) :=
      ⟨fun h => sigma_snd_eq h, fun h => by rw [h]⟩
    have hgiff : (t.2.1 : (prodGrp G₁ G₂).carrier) = g ↔ t.2.1 = (g.1, g.2) := Iff.rfl
    dsimp only
    by_cases h1 : t.2.1 = (g.1, g.2)
    · by_cases h2 : t.2.2 = (a, b)
      · rw [if_pos ⟨hgiff.mpr h1, hiff.mpr h2⟩, if_pos ⟨h1, h2⟩]
      · rw [if_neg (fun h => h2 (hiff.mp h.2)), if_neg (fun h => h2 h.2)]
    · rw [if_neg (fun h => h1 (hgiff.mp h.1)), if_neg (fun h => h1 h.1)]
  · simp only [hpq, dite_false]
    have h0 : c.foldl (fun acc t => acc + t.1 * if t.2.1 = g ∧ (⟨p, t.2.2⟩ : prodCell E₁ E₂ n) = ⟨q, (a, b)⟩ then 1 else 0) 0 = 0 := by
      rw [foldl_add_congr c _ (fun _ => 0) (fun t _ => by
        have hne : (⟨p, t.2.2⟩ : prodCell E₁ E₂ n) ≠ ⟨q, (a, b)⟩ := fun h => hpq (sigma_fst_eq h)
        simp [hne]), foldl_add_zero]
    exact h0

private theorem coeff_tensorChain {G₁ G₂ I₁ I₂ : Type}
    [DecidableEq G₁] [DecidableEq G₂] [DecidableEq I₁] [DecidableEq I₂]
    (c₁ : Chain G₁ I₁) (c₂ : Chain G₂ I₂) (g₁ : G₁) (g₂ : G₂) (i₁ : I₁) (i₂ : I₂) :
    coeff (tensorChain c₁ c₂) (g₁, g₂) (i₁, i₂) = coeff c₁ g₁ i₁ * coeff c₂ g₂ i₂ := by
  rw [coeff_eq_evalLin, coeff_eq_evalLin, coeff_eq_evalLin]
  unfold tensorChain evalLin
  rw [foldl_add_flatMap]
  have h1 : c₁.foldl (fun acc t₁ => acc +
      (c₂.map fun t₂ => (t₁.1 * t₂.1, (t₁.2.1, t₂.2.1), (t₁.2.2, t₂.2.2))).foldl
        (fun acc' y => acc' + y.1 * if y.2.1 = (g₁, g₂) ∧ y.2.2 = (i₁, i₂) then 1 else 0) 0) 0 =
      c₁.foldl (fun acc t₁ => acc +
        (t₁.1 * if t₁.2.1 = g₁ ∧ t₁.2.2 = i₁ then 1 else 0) *
        c₂.foldl (fun acc' t₂ => acc' + t₂.1 * if t₂.2.1 = g₂ ∧ t₂.2.2 = i₂ then 1 else 0) 0) 0 := by
    refine foldl_add_congr c₁ _ _ (fun t₁ _ => ?_)
    rw [foldl_add_map, ← foldl_add_mul_left]
    refine foldl_add_congr c₂ _ _ (fun t₂ _ => ?_)
    by_cases h1 : t₁.2.1 = g₁ ∧ t₁.2.2 = i₁ <;> by_cases h2 : t₂.2.1 = g₂ ∧ t₂.2.2 = i₂
    · simp [h1.1, h1.2, h2.1, h2.2]
    · have hne : ¬((t₁.2.1, t₂.2.1) = (g₁, g₂) ∧ (t₁.2.2, t₂.2.2) = (i₁, i₂)) := fun ⟨ha, hb⟩ =>
        h2 ⟨congrArg Prod.snd ha, congrArg Prod.snd hb⟩
      rw [if_neg hne, if_pos h1, if_neg h2]; simp
    · have hne : ¬((t₁.2.1, t₂.2.1) = (g₁, g₂) ∧ (t₁.2.2, t₂.2.2) = (i₁, i₂)) := fun ⟨ha, hb⟩ =>
        h1 ⟨congrArg Prod.fst ha, congrArg Prod.fst hb⟩
      rw [if_neg hne, if_neg h1, if_pos h2]; simp
    · have hne : ¬((t₁.2.1, t₂.2.1) = (g₁, g₂) ∧ (t₁.2.2, t₂.2.2) = (i₁, i₂)) := fun ⟨ha, hb⟩ =>
        h1 ⟨congrArg Prod.fst ha, congrArg Prod.fst hb⟩
      rw [if_neg hne, if_neg h1, if_neg h2]; simp
  rw [h1]
  have hmul : ∀ (l : List (Int × G₁ × I₁)) (f : Int × G₁ × I₁ → Int) (K : Int),
      l.foldl (fun acc t => acc + f t * K) 0 = l.foldl (fun acc t => acc + f t) 0 * K := by
    intro l f K
    have := foldl_add_mul_left l K f
    rw [Int.mul_comm] at this
    rw [← this]
    exact foldl_add_congr l _ _ (fun t _ => Int.mul_comm _ _)
  exact hmul c₁ _ _

private theorem evalLin_liftProd {G₁ G₂ : Grp} {E₁ : FreeGCW G₁} {E₂ : FreeGCW G₂} {n : Nat}
    (p : Fin (n + 1)) (c : Chain (G₁.carrier × G₂.carrier) (E₁.cells p.val × E₂.cells (n - p.val)))
    (φ : (prodGrp G₁ G₂).carrier → prodCell E₁ E₂ n → Int) :
    evalLin φ (liftProd p c) = evalLin (fun g ab => φ g ⟨p, ab⟩) c := by
  unfold evalLin liftProd; exact foldl_add_map c _ _

private theorem evalLin_tensorChain {G₁ G₂ I₁ I₂ : Type}
    (c₁ : Chain G₁ I₁) (c₂ : Chain G₂ I₂) (φ₁ : G₁ → I₁ → Int) (φ₂ : G₂ → I₂ → Int) :
    evalLin (fun g ab => φ₁ g.1 ab.1 * φ₂ g.2 ab.2) (tensorChain c₁ c₂) =
    evalLin φ₁ c₁ * evalLin φ₂ c₂ := by
  unfold evalLin tensorChain
  rw [foldl_add_flatMap]
  have h1 : c₁.foldl (fun acc t₁ => acc +
      (c₂.map fun t₂ => (t₁.1 * t₂.1, (t₁.2.1, t₂.2.1), (t₁.2.2, t₂.2.2))).foldl
        (fun acc' y => acc' + y.1 * (φ₁ y.2.1.1 y.2.2.1 * φ₂ y.2.1.2 y.2.2.2)) 0) 0 =
      c₁.foldl (fun acc t₁ => acc +
        (t₁.1 * φ₁ t₁.2.1 t₁.2.2) * c₂.foldl (fun acc' t₂ => acc' + t₂.1 * φ₂ t₂.2.1 t₂.2.2) 0) 0 := by
    refine foldl_add_congr c₁ _ _ (fun t₁ _ => ?_)
    rw [foldl_add_map, ← foldl_add_mul_left]
    refine foldl_add_congr c₂ _ _ (fun t₂ _ => ?_)
    have : t₁.1 * t₂.1 * (φ₁ t₁.2.1 t₁.2.2 * φ₂ t₂.2.1 t₂.2.2) =
        t₁.1 * φ₁ t₁.2.1 t₁.2.2 * (t₂.1 * φ₂ t₂.2.1 t₂.2.2) := by
      rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc t₂.1, Int.mul_comm t₂.1 (φ₁ _ _), Int.mul_assoc]
    exact this
  rw [h1]
  have hmul : ∀ (l : List (Int × G₁ × I₁)) (f : Int × G₁ × I₁ → Int) (K : Int),
      l.foldl (fun acc t => acc + f t * K) 0 = l.foldl (fun acc t => acc + f t) 0 * K := by
    intro l f K
    have := foldl_add_mul_left l K f
    rw [Int.mul_comm] at this
    rw [← this]
    exact foldl_add_congr l _ _ (fun t _ => Int.mul_comm _ _)
  exact hmul c₁ _ _

private theorem augment_tensorChain {G₁ G₂ I₁ I₂ : Type} (c₁ : Chain G₁ I₁) (c₂ : Chain G₂ I₂) :
    augment (tensorChain c₁ c₂) = augment c₁ * augment c₂ := by
  rw [augment_eq_evalLin, augment_eq_evalLin, augment_eq_evalLin]
  exact evalLin_tensorChain c₁ c₂ (fun _ _ => 1) (fun _ _ => 1)

private theorem prod_extendG_lift_tensor {G₁ G₂ : Grp} (E₁ : FreeGCW G₁) (E₂ : FreeGCW G₂)
    (n : Nat) (p : Fin (n + 2))
    (c₁ : Chain G₁.carrier (E₁.cells p.val)) (c₂ : Chain G₂.carrier (E₂.cells (n + 1 - p.val))) :
    @chainEq (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n)
      (prodGrp G₁ G₂).decEq (prodCellDec E₁ E₂ n)
      (extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ n) (liftProd p (tensorChain c₁ c₂)))
      (chainAdd
        (match hp : p.val with
         | 0 => []
         | p' + 1 =>
           let pFin : Fin (n + 1) := ⟨p', by omega⟩
           let c₁' : Chain G₁.carrier (E₁.cells (p' + 1)) := (by omega : p.val = p' + 1) ▸ c₁
           let c₂' : Chain G₂.carrier (E₂.cells (n - p')) := (by omega : n + 1 - p.val = n - p') ▸ c₂
           liftProd pFin (tensorChain (extendG G₁ (E₁.bdry p') c₁') c₂'))
        (if hq : p.val ≤ n then
           let pFin : Fin (n + 1) := ⟨p.val, by omega⟩
           let c₂' : Chain G₂.carrier (E₂.cells ((n - p.val) + 1)) :=
             (by omega : n + 1 - p.val = (n - p.val) + 1) ▸ c₂
           chainScale (signPow p.val) (liftProd pFin (tensorChain c₁ (extendG G₂ (E₂.bdry (n - p.val)) c₂')))
         else [])) := by
  let _ : DecidableEq (prodGrp G₁ G₂).carrier := (prodGrp G₁ G₂).decEq
  let _ := G₁.decEq
  let _ := G₂.decEq
  let _ := prodCellDec E₁ E₂ n
  intro g ⟨q, (a, b)⟩
  let _ := E₁.cellDec q.val
  let _ := E₂.cellDec (n - q.val)
  have hlhs : @coeff (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n) (prodGrp G₁ G₂).decEq (prodCellDec E₁ E₂ n)
      (extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ n) (liftProd p (tensorChain c₁ c₂))) g ⟨q, (a, b)⟩ =
      evalLin (fun x ab => evalLin (fun (y : (prodGrp G₁ G₂).carrier) u => if (G₁.mul x.1 y.1, G₂.mul x.2 y.2) = (g.1, g.2) ∧ u = ⟨q, (a, b)⟩ then 1 else 0) (prodBdry E₁ E₂ n ⟨p, ab⟩)) (tensorChain c₁ c₂) := by
    rw [@coeff_eq_evalLin (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n) (prodGrp G₁ G₂).decEq (prodCellDec E₁ E₂ n)]
    have hext := evalLin_extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ n)
      (fun (y : (prodGrp G₁ G₂).carrier) u => if y = g ∧ u = ⟨q, (a, b)⟩ then 1 else 0)
      (liftProd p (tensorChain c₁ c₂))
    exact hext.trans (evalLin_liftProd p (tensorChain c₁ c₂) _)
  rw [hlhs, coeff_add]
  have hinner : ∀ (x : G₁.carrier × G₂.carrier) (ab : E₁.cells p.val × E₂.cells (n + 1 - p.val)),
      evalLin (fun (y : (prodGrp G₁ G₂).carrier) u => if (G₁.mul x.1 y.1, G₂.mul x.2 y.2) = (g.1, g.2) ∧ u = ⟨q, (a, b)⟩ then 1 else 0)
        (prodBdry E₁ E₂ n ⟨p, ab⟩) =
      (match hp : p.val with
       | 0 => 0
       | p' + 1 =>
         if hqp : q.val = p' then
           let _ := E₁.cellDec p'
           let _ := E₂.cellDec (n - p')
           evalLin (fun y₁ a₁ => if G₁.mul x.1 y₁ = g.1 ∧ a₁ = (hqp ▸ a) then 1 else 0) (E₁.bdry p' ((by omega : p.val = p' + 1) ▸ ab.1)) *
           (if x.2 = g.2 ∧ ((by omega : n + 1 - p.val = n - p') ▸ ab.2) = ((by omega : n - q.val = n - p') ▸ b) then 1 else 0)
         else 0) +
      (if hle : p.val ≤ n then
         if hqp : q.val = p.val then
           let _ := E₁.cellDec p.val
           let _ := E₂.cellDec (n - p.val)
           signPow p.val *
           (if x.1 = g.1 ∧ ab.1 = (hqp ▸ a) then 1 else 0) *
           evalLin (fun y₂ b₂ => if G₂.mul x.2 y₂ = g.2 ∧ b₂ = ((by omega : n - q.val = n - p.val) ▸ b) then 1 else 0)
             (E₂.bdry (n - p.val) ((by omega : n + 1 - p.val = (n - p.val) + 1) ▸ ab.2))
         else 0
       else 0) := by
    intro x ⟨a₀, b₀⟩
    dsimp only [prodBdry, chainAdd]
    rw [evalLin_append]
    congr 1
    · rcases p with ⟨pv, hpv⟩
      cases pv with
      | zero => rfl
      | succ p' =>
        simp only [evalLin_liftProd]
        by_cases hqp : q.val = p'
        · have hqeq : q = ⟨p', Nat.lt_of_succ_lt_succ hpv⟩ := Fin.ext hqp
          subst hqeq
          simp only [dite_true]
          let _ := E₁.cellDec p'
          let _ := E₂.cellDec (n - p')
          have hc : evalLin (fun y uv =>
              if (G₁.mul x.1 y.1, G₂.mul x.2 y.2) = (g.1, g.2) ∧
                (⟨⟨p', Nat.lt_of_succ_lt_succ hpv⟩, uv⟩ : prodCell E₁ E₂ n) = ⟨⟨p', Nat.lt_of_succ_lt_succ hpv⟩, (a, b)⟩ then 1 else 0)
              (tensorChain (E₁.bdry p' a₀) [(1, G₂.one, ((by omega : n + 1 - (p' + 1) = n - p') ▸ b₀))]) =
              evalLin (fun y uv =>
                (if G₁.mul x.1 y.1 = g.1 ∧ uv.1 = a then 1 else 0) *
                (if G₂.mul x.2 y.2 = g.2 ∧ uv.2 = b then 1 else 0))
              (tensorChain (E₁.bdry p' a₀) [(1, G₂.one, ((by omega : n + 1 - (p' + 1) = n - p') ▸ b₀))]) := by
            refine evalLin_congr _ _ _ (fun t _ => ?_)
            have hiff : ((G₁.mul x.1 t.2.1.1, G₂.mul x.2 t.2.1.2) = (g.1, g.2) ∧
                (⟨⟨p', Nat.lt_of_succ_lt_succ hpv⟩, t.2.2⟩ : prodCell E₁ E₂ n) = ⟨⟨p', Nat.lt_of_succ_lt_succ hpv⟩, (a, b)⟩) ↔
                (G₁.mul x.1 t.2.1.1 = g.1 ∧ t.2.2.1 = a) ∧ (G₂.mul x.2 t.2.1.2 = g.2 ∧ t.2.2.2 = b) := by
              constructor
              · rintro ⟨h1, h2⟩
                have h2' : t.2.2 = (a, b) := sigma_snd_eq h2
                exact ⟨⟨congrArg Prod.fst h1, congrArg Prod.fst h2'⟩,
                       ⟨congrArg Prod.snd h1, congrArg Prod.snd h2'⟩⟩
              · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
                exact ⟨Prod.ext h1 h3, congrArg (Sigma.mk _) (Prod.ext h2 h4)⟩
            by_cases ha1 : G₁.mul x.1 t.2.1.1 = g.1 ∧ t.2.2.1 = a
            · by_cases hb1 : G₂.mul x.2 t.2.1.2 = g.2 ∧ t.2.2.2 = b
              · rw [if_pos (hiff.mpr ⟨ha1, hb1⟩), if_pos ha1, if_pos hb1]; rfl
              · rw [if_neg (fun h => hb1 (hiff.mp h).2), if_pos ha1, if_neg hb1]; rfl
            · rw [if_neg (fun h => ha1 (hiff.mp h).1), if_neg ha1, Int.zero_mul]
          refine hc.trans ?_
          rw [evalLin_tensorChain _ _ (fun y₁ a₁ => if G₁.mul x.1 y₁ = g.1 ∧ a₁ = a then 1 else 0) (fun y₂ b₂ => if G₂.mul x.2 y₂ = g.2 ∧ b₂ = b then 1 else 0)]
          simp only [evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul, G₂.mul_one]
        · simp only [hqp, dite_false]
          unfold evalLin
          refine (foldl_add_congr _ _ (fun _ => 0) (fun t _ => ?_)).trans (foldl_add_zero _)
          have hne : (⟨⟨p', Nat.lt_of_succ_lt_succ hpv⟩, t.2.2⟩ : prodCell E₁ E₂ n) ≠ ⟨q, (a, b)⟩ :=
            fun h => hqp (congrArg Fin.val (sigma_fst_eq h)).symm
          exact (congrArg (t.1 * ·) (if_neg (fun h => hne h.2))).trans (Int.mul_zero _)
    · by_cases hle : p.val ≤ n
      · simp only [hle, dite_true, evalLin_scale, evalLin_liftProd]
        by_cases hqp : q.val = p.val
        · have hqeq : q = ⟨p.val, Nat.lt_succ_of_le hle⟩ := Fin.ext hqp
          subst hqeq
          simp only [dite_true]
          let _ := E₁.cellDec p.val
          let _ := E₂.cellDec (n - p.val)
          have hc : evalLin (fun y uv =>
              if (G₁.mul x.1 y.1, G₂.mul x.2 y.2) = (g.1, g.2) ∧
                (⟨⟨p.val, Nat.lt_succ_of_le hle⟩, uv⟩ : prodCell E₁ E₂ n) = ⟨⟨p.val, Nat.lt_succ_of_le hle⟩, (a, b)⟩ then 1 else 0)
              (tensorChain [(1, G₁.one, a₀)] (E₂.bdry (n - p.val) ((by omega : n + 1 - p.val = (n - p.val) + 1) ▸ b₀))) =
              evalLin (fun y uv =>
                (if G₁.mul x.1 y.1 = g.1 ∧ uv.1 = a then 1 else 0) *
                (if G₂.mul x.2 y.2 = g.2 ∧ uv.2 = b then 1 else 0))
              (tensorChain [(1, G₁.one, a₀)] (E₂.bdry (n - p.val) ((by omega : n + 1 - p.val = (n - p.val) + 1) ▸ b₀))) := by
            refine evalLin_congr _ _ _ (fun t _ => ?_)
            have hiff : ((G₁.mul x.1 t.2.1.1, G₂.mul x.2 t.2.1.2) = (g.1, g.2) ∧
                (⟨⟨p.val, Nat.lt_succ_of_le hle⟩, t.2.2⟩ : prodCell E₁ E₂ n) = ⟨⟨p.val, Nat.lt_succ_of_le hle⟩, (a, b)⟩) ↔
                (G₁.mul x.1 t.2.1.1 = g.1 ∧ t.2.2.1 = a) ∧ (G₂.mul x.2 t.2.1.2 = g.2 ∧ t.2.2.2 = b) := by
              constructor
              · rintro ⟨h1, h2⟩
                have h2' : t.2.2 = (a, b) := sigma_snd_eq h2
                exact ⟨⟨congrArg Prod.fst h1, congrArg Prod.fst h2'⟩,
                       ⟨congrArg Prod.snd h1, congrArg Prod.snd h2'⟩⟩
              · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
                exact ⟨Prod.ext h1 h3, congrArg (Sigma.mk _) (Prod.ext h2 h4)⟩
            by_cases ha1 : G₁.mul x.1 t.2.1.1 = g.1 ∧ t.2.2.1 = a
            · by_cases hb1 : G₂.mul x.2 t.2.1.2 = g.2 ∧ t.2.2.2 = b
              · rw [if_pos (hiff.mpr ⟨ha1, hb1⟩), if_pos ha1, if_pos hb1]; rfl
              · rw [if_neg (fun h => hb1 (hiff.mp h).2), if_pos ha1, if_neg hb1]; rfl
            · rw [if_neg (fun h => ha1 (hiff.mp h).1), if_neg ha1, Int.zero_mul]
          refine (congrArg (signPow p.val * ·) hc).trans ?_
          rw [evalLin_tensorChain _ _ (fun y₁ a₁ => if G₁.mul x.1 y₁ = g.1 ∧ a₁ = a then 1 else 0) (fun y₂ b₂ => if G₂.mul x.2 y₂ = g.2 ∧ b₂ = b then 1 else 0)]
          simp only [evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul, G₁.mul_one, Int.mul_assoc]
        · simp only [hqp, dite_false]
          unfold evalLin
          have h0 : List.foldl (fun acc t => acc + t.1 * if (G₁.mul x.1 t.2.1.1, G₂.mul x.2 t.2.1.2) = (g.1, g.2) ∧
              (⟨⟨p.val, Nat.lt_succ_of_le hle⟩, t.2.2⟩ : prodCell E₁ E₂ n) = ⟨q, (a, b)⟩ then 1 else 0) 0
              (tensorChain [(1, G₁.one, a₀)] (E₂.bdry (n - p.val) ((by omega : n + 1 - p.val = (n - p.val) + 1) ▸ b₀))) = 0 := by
            refine (foldl_add_congr _ _ (fun _ => 0) (fun t _ => ?_)).trans (foldl_add_zero _)
            have hne : (⟨⟨p.val, Nat.lt_succ_of_le hle⟩, t.2.2⟩ : prodCell E₁ E₂ n) ≠ ⟨q, (a, b)⟩ :=
              fun h => hqp (congrArg Fin.val (sigma_fst_eq h)).symm
            exact (congrArg (t.1 * ·) (if_neg (fun h => hne h.2))).trans (Int.mul_zero _)
          exact (congrArg (signPow p.val * ·) h0).trans (Int.mul_zero _)
      · simp only [hle, dite_false, evalLin_nil]
  -- Split `evalLin` over `tensorChain c₁ c₂` into the sum of the two terms!
  have hsplit : evalLin (fun x ab =>
      evalLin (fun (y : (prodGrp G₁ G₂).carrier) u => if (G₁.mul x.1 y.1, G₂.mul x.2 y.2) = (g.1, g.2) ∧ u = ⟨q, (a, b)⟩ then 1 else 0)
        (prodBdry E₁ E₂ n ⟨p, ab⟩)) (tensorChain c₁ c₂) =
      evalLin (fun x ab =>
        match hp : p.val with
        | 0 => 0
        | p' + 1 =>
          if hqp : q.val = p' then
            let _ := E₁.cellDec p'
            let _ := E₂.cellDec (n - p')
            evalLin (fun y₁ a₁ => if G₁.mul x.1 y₁ = g.1 ∧ a₁ = (hqp ▸ a) then 1 else 0) (E₁.bdry p' ((by omega : p.val = p' + 1) ▸ ab.1)) *
            (if x.2 = g.2 ∧ ((by omega : n + 1 - p.val = n - p') ▸ ab.2) = ((by omega : n - q.val = n - p') ▸ b) then 1 else 0)
          else 0) (tensorChain c₁ c₂) +
      evalLin (fun x ab =>
        if hle : p.val ≤ n then
          if hqp : q.val = p.val then
            let _ := E₁.cellDec p.val
            let _ := E₂.cellDec (n - p.val)
            signPow p.val *
            (if x.1 = g.1 ∧ ab.1 = (hqp ▸ a) then 1 else 0) *
            evalLin (fun y₂ b₂ => if G₂.mul x.2 y₂ = g.2 ∧ b₂ = ((by omega : n - q.val = n - p.val) ▸ b) then 1 else 0)
              (E₂.bdry (n - p.val) ((by omega : n + 1 - p.val = (n - p.val) + 1) ▸ ab.2))
          else 0
        else 0) (tensorChain c₁ c₂) := by
    rw [← evalLin_add]
    refine evalLin_congr (tensorChain c₁ c₂) _ _ (fun t _ => hinner t.2.1 t.2.2)
  rw [hsplit]
  congr 1
  · rcases p with ⟨pv, hpv⟩
    cases pv with
    | zero =>
      unfold evalLin; rw [foldl_add_congr _ _ (fun _ => 0) (fun t _ => Int.mul_zero t.1), foldl_add_zero]; rfl
    | succ p' =>
      rw [coeff_liftProd]
      by_cases hqp : q.val = p'
      · have hqeq : (⟨p', Nat.lt_of_succ_lt_succ hpv⟩ : Fin (n + 1)) = q := Fin.ext hqp.symm
        subst hqeq
        simp only [dite_true]
        let _ := E₁.cellDec p'
        let _ := E₂.cellDec (n - p')
        rw [coeff_tensorChain, coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendG]
        rw [evalLin_tensorChain c₁ c₂ (fun x₁ a₁ => evalLin (fun y₁ a₁' => if G₁.mul x₁ y₁ = g.1 ∧ a₁' = a then 1 else 0) (E₁.bdry p' a₁)) (fun x₂ b₂ => if x₂ = g.2 ∧ ((by omega : n + 1 - (p' + 1) = n - p') ▸ b₂) = b then 1 else 0)]
        congr 1
        have hcast_eq : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂) [DecidableEq (E₂.cells k₂)]
            (c : Chain G₂.carrier (E₂.cells k₁)) (b' : E₂.cells k₂),
            evalLin (fun x₂ b₂ => if x₂ = g.2 ∧ (hk ▸ b₂) = b' then 1 else 0) c =
            evalLin (fun x₂ b₂ => if x₂ = g.2 ∧ b₂ = b' then 1 else 0) (hk ▸ c) := by
          intro k₁ k₂ hk _ c b'; subst hk; rfl
        exact hcast_eq (by omega : n + 1 - (p' + 1) = n - p') c₂ b
      · have hne : (⟨p', Nat.lt_of_succ_lt_succ hpv⟩ : Fin (n + 1)) ≠ q := fun h => hqp (congrArg Fin.val h).symm
        simp only [hqp, hne, dite_false]
        unfold evalLin; rw [foldl_add_congr _ _ (fun _ => 0) (fun t _ => Int.mul_zero t.1), foldl_add_zero]
  · by_cases hle : p.val ≤ n
    · simp only [hle, dite_true, coeff_scale, coeff_liftProd]
      by_cases hqp : q.val = p.val
      · have hqeq : (⟨p.val, Nat.lt_succ_of_le hle⟩ : Fin (n + 1)) = q := Fin.ext hqp.symm
        subst hqeq
        simp only [dite_true]
        let _ := E₁.cellDec p.val
        let _ := E₂.cellDec (n - p.val)
        rw [coeff_tensorChain, coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendG]
        have hfact : evalLin (fun x ab =>
            signPow p.val * (if x.1 = g.1 ∧ ab.1 = a then 1 else 0) *
            evalLin (fun y₂ b₂ => if G₂.mul x.2 y₂ = g.2 ∧ b₂ = b then 1 else 0)
              (E₂.bdry (n - p.val) ((by omega : n + 1 - p.val = (n - p.val) + 1) ▸ ab.2)))
            (tensorChain c₁ c₂) =
            signPow p.val * evalLin (fun x ab =>
              (if x.1 = g.1 ∧ ab.1 = a then 1 else 0) *
              evalLin (fun y₂ b₂ => if G₂.mul x.2 y₂ = g.2 ∧ b₂ = b then 1 else 0)
                (E₂.bdry (n - p.val) ((by omega : n + 1 - p.val = (n - p.val) + 1) ▸ ab.2)))
            (tensorChain c₁ c₂) := by
          unfold evalLin
          rw [← foldl_add_mul_left]
          refine foldl_add_congr _ _ _ (fun t _ => by dsimp only; rw [Int.mul_assoc (signPow _), ← Int.mul_assoc t.1, Int.mul_comm t.1 (signPow _), Int.mul_assoc])
        rw [hfact]
        congr 1
        rw [evalLin_tensorChain c₁ c₂ (fun x₁ a₁ => if x₁ = g.1 ∧ a₁ = a then 1 else 0) (fun x₂ b₂ => evalLin (fun y₂ b₂' => if G₂.mul x₂ y₂ = g.2 ∧ b₂' = b then 1 else 0) (E₂.bdry (n - p.val) ((by omega : n + 1 - p.val = (n - p.val) + 1) ▸ b₂)))]
        congr 1
        have hcast2 : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂) (f : G₂.carrier → E₂.cells k₂ → Int) (c : Chain G₂.carrier (E₂.cells k₁)),
            evalLin (fun x₂ b₂ => f x₂ (hk ▸ b₂)) c = evalLin f (hk ▸ c) := by
          intro k₁ k₂ hk f c; subst hk; rfl
        exact hcast2 (by omega : n + 1 - p.val = (n - p.val) + 1) (fun x₂ b₂ => evalLin (fun y₂ b₂' => if G₂.mul x₂ y₂ = g.2 ∧ b₂' = b then 1 else 0) (E₂.bdry (n - p.val) b₂)) c₂
      · have hne : (⟨p.val, Nat.lt_succ_of_le hle⟩ : Fin (n + 1)) ≠ q := fun h => hqp (congrArg Fin.val h).symm
        simp only [hqp, hne, dite_false]
        unfold evalLin; rw [foldl_add_congr _ _ (fun _ => 0) (fun t _ => Int.mul_zero t.1), foldl_add_zero, Int.mul_zero]
    · simp only [hle, dite_false]
      unfold evalLin; rw [foldl_add_congr _ _ (fun _ => 0) (fun t _ => Int.mul_zero t.1), foldl_add_zero]; rfl

private theorem prod_extendZ_homotopy {G₁ G₂ : Grp} (E₁ : FreeGCW G₁) (E₂ : FreeGCW G₂)
    (n : Nat) (p : Fin (n + 1))
    (c₁ : Chain G₁.carrier (E₁.cells p.val)) (c₂ : Chain G₂.carrier (E₂.cells (n - p.val))) :
    @chainEq (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ (n + 1))
      (prodGrp G₁ G₂).decEq (prodCellDec E₁ E₂ (n + 1))
      (extendZ (prodHomotopy E₁ E₂ n) (liftProd p (tensorChain c₁ c₂)))
      (chainAdd
        (liftProd ⟨p.val + 1, by omega⟩
          (tensorChain (extendZ (E₁.homotopy p.val) c₁)
            ((by omega : n - p.val = n + 1 - (p.val + 1)) ▸ c₂)))
        (match hp : p.val with
         | 0 =>
           chainScale (augment c₁)
             (liftProd ⟨0, Nat.zero_lt_succ _⟩
               (tensorChain E₁.eta (extendZ (E₂.homotopy n) ((by omega : n - p.val = n) ▸ c₂))))
         | _ + 1 => [])) := by
  let _ := G₁.decEq
  let _ := G₂.decEq
  let _ := prodCellDec E₁ E₂ (n + 1)
  intro g ⟨q, (a, b)⟩
  let _ := E₁.cellDec q.val
  let _ := E₂.cellDec (n + 1 - q.val)
  let _ := E₁.cellDec (p.val + 1)
  let _ := E₂.cellDec (n + 1 - (p.val + 1))
  let _ := E₁.cellDec 0
  let _ := E₂.cellDec (n + 1)
  let _ : DecidableEq (prodGrp G₁ G₂).carrier := (prodGrp G₁ G₂).decEq
  rw [@coeff_eq_evalLin (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ (n + 1)) (prodGrp G₁ G₂).decEq (prodCellDec E₁ E₂ (n + 1)), evalLin_extendZ, evalLin_liftProd, coeff_add]
  have hinner : ∀ (x : G₁.carrier × G₂.carrier) (ab : E₁.cells p.val × E₂.cells (n - p.val)),
      evalLin (fun y u => if y = g ∧ u = ⟨q, (a, b)⟩ then 1 else 0)
        (prodHomotopy E₁ E₂ n x ⟨p, ab⟩) =
      (if hqp : q.val = p.val + 1 then
         evalLin (fun y₁ a₁ => if y₁ = g.1 ∧ a₁ = (hqp ▸ a) then 1 else 0) (E₁.homotopy p.val x.1 ab.1) *
         (if x.2 = g.2 ∧ ((by omega : n - p.val = n + 1 - (p.val + 1)) ▸ ab.2) = ((by omega : n + 1 - q.val = n + 1 - (p.val + 1)) ▸ b) then 1 else 0)
       else 0) +
      (match hp : p.val with
       | 0 =>
         if hq0 : q.val = 0 then
           evalLin (fun y₁ a₁ => if y₁ = g.1 ∧ a₁ = (hq0 ▸ a) then 1 else 0) E₁.eta *
           evalLin (fun y₂ b₂ => if y₂ = g.2 ∧ b₂ = ((by omega : n + 1 - q.val = n + 1) ▸ b) then 1 else 0)
             (E₂.homotopy n x.2 ((by omega : n - p.val = n) ▸ ab.2))
         else 0
       | _ + 1 => 0) := by
    intro x ⟨a₀, b₀⟩
    dsimp only [prodHomotopy, chainAdd]
    rw [evalLin_append]
    congr 1
    · rw [evalLin_liftProd]
      by_cases hqp : q.val = p.val + 1
      · have hqeq : q = ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ := Fin.ext hqp
        subst hqeq
        simp only [dite_true]
        have hc : evalLin (fun y uv =>
            if y = g ∧ (⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, uv⟩ : prodCell E₁ E₂ (n + 1)) = ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, (a, b)⟩
            then 1 else 0) (tensorChain (E₁.homotopy p.val x.1 a₀) [(1, x.2, (by omega : n - p.val = n + 1 - (p.val + 1)) ▸ b₀)]) =
            evalLin (fun y uv => (if y.1 = g.1 ∧ uv.1 = a then 1 else 0) * (if y.2 = g.2 ∧ uv.2 = b then 1 else 0))
              (tensorChain (E₁.homotopy p.val x.1 a₀) [(1, x.2, (by omega : n - p.val = n + 1 - (p.val + 1)) ▸ b₀)]) := by
          refine evalLin_congr _ _ _ (fun t _ => ?_)
          have hiff : (t.2.1 = g ∧ (⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, t.2.2⟩ : prodCell E₁ E₂ (n + 1)) = ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, (a, b)⟩) ↔
              (t.2.1.1 = g.1 ∧ t.2.2.1 = a) ∧ (t.2.1.2 = g.2 ∧ t.2.2.2 = b) := by
            constructor
            · rintro ⟨h1, h2⟩; have h2' : t.2.2 = (a, b) := sigma_snd_eq h2
              exact ⟨⟨congrArg Prod.fst h1, congrArg Prod.fst h2'⟩, ⟨congrArg Prod.snd h1, congrArg Prod.snd h2'⟩⟩
            · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨Prod.ext h1 h3, congrArg (Sigma.mk _) (Prod.ext h2 h4)⟩
          by_cases ha1 : t.2.1.1 = g.1 ∧ t.2.2.1 = a
          · by_cases hb1 : t.2.1.2 = g.2 ∧ t.2.2.2 = b
            · rw [if_pos (hiff.mpr ⟨ha1, hb1⟩), if_pos ha1, if_pos hb1]; rfl
            · rw [if_neg (fun h => hb1 (hiff.mp h).2), if_pos ha1, if_neg hb1]; rfl
          · rw [if_neg (fun h => ha1 (hiff.mp h).1), if_neg ha1, Int.zero_mul]
        rw [hc, evalLin_tensorChain _ _ (fun y₁ a₁ => if y₁ = g.1 ∧ a₁ = a then 1 else 0) (fun y₂ b₂ => if y₂ = g.2 ∧ b₂ = b then 1 else 0)]
        simp only [evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
      · simp only [hqp, dite_false]
        unfold evalLin
        refine (foldl_add_congr _ _ (fun _ => 0) (fun t _ => ?_)).trans (foldl_add_zero _)
        have hne : (⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, t.2.2⟩ : prodCell E₁ E₂ (n + 1)) ≠ ⟨q, (a, b)⟩ :=
          fun h => hqp (congrArg Fin.val (sigma_fst_eq h)).symm
        exact (congrArg (t.1 * ·) (if_neg (fun h => hne h.2))).trans (Int.mul_zero _)
    · rcases p with ⟨pv, hpv⟩
      cases pv with
      | succ _ => rfl
      | zero =>
        simp only [evalLin_liftProd]
        by_cases hq0 : q.val = 0
        · have hqeq : q = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hq0
          subst hqeq
          simp only [dite_true]
          have hc : evalLin (fun y uv =>
              if y = g ∧ (⟨⟨0, Nat.zero_lt_succ _⟩, uv⟩ : prodCell E₁ E₂ (n + 1)) = ⟨⟨0, Nat.zero_lt_succ _⟩, (a, b)⟩
              then 1 else 0) (tensorChain E₁.eta (E₂.homotopy n x.2 b₀)) =
              evalLin (fun y uv => (if y.1 = g.1 ∧ uv.1 = a then 1 else 0) * (if y.2 = g.2 ∧ uv.2 = b then 1 else 0))
                (tensorChain E₁.eta (E₂.homotopy n x.2 b₀)) := by
            refine evalLin_congr _ _ _ (fun t _ => ?_)
            have hiff : (t.2.1 = g ∧ (⟨⟨0, Nat.zero_lt_succ _⟩, t.2.2⟩ : prodCell E₁ E₂ (n + 1)) = ⟨⟨0, Nat.zero_lt_succ _⟩, (a, b)⟩) ↔
                (t.2.1.1 = g.1 ∧ t.2.2.1 = a) ∧ (t.2.1.2 = g.2 ∧ t.2.2.2 = b) := by
              constructor
              · rintro ⟨h1, h2⟩; have h2' : t.2.2 = (a, b) := sigma_snd_eq h2
                exact ⟨⟨congrArg Prod.fst h1, congrArg Prod.fst h2'⟩, ⟨congrArg Prod.snd h1, congrArg Prod.snd h2'⟩⟩
              · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨Prod.ext h1 h3, congrArg (Sigma.mk _) (Prod.ext h2 h4)⟩
            by_cases ha1 : t.2.1.1 = g.1 ∧ t.2.2.1 = a
            · by_cases hb1 : t.2.1.2 = g.2 ∧ t.2.2.2 = b
              · rw [if_pos (hiff.mpr ⟨ha1, hb1⟩), if_pos ha1, if_pos hb1]; rfl
              · rw [if_neg (fun h => hb1 (hiff.mp h).2), if_pos ha1, if_neg hb1]; rfl
            · rw [if_neg (fun h => ha1 (hiff.mp h).1), if_neg ha1, Int.zero_mul]
          rw [hc]
          exact evalLin_tensorChain E₁.eta (E₂.homotopy n x.2 b₀) (fun y₁ a₁ => if y₁ = g.1 ∧ a₁ = a then 1 else 0) (fun y₂ b₂ => if y₂ = g.2 ∧ b₂ = b then 1 else 0)
        · simp only [hq0, dite_false]
          unfold evalLin
          refine (foldl_add_congr _ _ (fun _ => 0) (fun t _ => ?_)).trans (foldl_add_zero _)
          have hne : (⟨⟨0, Nat.zero_lt_succ _⟩, t.2.2⟩ : prodCell E₁ E₂ (n + 1)) ≠ ⟨q, (a, b)⟩ :=
            fun h => hq0 (congrArg Fin.val (sigma_fst_eq h)).symm
          exact (congrArg (t.1 * ·) (if_neg (fun h => hne h.2))).trans (Int.mul_zero _)
  have hsplit : evalLin (fun x ab => evalLin (fun y u => if y = g ∧ u = ⟨q, (a, b)⟩ then 1 else 0)
      (prodHomotopy E₁ E₂ n x ⟨p, ab⟩)) (tensorChain c₁ c₂) =
      evalLin (fun x ab =>
        if hqp : q.val = p.val + 1 then
          evalLin (fun y₁ a₁ => if y₁ = g.1 ∧ a₁ = (hqp ▸ a) then 1 else 0) (E₁.homotopy p.val x.1 ab.1) *
          (if x.2 = g.2 ∧ ((by omega : n - p.val = n + 1 - (p.val + 1)) ▸ ab.2) = ((by omega : n + 1 - q.val = n + 1 - (p.val + 1)) ▸ b) then 1 else 0)
        else 0) (tensorChain c₁ c₂) +
      evalLin (fun x ab =>
        match hp : p.val with
        | 0 =>
          if hq0 : q.val = 0 then
            evalLin (fun y₁ a₁ => if y₁ = g.1 ∧ a₁ = (hq0 ▸ a) then 1 else 0) E₁.eta *
            evalLin (fun y₂ b₂ => if y₂ = g.2 ∧ b₂ = ((by omega : n + 1 - q.val = n + 1) ▸ b) then 1 else 0)
              (E₂.homotopy n x.2 ((by omega : n - p.val = n) ▸ ab.2))
          else 0
        | _ + 1 => 0) (tensorChain c₁ c₂) := by
    rw [← evalLin_add]
    refine evalLin_congr _ _ _ (fun t _ => hinner t.2.1 t.2.2)
  rw [hsplit]
  congr 1
  · rw [coeff_liftProd]
    by_cases hqp : q.val = p.val + 1
    · have hqeq : (⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ : Fin (n + 2)) = q := Fin.ext hqp.symm
      subst hqeq
      simp only [dite_true]
      let _ := E₁.cellDec (p.val + 1)
      let _ := E₂.cellDec (n + 1 - (p.val + 1))
      rw [coeff_tensorChain, coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendZ]
      rw [evalLin_tensorChain c₁ c₂ (fun x₁ a₁ => evalLin (fun y₁ a₁' => if y₁ = g.1 ∧ a₁' = a then 1 else 0) (E₁.homotopy p.val x₁ a₁)) (fun x₂ b₂ => if x₂ = g.2 ∧ ((by omega : n - p.val = n + 1 - (p.val + 1)) ▸ b₂) = b then 1 else 0)]
      congr 1
      have hcast_eq : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂) [DecidableEq (E₂.cells k₂)]
          (c : Chain G₂.carrier (E₂.cells k₁)) (b' : E₂.cells k₂),
          evalLin (fun x₂ b₂ => if x₂ = g.2 ∧ (hk ▸ b₂) = b' then 1 else 0) c =
          evalLin (fun x₂ b₂ => if x₂ = g.2 ∧ b₂ = b' then 1 else 0) (hk ▸ c) := by
        intro k₁ k₂ hk _ c b'; subst hk; rfl
      exact hcast_eq (by omega) c₂ b
    · have hne : (⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ : Fin (n + 2)) ≠ q := fun h => hqp (congrArg Fin.val h).symm
      simp only [hqp, hne, dite_false]
      unfold evalLin; rw [foldl_add_congr _ _ (fun _ => 0) (fun t _ => Int.mul_zero t.1), foldl_add_zero]
  · rcases p with ⟨pv, hpv⟩
    cases pv with
    | succ _ =>
      unfold evalLin; rw [foldl_add_congr _ _ (fun _ => 0) (fun t _ => Int.mul_zero t.1), foldl_add_zero]; rfl
    | zero =>
      rw [coeff_scale, coeff_liftProd]
      by_cases hq0 : q.val = 0
      · have hqeq : (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)) = q := Fin.ext hq0.symm
        subst hqeq
        simp only [dite_true]
        let _ := E₁.cellDec 0
        let _ := E₂.cellDec (n + 1)
        rw [coeff_tensorChain, coeff_eq_evalLin, coeff_eq_evalLin, evalLin_extendZ, augment_eq_evalLin]
        have hfact : evalLin (fun x ab =>
            evalLin (fun y₁ a₁ => if y₁ = g.1 ∧ a₁ = a then 1 else 0) E₁.eta *
            evalLin (fun y₂ b₂ => if y₂ = g.2 ∧ b₂ = b then 1 else 0) (E₂.homotopy n x.2 ab.2))
            (tensorChain c₁ c₂) =
            evalLin (fun y₁ a₁ => if y₁ = g.1 ∧ a₁ = a then 1 else 0) E₁.eta *
            evalLin (fun x ab => (1 : Int) * evalLin (fun y₂ b₂ => if y₂ = g.2 ∧ b₂ = b then 1 else 0)
              (E₂.homotopy n x.2 ab.2)) (tensorChain c₁ c₂) := by
          unfold evalLin
          rw [← foldl_add_mul_left]
          refine foldl_add_congr _ _ _ (fun t _ => by simp only [Int.one_mul, Int.mul_assoc, Int.mul_comm t.1])
        change evalLin (fun x ab => evalLin (fun y₁ a₁ => if y₁ = g.1 ∧ a₁ = a then 1 else 0) E₁.eta *
            evalLin (fun y₂ b₂ => if y₂ = g.2 ∧ b₂ = b then 1 else 0) (E₂.homotopy n x.2 ab.2)) (tensorChain c₁ c₂) = _
        rw [hfact]
        rw [evalLin_tensorChain c₁ c₂ (fun _ _ => (1 : Int)) (fun x₂ b₂ => evalLin (fun y₂ b₂' => if y₂ = g.2 ∧ b₂' = b then 1 else 0) (E₂.homotopy n x₂ b₂))]
        rw [← Int.mul_assoc, Int.mul_comm (evalLin _ E₁.eta), Int.mul_assoc]; rfl
      · have hne : (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)) ≠ q := fun h => hq0 (congrArg Fin.val h).symm
        simp only [hq0, hne, dite_false]
        unfold evalLin; rw [foldl_add_congr _ _ (fun _ => 0) (fun t _ => Int.mul_zero t.1), foldl_add_zero, Int.mul_zero]

private theorem prodCW_bdry_bdry {G₁ G₂ : Grp} (E₁ : FreeGCW G₁) (E₂ : FreeGCW G₂)
    (n : Nat) (e : prodCell E₁ E₂ (n + 2)) :
    @chainEq (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n) (prodGrp G₁ G₂).decEq (prodCellDec E₁ E₂ n)
      (extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ n) (prodBdry E₁ E₂ (n + 1) e)) [] := by
  rcases e with ⟨p, a, b⟩
  let _ : DecidableEq (prodGrp G₁ G₂).carrier := (prodGrp G₁ G₂).decEq
  let _ := G₁.decEq
  let _ := G₂.decEq
  let _ := prodCellDec E₁ E₂ n
  have hext_app : extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ n) (prodBdry E₁ E₂ (n + 1) ⟨p, (a, b)⟩) =
      chainAdd
        (extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ n)
          (match hp : p.val with
           | 0 => []
           | p' + 1 => liftProd ⟨p', by omega⟩ (tensorChain (E₁.bdry p' ((by omega : p.val = p' + 1) ▸ a)) [(1, G₂.one, (by omega : n + 2 - p.val = n + 1 - p') ▸ b)])))
        (extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ n)
          (if hq : p.val ≤ n + 1 then
            chainScale (signPow p.val) (liftProd ⟨p.val, by omega⟩ (tensorChain [(1, G₁.one, a)] (E₂.bdry (n + 1 - p.val) ((by omega : n + 2 - p.val = (n + 1 - p.val) + 1) ▸ b))))
          else [])) := List.flatMap_append
  refine Eq.ndrec (motive := fun c => chainEq c []) ?_ hext_app.symm
  intro g ⟨q, (qa, qb)⟩
  rw [coeff_add]
  rcases p with ⟨pv, hpv⟩
  -- Compute both terms using `prod_extendG_lift_tensor`!
  cases pv with
  | zero =>
    -- `leftTerm = []`, `rightTerm = signPow 0 * liftProd 0 (tensorChain [1,a] (bdry₂ (n+1) b))`
    rw [show coeff (extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ n) []) g ⟨q, (qa, qb)⟩ = 0 from rfl, Int.zero_add]
    simp only [Nat.zero_le, dite_true, Nat.sub_zero]
    rw [extendG_scale (prodGrp G₁ G₂) (prodBdry E₁ E₂ n) _ _ g ⟨q, (qa, qb)⟩, coeff_scale,
        prod_extendG_lift_tensor E₁ E₂ n ⟨0, by omega⟩ [(1, G₁.one, a)] (E₂.bdry (n + 1) b) g ⟨q, (qa, qb)⟩,
        coeff_add]
    rw [show coeff ([] : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n)) g ⟨q, (qa, qb)⟩ = 0 from rfl, Int.zero_add]
    simp only [Nat.zero_le, dite_true, coeff_scale, coeff_liftProd]
    by_cases hq0 : (⟨0, by omega⟩ : Fin (n + 1)) = q
    · subst hq0
      simp only [dite_true, Nat.sub_zero]
      let _ := E₁.cellDec 0
      let _ := E₂.cellDec n
      rw [coeff_tensorChain, E₂.bdry_bdry n b g.2 qb]
      simp [coeff]
    · simp only [hq0, dite_false, Int.mul_zero]
  | succ p' =>
    cases p' with
    | zero =>
      -- `p = 1`: `leftTerm` gives `0` (since `p' = 0` has no `leftTerm`) + `d₁a ⊗ d₂b`,
      -- `rightTerm` gives `- d₁a ⊗ d₂b + a ⊗ d₂²b`; they cancel!
      by_cases hle : 1 ≤ n
      · dsimp only
        simp only [dite_true, show 1 ≤ n + 1 by omega]
        rw [prod_extendG_lift_tensor E₁ E₂ n ⟨0, by omega⟩ (E₁.bdry 0 a) [(1, G₂.one, b)] g ⟨q, (qa, qb)⟩,
            extendG_scale (prodGrp G₁ G₂) (prodBdry E₁ E₂ n) _ _ g ⟨q, (qa, qb)⟩, coeff_scale,
            prod_extendG_lift_tensor E₁ E₂ n ⟨1, by omega⟩ _ _ g ⟨q, (qa, qb)⟩,
            coeff_add, coeff_add]
        rw [show coeff ([] : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n)) g ⟨q, (qa, qb)⟩ = 0 from rfl, Int.zero_add]
        simp only [Nat.zero_le, hle, dite_true, coeff_scale, coeff_liftProd]
        by_cases hq0 : (⟨0, by omega⟩ : Fin (n + 1)) = q
        · subst hq0
          have hne1 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨0, by omega⟩ := fun h => by cases h
          simp only [dite_true, hne1, dite_false, Int.mul_zero, Int.add_zero, Nat.sub_zero]
          let _ := E₁.cellDec 0
          let _ := E₂.cellDec n
          rw [coeff_tensorChain, coeff_tensorChain]
          have hbd1 : extendG G₁ (E₁.bdry 0) [(1, G₁.one, a)] =
              (E₁.bdry 0 a).map (fun u => (1 * u.1, G₁.mul G₁.one u.2.1, u.2.2)) := by simp [extendG]
          have hbd2 : extendG G₂ (E₂.bdry n) [(1, G₂.one, b)] =
              (E₂.bdry n b).map (fun u => (1 * u.1, G₂.mul G₂.one u.2.1, u.2.2)) := by simp [extendG]
          have hmap1 : ∀ {G : Grp} {I : Type} (c : Chain G.carrier I),
              c.map (fun u => (1 * u.1, G.mul G.one u.2.1, u.2.2)) = c := by
            intro G I c; induction c with | nil => rfl | cons t c ih => simp [Int.one_mul, G.one_mul]
          rw [hbd1, hbd2, hmap1, hmap1, show signPow 0 = 1 from rfl, show signPow (0 + 1) = -1 from rfl,
              Int.one_mul, Int.neg_mul, Int.one_mul]
          exact Int.add_right_neg _
        · by_cases hq1 : (⟨1, by omega⟩ : Fin (n + 1)) = q
          · subst hq1
            simp only [hq0, dite_false, dite_true, Int.mul_zero, Int.zero_add]
            let _ := E₁.cellDec 1
            let _ := E₂.cellDec (n - 1)
            rw [coeff_tensorChain]
            have hcast : ∀ (m₁ m₂ : Nat) (hm : m₁ + 1 = m₂) (b₀ : E₂.cells (m₂ + 1)) (qb₀ : E₂.cells m₁),
                @coeff G₂.carrier (E₂.cells m₁) G₂.decEq (E₂.cellDec m₁)
                  (extendG G₂ (E₂.bdry m₁) (hm.symm ▸ E₂.bdry m₂ b₀)) g.2 qb₀ = 0 := by
              intro m₁ m₂ hm b₀ qb₀; subst hm; exact E₂.bdry_bdry m₁ b₀ g.2 qb₀
            rw [hcast (n - 1) (n + 1 - 1) (by omega) _ qb]; simp only [Int.mul_zero]
          · simp only [hq0, hq1, dite_false, Int.mul_zero, Int.add_zero]
      · -- `n = 0`: `p = 1 ≤ 1`, `n - 1 = 0`, `¬(1 ≤ 0)`
        have hn0 : n = 0 := by omega
        subst hn0
        simp only [Nat.le_refl, dite_true]
        rw [prod_extendG_lift_tensor E₁ E₂ 0 ⟨0, Nat.zero_lt_succ _⟩ (E₁.bdry 0 a) [(1, G₂.one, b)] g ⟨q, (qa, qb)⟩,
            extendG_scale (prodGrp G₁ G₂) (prodBdry E₁ E₂ 0) _ _ g ⟨q, (qa, qb)⟩, coeff_scale,
            prod_extendG_lift_tensor E₁ E₂ 0 ⟨1, by omega⟩ [(1, G₁.one, a)] (E₂.bdry 0 b) g ⟨q, (qa, qb)⟩,
            coeff_add, coeff_add]
        have h0 : coeff ([] : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ 0)) g ⟨q, (qa, qb)⟩ = 0 := rfl
        rw [h0, Int.zero_add]
        simp only [Nat.zero_le, dite_true, Nat.not_le.mpr (Nat.zero_lt_one), dite_false,
          coeff_scale, coeff_liftProd, h0, Int.add_zero]
        have hq0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = q := Fin.ext (by omega)
        subst hq0
        simp only [dite_true]
        let _ := E₁.cellDec 0
        let _ := E₂.cellDec 0
        rw [coeff_tensorChain, coeff_tensorChain]
        have hbd1 : extendG G₁ (E₁.bdry 0) [(1, G₁.one, a)] =
            (E₁.bdry 0 a).map (fun u => (1 * u.1, G₁.mul G₁.one u.2.1, u.2.2)) := by simp [extendG]
        have hbd2 : extendG G₂ (E₂.bdry 0) [(1, G₂.one, b)] =
            (E₂.bdry 0 b).map (fun u => (1 * u.1, G₂.mul G₂.one u.2.1, u.2.2)) := by simp [extendG]
        have hmap1 : ∀ {G : Grp} {I : Type} (c : Chain G.carrier I),
            c.map (fun u => (1 * u.1, G.mul G.one u.2.1, u.2.2)) = c := by
          intro G I c; induction c with | nil => rfl | cons t c ih => simp [Int.one_mul, G.one_mul]
        rw [hbd1, hbd2, hmap1, hmap1, show signPow 0 = 1 from rfl, show signPow (0 + 1) = -1 from rfl,
            Int.one_mul, Int.neg_mul, Int.one_mul]
        exact Int.add_right_neg _
    | succ p'' =>
      -- General `p = p'' + 2`: `d₁²a ⊗ b` (0) + `signPow (p''+1) * d₁a ⊗ d₂b` + `signPow (p''+2) * d₁a ⊗ d₂b` (cancel!) + `a ⊗ d₂²b` (0)
      dsimp only
      rw [prod_extendG_lift_tensor E₁ E₂ n ⟨p'' + 1, by omega⟩ _ _ g ⟨q, (qa, qb)⟩, coeff_add]
      dsimp only
      have hterm1 : ∀ (c₂ : Chain G₂.carrier (E₂.cells (n - p''))),
          coeff (liftProd (E₁ := E₁) (E₂ := E₂) ⟨p'', by omega⟩
            (tensorChain (extendG G₁ (E₁.bdry p'') (E₁.bdry (p'' + 1) a))
              c₂)) g ⟨q, (qa, qb)⟩ = 0 := by
        intro c₂
        rw [coeff_liftProd]
        by_cases hqp : (⟨p'', by omega⟩ : Fin (n + 1)) = q
        · subst hqp
          simp only [dite_true]
          let _ := E₁.cellDec p''
          let _ := E₂.cellDec (n - p'')
          rw [coeff_tensorChain, E₁.bdry_bdry p'' a g.1 qa]
          simp [coeff]
        · simp only [hqp, dite_false]
      rw [hterm1, Int.zero_add]
      clear hterm1
      by_cases hle : p'' + 2 ≤ n + 1
      · simp only [hle, dite_true]
        rw [extendG_scale (prodGrp G₁ G₂) (prodBdry E₁ E₂ n) _ _ g ⟨q, (qa, qb)⟩, coeff_scale,
            prod_extendG_lift_tensor E₁ E₂ n ⟨p'' + 2, by omega⟩ [(1, G₁.one, a)]
              (E₂.bdry (n + 1 - (p'' + 2)) ((by omega : n + 2 - (p'' + 2) = n + 1 - (p'' + 2) + 1) ▸ b))
              g ⟨q, (qa, qb)⟩, coeff_add]
        have hle1 : p'' + 1 ≤ n := by omega
        simp only [hle1, dite_true, coeff_scale]
        by_cases hle2 : p'' + 2 ≤ n
        · simp only [hle2, dite_true, coeff_scale]
          have hterm4 : coeff (liftProd (E₁ := E₁) (E₂ := E₂) (n := n) ⟨p'' + 2, by omega⟩
              (tensorChain [(1, G₁.one, a)]
                (extendG G₂ (E₂.bdry (n - (p'' + 2)))
                  ((by omega : n + 1 - (p'' + 2) = n - (p'' + 2) + 1) ▸
                    E₂.bdry (n + 1 - (p'' + 2)) ((by omega : n + 2 - (p'' + 2) = n + 1 - (p'' + 2) + 1) ▸ b)))))
              g ⟨q, (qa, qb)⟩ = 0 := by
            rw [coeff_liftProd]
            by_cases hqp : (⟨p'' + 2, by omega⟩ : Fin (n + 1)) = q
            · subst hqp
              simp only [dite_true]
              let _ := E₁.cellDec (p'' + 2)
              let _ := E₂.cellDec (n - (p'' + 2))
              rw [coeff_tensorChain]
              have hcast2 : ∀ (m₁ m₂ : Nat) (hm : m₁ + 1 = m₂) (b₀ : E₂.cells (m₂ + 1)) (qb₀ : E₂.cells m₁),
                  @coeff G₂.carrier (E₂.cells m₁) G₂.decEq (E₂.cellDec m₁)
                    (extendG G₂ (E₂.bdry m₁) (hm.symm ▸ E₂.bdry m₂ b₀)) g.2 qb₀ = 0 := by
                intro m₁ m₂ hm b₀ qb₀; subst hm; exact E₂.bdry_bdry m₁ b₀ g.2 qb₀
              rw [hcast2 (n - (p'' + 2)) (n + 1 - (p'' + 2)) (by omega) _ qb]; simp only [Int.mul_zero]
            · simp only [hqp, dite_false]
          rw [hterm4, Int.mul_zero, Int.add_zero, coeff_liftProd, coeff_liftProd]; clear hterm4
          by_cases hqp : (⟨p'' + 1, by omega⟩ : Fin (n + 1)) = q
          · subst hqp
            simp only [dite_true]
            let _ := E₁.cellDec (p'' + 1)
            let _ := E₂.cellDec (n - (p'' + 1))
            rw [coeff_tensorChain, coeff_tensorChain]
            have hbd1 : extendG G₁ (E₁.bdry (p'' + 1)) [(1, G₁.one, a)] =
                (E₁.bdry (p'' + 1) a).map (fun u => (1 * u.1, G₁.mul G₁.one u.2.1, u.2.2)) := by simp [extendG]
            have hmap1 : ∀ {G : Grp} {I : Type} (c : Chain G.carrier I),
                c.map (fun u => (1 * u.1, G.mul G.one u.2.1, u.2.2)) = c := by
              intro G I c; induction c with | nil => rfl | cons t c ih => simp [Int.one_mul, G.one_mul]
            rw [hbd1, hmap1]
            have hbd2_eq : ∀ {m₀ k₁ k₂ m : Nat} {b₀ : E₂.cells m₀} (hk : k₁ = k₂)
                (h1 : m₀ = m) (h2 : m = k₁ + 1) (h3 : m₀ = k₂ + 1) (qb₀ : E₂.cells k₁),
                @coeff G₂.carrier (E₂.cells k₁) G₂.decEq (E₂.cellDec k₁)
                  (extendG G₂ (E₂.bdry k₁) (h2 ▸ [(1, G₂.one, h1 ▸ b₀)])) g.2 qb₀ =
                @coeff G₂.carrier (E₂.cells k₁) G₂.decEq (E₂.cellDec k₁)
                  (hk.symm ▸ E₂.bdry k₂ (h3 ▸ b₀)) g.2 qb₀ := by
              intro m₀ k₁ k₂ m b₀ hk h1 h2 h3 qb₀
              subst hk; subst h1; subst h2
              have h : extendG G₂ (E₂.bdry k₁) [(1, G₂.one, b₀)] =
                  (E₂.bdry k₁ b₀).map (fun u => (1 * u.1, G₂.mul G₂.one u.2.1, u.2.2)) := by simp [extendG]
              rw [h, hmap1]
            rw [hbd2_eq (k₂ := n + 1 - (p'' + 2)) (by dsimp; omega) _ _ (by omega) qb,
                signPow_succ (p'' + 1), Int.neg_mul]
            exact Int.add_right_neg _
          · simp only [hqp, dite_false, Int.mul_zero, Int.add_zero]; rfl
        · simp only [hle2, dite_false]
          rw [show coeff ([] : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n)) g ⟨q, (qa, qb)⟩ = 0 from rfl, Int.add_zero, coeff_liftProd, coeff_liftProd]
          by_cases hqp : (⟨p'' + 1, by omega⟩ : Fin (n + 1)) = q
          · subst hqp
            simp only [dite_true]
            let _ := E₁.cellDec (p'' + 1)
            let _ := E₂.cellDec (n - (p'' + 1))
            rw [coeff_tensorChain, coeff_tensorChain]
            have hbd1 : extendG G₁ (E₁.bdry (p'' + 1)) [(1, G₁.one, a)] =
                (E₁.bdry (p'' + 1) a).map (fun u => (1 * u.1, G₁.mul G₁.one u.2.1, u.2.2)) := by simp [extendG]
            have hmap1 : ∀ {G : Grp} {I : Type} (c : Chain G.carrier I),
                c.map (fun u => (1 * u.1, G.mul G.one u.2.1, u.2.2)) = c := by
              intro G I c; induction c with | nil => rfl | cons t c ih => simp [Int.one_mul, G.one_mul]
            rw [hbd1, hmap1]
            have hbd2_eq : ∀ {m₀ k₁ k₂ m : Nat} {b₀ : E₂.cells m₀} (hk : k₁ = k₂)
                (h1 : m₀ = m) (h2 : m = k₁ + 1) (h3 : m₀ = k₂ + 1) (qb₀ : E₂.cells k₁),
                @coeff G₂.carrier (E₂.cells k₁) G₂.decEq (E₂.cellDec k₁)
                  (extendG G₂ (E₂.bdry k₁) (h2 ▸ [(1, G₂.one, h1 ▸ b₀)])) g.2 qb₀ =
                @coeff G₂.carrier (E₂.cells k₁) G₂.decEq (E₂.cellDec k₁)
                  (hk.symm ▸ E₂.bdry k₂ (h3 ▸ b₀)) g.2 qb₀ := by
              intro m₀ k₁ k₂ m b₀ hk h1 h2 h3 qb₀
              subst hk; subst h1; subst h2
              have h : extendG G₂ (E₂.bdry k₁) [(1, G₂.one, b₀)] =
                  (E₂.bdry k₁ b₀).map (fun u => (1 * u.1, G₂.mul G₂.one u.2.1, u.2.2)) := by simp [extendG]
              rw [h, hmap1]
            rw [hbd2_eq (k₂ := n + 1 - (p'' + 2)) (by dsimp; omega) _ _ (by omega) qb,
                signPow_succ (p'' + 1), Int.neg_mul]
            exact Int.add_right_neg _
          · simp only [hqp, dite_false, Int.mul_zero, Int.add_zero]
      · have hle1 : ¬(p'' + 1 ≤ n) := by omega
        simp only [hle, hle1, dite_false]
        rfl

private theorem prodCW_homotopy_succ {G₁ G₂ : Grp} (E₁ : FreeGCW G₁) (E₂ : FreeGCW G₂)
    (n : Nat) (g : (prodGrp G₁ G₂).carrier) (e : prodCell E₁ E₂ (n + 1)) :
    @chainEq (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ (n + 1)) (prodGrp G₁ G₂).decEq (prodCellDec E₁ E₂ (n + 1))
      (chainAdd (extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ (n + 1)) (prodHomotopy E₁ E₂ (n + 1) g e))
        (extendZ (prodHomotopy E₁ E₂ n) (gAct (prodGrp G₁ G₂) g (prodBdry E₁ E₂ n e))))
      [(1, g, e)] := by
  rcases e with ⟨p, a, b⟩
  let _ : DecidableEq (prodGrp G₁ G₂).carrier := (prodGrp G₁ G₂).decEq
  let _ := G₁.decEq
  let _ := G₂.decEq
  let _ := prodCellDec E₁ E₂ (n + 1)
  have hext_app : extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ (n + 1)) (prodHomotopy E₁ E₂ (n + 1) g ⟨p, (a, b)⟩) =
      chainAdd
        (extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ (n + 1)) (liftProd ⟨p.val + 1, by omega⟩ (tensorChain (E₁.homotopy p.val g.1 a) [(1, g.2, (by omega : n + 1 - p.val = n + 2 - (p.val + 1)) ▸ b)])))
        (extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ (n + 1))
          (match hp : p.val with
           | 0 => liftProd ⟨0, by omega⟩ (tensorChain E₁.eta (E₂.homotopy (n + 1) g.2 ((by omega : n + 1 - p.val = n + 1) ▸ b)))
           | _ + 1 => [])) := List.flatMap_append
  refine Eq.ndrec (motive := fun c => chainEq (chainAdd c (extendZ (prodHomotopy E₁ E₂ n) (gAct (prodGrp G₁ G₂) g (prodBdry E₁ E₂ n ⟨p, (a, b)⟩)))) [(1, g, ⟨p, (a, b)⟩)]) ?_ hext_app.symm
  dsimp only [prodBdry]
  intro x ⟨q, (qa, qb)⟩
  -- Helper for `gAct` on `liftProd` + `tensorChain`
  have hgAct_lift : ∀ (r : Fin (n + 1)) (c₁ : Chain G₁.carrier (E₁.cells r.val))
      (c₂ : Chain G₂.carrier (E₂.cells (n - r.val))),
      gAct (prodGrp G₁ G₂) g (liftProd (E₁ := E₁) (E₂ := E₂) r (tensorChain c₁ c₂)) =
      liftProd (E₁ := E₁) (E₂ := E₂) r (tensorChain (gAct G₁ g.1 c₁) (gAct G₂ g.2 c₂)) := by
    intro r c₁ c₂
    unfold gAct liftProd tensorChain
    rw [List.map_map, List.flatMap_map, List.map_flatMap, List.map_flatMap]
    congr 1; funext t₁
    rw [List.map_map, List.map_map, List.map_map]; rfl
  have hgAct_add : ∀ (c₁ c₂ : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n)),
      gAct (prodGrp G₁ G₂) g (chainAdd c₁ c₂) = chainAdd (gAct (prodGrp G₁ G₂) g c₁) (gAct (prodGrp G₁ G₂) g c₂) :=
    fun c₁ c₂ => List.map_append
  have hgAct_scale : ∀ (k : Int) (c : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ n)),
      gAct (prodGrp G₁ G₂) g (chainScale k c) = chainScale k (gAct (prodGrp G₁ G₂) g c) := by
    intro k c; unfold gAct chainScale; rw [List.map_map, List.map_map]; rfl
  rw [hgAct_add, extendZ_append, coeff_add, coeff_add, coeff_add]
  have hsingle : coeff [(1, g, (⟨p, (a, b)⟩ : prodCell E₁ E₂ (n + 1)))] x ⟨q, (qa, qb)⟩ =
      if hpq : p = q then
        @coeff G₁.carrier (E₁.cells p.val) G₁.decEq (E₁.cellDec p.val) [(1, g.1, a)] x.1 (hpq ▸ qa) *
        @coeff G₂.carrier (E₂.cells (n + 1 - p.val)) G₂.decEq (E₂.cellDec (n + 1 - p.val)) [(1, g.2, b)] x.2 (hpq ▸ qb)
      else 0 := by
    rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul]
    by_cases hpq : p = q
    · subst hpq
      simp only [dite_true]
      let _ := E₁.cellDec p.val
      let _ := E₂.cellDec (n + 1 - p.val)
      rw [coeff_eq_evalLin, coeff_eq_evalLin, evalLin_cons, evalLin_nil, evalLin_cons, evalLin_nil]
      simp only [Int.add_zero, Int.one_mul]
      have hiff : (g = x ∧ (⟨p, (a, b)⟩ : prodCell E₁ E₂ (n + 1)) = ⟨p, (qa, qb)⟩) ↔
          (g.1 = x.1 ∧ a = qa) ∧ (g.2 = x.2 ∧ b = qb) := by
        constructor
        · rintro ⟨ha, hb⟩; have hb' : (a, b) = (qa, qb) := by cases hb; rfl
          exact ⟨⟨congrArg Prod.fst ha, congrArg Prod.fst hb'⟩, ⟨congrArg Prod.snd ha, congrArg Prod.snd hb'⟩⟩
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; refine ⟨Prod.ext h1 h3, ?_⟩; rw [h2, h4]
      by_cases ha : g.1 = x.1 ∧ a = qa
      · by_cases hb : g.2 = x.2 ∧ b = qb
        · rw [if_pos (hiff.mpr ⟨ha, hb⟩), if_pos ha, if_pos hb]; rfl
        · rw [if_neg (fun h => hb (hiff.mp h).2), if_pos ha, if_neg hb]; rfl
      · rw [if_neg (fun h => ha (hiff.mp h).1), if_neg ha, Int.zero_mul]
    · have hne : (⟨p, (a, b)⟩ : prodCell E₁ E₂ (n + 1)) ≠ ⟨q, (qa, qb)⟩ := fun h => hpq (by cases h; rfl)
      simp [hpq, hne]
  rw [hsingle]; clear hsingle
  rcases p with ⟨pv, hpv⟩
  cases pv with
  | zero =>
    -- `p = 0`: `d(s₁ a ⊗ b + η₁ ⊗ s₂ b) + s(a ⊗ d₂ b) = a ⊗ b`!
    simp only [Nat.zero_le, dite_true, Nat.sub_zero]
    rw [prod_extendG_lift_tensor E₁ E₂ (n + 1) ⟨1, by omega⟩ (E₁.homotopy 0 g.1 a) [(1, g.2, b)] x ⟨q, (qa, qb)⟩,
        prod_extendG_lift_tensor E₁ E₂ (n + 1) ⟨0, by omega⟩ E₁.eta (E₂.homotopy (n + 1) g.2 b) x ⟨q, (qa, qb)⟩,
        hgAct_scale, extendZ_scale (prodHomotopy E₁ E₂ n) _ _ x ⟨q, (qa, qb)⟩, coeff_scale,
        hgAct_lift ⟨0, Nat.zero_lt_succ n⟩ [(1, G₁.one, a)] (E₂.bdry n b),
        prod_extendZ_homotopy E₁ E₂ n ⟨0, Nat.zero_lt_succ n⟩ (gAct G₁ g.1 [(1, G₁.one, a)])
          (gAct G₂ g.2 (E₂.bdry n b)) x ⟨q, (qa, qb)⟩,
        coeff_add, coeff_add, coeff_add]
    simp only [Nat.zero_le, show 1 ≤ n + 1 by omega, dite_true,
      show coeff ([] : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ (n + 1))) x ⟨q, (qa, qb)⟩ = 0 from rfl,
      show coeff (extendZ (prodHomotopy E₁ E₂ n) (gAct (prodGrp G₁ G₂) g [])) x ⟨q, (qa, qb)⟩ = 0 from rfl,
      Int.zero_add, coeff_scale, coeff_liftProd, signPow, Nat.zero_mod, if_true, Int.one_mul]
    have hg1_a : gAct G₁ g.1 [(1, G₁.one, a)] = [(1, g.1, a)] := by simp [gAct, G₁.mul_one]
    have haug1 : augment (gAct G₁ g.1 [(1, G₁.one, a)]) = 1 := by rw [hg1_a]; rfl
    rw [haug1, hg1_a, Int.one_mul]
    by_cases hq0 : (⟨0, by omega⟩ : Fin (n + 2)) = q
    · subst hq0
      have hne1 : (⟨1, by omega⟩ : Fin (n + 2)) ≠ ⟨0, by omega⟩ := fun h => by cases h
      simp only [dite_true, hne1, dite_false, Int.mul_zero, Int.add_zero, Int.zero_add]
      let _ := E₁.cellDec 0
      let _ := E₂.cellDec (n + 1)
      rw [coeff_tensorChain, coeff_tensorChain, coeff_tensorChain]
      simp only [Nat.sub_zero]
      have h1 := E₁.homotopy_zero g.1 a x.1 qa
      have h2 := E₂.homotopy_succ n g.2 b x.2 qb
      rw [coeff_add] at h1 h2
      rw [Int.add_assoc, ← Int.mul_add, h2, ← Int.add_mul, h1]
    · by_cases hq1 : (⟨1, by omega⟩ : Fin (n + 2)) = q
      · subst hq1
        simp only [hq0, dite_false, dite_true, Int.zero_add, Int.add_zero]
        let _ := E₁.cellDec 1
        let _ := E₂.cellDec n
        rw [coeff_tensorChain, coeff_tensorChain]
        have hbd2 : extendG G₂ (E₂.bdry (n + 1 - 1)) [(1, g.2, b)] =
            (gAct G₂ g.2 (E₂.bdry n b)).map (fun u => (1 * u.1, u.2.1, u.2.2)) := by
          unfold extendG gAct; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]; rfl
        have hmap1 : ∀ c : Chain G₂.carrier (E₂.cells n),
            c.map (fun u => (1 * u.1, u.2.1, u.2.2)) = c := by
          intro c; induction c with | nil => rfl | cons t c ih => rcases t with ⟨a, b, d⟩; rw [List.map_cons, Int.one_mul, ih]
        have hhom1 : extendZ (E₁.homotopy 0) [(1, g.1, a)] =
            (E₁.homotopy 0 g.1 a).map (fun u => (1 * u.1, u.2.1, u.2.2)) := by
          unfold extendZ chainScale; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hmap2 : ∀ c : Chain G₁.carrier (E₁.cells 1),
            c.map (fun u => (1 * u.1, u.2.1, u.2.2)) = c := by
          intro c; induction c with | nil => rfl | cons t c ih => rcases t with ⟨a, b, d⟩; rw [List.map_cons, Int.one_mul, ih]
        rw [hbd2, hmap1, hhom1, hmap2, show (if 1 % 2 = 0 then (1 : Int) else -1) = -1 from rfl,
            Int.neg_mul, Int.one_mul]
        exact Int.add_left_neg _
      · simp only [hq0, hq1, dite_false, Int.mul_zero, Int.add_zero]
  | succ p' =>
    -- `p = p' + 1 ≥ 1`: `term2 = []`!
    dsimp only
    rw [show coeff (extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ (n + 1)) []) x ⟨q, (qa, qb)⟩ = 0 from rfl, Int.add_zero,
        prod_extendG_lift_tensor E₁ E₂ (n + 1) ⟨p' + 1 + 1, by omega⟩ _ _ x ⟨q, (qa, qb)⟩,
        hgAct_lift ⟨p', by omega⟩ _ _,
        prod_extendZ_homotopy E₁ E₂ n ⟨p', by omega⟩ _ _ x ⟨q, (qa, qb)⟩,
        coeff_add, coeff_add]
    have hg2_b : gAct G₂ g.2 [(1, G₂.one, (by omega : n + 1 - (p' + 1) = n - p') ▸ b)] =
        [(1, g.2, (by omega : n + 1 - (p' + 1) = n - p') ▸ b)] := by simp [gAct, G₂.mul_one]
    rw [hg2_b]
    -- In `prod_extendZ_homotopy`, the `match p'` term vanishes even when `p' = 0` because `augment (gAct G₁ g.1 (E₁.bdry 0 a)) = 0`!
    have hmatch0 : coeff (match hp : p' with
        | 0 => chainScale (augment (gAct G₁ g.1 (E₁.bdry p' a)))
            (liftProd (E₁ := E₁) (E₂ := E₂) ⟨0, Nat.zero_lt_succ _⟩
              (tensorChain E₁.eta (extendZ (E₂.homotopy n)
                ((by omega : n - p' = n) ▸ [(1, g.2, (by omega : n + 1 - (p' + 1) = n - p') ▸ b)]))))
        | _ + 1 => []) x ⟨q, (qa, qb)⟩ = 0 := by
      cases p' with
      | zero => rw [coeff_scale, augment_gAct, E₁.aug_bdry0, Int.zero_mul]
      | succ _ => rfl
    rw [hmatch0, Int.add_zero]; clear hmatch0
    -- Now split on whether `p' + 1 ≤ n` (i.e., whether `rightTerm` of `prodBdry` is nonzero)
    by_cases hle : p' + 1 ≤ n
    · have hle2 : p' + 2 ≤ n + 1 := by omega
      simp only [hle, hle2, dite_true]
      rw [hgAct_scale, extendZ_scale (prodHomotopy E₁ E₂ n) _ _ x ⟨q, (qa, qb)⟩, coeff_scale, coeff_scale,
          hgAct_lift ⟨p' + 1, by omega⟩ _ _,
          prod_extendZ_homotopy E₁ E₂ n ⟨p' + 1, by omega⟩ _ _ x ⟨q, (qa, qb)⟩, coeff_add]
      rw [show coeff ([] : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ (n + 1))) x ⟨q, (qa, qb)⟩ = 0 from rfl, Int.add_zero, coeff_liftProd, coeff_liftProd, coeff_liftProd, coeff_liftProd]
      by_cases hqp1 : (⟨p' + 1, by omega⟩ : Fin (n + 2)) = q
      · subst hqp1
        have hne2 : (⟨p' + 2, by omega⟩ : Fin (n + 2)) ≠ ⟨p' + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this
        simp only [dite_true, hne2, dite_false, Int.mul_zero, Int.add_zero]
        let _ := E₁.cellDec (p' + 1)
        let _ := E₂.cellDec (n + 1 - (p' + 1))
        rw [coeff_tensorChain, coeff_tensorChain]
        have hcast_b : ∀ (m : Nat) (h1 : n + 1 - (p' + 1) = m) (h2 : m = n + 1 - (p' + 1)),
            (h2 ▸ [(1, g.2, h1 ▸ b)] : Chain G₂.carrier (E₂.cells (n + 1 - (p' + 1)))) = [(1, g.2, b)] := by
          intro m h1 h2; subst h1; rfl
        rw [hcast_b, hcast_b]
        have h1 := E₁.homotopy_succ p' g.1 a x.1 qa
        rw [coeff_add] at h1
        rw [← h1, Int.add_mul]
      · by_cases hqp2 : (⟨p' + 2, by omega⟩ : Fin (n + 2)) = q
        · subst hqp2
          simp only [hqp1, dite_false, dite_true, Int.zero_add]
          let _ := E₁.cellDec (p' + 2)
          let _ := E₂.cellDec (n + 1 - (p' + 2))
          rw [coeff_tensorChain, coeff_tensorChain]
          have hg1_a : gAct G₁ g.1 [(1, G₁.one, a)] = [(1, g.1, a)] := by simp [gAct, G₁.mul_one]
          rw [hg1_a]
          have hhom1 : extendZ (E₁.homotopy (p' + 1)) [(1, g.1, a)] =
              (E₁.homotopy (p' + 1) g.1 a).map (fun u => (1 * u.1, u.2.1, u.2.2)) := by
            unfold extendZ chainScale; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hmap1 : ∀ {G : Grp} {I : Type} (c : Chain G.carrier I),
              c.map (fun u => (1 * u.1, u.2.1, u.2.2)) = c := by
            intro G I c; induction c with | nil => rfl | cons t c ih => simp [Int.one_mul]
          rw [hhom1, hmap1]
          have hbd2_eq : ∀ (m₀ k₁ k₂ m : Nat) (b₀ : E₂.cells m₀) (hk : k₁ = k₂)
              (h1 : m₀ = m) (h2 : m = k₁ + 1) (h3 : m₀ = k₂ + 1)
              (qb₀ : E₂.cells k₁),
              @coeff G₂.carrier (E₂.cells k₁) G₂.decEq (E₂.cellDec k₁)
                (extendG G₂ (E₂.bdry k₁) (h2 ▸ [(1, g.2, h1 ▸ b₀)])) x.2 qb₀ =
              @coeff G₂.carrier (E₂.cells k₁) G₂.decEq (E₂.cellDec k₁)
                (hk.symm ▸ gAct G₂ g.2 (E₂.bdry k₂ (h3 ▸ b₀))) x.2 qb₀ := by
            intro m₀ k₁ k₂ m b₀ hk h1 h2 h3 qb₀
            subst hk; subst h1; subst h2
            have h : extendG G₂ (E₂.bdry k₁) [(1, g.2, b₀)] =
                (gAct G₂ g.2 (E₂.bdry k₁ b₀)).map (fun u => (1 * u.1, u.2.1, u.2.2)) := by
              unfold extendG gAct; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]; rfl
            rw [h, hmap1]
          have hstep := hbd2_eq (n + 1 - (p' + 1)) (n + 1 - (p' + 1 + 1)) (n - (p' + 1)) _ b (by omega)
            (by omega : n + 1 - (p' + 1) = n + 2 - (p' + 1 + 1))
            (by omega : n + 2 - (p' + 1 + 1) = n + 1 - (p' + 1 + 1) + 1)
            (by omega : n + 1 - (p' + 1) = n - (p' + 1) + 1) qb
          have hsign : ∀ (A : Int), signPow (p' + 1 + 1) * A + signPow (p' + 1) * A = 0 := fun A => by
            rw [signPow_succ (p' + 1), Int.neg_mul]; exact Int.add_left_neg _
          exact (congrArg (fun v => signPow (p' + 1 + 1) * (coeff (E₁.homotopy (p' + 1) g.1 a) x.1 qa * v) + _) hstep).trans (hsign _)
        · simp only [hqp1, hqp2, dite_false, Int.mul_zero, Int.add_zero]
    · have hle2 : ¬(p' + 2 ≤ n + 1) := by omega
      simp only [hle, hle2, dite_false]
      rw [show coeff ([] : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ (n + 1))) x ⟨q, (qa, qb)⟩ = 0 from rfl, show coeff (extendZ (prodHomotopy E₁ E₂ n) (gAct (prodGrp G₁ G₂) g [])) x ⟨q, (qa, qb)⟩ = 0 from rfl, Int.add_zero, Int.add_zero, coeff_liftProd, coeff_liftProd]
      by_cases hqp1 : (⟨p' + 1, by omega⟩ : Fin (n + 2)) = q
      · subst hqp1
        simp only [dite_true]
        let _ := E₁.cellDec (p' + 1)
        let _ := E₂.cellDec (n + 1 - (p' + 1))
        rw [coeff_tensorChain, coeff_tensorChain]
        have hcast_b : ∀ (m : Nat) (h1 : n + 1 - (p' + 1) = m) (h2 : m = n + 1 - (p' + 1)),
            (h2 ▸ [(1, g.2, h1 ▸ b)] : Chain G₂.carrier (E₂.cells (n + 1 - (p' + 1)))) = [(1, g.2, b)] := by
          intro m h1 h2; subst h1; rfl
        rw [hcast_b, hcast_b]
        have h1 := E₁.homotopy_succ p' g.1 a x.1 qa
        rw [coeff_add] at h1
        rw [← h1, Int.add_mul]
      · simp only [hqp1, dite_false, Int.add_zero]


private def prodCW {G₁ G₂ : Grp} (E₁ : FreeGCW G₁) (E₂ : FreeGCW G₂) : FreeGCW (prodGrp G₁ G₂) where
  cells := prodCell E₁ E₂
  cellDec := prodCellDec E₁ E₂
  bdry := prodBdry E₁ E₂
  eta := prodEta E₁ E₂
  homotopy := prodHomotopy E₁ E₂
  aug_eta := by
    change augment (liftProd (E₁ := E₁) (E₂ := E₂) ⟨0, Nat.zero_lt_one⟩ (tensorChain E₁.eta E₂.eta)) = 1
    have hlift : augment (liftProd (E₁ := E₁) (E₂ := E₂) ⟨0, Nat.zero_lt_one⟩ (tensorChain E₁.eta E₂.eta)) =
        augment (tensorChain E₁.eta E₂.eta) := by
      unfold augment liftProd; exact foldl_add_map _ _ _
    rw [hlift, augment_tensorChain, E₁.aug_eta, E₂.aug_eta]; rfl
  aug_bdry0 := fun ⟨p, (a, b)⟩ => by
    rcases p with ⟨pv, hpv⟩
    have hlift_aug : ∀ (q : Fin 1) c, augment (liftProd (E₁ := E₁) (E₂ := E₂) q c) = augment c := by
      intro q c; unfold augment liftProd; exact foldl_add_map c _ _
    cases pv with
    | zero =>
      change augment (chainScale (signPow 0) (liftProd (E₁ := E₁) (E₂ := E₂) ⟨0, Nat.zero_lt_one⟩ (tensorChain [(1, G₁.one, a)] (E₂.bdry 0 b)))) = 0
      rw [augment_scale, hlift_aug, augment_tensorChain, E₂.aug_bdry0, Int.mul_zero, Int.mul_zero]
    | succ p' =>
      have hp'0 : p' = 0 := by omega
      subst hp'0
      dsimp only [prodBdry, chainAdd]
      rw [dif_neg (Nat.not_le.mpr Nat.zero_lt_one), List.append_nil]
      change augment (liftProd (E₁ := E₁) (E₂ := E₂) ⟨0, Nat.zero_lt_one⟩ (tensorChain (E₁.bdry 0 a) [(1, G₂.one, b)])) = 0
      rw [hlift_aug, augment_tensorChain, E₁.aug_bdry0, Int.zero_mul]
  bdry_bdry := prodCW_bdry_bdry E₁ E₂
  homotopy_zero := fun g ⟨p, (a, b)⟩ => by
    let _ : DecidableEq (prodGrp G₁ G₂).carrier := (prodGrp G₁ G₂).decEq
    let _ := G₁.decEq
    let _ := G₂.decEq
    let _ := prodCellDec E₁ E₂ 0
    have hp0 : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hp0
    have hext_app : extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ 0) (prodHomotopy E₁ E₂ 0 g ⟨⟨0, Nat.zero_lt_one⟩, (a, b)⟩) =
        chainAdd
          (extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ 0) (liftProd ⟨1, by omega⟩ (tensorChain (E₁.homotopy 0 g.1 a) [(1, g.2, b)])))
          (extendG (prodGrp G₁ G₂) (prodBdry E₁ E₂ 0) (liftProd ⟨0, by omega⟩ (tensorChain E₁.eta (E₂.homotopy 0 g.2 b)))) :=
      List.flatMap_append
    refine Eq.ndrec (motive := fun c => chainEq (chainAdd c (prodEta E₁ E₂)) [(1, g, ⟨⟨0, Nat.zero_lt_one⟩, (a, b)⟩)]) ?_ hext_app.symm
    dsimp only [prodEta]
    intro x ⟨q, (qa, qb)⟩
    have hq0 : q = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hq0
    let _ := E₁.cellDec 0
    let _ := E₂.cellDec 0
    rw [coeff_add, coeff_add,
        prod_extendG_lift_tensor E₁ E₂ 0 ⟨1, by omega⟩ (E₁.homotopy 0 g.1 a) [(1, g.2, b)] x ⟨⟨0, Nat.zero_lt_one⟩, (qa, qb)⟩,
        prod_extendG_lift_tensor E₁ E₂ 0 ⟨0, by omega⟩ E₁.eta (E₂.homotopy 0 g.2 b) x ⟨⟨0, Nat.zero_lt_one⟩, (qa, qb)⟩,
        coeff_add, coeff_add]
    have h0 : coeff ([] : Chain (prodGrp G₁ G₂).carrier (prodCell E₁ E₂ 0)) x ⟨⟨0, Nat.zero_lt_one⟩, (qa, qb)⟩ = 0 := rfl
    simp only [Nat.zero_le, dite_true, Nat.not_le.mpr (Nat.zero_lt_one), dite_false,
      h0, Int.zero_add, Int.add_zero, coeff_scale, signPow, Nat.zero_mod, if_true, Int.one_mul]
    rw [coeff_liftProd, coeff_liftProd, coeff_liftProd]
    simp only [dite_true]
    rw [coeff_tensorChain, coeff_tensorChain, coeff_tensorChain]
    have h1 := E₁.homotopy_zero g.1 a x.1 qa
    have h2 := E₂.homotopy_zero g.2 b x.2 qb
    rw [coeff_add] at h1 h2
    have hsingle : coeff [(1, g, (⟨⟨0, Nat.zero_lt_one⟩, (a, b)⟩ : prodCell E₁ E₂ 0))] x ⟨⟨0, Nat.zero_lt_one⟩, (qa, qb)⟩ =
        coeff [(1, g.1, a)] x.1 qa * coeff [(1, g.2, b)] x.2 qb := by
      rw [coeff_eq_evalLin, coeff_eq_evalLin, coeff_eq_evalLin,
          evalLin_cons, evalLin_nil, evalLin_cons, evalLin_nil, evalLin_cons, evalLin_nil]
      simp only [Int.add_zero, Int.one_mul]
      have hiff : (g = x ∧ (⟨⟨0, Nat.zero_lt_one⟩, (a, b)⟩ : prodCell E₁ E₂ 0) = ⟨⟨0, Nat.zero_lt_one⟩, (qa, qb)⟩) ↔
          (g.1 = x.1 ∧ a = qa) ∧ (g.2 = x.2 ∧ b = qb) := by
        constructor
        · rintro ⟨ha, hb⟩; have hb' : (a, b) = (qa, qb) := by cases hb; rfl
          exact ⟨⟨congrArg Prod.fst ha, congrArg Prod.fst hb'⟩, ⟨congrArg Prod.snd ha, congrArg Prod.snd hb'⟩⟩
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; refine ⟨Prod.ext h1 h3, ?_⟩; rw [h2, h4]
      by_cases ha : g.1 = x.1 ∧ a = qa
      · by_cases hb : g.2 = x.2 ∧ b = qb
        · rw [if_pos (hiff.mpr ⟨ha, hb⟩), if_pos ha, if_pos hb]; rfl
        · rw [if_neg (fun h => hb (hiff.mp h).2), if_pos ha, if_neg hb]; rfl
      · rw [if_neg (fun h => ha (hiff.mp h).1), if_neg ha, Int.zero_mul]
    rw [hsingle, Int.add_assoc, ← Int.mul_add, h2, ← Int.add_mul, h1]
  homotopy_succ := prodCW_homotopy_succ E₁ E₂

private theorem part5_prod_finiteType (G₁ G₂ : Grp)
    (h₁ : HasFiniteTypeBG G₁) (h₂ : HasFiniteTypeBG G₂) : HasFiniteTypeBG (prodGrp G₁ G₂) := by
  rcases h₁ with ⟨E₁, hft₁⟩
  rcases h₂ with ⟨E₂, hft₂⟩
  refine ⟨prodCW E₁ E₂, fun n => ?_⟩
  -- For each `p : Fin (n + 1)`, `E₁.cells p.val` and `E₂.cells (n - p.val)` are finite!
  have hfin_p : ∀ p : Fin (n + 1), ∃ l : List (prodCell E₁ E₂ n),
      ∀ (a : E₁.cells p.val) (b : E₂.cells (n - p.val)), (⟨p, (a, b)⟩ : prodCell E₁ E₂ n) ∈ l := by
    intro p
    rcases hft₁ p.val with ⟨l₁, hl₁⟩
    rcases hft₂ (n - p.val) with ⟨l₂, hl₂⟩
    refine ⟨l₁.flatMap (fun a => l₂.map (fun b => ⟨p, (a, b)⟩)), fun a b => ?_⟩
    exact List.mem_flatMap.mpr ⟨a, hl₁ a, List.mem_map.mpr ⟨b, hl₂ b, rfl⟩⟩
  let listOf : Fin (n + 1) → List (prodCell E₁ E₂ n) := fun p => Classical.choose (hfin_p p)
  refine ⟨(List.finRange (n + 1)).flatMap listOf, fun ⟨p, (a, b)⟩ => ?_⟩
  exact List.mem_flatMap.mpr ⟨p, List.mem_finRange p, Classical.choose_spec (hfin_p p) a b⟩

private theorem part5_prod_finite (G₁ G₂ : Grp)
    (h₁ : HasFiniteBG G₁) (h₂ : HasFiniteBG G₂) : HasFiniteBG (prodGrp G₁ G₂) := by
  rcases h₁ with ⟨E₁, hft₁, N₁, hdim₁⟩
  rcases h₂ with ⟨E₂, hft₂, N₂, hdim₂⟩
  refine ⟨prodCW E₁ E₂, ?_, N₁ + N₂, fun n hn ⟨p, (a, b)⟩ => ?_⟩
  · -- Finite type proof identical to above
    intro n
    have hfin_p : ∀ p : Fin (n + 1), ∃ l : List (prodCell E₁ E₂ n),
        ∀ (a : E₁.cells p.val) (b : E₂.cells (n - p.val)), (⟨p, (a, b)⟩ : prodCell E₁ E₂ n) ∈ l := by
      intro p
      rcases hft₁ p.val with ⟨l₁, hl₁⟩
      rcases hft₂ (n - p.val) with ⟨l₂, hl₂⟩
      refine ⟨l₁.flatMap (fun a => l₂.map (fun b => ⟨p, (a, b)⟩)), fun a b => ?_⟩
      exact List.mem_flatMap.mpr ⟨a, hl₁ a, List.mem_map.mpr ⟨b, hl₂ b, rfl⟩⟩
    let listOf : Fin (n + 1) → List (prodCell E₁ E₂ n) := fun p => Classical.choose (hfin_p p)
    refine ⟨(List.finRange (n + 1)).flatMap listOf, fun ⟨p, (a, b)⟩ => ?_⟩
    exact List.mem_flatMap.mpr ⟨p, List.mem_finRange p, Classical.choose_spec (hfin_p p) a b⟩
  · by_cases hp : N₁ < p.val
    · exact hdim₁ p.val hp a
    · exact hdim₂ (n - p.val) (by omega) b

/-! ## Section 6: Part 6 — Sharp Separating Witnesses (`B(ℤ/2ℤ)`, `Bℤ = S¹`, `B(ℤ²) = T²`) -/

/-- Explicit 1-dimensional free `ℤ`-CW-complex `Eℤ = ℝ` with `Bℤ = S¹` (one 0-cell, one 1-cell). -/
private def zHomotopy0 (k : Int) (_ : Unit) : Chain Int Unit :=
  if 0 ≤ k then
    (List.range k.toNat).map fun (j : Nat) => (1, (j : Int), ())
  else
    (List.range (-k).toNat).map fun (j : Nat) => (-1, k + (j : Int), ())

private theorem coeff_zHomotopy0 (k x : Int) :
    coeff (zHomotopy0 k ()) x () =
    if 0 ≤ k then (if 0 ≤ x ∧ x < k then 1 else 0)
    else (if k ≤ x ∧ x < 0 then -1 else 0) := by
  unfold zHomotopy0
  by_cases hk : 0 ≤ k
  · simp only [hk, if_true]
    rw [coeff_eq_evalLin]; unfold evalLin; rw [foldl_add_map]
    suffices ∀ n : Nat,
        (List.range n).foldl (fun acc (j : Nat) => acc + (1 : Int) * if (j : Int) = x ∧ () = () then 1 else 0) 0 =
        if 0 ≤ x ∧ x < (n : Int) then 1 else 0 by
      have h := this k.toNat
      have hk_eq : (k.toNat : Int) = k := Int.toNat_of_nonneg hk
      rw [hk_eq] at h; exact h
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, foldl_add_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, Int.zero_add, Int.one_mul]
      by_cases h1 : (n : Int) = x
      · subst h1; simp; omega
      · by_cases h2 : 0 ≤ x ∧ x < (n : Int)
        · simp [h1, h2]; omega
        · simp [h1, h2]; omega
  · simp only [hk, if_false]
    rw [coeff_eq_evalLin]; unfold evalLin; rw [foldl_add_map]
    suffices ∀ n : Nat,
        (List.range n).foldl (fun acc (j : Nat) => acc + (-1 : Int) * if k + (j : Int) = x ∧ () = () then 1 else 0) 0 =
        if k ≤ x ∧ x < k + (n : Int) then -1 else 0 by
      have h := this (-k).toNat
      have hk_eq : ((-k).toNat : Int) = -k := Int.toNat_of_nonneg (by omega)
      rw [hk_eq] at h
      have h0 : k + -k = 0 := by omega
      rw [h0] at h; exact h
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, foldl_add_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
      by_cases h1 : k + (n : Int) = x
      · subst h1; simp; omega
      · by_cases h2 : k ≤ x ∧ x < k + (n : Int)
        · simp [h1, h2]; omega
        · simp [h1, h2]; omega

private def circleCW : FreeGCW grpZ where
  cells := fun n => match n with | 0 => Unit | 1 => Unit | _ + 2 => Empty
  cellDec := fun n => match n with | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
  bdry := fun n e => match n, e with
    | 0, () => [(1, (1 : Int), ()), (-1, (0 : Int), ())]
    | _ + 1, e => Empty.elim e
  eta := [(1, (0 : Int), ())]
  homotopy := fun n k e => match n, e with
    | 0, () => zHomotopy0 k ()
    | 1, () => []
    | _ + 2, e => Empty.elim e
  aug_eta := rfl
  aug_bdry0 := fun _ => rfl
  bdry_bdry := fun _ e => Empty.elim e
  homotopy_zero := fun (k : Int) _ (x : Int) _ => by
    let c1 : Chain Int Unit := extendG grpZ (fun _ => [(1, (1 : Int), ()), (-1, (0 : Int), ())]) (zHomotopy0 k ())
    have hca : @coeff Int Unit _ _ (chainAdd c1 [(1, (0 : Int), ())]) x () =
        @coeff Int Unit _ _ c1 x () + @coeff Int Unit _ _ [(1, (0 : Int), ())] x () :=
      @coeff_add Int Unit _ _ c1 [(1, (0 : Int), ())] x ()
    change @coeff Int Unit _ _ (chainAdd c1 [(1, (0 : Int), ())]) x () = @coeff Int Unit _ _ [(1, k, ())] x ()
    rw [hca, @coeff_eq_evalLin Int Unit _ _ c1]
    dsimp only [c1]
    let _ : DecidableEq grpZ.carrier := grpZ.decEq
    let oneZ : grpZ.carrier := (1 : Int)
    let zeroZ : grpZ.carrier := (0 : Int)
    let xZ : grpZ.carrier := x
    have hext := evalLin_extendG grpZ (fun _ : Unit => [(1, oneZ, ()), (-1, zeroZ, ())])
      (fun (z : grpZ.carrier) (u : Unit) => if z = xZ ∧ u = () then 1 else 0) (zHomotopy0 k ())
    refine (congrArg (· + @coeff Int Unit _ _ [(1, (0 : Int), ())] x ()) hext).trans ?_
    change evalLin (fun y i =>
        evalLin (fun z u => if y + z = x ∧ u = () then 1 else 0) [(1, (1 : Int), ()), (-1, (0 : Int), ())])
        (zHomotopy0 k ()) + @coeff Int Unit _ _ [(1, (0 : Int), ())] x () =
      @coeff Int Unit _ _ [(1, k, ())] x ()
    have hinner : ∀ (y : Int) (_ : Unit),
        evalLin (fun z u => if y + z = x ∧ u = () then 1 else 0) [(1, (1 : Int), ()), (-1, (0 : Int), ())] =
        (if y = x - 1 then 1 else 0) - (if y = x then 1 else 0) := by
      intro y _
      rw [evalLin_cons, evalLin_cons, evalLin_nil, Int.add_zero, Int.one_mul, Int.add_zero]
      have h1 : (y + 1 = x) ↔ (y = x - 1) := by omega
      have hne : x - 1 ≠ x := by omega
      by_cases ha : y = x - 1 <;> by_cases hb : y = x <;> simp [h1, ha, hb, hne] <;> omega
    have hsum : evalLin (fun y i =>
        evalLin (fun z u => if y + z = x ∧ u = () then 1 else 0) [(1, (1 : Int), ()), (-1, (0 : Int), ())])
        (zHomotopy0 k ()) =
        coeff (zHomotopy0 k ()) (x - 1) () - coeff (zHomotopy0 k ()) x () := by
      rw [coeff_eq_evalLin, coeff_eq_evalLin]
      have h1 := evalLin_congr (zHomotopy0 k ())
        (fun y _ => evalLin (fun z u => if y + z = x ∧ u = () then 1 else 0) [(1, (1 : Int), ()), (-1, (0 : Int), ())])
        (fun y u => (if y = x - 1 ∧ u = () then 1 else 0) + (-1) * (if y = x ∧ u = () then 1 else 0))
        (fun t _ => by
          rcases t with ⟨c, y, ⟨⟩⟩
          rw [hinner y ()]
          have hne1 : x - 1 ≠ x := by omega
          have hne2 : x ≠ x - 1 := by omega
          by_cases ha : y = x - 1 <;> by_cases hb : y = x <;> simp [ha, hb, hne1, hne2])
      rw [h1, evalLin_add]
      have hneg : evalLin (fun y u => (-1) * (if y = x ∧ u = () then 1 else 0)) (zHomotopy0 k ()) =
          (-1) * evalLin (fun y u => if y = x ∧ u = () then 1 else 0) (zHomotopy0 k ()) := by
        unfold evalLin
        rw [← foldl_add_mul_left]
        refine foldl_add_congr (zHomotopy0 k ()) _ _ (fun t _ => ?_)
        dsimp only; rw [← Int.mul_assoc, Int.mul_comm t.1 (-1), Int.mul_assoc]
      rw [hneg]; omega
    rw [hsum, coeff_zHomotopy0, coeff_zHomotopy0]
    have hc0 : coeff [(1, (0 : Int), ())] x () = if 0 = x then 1 else 0 := by
      rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil]; simp
    have hck : coeff [(1, k, ())] x () = if k = x then 1 else 0 := by
      rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil]; simp
    rw [hc0, hck]
    by_cases hk : 0 ≤ k <;> by_cases h0 : 0 = x <;> by_cases hxk : k = x <;>
      simp only [hk, h0, hxk, ite_true, ite_false] <;> (try split) <;> (try split) <;> omega
  homotopy_succ := fun n (k : Int) e => by
    cases n with
    | succ _ => exact Empty.elim e
    | zero =>
      intro (x : Int) _
      change @coeff Int Unit _ _ (List.append (extendG grpZ (fun e : Empty => Empty.elim e) []) (extendZ zHomotopy0 (gAct grpZ k [(1, (1 : Int), ()), (-1, (0 : Int), ())]))) x () = @coeff Int Unit _ _ [(1, k, ())] x ()
      have h0 : (extendG grpZ (fun e : Empty => Empty.elim e) [] : Chain grpZ.carrier Unit) = [] := rfl
      rw [h0]
      change @coeff Int Unit _ _ (extendZ zHomotopy0 (gAct grpZ k [(1, (1 : Int), ()), (-1, (0 : Int), ())])) x () = @coeff Int Unit _ _ [(1, k, ())] x ()
      have hg : gAct grpZ k [(1, (1 : Int), ()), (-1, (0 : Int), ())] =
          [(1, k + 1, ()), (-1, k, ())] := by simp [gAct, grpZ]
      rw [hg]
      have hleft : coeff (extendZ zHomotopy0 [(1, k + 1, ()), (-1, k, ())]) x () =
          coeff (zHomotopy0 (k + 1) ()) x () - coeff (zHomotopy0 k ()) x () := by
        rw [coeff_eq_evalLin, evalLin_extendZ, evalLin_cons, evalLin_cons, evalLin_nil, Int.add_zero,
            Int.one_mul, ← coeff_eq_evalLin, ← coeff_eq_evalLin]
        dsimp only; omega
      rw [hleft, coeff_zHomotopy0, coeff_zHomotopy0]
      have hck : coeff [(1, k, ())] x () = if k = x then 1 else 0 := by
        rw [coeff_eq_evalLin, evalLin_cons, evalLin_nil]; simp
      rw [hck]
      by_cases hk1 : 0 ≤ k + 1 <;> by_cases hk : 0 ≤ k <;> by_cases hxk : k = x <;>
        (try simp only [hk1, hk, hxk, ite_true, ite_false]) <;> (try split) <;> (try split) <;> omega

private theorem part6_witnesses :
    HasFiniteTypeBG grpZ2 ∧ ¬ HasFiniteBG grpZ2 ∧
    HasFiniteBG grpZ ∧ HasFiniteBG (prodGrp grpZ grpZ) := by
  have hZ2_ft : HasFiniteTypeBG grpZ2 :=
    part4_finite_hasFiniteTypeBG grpZ2 ⟨[(false : grpZ2.carrier), (true : grpZ2.carrier)], fun b => by
      cases b
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)⟩
  have hZ2_nf : ¬ HasFiniteBG grpZ2 := by
    intro hFB
    have htf := part2_torsionFree grpZ2 hFB
    have htrue : true = grpZ2.one := htf true 2 (Nat.le_refl 2) rfl
    cases htrue
  have hZ_fin : HasFiniteBG grpZ := by
    refine ⟨circleCW, ⟨fun n => ?_, ⟨1, fun n hn e => ?_⟩⟩⟩
    · cases n with
      | zero => exact ⟨[()], fun _ => List.Mem.head _⟩
      | succ n =>
        cases n with
        | zero => exact ⟨[()], fun _ => List.Mem.head _⟩
        | succ _ => exact ⟨[], fun e => Empty.elim e⟩
    · cases n with
      | zero => omega
      | succ n =>
        cases n with
        | zero => omega
        | succ _ => exact Empty.elim e
  exact ⟨hZ2_ft, hZ2_nf, hZ_fin, part5_prod_finite grpZ grpZ hZ_fin hZ_fin⟩

end OMA.P_mo_253771

/-- Official solution theorem matching `OMA.S_mo_253771.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_253771.main :=
  ⟨OMA.P_mo_253771.part1_finGen,
   OMA.P_mo_253771.part2_torsionFree,
   OMA.P_mo_253771.part3_finiteEG_iff,
   OMA.P_mo_253771.part4_finite_hasFiniteTypeBG,
   OMA.P_mo_253771.part4_finite_hasFiniteBG_iff,
   OMA.P_mo_253771.part5_prod_finiteType,
   OMA.P_mo_253771.part5_prod_finite,
   OMA.P_mo_253771.part6_witnesses⟩
