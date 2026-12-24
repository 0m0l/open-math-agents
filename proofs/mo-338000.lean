import OMAStatements.S_mo_338000
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_338000

namespace P338

theorem linv_linv (x : F2Letter) : f2LetterInv (f2LetterInv x) = x := by cases x <;> rfl

theorem cons_ne (x y : F2Letter) (r : List F2Letter) (h : y ≠ f2LetterInv x) :
    f2Cons x (y :: r) = x :: y :: r := by
  simp [f2Cons, h]

theorem cons_eq (x : F2Letter) (r : List F2Letter) : f2Cons x (f2LetterInv x :: r) = r := by
  simp [f2Cons]

theorem red_cc (x y : F2Letter) (r : List F2Letter) :
    isReduced (x :: y :: r) = true ↔ y ≠ f2LetterInv x ∧ isReduced (y :: r) = true := by
  simp [isReduced]

theorem red_tail {x : F2Letter} {r : List F2Letter} (h : isReduced (x :: r) = true) :
    isReduced r = true := by
  cases r with
  | nil => rfl
  | cons y r => exact ((red_cc x y r).1 h).2

theorem red_f2Cons (x : F2Letter) {L : List F2Letter} (h : isReduced L = true) :
    isReduced (f2Cons x L) = true := by
  cases L with
  | nil => rfl
  | cons y r =>
    by_cases hy : y = f2LetterInv x
    · subst hy; rw [cons_eq]; exact red_tail h
    · rw [cons_ne x y r hy]; exact (red_cc _ _ _).2 ⟨hy, h⟩

theorem red_f2Reduce (L : List F2Letter) : isReduced (f2Reduce L) = true := by
  induction L with
  | nil => rfl
  | cons x r ih => exact red_f2Cons x ih

theorem f2Reduce_cons (x : F2Letter) (r : List F2Letter) :
    f2Reduce (x :: r) = f2Cons x (f2Reduce r) := rfl

theorem f2Reduce_red {L : List F2Letter} (h : isReduced L = true) : f2Reduce L = L := by
  induction L with
  | nil => rfl
  | cons x r ih =>
    rw [f2Reduce_cons, ih (red_tail h)]
    cases r with
    | nil => rfl
    | cons y r => exact cons_ne x y r ((red_cc x y r).1 h).1

theorem f2Reduce_append (xs ys : List F2Letter) :
    f2Reduce (xs ++ ys) = xs.foldr f2Cons (f2Reduce ys) := by
  induction xs with
  | nil => rfl
  | cons x r ih => rw [List.cons_append, f2Reduce_cons, ih]; rfl

theorem cancel (x : F2Letter) {S : List F2Letter} (h : isReduced S = true) :
    f2Cons x (f2Cons (f2LetterInv x) S) = S := by
  cases S with
  | nil => exact cons_eq x []
  | cons y r =>
    by_cases hy : y = x
    · subst hy
      have : f2Cons (f2LetterInv y) (y :: r) = r := by
        have := cons_eq (f2LetterInv y) r
        rwa [linv_linv] at this
      rw [this]
      cases r with
      | nil => rfl
      | cons z r => exact cons_ne y z r ((red_cc y z r).1 h).1
    · have hy' : y ≠ f2LetterInv (f2LetterInv x) := by rwa [linv_linv]
      rw [cons_ne _ y r hy', cons_eq]

theorem cancel' (x : F2Letter) {S : List F2Letter} (h : isReduced S = true) :
    f2Cons (f2LetterInv x) (f2Cons x S) = S := by
  have := cancel (f2LetterInv x) h
  rwa [linv_linv] at this

theorem red_foldr (xs : List F2Letter) {T : List F2Letter} (hT : isReduced T = true) :
    isReduced (xs.foldr f2Cons T) = true := by
  induction xs with
  | nil => exact hT
  | cons x r ih => exact red_f2Cons x ih

theorem foldr_f2Cons (x : F2Letter) {L T : List F2Letter} (hT : isReduced T = true) :
    (f2Cons x L).foldr f2Cons T = f2Cons x (L.foldr f2Cons T) := by
  cases L with
  | nil => rfl
  | cons y r =>
    by_cases hy : y = f2LetterInv x
    · subst hy
      rw [cons_eq]
      simp only [List.foldr_cons]
      rw [cancel x (red_foldr r hT)]
    · rw [cons_ne x y r hy]; rfl

theorem foldr_reduce (xs : List F2Letter) {T : List F2Letter} (hT : isReduced T = true) :
    xs.foldr f2Cons T = (f2Reduce xs).foldr f2Cons T := by
  induction xs with
  | nil => rfl
  | cons x r ih =>
    rw [List.foldr_cons, ih, f2Reduce_cons, foldr_f2Cons x hT]

theorem f2Reduce_assoc (u v w : List F2Letter) :
    f2Reduce (f2Reduce (u ++ v) ++ w) = f2Reduce (u ++ f2Reduce (v ++ w)) := by
  rw [f2Reduce_append, ← foldr_reduce _ (red_f2Reduce w), List.foldr_append,
    f2Reduce_append u, f2Reduce_red (red_f2Reduce _), f2Reduce_append]

theorem invList_cons (x : F2Letter) (L : List F2Letter) :
    f2InvList (x :: L) = f2InvList L ++ [f2LetterInv x] := by
  simp [f2InvList]

theorem invList_invList (L : List F2Letter) : f2InvList (f2InvList L) = L := by
  induction L with
  | nil => rfl
  | cons x r ih =>
    rw [invList_cons]
    simp only [f2InvList, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.map_cons, List.cons_append,
      linv_linv] at ih ⊢
    rw [ih]

theorem foldr_inv (u : List F2Letter) {T : List F2Letter} (hT : isReduced T = true) :
    (f2InvList u).foldr f2Cons (u.foldr f2Cons T) = T := by
  induction u with
  | nil => rfl
  | cons x r ih =>
    rw [invList_cons, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    rw [cancel' x (red_foldr r hT), ih]

theorem red_iff (L : List F2Letter) :
    isReduced L = true ↔ List.IsChain (fun x y => y ≠ f2LetterInv x) L := by
  induction L with
  | nil => simp [isReduced]
  | cons x r ih =>
    cases r with
    | nil => simp [isReduced]
    | cons y r => rw [red_cc, List.isChain_cons_cons, ih]

theorem red_inv {L : List F2Letter} (h : isReduced L = true) : isReduced (f2InvList L) = true := by
  rw [red_iff] at h ⊢
  unfold f2InvList
  rw [List.isChain_map, List.isChain_reverse]
  refine List.IsChain.imp ?_ h
  intro a b hab heq
  apply hab
  rw [linv_linv] at heq
  exact heq.symm

theorem f2Reduce_foldr (L : List F2Letter) : f2Reduce L = L.foldr f2Cons [] := by
  have := f2Reduce_append L []
  rwa [List.append_nil] at this

theorem foldr_inv0 {u : List F2Letter} (hu : isReduced u = true) :
    (f2InvList u).foldr f2Cons u = [] := by
  have := foldr_inv u (T := []) rfl
  rwa [← f2Reduce_foldr, f2Reduce_red hu] at this

def F2mul (u v : F2) : F2 := ⟨f2Reduce (u.val ++ v.val), red_f2Reduce _⟩
def F2inv (u : F2) : F2 := ⟨f2InvList u.val, red_inv u.property⟩
def F2one : F2 := ⟨[], rfl⟩
def F2ops : GroupOps F2 := ⟨F2mul, F2one, F2inv⟩

theorem F2ops_isF2 : IsF2Ops F2ops := ⟨fun _ _ => rfl, rfl, fun _ => rfl⟩

theorem F2ops_group : IsGroup F2ops where
  mul_assoc a b c := Subtype.ext (f2Reduce_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (f2Reduce_red a.property)
  mul_one a := Subtype.ext (by
    show f2Reduce (a.val ++ []) = a.val
    rw [List.append_nil, f2Reduce_red a.property])
  inv_mul_cancel a := Subtype.ext (by
    show f2Reduce (f2InvList a.val ++ a.val) = []
    rw [f2Reduce_append, f2Reduce_red a.property]
    exact foldr_inv0 a.property)
  mul_inv_cancel a := Subtype.ext (by
    show f2Reduce (a.val ++ f2InvList a.val) = []
    rw [f2Reduce_append, f2Reduce_red (red_inv a.property)]
    have := foldr_inv0 (red_inv a.property)
    rwa [invList_invList] at this)

end P338

namespace P338

def hs (x : F2Letter) : List F2Letter → Int
  | [] => 0
  | y :: _ => brooksPairScore x y

theorem bc_cons (x : F2Letter) (L : List F2Letter) :
    brooksCount (x :: L) = hs x L + brooksCount L := by
  cases L <;> simp [brooksCount, hs]

def bnd : List F2Letter → List F2Letter → Int
  | [], _ => 0
  | [x], ys => hs x ys
  | _ :: y :: r, ys => bnd (y :: r) ys

theorem bc_append (xs ys : List F2Letter) :
    brooksCount (xs ++ ys) = brooksCount xs + brooksCount ys + bnd xs ys := by
  induction xs with
  | nil => simp [brooksCount, bnd]
  | cons x r ih =>
    rw [List.cons_append, bc_cons, ih, bc_cons]
    cases r with
    | nil => simp [hs, bnd, brooksCount, add_comm]
    | cons y r => simp only [hs, bnd, List.cons_append]; ring

theorem score_abs (x y : F2Letter) : -1 ≤ brooksPairScore x y ∧ brooksPairScore x y ≤ 1 := by
  cases x <;> cases y <;> decide

theorem hs_abs (x : F2Letter) (L : List F2Letter) : -1 ≤ hs x L ∧ hs x L ≤ 1 := by
  cases L with
  | nil => simp [hs]
  | cons y r => exact score_abs x y

theorem bnd_abs : ∀ xs ys : List F2Letter, -1 ≤ bnd xs ys ∧ bnd xs ys ≤ 1
  | [], _ => by simp [bnd]
  | [x], ys => hs_abs x ys
  | _ :: y :: r, ys => by simp only [bnd]; exact bnd_abs (y :: r) ys

theorem bnd_snoc : ∀ (L : List F2Letter) (z : F2Letter) (ys : List F2Letter),
    bnd (L ++ [z]) ys = hs z ys
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: y :: r, z, ys => by
    show bnd (y :: (r ++ [z])) ys = _
    exact bnd_snoc (y :: r) z ys

theorem score_inv (x y : F2Letter) :
    brooksPairScore (f2LetterInv y) (f2LetterInv x) = - brooksPairScore x y := by
  cases x <;> cases y <;> rfl

theorem bc_inv (L : List F2Letter) : brooksCount (f2InvList L) = - brooksCount L := by
  induction L with
  | nil => rfl
  | cons x r ih =>
    rw [invList_cons, bc_append, ih, bc_cons]
    cases r with
    | nil => simp [f2InvList, bnd, hs, brooksCount]
    | cons y r =>
      rw [invList_cons, bnd_snoc]
      simp only [hs, score_inv, brooksCount]
      ring

theorem decomp (u v : List F2Letter) (hu : isReduced u = true) :
    ∃ u' c v' : List F2Letter, u = u' ++ c ∧ v = f2InvList c ++ v' ∧
      u.foldr f2Cons v = u' ++ v' := by
  induction u with
  | nil => exact ⟨[], [], v, rfl, rfl, rfl⟩
  | cons x u0 ih =>
    obtain ⟨u0', c0, v0', h1, h2, h3⟩ := ih (red_tail hu)
    rw [List.foldr_cons, h3]
    cases u0' with
    | cons z r =>
      have hz : z ≠ f2LetterInv x := by
        rw [h1] at hu
        exact ((red_cc x z _).1 hu).1
      refine ⟨x :: z :: r, c0, v0', by rw [h1]; rfl, h2, ?_⟩
      rw [List.cons_append, cons_ne x z _ hz]; rfl
    | nil =>
      simp only [List.nil_append] at h1 ⊢
      cases v0' with
      | nil => exact ⟨[x], c0, [], by rw [h1]; rfl, h2, rfl⟩
      | cons y r =>
        by_cases hy : y = f2LetterInv x
        · subst hy
          refine ⟨[], x :: c0, r, by rw [h1]; rfl, ?_, by rw [cons_eq]; rfl⟩
          rw [h2, invList_cons, List.append_assoc]; rfl
        · exact ⟨[x], c0, y :: r, by rw [h1]; rfl, h2, by rw [cons_ne x y r hy]; rfl⟩

theorem bc_defect (u v : F2) :
    -3 ≤ brooksCount u.val + brooksCount v.val - brooksCount (F2mul u v).val ∧
    brooksCount u.val + brooksCount v.val - brooksCount (F2mul u v).val ≤ 3 := by
  have hm : (F2mul u v).val = u.val.foldr f2Cons v.val := by
    show f2Reduce (u.val ++ v.val) = _
    rw [f2Reduce_append, f2Reduce_red v.property]
  obtain ⟨u', c, v', h1, h2, h3⟩ := decomp u.val v.val u.property
  rw [hm, h3, h1, h2, bc_append, bc_append, bc_append, bc_inv]
  have e1 := bnd_abs u' c
  have e2 := bnd_abs (f2InvList c) v'
  have e3 := bnd_abs u' v'
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

def LA : F2 := ⟨[.a], rfl⟩
def LB : F2 := ⟨[.b], rfl⟩
def LAB : F2 := ⟨[.a, .b], rfl⟩

theorem gpow_succ_val (X : F2) (n : Nat) :
    (gpow F2ops X (n + 1)).val = X.val.foldr f2Cons (gpow F2ops X n).val := by
  show f2Reduce (X.val ++ (gpow F2ops X n).val) = _
  rw [f2Reduce_append, f2Reduce_red (gpow F2ops X n).property]

theorem gpow_LA (n : Nat) : (gpow F2ops LA n).val = List.replicate n .a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gpow_succ_val, ih]
    cases n with
    | zero => rfl
    | succ k => simp [LA, List.replicate_succ, f2Cons, f2LetterInv]

theorem gpow_LB (n : Nat) : (gpow F2ops LB n).val = List.replicate n .b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gpow_succ_val, ih]
    cases n with
    | zero => rfl
    | succ k => simp [LB, List.replicate_succ, f2Cons, f2LetterInv]

theorem gpow_LAB (n : Nat) :
    (gpow F2ops LAB n).val = (List.replicate n [F2Letter.a, F2Letter.b]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gpow_succ_val, ih]
    cases n with
    | zero => rfl
    | succ k => simp [LAB, List.replicate_succ, f2Cons, f2LetterInv]

theorem bc_repA (n : Nat) : brooksCount (List.replicate n F2Letter.a) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, bc_cons, ih]
    cases n <;> simp [hs, List.replicate_succ, brooksPairScore]

theorem bc_repB (n : Nat) : brooksCount (List.replicate n F2Letter.b) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, bc_cons, ih]
    cases n <;> simp [hs, List.replicate_succ, brooksPairScore]

theorem bc_repAB (n : Nat) :
    brooksCount (List.replicate n [F2Letter.a, F2Letter.b]).flatten = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.cons_append, List.cons_append,
      List.nil_append, bc_cons, bc_cons, ih]
    cases n
    · simp [hs, brooksPairScore]
    · simp [hs, List.replicate_succ, brooksPairScore]; ring

theorem hom_one {G : Type} {ops : GroupOps G} (hG : IsGroup ops) {h : G → Int}
    (hh : IsHom ops intOrdAbOps h) : h ops.one = 0 := by
  have := hh ops.one ops.one
  rw [hG.one_mul] at this
  change h ops.one = h ops.one + h ops.one at this
  omega

theorem hom_gpow {G : Type} {ops : GroupOps G} (hG : IsGroup ops) {h : G → Int}
    (hh : IsHom ops intOrdAbOps h) (g : G) (n : Nat) : h (gpow ops g n) = n * h g := by
  induction n with
  | zero => simp [gpow, hom_one hG hh]
  | succ n ih =>
    have := hh g (gpow ops g n)
    change h (gpow ops g (n + 1)) = h g + h (gpow ops g n) at this
    rw [this, ih]; push_cast; ring

theorem small {c B : Int} (h : ∀ n : Nat, |(n : Int) * c| ≤ B) : c = 0 := by
  by_contra hc
  have h1 := h (B.natAbs + 1)
  rw [abs_mul] at h1
  have h2 : 1 ≤ |c| := Int.one_le_abs hc
  have h3 : B ≤ (B.natAbs : Int) := Int.le_natAbs
  have h4 : |((B.natAbs + 1 : Nat) : Int)| = (B.natAbs : Int) + 1 := by
    rw [abs_of_nonneg (by positivity)]; push_cast; ring
  rw [h4] at h1
  nlinarith

theorem not_close (k : Int) (hk : k ≠ 0) (h : F2 → Int) (hh : IsHom F2ops intOrdAbOps h)
    (B : Int) (hB : ∀ g : F2, |k * brooksCount g.val - h g| ≤ B) : False := by
  have hA : h LA = 0 := small (B := B) (fun n => by
    have := hB (gpow F2ops LA n)
    rw [gpow_LA, bc_repA, hom_gpow F2ops_group hh] at this
    rwa [mul_zero, zero_sub, abs_neg] at this)
  have hBB : h LB = 0 := small (B := B) (fun n => by
    have := hB (gpow F2ops LB n)
    rw [gpow_LB, bc_repB, hom_gpow F2ops_group hh] at this
    rwa [mul_zero, zero_sub, abs_neg] at this)
  have hAB : h LAB = 0 := by
    have : LAB = F2ops.mul LA LB := Subtype.ext rfl
    rw [this, hh]
    change h LA + h LB = 0
    rw [hA, hBB]; rfl
  apply hk
  refine small (B := B) (fun n => ?_)
  have := hB (gpow F2ops LAB n)
  rw [gpow_LAB, bc_repAB, hom_gpow F2ops_group hh, hAB] at this
  rwa [mul_zero, sub_zero, mul_comm] at this

theorem F2_not_abelian : ¬ IsAbelian F2ops := by
  intro h
  have := congrArg Subtype.val (h LA LB)
  exact absurd this (by decide)

theorem F2_qm : IsQuasimorphism F2ops intOrdAbOps (fun w => brooksCount w.val) := by
  refine ⟨3, (by norm_num : (0:Int) ≤ 3), fun g h => ?_⟩
  have := bc_defect g h
  exact this

theorem F2_not_close_k (k : Int) (hk : k ≠ 0) (H : F2 → Int) (hH : IsHom F2ops intOrdAbOps H)
    (b : F2 → Int) (B : Int) (hb : ∀ g, absLe intOrdAbOps (b g) B)
    (hrel : ∀ g, b g = k * brooksCount g.val - H g) : False := by
  refine not_close k hk H hH B (fun g => ?_)
  rw [← hrel]
  exact abs_le.mpr (hb g)

theorem F2_not_close : ¬ CloseToHom F2ops intOrdAbOps (fun w => brooksCount w.val) := by
  rintro ⟨H, hH, B, _, hB⟩
  exact F2_not_close_k 1 one_ne_zero H hH _ B hB (fun g => by
    change brooksCount g.val + -H g = _; ring)

theorem F2_k (k₁ k₂ : Int) (hk : k₁ ≠ k₂) :
    ¬ IsBoundedCoboundary F2ops intOrdAbOps
      (fun g h => (k₁ - k₂) * coboundary F2ops intOrdAbOps (fun w => brooksCount w.val) g h) := by
  rintro ⟨b, ⟨B, _, hB⟩, hrel⟩
  have hk' : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hk
  refine F2_not_close_k (k₁ - k₂) hk' (fun g => (k₁ - k₂) * brooksCount g.val - b g) ?_ b B hB
    (fun g => by ring)
  intro g₁ g₂
  have := hrel g₁ g₂
  change (k₁ - k₂) * (brooksCount g₁.val + brooksCount g₂.val + -brooksCount (F2mul g₁ g₂).val)
    = b g₁ + b g₂ + -b (F2mul g₁ g₂) at this
  change (k₁ - k₂) * brooksCount (F2mul g₁ g₂).val - b (F2mul g₁ g₂) =
    ((k₁ - k₂) * brooksCount g₁.val - b g₁) + ((k₁ - k₂) * brooksCount g₂.val - b g₂)
  linear_combination -this

end P338

namespace P338

def gops (G : Type) [Group G] : GroupOps G := ⟨(· * ·), 1, (·⁻¹)⟩
def vops (V : Type) [AddCommGroup V] [LinearOrder V] : OrdAbOps V := ⟨(· + ·), 0, Neg.neg, (· ≤ ·)⟩

section core
variable {G V : Type} [Group G] [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]

@[simp] theorem gops_mul (a b : G) : (gops G).mul a b = a * b := rfl
@[simp] theorem gops_one : (gops G).one = 1 := rfl
@[simp] theorem gops_inv (a : G) : (gops G).inv a = a⁻¹ := rfl
@[simp] theorem vops_add (a b : V) : (vops V).add a b = a + b := rfl
@[simp] theorem vops_zero : (vops V).zero = 0 := rfl
@[simp] theorem vops_neg (a : V) : (vops V).neg a = -a := rfl
@[simp] theorem vops_le (a b : V) : (vops V).le a b ↔ a ≤ b := Iff.rfl
@[simp] theorem osub_v (a b : V) : osub (vops V) a b = a - b := (sub_eq_add_neg a b).symm
@[simp] theorem cob_v (φ : G → V) (g h : G) :
    coboundary (gops G) (vops V) φ g h = φ g + φ h - φ (g * h) := (sub_eq_add_neg _ _).symm
@[simp] theorem absLe_v (x d : V) : absLe (vops V) x d ↔ |x| ≤ d := abs_le.symm
@[simp] theorem nsmul_v (n : ℕ) (x : V) : nsmul (vops V) n x = n • x := by
  induction n with
  | zero => rw [zero_nsmul]; rfl
  | succ n ih =>
    show x + nsmul (vops V) n x = _
    rw [ih, succ_nsmul, add_comm]
@[simp] theorem gpow_g (g : G) (n : ℕ) : gpow (gops G) g n = g ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    show g * gpow (gops G) g n = _
    rw [ih, pow_succ']
@[simp] theorem comm_g (a b : G) : comm (gops G) a b = a * b * a⁻¹ * b⁻¹ := rfl

theorem cocycle_cob (φ : G → V) :
    IsTwoCocycle (gops G) (vops V) (coboundary (gops G) (vops V) φ) := by
  intro g h k
  simp only [cob_v, gops_mul, vops_add, mul_assoc]
  abel

theorem core1 : ComparisonKernelTrivial (gops G) (vops V) ↔
    ∀ φ : G → V, IsQuasimorphism (gops G) (vops V) φ → CloseToHom (gops G) (vops V) φ := by
  constructor
  · intro hK φ hφ
    obtain ⟨b, ⟨B, hB0, hB⟩, hfb⟩ := hK _ ⟨cocycle_cob φ, hφ, φ, fun _ _ => rfl⟩
    refine ⟨fun g => φ g - b g, ?_, B, hB0, fun g => ?_⟩
    · intro g h
      have h1 := hfb g h
      simp only [cob_v] at h1
      simp only [gops_mul, vops_add]
      have h2 : φ (g * h) - b (g * h) = (φ g - b g) + (φ h - b h) -
          ((φ g + φ h - φ (g * h)) - (b g + b h - b (g * h))) := by abel
      rw [h2, h1, sub_self, sub_zero]
    · have := hB g
      simp only [absLe_v, osub_v] at this ⊢
      rwa [sub_sub_cancel]
  · rintro hQ f ⟨_, ⟨B, hB0, hB⟩, φ, hfφ⟩
    have hφ : IsQuasimorphism (gops G) (vops V) φ :=
      ⟨B, hB0, fun g h => by rw [← hfφ]; exact hB g h⟩
    obtain ⟨h, hh, hb⟩ := hQ φ hφ
    refine ⟨fun g => osub (vops V) (φ g) (h g), hb, fun g k => ?_⟩
    rw [hfφ]
    have := hh g k
    simp only [cob_v, osub_v, gops_mul, vops_add] at this ⊢
    rw [this]
    abel

theorem abs5 (p q r s t : V) : |p + q - r - s - t| ≤ |p| + |q| + |r| + |s| + |t| :=
  calc |p + q - r - s - t| ≤ |p + q - r - s| + |t| := abs_sub _ _
    _ ≤ (|p + q - r| + |s|) + |t| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ ((|p + q| + |r|) + |s|) + |t| := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    _ ≤ (((|p| + |q|) + |r|) + |s|) + |t| :=
      add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl

section qm
variable {φ : G → V} {D : V} (hD : ∀ g h, |φ g + φ h - φ (g * h)| ≤ D)
include hD

theorem qm_one : |φ 1| ≤ D := by
  have := hD 1 1
  rwa [mul_one, add_sub_cancel_right] at this

theorem qm_inv (a : G) : |φ a + φ a⁻¹| ≤ D + D := by
  have h1 := hD a a⁻¹
  rw [mul_inv_cancel] at h1
  have : φ a + φ a⁻¹ = (φ a + φ a⁻¹ - φ 1) + φ 1 := by abel
  rw [this]
  exact (abs_add_le _ _).trans (add_le_add h1 (qm_one hD))

theorem qm_mul (x y : G) : |φ (x * y)| ≤ |φ x| + |φ y| + D := by
  have : φ (x * y) = φ x + φ y - (φ x + φ y - φ (x * y)) := by abel
  rw [this]
  exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (hD x y))

theorem qm_comm (a b : G) :
    |φ (a * b * a⁻¹ * b⁻¹)| ≤ |φ a + φ a⁻¹| + |φ b + φ b⁻¹| + D + D + D := by
  have : φ (a * b * a⁻¹ * b⁻¹) = (φ a + φ a⁻¹) + (φ b + φ b⁻¹) - (φ a + φ b - φ (a * b))
      - (φ (a * b) + φ a⁻¹ - φ (a * b * a⁻¹))
      - (φ (a * b * a⁻¹) + φ b⁻¹ - φ (a * b * a⁻¹ * b⁻¹)) := by abel
  rw [this]
  exact (abs5 _ _ _ _ _).trans (add_le_add (add_le_add (add_le_add le_rfl (hD _ _))
    (hD _ _)) (hD _ _))

theorem qm_prod {C C0 : V} (hC : ∀ a b : G, |φ (a * b * a⁻¹ * b⁻¹)| ≤ C) (h1 : |φ 1| ≤ C0)
    {k : ℕ} {x : G} (hx : IsProdOfCommutators (gops G) k x) : |φ x| ≤ C0 + k • (C + D) := by
  induction hx with
  | zero => simpa using h1
  | succ a b _ ih =>
    simp only [gops_mul, comm_g]
    refine (qm_mul hD _ _).trans ?_
    refine (add_le_add (add_le_add (hC a b) ih) le_rfl).trans (le_of_eq ?_)
    rw [succ_nsmul]
    abel

end qm

theorem ckt_of_bdd (H : ∀ φ : G → V, IsQuasimorphism (gops G) (vops V) φ → IsBounded1 (vops V) φ) :
    ComparisonKernelTrivial (gops G) (vops V) := by
  rintro f ⟨_, ⟨B, hB0, hB⟩, φ, hfφ⟩
  have hφ : IsQuasimorphism (gops G) (vops V) φ :=
    ⟨B, hB0, fun g h => by rw [← hfφ]; exact hB g h⟩
  exact ⟨φ, H φ hφ, hfφ⟩

theorem core2a (hU : IsUniformlyPerfect (gops G)) : ComparisonKernelTrivial (gops G) (vops V) := by
  apply ckt_of_bdd
  rintro φ ⟨D, hD0, hD⟩
  simp only [cob_v, absLe_v] at hD
  simp only [vops_le, vops_zero] at hD0
  obtain ⟨K, hK⟩ := hU
  have hE : (0 : V) ≤ (D + D) + (D + D) + D + D + D + D := by
    have := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hD0 hD0)
      (add_nonneg hD0 hD0)) hD0) hD0) hD0) hD0
    exact this
  refine ⟨D + K • ((D + D) + (D + D) + D + D + D + D), add_nonneg hD0 (nsmul_nonneg hE K),
    fun g => ?_⟩
  obtain ⟨k, hk, hp⟩ := hK g
  rw [absLe_v]
  have := qm_prod hD (C := (D + D) + (D + D) + D + D + D)
    (fun a b => (qm_comm hD a b).trans (add_le_add (add_le_add (add_le_add (add_le_add
      (qm_inv hD a) (qm_inv hD b)) le_rfl) le_rfl) le_rfl)) (qm_one hD) hp
  exact this.trans (add_le_add le_rfl (nsmul_le_nsmul_left hE hk))

theorem pow_bound {φ : G → V} {D : V} (hD : ∀ g h, |φ g + φ h - φ (g * h)| ≤ D) (g : G) (n : ℕ) :
    |φ (g ^ n) - n • φ g| ≤ (n + 1) • D := by
  induction n with
  | zero => simpa using qm_one hD
  | succ n ih =>
    have e : φ (g ^ (n + 1)) - (n + 1) • φ g =
        (φ (g ^ n) - n • φ g) - (φ g + φ (g ^ n) - φ (g * g ^ n)) := by
      rw [pow_succ', succ_nsmul]; abel
    rw [e, succ_nsmul (n := n + 1)]
    exact (abs_sub _ _).trans (add_le_add ih (hD _ _))

theorem le_nsmul_self {x : V} (hx : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N) : x ≤ N • x := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [succ_nsmul]
  exact le_add_of_nonneg_left (nsmul_nonneg hx M)

theorem core2b (hB : HasBoundedExponent (gops G)) : ComparisonKernelTrivial (gops G) (vops V) := by
  apply ckt_of_bdd
  rintro φ ⟨D, hD0, hD⟩
  simp only [cob_v, absLe_v] at hD
  simp only [vops_le, vops_zero] at hD0
  obtain ⟨N, hN, hN1⟩ := hB
  simp only [gpow_g, gops_one] at hN1
  refine ⟨D + (N + 1) • D, add_nonneg hD0 (nsmul_nonneg hD0 _), fun g => ?_⟩
  rw [absLe_v]
  have h1 := pow_bound hD g N
  rw [hN1 g] at h1
  have e : N • φ g = φ 1 - (φ 1 - N • φ g) := by abel
  have h2 : |N • φ g| ≤ D + (N + 1) • D := by
    rw [e]; exact (abs_sub _ _).trans (add_le_add (qm_one hD) h1)
  rw [abs_nsmul] at h2
  exact (le_nsmul_self (abs_nonneg _) hN).trans h2

section hom
variable (harch : ∀ x y : V, (vops V).le (vops V).zero x → (vops V).le (vops V).zero y →
    (∀ n : Nat, (vops V).le (nsmul (vops V) n x) y) → x = (vops V).zero)
include harch

theorem arch_eq {d C : V} (h : ∀ n : ℕ, |n • d| ≤ C) : d = 0 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0)
  have := harch |d| C (abs_nonneg _) hC (fun n => by
    simp only [nsmul_v, vops_le]; rw [← abs_nsmul]; exact h n)
  exact abs_eq_zero.mp this

theorem core3 :
    (∀ φ : G → V, IsHomogeneousQM (gops G) (vops V) φ →
      ∀ a b : G, φ ((gops G).mul ((gops G).mul a b) ((gops G).inv a)) = φ b) ∧
    (IsAbelian (gops G) → ∀ φ : G → V, IsHomogeneousQM (gops G) (vops V) φ →
      IsHom (gops G) (vops V) φ) ∧
    (HasVanishingScl (gops G) → ∀ φ : G → V, IsHomogeneousQM (gops G) (vops V) φ →
      ∀ g : G, φ g = (vops V).zero) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro φ ⟨⟨D, hD0, hD⟩, hpow, hinv⟩ a b
    simp only [cob_v, absLe_v] at hD
    simp only [gpow_g, nsmul_v] at hpow
    simp only [gops_inv, vops_neg] at hinv
    simp only [gops_mul, gops_inv]
    apply eq_of_sub_eq_zero
    apply arch_eq harch (C := D + D)
    intro n
    have key : ∀ y : G, φ (a * y * a⁻¹) - φ y = -(φ a + φ y - φ (a * y)) -
        (φ (a * y) + φ a⁻¹ - φ (a * y * a⁻¹)) := by
      intro y; rw [hinv a]; abel
    rw [nsmul_sub, ← hpow, ← hpow, conj_pow, key]
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact hD _ _) (hD _ _))
  · rintro hab φ ⟨⟨D, hD0, hD⟩, hpow, hinv⟩ g h
    simp only [cob_v, absLe_v] at hD
    simp only [gpow_g, nsmul_v] at hpow
    simp only [gops_mul, vops_add]
    apply eq_of_sub_eq_zero
    apply arch_eq harch (C := D)
    intro n
    have hc : Commute g h := hab g h
    rw [nsmul_sub, nsmul_add, ← hpow, ← hpow, ← hpow, hc.mul_pow]
    have e : φ (g ^ n * h ^ n) - (φ (g ^ n) + φ (h ^ n)) =
        -(φ (g ^ n) + φ (h ^ n) - φ (g ^ n * h ^ n)) := by abel
    rw [e, abs_neg]
    exact hD _ _
  · rintro hscl φ ⟨⟨D, hD0, hD⟩, hpow, hinv⟩ g
    simp only [cob_v, absLe_v] at hD
    simp only [vops_le, vops_zero] at hD0
    simp only [gpow_g, nsmul_v] at hpow
    simp only [gops_inv, vops_neg] at hinv
    simp only [vops_zero]
    have h1 : φ 1 = 0 := by have := hpow 1 0; rwa [pow_zero, zero_nsmul] at this
    have hC : ∀ a b : G, |φ (a * b * a⁻¹ * b⁻¹)| ≤ 0 + 0 + D + D + D := by
      intro a b
      have := qm_comm hD a b
      rwa [hinv a, hinv b, add_neg_cancel, add_neg_cancel, abs_zero] at this
    set E : V := 0 + 0 + D + D + D + D with hEdef
    have hE : 0 ≤ E := by
      rw [hEdef, zero_add, zero_add]
      exact add_nonneg (add_nonneg (add_nonneg hD0 hD0) hD0) hD0
    have hx : 0 ≤ |φ g| := abs_nonneg _
    have hM : ∀ M : ℕ, M • |φ g| ≤ E := by
      intro M
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · rw [zero_nsmul]; exact hE
      obtain ⟨n, k, hn, hp, hlt⟩ := hscl g M hMpos
      simp only [gpow_g] at hp
      have hb := qm_prod hD hC (C0 := 0) (by rw [h1, abs_zero]) hp
      rw [zero_add, hpow, abs_nsmul] at hb
      have h2 : (M * k) • |φ g| ≤ n • |φ g| := nsmul_le_nsmul_left hx (le_of_lt hlt)
      rw [mul_nsmul] at h2
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [zero_nsmul] at hb
        have : |φ g| ≤ 0 := (le_nsmul_self hx hn).trans hb
        have hz : |φ g| = 0 := le_antisymm this hx
        rw [hz, nsmul_zero]; exact hE
      · exact le_of_nsmul_le_nsmul_right (Nat.pos_iff_ne_zero.mp hkpos) (h2.trans hb)
    have := harch |φ g| E hx hE (fun n => by simp only [nsmul_v, vops_le]; exact hM n)
    exact abs_eq_zero.mp this

end hom
end core

end P338

namespace P338

def WG {G : Type} (Gops : GroupOps G) (_ : IsGroup Gops) : Type := G
def WV {V : Type} (Vops : OrdAbOps V) (_ : IsOrdAbGrp Vops) : Type := V

instance instGroupWG {G : Type} (Gops : GroupOps G) (hG : IsGroup Gops) : Group (WG Gops hG) where
  mul := Gops.mul
  one := Gops.one
  inv := Gops.inv
  mul_assoc := hG.mul_assoc
  one_mul := hG.one_mul
  mul_one := hG.mul_one
  inv_mul_cancel := hG.inv_mul_cancel

instance instACGWV {V : Type} (Vops : OrdAbOps V) (hV : IsOrdAbGrp Vops) :
    AddCommGroup (WV Vops hV) where
  add := Vops.add
  zero := Vops.zero
  neg := Vops.neg
  add_assoc := hV.add_assoc
  zero_add := hV.zero_add
  add_zero := hV.add_zero
  add_comm := hV.add_comm
  nsmul := fun n x => OMA.S_mo_338000.nsmul Vops n x
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ x => hV.add_comm x _
  sub := fun a b => Vops.add a (Vops.neg b)
  sub_eq_add_neg := fun _ _ => rfl
  zsmul := fun z x => match z with
    | Int.ofNat n => OMA.S_mo_338000.nsmul Vops n x
    | Int.negSucc n => Vops.neg (OMA.S_mo_338000.nsmul Vops (n + 1) x)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ x => hV.add_comm x _
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := fun a => (hV.add_comm _ _).trans (hV.add_neg_cancel a)

noncomputable instance instLOWV {V : Type} (Vops : OrdAbOps V) (hV : IsOrdAbGrp Vops) :
    LinearOrder (WV Vops hV) where
  le := Vops.le
  le_refl := hV.le_refl
  le_trans := hV.le_trans
  le_antisymm := hV.le_antisymm
  le_total := hV.le_total
  toDecidableLE := Classical.decRel _

instance instOrdWV {V : Type} (Vops : OrdAbOps V) (hV : IsOrdAbGrp Vops) :
    IsOrderedAddMonoid (WV Vops hV) where
  add_le_add_left a b h c := by
    have := hV.add_le_add_left a b c h
    show Vops.le (Vops.add a c) (Vops.add b c)
    rw [hV.add_comm a c, hV.add_comm b c]
    exact this

theorem nsmul_int (n : Nat) (x : Int) : nsmul intOrdAbOps n x = n * x := by
  induction n with
  | zero => simp [nsmul, intOrdAbOps]
  | succ n ih =>
    show x + nsmul intOrdAbOps n x = _
    rw [ih]; push_cast; ring

theorem intGrp : IsOrdAbGrp intOrdAbOps where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg_cancel := Int.add_right_neg
  add_comm := Int.add_comm
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  le_antisymm := fun _ _ => Int.le_antisymm
  le_total := Int.le_total
  add_le_add_left := fun _ _ c h => Int.add_le_add_left h c
  archimedean := by
    intro x y hx hy h
    have h1 := h (y.toNat + 1)
    rw [nsmul_int] at h1
    change (0:Int) ≤ x at hx
    change ((y.toNat + 1 : Nat) : Int) * x ≤ y at h1
    change x = 0
    push_cast at h1
    have : (y.toNat : Int) = y := Int.toNat_of_nonneg hy
    rw [this] at h1
    nlinarith

theorem s3Group : IsGroup s3Ops where
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  inv_mul_cancel := by intro a; cases a <;> rfl
  mul_inv_cancel := by intro a; cases a <;> rfl

theorem s3NotAb : ¬ IsAbelian s3Ops := by
  intro h
  have := h S3Elem.r S3Elem.s
  exact absurd this (by decide)

theorem s3BE : HasBoundedExponent s3Ops := ⟨6, by norm_num, by intro g; cases g <;> rfl⟩

end P338

open P338 in
theorem OMA.solution : type_of% @OMA.S_mo_338000.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G V Gops Vops hG hV
    exact core1 (G := WG Gops hG) (V := WV Vops hV)
  · intro G V Gops Vops hG hV
    exact ⟨core2a (G := WG Gops hG) (V := WV Vops hV), core2b (G := WG Gops hG) (V := WV Vops hV)⟩
  · intro G V Gops Vops hG hV
    exact core3 (G := WG Gops hG) (V := WV Vops hV) hV.archimedean
  · exact ⟨intGrp, s3Group, s3NotAb, s3BE,
      core2b (G := WG s3Ops s3Group) (V := WV intOrdAbOps intGrp) s3BE⟩
  · refine ⟨F2ops, F2ops_isF2, F2ops_group, F2_not_abelian, F2_qm, F2_not_close, ?_, F2_k⟩
    intro h
    exact F2_not_close
      (((core1 (G := WG F2ops F2ops_group) (V := WV intOrdAbOps intGrp)).1 h) _ F2_qm)
