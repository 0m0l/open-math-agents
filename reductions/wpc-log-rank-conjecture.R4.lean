import OMAStatements.S_wpc_log_rank_conjecture
import Mathlib

/-!
# Twin-free reduction of the log-rank conjecture

Merging equal rows and equal columns of a Boolean matrix changes neither the real rank of its
communication matrix nor its deterministic communication complexity, since protocols transfer
in both directions along the quotient maps. After merging, the rows are pairwise distinct
`0/1` vectors in a space of dimension `r = rank`. Every row is determined by its entries on
any family of columns that spans the column space, and such a family can be chosen with
exactly `r` members. So a twin-free matrix of rank `r` has at most `2^r` rows, and likewise
at most `2^r` columns.

A twin-free matrix of rank at most `1` therefore has at most two rows, and is computed by a
depth-two protocol: Alice announces her row, then Bob announces the answer.

* `H1` (open core) asks for the log-rank bound only for twin-free `Fin m × Fin n` matrices of
  rank at least `2` whose dimensions are at most `2^rank`, with no additive constant. For each
  fixed rank it is a statement about finitely many matrices.
* `H2` (true) is the counting fact above: distinct `0/1` rows number at most `2^rank`. It is
  applied to the merged matrix and to its transpose.

`main` proves the invariance of rank and of communication complexity under merging, and the
rank `≤ 1` base case.
-/

namespace OMA.R_wpc_log_rank_conjecture_R4

open OMA.S_wpc_log_rank_conjecture

/-- Log-rank for twin-free matrices (distinct rows and distinct columns) of rank at least
two, whose dimensions are at most `2 ^ rank`, with a purely multiplicative constant. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    Function.Injective f → Function.Injective (Function.swap f) →
    2 ≤ (commMatrix f).rank →
    m ≤ 2 ^ (commMatrix f).rank → n ≤ 2 ^ (commMatrix f).rank →
    (commComplexity f : ℝ) ≤ C * Real.logb 2 (commMatrix f).rank ^ k

/-- A Boolean matrix with pairwise distinct rows has at most `2 ^ rank` rows. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (f : Fin m → Fin n → Bool), Function.Injective f → m ≤ 2 ^ (commMatrix f).rank

lemma protocol_comap {X Y X' Y' : Type} (u : X → X') (v : Y → Y') (P : Protocol X' Y') :
    ∃ Q : Protocol X Y, Q.depth = P.depth ∧ ∀ x y, Q.eval x y = P.eval (u x) (v y) := by
  induction P with
  | leaf b => exact ⟨.leaf b, rfl, fun _ _ => rfl⟩
  | alice a p q ihp ihq =>
    obtain ⟨P1, h1, e1⟩ := ihp
    obtain ⟨Q1, h2, e2⟩ := ihq
    exact ⟨.alice (a ∘ u) P1 Q1, by simp [Protocol.depth, h1, h2],
      fun x y => by simp [Protocol.eval, e1, e2]⟩
  | bob b p q ihp ihq =>
    obtain ⟨P1, h1, e1⟩ := ihp
    obtain ⟨Q1, h2, e2⟩ := ihq
    exact ⟨.bob (b ∘ v) P1 Q1, by simp [Protocol.depth, h1, h2],
      fun x y => by simp [Protocol.eval, e1, e2]⟩

lemma commComplexity_eq_of_factor {X Y X' Y' : Type} (f : X → Y → Bool) (g : X' → Y' → Bool)
    (u : X → X') (v : Y → Y') (u' : X' → X) (v' : Y' → Y)
    (h1 : ∀ x y, f x y = g (u x) (v y)) (h2 : ∀ x y, g x y = f (u' x) (v' y)) :
    commComplexity f = commComplexity g := by
  unfold commComplexity
  congr 1
  ext d
  constructor
  · rintro ⟨P, hd, hP⟩
    obtain ⟨Q, hQ, eQ⟩ := protocol_comap u' v' P
    exact ⟨Q, hQ.trans hd, fun x y => by rw [eQ, hP, h2]⟩
  · rintro ⟨P, hd, hP⟩
    obtain ⟨Q, hQ, eQ⟩ := protocol_comap u v P
    exact ⟨Q, hQ.trans hd, fun x y => by rw [eQ, hP, h1]⟩

/-- A matrix with at most two rows is computed by a depth-two protocol. -/
lemma commComplexity_le_two {m n : ℕ} (g : Fin m → Fin n → Bool) (hm : m ≤ 2) :
    commComplexity g ≤ 2 := by
  let g' : ℕ → Fin n → Bool := fun i j => if h : i < m then g ⟨i, h⟩ j else false
  let P : Protocol (Fin m) (Fin n) :=
    .alice (fun i => decide (i.val = 1))
      (.bob (fun j => g' 0 j) (.leaf false) (.leaf true))
      (.bob (fun j => g' 1 j) (.leaf false) (.leaf true))
  have hP : ∀ i j, P.eval i j = g i j := by
    intro i j
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    have hg : ∀ t, i.val = t → g' t j = g i j := by
      intro t ht; subst ht; simp [g', i.isLt]
    rcases hi with h | h
    · simp only [P, Protocol.eval, h, hg 0 h]
      cases g i j <;> simp
    · simp only [P, Protocol.eval, h, hg 1 h]
      cases g i j <;> simp
  have hd : P.depth = 2 := by simp [P, Protocol.depth]
  exact Nat.sInf_le ⟨P, hd, hP⟩

theorem main : H1 → H2 → type_of% @OMA.S_wpc_log_rank_conjecture.main := by
  rintro ⟨k, C, hC⟩ hcount
  refine ⟨k, max C 2, ?_⟩
  intro X Y _ _ _ _ f
  classical
  -- merge equal rows and equal columns
  let RX := Finset.univ.image f
  let RY := Finset.univ.image (fun y x => f x y)
  let eX := RX.equivFin
  let eY := RY.equivFin
  let rx : X → Fin RX.card := fun x => eX ⟨f x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let ry : Y → Fin RY.card :=
    fun y => eY ⟨fun x => f x y, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have rx_eq : ∀ x x', rx x = rx x' ↔ f x = f x' := by
    intro x x'
    constructor
    · intro h; exact congrArg Subtype.val (eX.injective h)
    · intro h; exact congrArg eX (Subtype.ext h)
  have ry_eq : ∀ y y', ry y = ry y' ↔ (fun x => f x y) = (fun x => f x y') := by
    intro y y'
    constructor
    · intro h; exact congrArg Subtype.val (eY.injective h)
    · intro h; exact congrArg eY (Subtype.ext h)
  have hrx : Function.Surjective rx := by
    intro i
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (eX.symm i).2
    refine ⟨x, ?_⟩
    have : (⟨f x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : RX) = eX.symm i :=
      Subtype.ext hx
    change eX _ = i
    rw [this, Equiv.apply_symm_apply]
  have hry : Function.Surjective ry := by
    intro j
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp (eY.symm j).2
    refine ⟨y, ?_⟩
    have : (⟨fun x => f x y, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : RY) = eY.symm j :=
      Subtype.ext hy
    change eY _ = j
    rw [this, Equiv.apply_symm_apply]
  let sx := Function.surjInv hrx
  let sy := Function.surjInv hry
  have hsx : ∀ i, rx (sx i) = i := Function.surjInv_eq hrx
  have hsy : ∀ j, ry (sy j) = j := Function.surjInv_eq hry
  have rowx : ∀ x, f (sx (rx x)) = f x := fun x => (rx_eq _ _).mp (hsx (rx x))
  have coly : ∀ x y, f x (sy (ry y)) = f x y := fun x y =>
    congrFun ((ry_eq _ _).mp (hsy (ry y))) x
  let g : Fin RX.card → Fin RY.card → Bool := fun i j => f (sx i) (sy j)
  have hfg : ∀ x y, f x y = g (rx x) (ry y) := by
    intro x y
    simp only [g, coly, rowx]
  have hD : commComplexity f = commComplexity g :=
    commComplexity_eq_of_factor f g rx ry sx sy hfg (fun _ _ => rfl)
  have hR : (commMatrix f).rank = (commMatrix g).rank := by
    apply le_antisymm
    · have : commMatrix f = (commMatrix g).submatrix rx ry := by
        ext x y; simp [commMatrix, hfg]
      rw [this]; exact Matrix.rank_submatrix_le _ _ _
    · exact Matrix.rank_submatrix_le (commMatrix f) sx sy
  have ginj : Function.Injective g := by
    intro i i' h
    have hf : f (sx i) = f (sx i') := by
      funext y
      rw [← coly (sx i) y, ← coly (sx i') y]
      exact congrFun h (ry y)
    rw [← hsx i, ← hsx i', (rx_eq _ _).mpr hf]
  have ginj' : Function.Injective (Function.swap g) := by
    intro j j' h
    have hf : (fun x => f x (sy j)) = (fun x => f x (sy j')) := by
      funext x
      rw [← rowx x]
      exact congrFun h (rx x)
    rw [← hsy j, ← hsy j', (ry_eq _ _).mpr hf]
  have hm : RX.card ≤ 2 ^ (commMatrix g).rank := by
    exact hcount _ _ g ginj
  have hn : RY.card ≤ 2 ^ (commMatrix g).rank := by
    have h1 := hcount _ _ (Function.swap g) ginj'
    have h2 : commMatrix (Function.swap g) = (commMatrix g).transpose := by
      ext j i; rfl
    rw [h2, Matrix.rank_transpose] at h1
    exact h1
  rw [hD, hR]
  have hlog : 0 ≤ Real.logb 2 ((commMatrix g).rank : ℝ) ^ k := by
    apply pow_nonneg
    rcases Nat.eq_zero_or_pos (commMatrix g).rank with h0 | hpos
    · simp [h0]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)
  have hCmax : C ≤ max C 2 := le_max_left _ _
  have h2max : (2 : ℝ) ≤ max C 2 := le_max_right _ _
  by_cases hr : 2 ≤ (commMatrix g).rank
  · have hb := hC _ _ g ginj ginj' hr hm hn
    calc (commComplexity g : ℝ) ≤ C * Real.logb 2 ((commMatrix g).rank : ℝ) ^ k := hb
      _ ≤ max C 2 * Real.logb 2 ((commMatrix g).rank : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hCmax hlog
      _ ≤ max C 2 * Real.logb 2 ((commMatrix g).rank : ℝ) ^ k + max C 2 := by linarith
  · have hpow : 2 ^ (commMatrix g).rank ≤ 2 := by
      have : (commMatrix g).rank ≤ 1 := by omega
      calc 2 ^ (commMatrix g).rank ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
        _ = 2 := by norm_num
    have hD2 : (commComplexity g : ℝ) ≤ 2 := by
      exact_mod_cast commComplexity_le_two g (hm.trans hpow)
    have : 0 ≤ max C 2 * Real.logb 2 ((commMatrix g).rank : ℝ) ^ k :=
      mul_nonneg (by linarith) hlog
    linarith

end OMA.R_wpc_log_rank_conjecture_R4
