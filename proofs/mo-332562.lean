import OMAStatements.S_mo_332562
import Mathlib

open OMA.S_mo_332562

namespace OMA.P_mo_332562

instance instFintypeTC : Fintype TileColor :=
  ⟨{TileColor.red, TileColor.green, TileColor.blue}, by intro x; cases x <;> simp⟩

def ir (x : TileColor) : ℕ := if x = TileColor.red then 1 else 0

lemma tri_vals : ∀ x y z : TileColor, x ≠ y → y ≠ z → z ≠ x → ir x + ir y + ir z = 1 := by
  decide

lemma five_vals : ∀ x0 x1 x2 x3 x4 : TileColor, x0 ≠ x1 → x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x4 →
    x4 ≠ x0 → 1 ≤ ir x0 + ir x1 + ir x2 + ir x3 + ir x4 ∧
      ir x0 + ir x1 + ir x2 + ir x3 + ir x4 ≤ 2 := by
  decide

lemma edge_vals : ∀ x y : TileColor, x ≠ y → ir x + ir y ≤ 1 := by
  decide

lemma tri_gen {V : Type} {adj : V → V → Prop} {c : V → TileColor}
    (hc : IsProper3Coloring adj c) (a b d : V) (h : IsTriangle adj a b d) :
    indRed c a + indRed c b + indRed c d = 1 :=
  tri_vals _ _ _ (hc _ _ h.1) (hc _ _ h.2.1) (hc _ _ h.2.2)

lemma five_gen {V : Type} {adj : V → V → Prop} {c : V → TileColor}
    (hc : IsProper3Coloring adj c) (v₀ v₁ v₂ v₃ v₄ : V)
    (h : IsFiveCycle adj v₀ v₁ v₂ v₃ v₄) :
    1 ≤ indRed c v₀ + indRed c v₁ + indRed c v₂ + indRed c v₃ + indRed c v₄ ∧
      indRed c v₀ + indRed c v₁ + indRed c v₂ + indRed c v₃ + indRed c v₄ ≤ 2 :=
  five_vals _ _ _ _ _ (hc _ _ h.1) (hc _ _ h.2.1) (hc _ _ h.2.2.1) (hc _ _ h.2.2.2.1)
    (hc _ _ h.2.2.2.2)

lemma edge_gen {V : Type} {adj : V → V → Prop} {c : V → TileColor}
    (hc : IsProper3Coloring adj c) (u v : V) (h : adj u v) :
    indRed c u + indRed c v ≤ 1 :=
  edge_vals _ _ (hc _ _ h)

lemma no2 {V : Type} (adj : V → V → Prop) (a b d : V) (h : IsTriangle adj a b d) :
    ¬ ∃ c₂ : V → Bool, IsProper2Coloring adj c₂ := by
  rintro ⟨c₂, hc⟩
  have h1 := hc _ _ h.1
  have h2 := hc _ _ h.2.1
  have h3 := hc _ _ h.2.2
  revert h1 h2 h3
  generalize c₂ a = x
  generalize c₂ b = y
  generalize c₂ d = z
  revert x y z
  decide

lemma redCount_eq {V : Type} [Fintype V] (c : V → TileColor) :
    redCount c = ∑ v, indRed c v :=
  Finset.card_filter _ _

lemma red_add_nonred {V : Type} [Fintype V] (c : V → TileColor) :
    redCount c + nonRedCount c = Fintype.card V := by
  unfold redCount nonRedCount
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have : ∀ v, ((if c v = TileColor.red then 1 else 0) +
      (if c v ≠ TileColor.red then 1 else 0) : ℕ) = 1 := by
    intro v; by_cases h : c v = TileColor.red <;> simp [h]
  simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

section general

variable {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

def Fp (c : V → TileColor) (u v : V) : ℕ :=
  if c u = TileColor.red ∧ c v ≠ TileColor.red ∧ adj u v then 1 else 0

def Gp (c : V → TileColor) (u v : V) : ℕ :=
  if c u ≠ TileColor.red ∧ c v ≠ TileColor.red ∧ adj u v then 1 else 0

lemma deg_symm (hreg : Is4Regular adj) (v : V) :
    (∑ u, if adj u v then 1 else 0 : ℕ) = 4 := by
  have hs := hreg.2.1
  have : (∑ u, if adj u v then 1 else 0 : ℕ) = ∑ u, if adj v u then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro u _
    by_cases h1 : adj u v
    · rw [if_pos h1, if_pos (hs _ _ h1)]
    · have h2 : ¬ adj v u := fun h => h1 (hs _ _ h)
      rw [if_neg h1, if_neg h2]
  rw [this, ← Finset.card_filter]
  exact hreg.2.2 v

lemma row_red (hreg : Is4Regular adj) (c : V → TileColor) (hc : IsProper3Coloring adj c)
    (u : V) : ∑ v, Fp adj c u v = if c u = TileColor.red then 4 else 0 := by
  unfold Fp
  by_cases hu : c u = TileColor.red
  · rw [if_pos hu, ← hreg.2.2 u, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : adj u v
    · have : c v ≠ TileColor.red := fun h' => hc u v h (hu.trans h'.symm)
      rw [if_pos ⟨hu, this, h⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2.2), if_neg h]
  · rw [if_neg hu]
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg (fun h' => hu h'.1)]

lemma F_le (c : V → TileColor) (v : V) (u : V) :
    Fp adj c u v ≤ if adj u v then 1 else 0 := by
  unfold Fp
  by_cases h : adj u v
  · rw [if_pos h]; split_ifs <;> omega
  · rw [if_neg h, if_neg (fun h' => h h'.2.2)]

lemma col_le (hreg : Is4Regular adj) (c : V → TileColor) (v : V) :
    ∑ u, Fp adj c u v ≤ if c v ≠ TileColor.red then 4 else 0 := by
  by_cases hv : c v ≠ TileColor.red
  · rw [if_pos hv, ← deg_symm adj hreg v]
    exact Finset.sum_le_sum (fun u _ => F_le adj c v u)
  · rw [if_neg hv]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro u _
    unfold Fp
    rw [if_neg (fun h' => hv h'.2.1)]

lemma P_eq (hreg : Is4Regular adj) (c : V → TileColor) (hc : IsProper3Coloring adj c) :
    ∑ v, ∑ u, Fp adj c u v = 4 * redCount c := by
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun u _ => row_red adj hreg c hc u), redCount_eq,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  unfold indRed
  split_ifs <;> simp

lemma N_eq (c : V → TileColor) :
    ∑ v, (if c v ≠ TileColor.red then 4 else 0 : ℕ) = 4 * nonRedCount c := by
  unfold nonRedCount
  rw [Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> simp

lemma part1a (hreg : Is4Regular adj) (c : V → TileColor) (hc : IsProper3Coloring adj c) :
    redCount c ≤ nonRedCount c ∧
      (redCount c = nonRedCount c ↔
        ∃ c₂ : V → Bool, IsProper2Coloring adj c₂ ∧
          ∀ v, c₂ v = true ↔ c v = TileColor.red) := by
  have hP := P_eq adj hreg c hc
  have hN := N_eq c
  have hle : ∑ v, ∑ u, Fp adj c u v ≤ ∑ v, (if c v ≠ TileColor.red then 4 else 0 : ℕ) :=
    Finset.sum_le_sum (fun v _ => col_le adj hreg c v)
  refine ⟨by omega, ?_, ?_⟩
  · intro hRN
    have heq : ∑ v, ∑ u, Fp adj c u v = ∑ v, (if c v ≠ TileColor.red then 4 else 0 : ℕ) := by
      omega
    have hall := (Finset.sum_eq_sum_iff_of_le (fun v _ => col_le adj hreg c v)).mp heq
    have key : ∀ v, c v ≠ TileColor.red → ∀ u, adj u v → c u = TileColor.red := by
      intro v hv u huv
      have e := hall v (Finset.mem_univ _)
      rw [if_pos hv, ← deg_symm adj hreg v] at e
      have e2 := (Finset.sum_eq_sum_iff_of_le (fun u _ => F_le adj c v u)).mp e u
        (Finset.mem_univ _)
      rw [if_pos huv] at e2
      by_contra hu
      unfold Fp at e2
      rw [if_neg (fun h' => hu h'.1)] at e2
      exact absurd e2 (by norm_num)
    refine ⟨fun v => decide (c v = TileColor.red), ?_, ?_⟩
    · intro u v huv h
      by_cases hu : c u = TileColor.red
      · have hv : c v ≠ TileColor.red := fun h' => hc u v huv (hu.trans h'.symm)
        simp [hu, hv] at h
      · by_cases hv : c v = TileColor.red
        · simp [hu, hv] at h
        · exact hu (key v hv u huv)
    · intro v; simp
  · rintro ⟨c₂, hp, hiff⟩
    have heq : ∑ v, ∑ u, Fp adj c u v = ∑ v, (if c v ≠ TileColor.red then 4 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : c v ≠ TileColor.red
      · rw [if_pos hv, ← deg_symm adj hreg v]
        apply Finset.sum_congr rfl
        intro u _
        unfold Fp
        by_cases huv : adj u v
        · have hu : c u = TileColor.red := by
            have h1 := hp u v huv
            have h2 : c₂ v = false := by
              cases h : c₂ v with
              | false => rfl
              | true => exact absurd ((hiff v).mp h) hv
            rw [h2] at h1
            have : c₂ u = true := by simpa using h1
            exact (hiff u).mp this
          rw [if_pos ⟨hu, hv, huv⟩, if_pos huv]
        · rw [if_neg (fun h' => huv h'.2.2), if_neg huv]
      · rw [if_neg hv]
        apply Finset.sum_eq_zero
        intro u _
        unfold Fp
        rw [if_neg (fun h' => hv h'.2.1)]
    omega

lemma col_sum (hreg : Is4Regular adj) (c : V → TileColor) (v : V) :
    ∑ u, Fp adj c u v + ∑ u, Gp adj c u v = if c v ≠ TileColor.red then 4 else 0 := by
  rw [← Finset.sum_add_distrib]
  by_cases hv : c v ≠ TileColor.red
  · rw [if_pos hv, ← deg_symm adj hreg v]
    apply Finset.sum_congr rfl
    intro u _
    unfold Fp Gp
    by_cases huv : adj u v <;> by_cases hu : c u = TileColor.red <;> simp [huv, hu, hv]
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro u _
    unfold Fp Gp
    rw [if_neg (fun h' => hv h'.2.1), if_neg (fun h' => hv h'.2.1)]
    rfl

lemma pair_le (f : V → ℕ) (a b : V) (h : a ≠ b) : f a + f b ≤ ∑ v, f v := by
  rw [← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

def Wt (c : V → TileColor) (l : List (V × V × V)) : ℕ :=
  ∑ v, ∑ u, Gp adj c u v * (l.filter (fun t => triHasEdge t u v)).length

lemma one_tri (hreg : Is4Regular adj) (c : V → TileColor) (hc : IsProper3Coloring adj c)
    (t : V × V × V) (ht : IsTriangle adj t.1 t.2.1 t.2.2) :
    2 ≤ ∑ v, ∑ u, Gp adj c u v * (if triHasEdge t u v then 1 else 0) := by
  have hs := hreg.2.1
  have pair : ∀ x y, c x ≠ TileColor.red → c y ≠ TileColor.red → adj x y →
      triHasEdge t x y = true → triHasEdge t y x = true →
      2 ≤ ∑ v, ∑ u, Gp adj c u v * (if triHasEdge t u v then 1 else 0) := by
    intro x y hx hy hxy h1 h2
    have hne : x ≠ y := fun e => hreg.1 x (e ▸ hxy)
    have k1 : Gp adj c x y * (if triHasEdge t x y then 1 else 0) = 1 := by
      unfold Gp; rw [if_pos ⟨hx, hy, hxy⟩, if_pos h1]
    have k2 : Gp adj c y x * (if triHasEdge t y x then 1 else 0) = 1 := by
      unfold Gp; rw [if_pos ⟨hy, hx, hs _ _ hxy⟩, if_pos h2]
    calc 2 = Gp adj c x y * (if triHasEdge t x y then 1 else 0) +
          Gp adj c y x * (if triHasEdge t y x then 1 else 0) := by rw [k1, k2]
      _ ≤ (∑ u, Gp adj c u y * (if triHasEdge t u y then 1 else 0)) +
          (∑ u, Gp adj c u x * (if triHasEdge t u x then 1 else 0)) :=
          add_le_add
            (Finset.single_le_sum (f := fun u => Gp adj c u y * (if triHasEdge t u y then 1 else 0))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
            (Finset.single_le_sum (f := fun u => Gp adj c u x * (if triHasEdge t u x then 1 else 0))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
      _ ≤ _ := pair_le (fun v => ∑ u, Gp adj c u v * (if triHasEdge t u v then 1 else 0)) y x
          (Ne.symm hne)
  obtain ⟨a, b, d⟩ := t
  obtain ⟨hab, hbd, hda⟩ := ht
  have cab := hc _ _ hab
  have cbd := hc _ _ hbd
  have cda := hc _ _ hda
  by_cases ha : c a = TileColor.red
  · exact pair b d (fun e => cab (ha.trans e.symm)) (fun e => cda (e.trans ha.symm)) hbd
      (by simp [triHasEdge]) (by simp [triHasEdge])
  · by_cases hb : c b = TileColor.red
    · exact pair d a (fun e => cbd (hb.trans e.symm)) ha hda
        (by simp [triHasEdge]) (by simp [triHasEdge])
    · exact pair a b ha hb hab (by simp [triHasEdge]) (by simp [triHasEdge])

lemma W_lower (hreg : Is4Regular adj) (c : V → TileColor) (hc : IsProper3Coloring adj c) :
    ∀ l : List (V × V × V), (∀ t ∈ l, IsTriangle adj t.1 t.2.1 t.2.2) →
      2 * l.length ≤ Wt adj c l := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons t l ih =>
    intro hl
    have h1 := ih (fun t' ht' => hl t' (List.mem_cons_of_mem _ ht'))
    have h2 := one_tri adj hreg c hc t (hl t List.mem_cons_self)
    have hsplit : Wt adj c (t :: l) =
        (∑ v, ∑ u, Gp adj c u v * (if triHasEdge t u v then 1 else 0)) + Wt adj c l := by
      unfold Wt
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [List.filter_cons]
      split <;> simp [mul_add, *] <;> ring
    rw [hsplit, List.length_cons]
    omega

lemma W_upper (c : V → TileColor) (tris : List (V × V × V))
    (hm : ∀ u v, adj u v → (tris.filter (fun t => triHasEdge t u v)).length ≤ 2) :
    Wt adj c tris ≤ 2 * ∑ v, ∑ u, Gp adj c u v := by
  unfold Wt
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  unfold Gp
  split_ifs with h
  · have := hm u v h.2.2
    omega
  · simp

lemma part1c (hreg : Is4Regular adj) (tris : List (V × V × V))
    (htri : ∀ t ∈ tris, IsTriangle adj t.1 t.2.1 t.2.2)
    (hm : ∀ u v, adj u v → (tris.filter (fun t => triHasEdge t u v)).length ≤ 2)
    (c : V → TileColor) (hc : IsProper3Coloring adj c) :
    8 * redCount c + tris.length ≤ 4 * Fintype.card V := by
  have hP := P_eq adj hreg c hc
  have hN := N_eq c
  have hPQ : ∑ v, ∑ u, Fp adj c u v + ∑ v, ∑ u, Gp adj c u v =
      ∑ v, (if c v ≠ TileColor.red then 4 else 0 : ℕ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => col_sum adj hreg c v)
  have hlo := W_lower adj hreg c hc tris htri
  have hup := W_upper adj c tris hm
  have hcard := red_add_nonred c
  omega

end general

lemma pc_succ (n : ℕ) : penroseCounts (n + 1) =
    (2 * (penroseCounts n).1 + (penroseCounts n).2, (penroseCounts n).1 + (penroseCounts n).2) := by
  rw [penroseCounts]

lemma pc_all (n : ℕ) :
    (((penroseCounts n).1 : ℤ) ^ 2 - ((penroseCounts n).1 : ℤ) * ((penroseCounts n).2 : ℤ) -
      ((penroseCounts n).2 : ℤ) ^ 2 = 1) ∧
    0 < (penroseCounts n).1 ∧ (penroseCounts n).2 ≤ (penroseCounts n).1 := by
  induction n with
  | zero => simp [penroseCounts]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [pc_succ]
    refine ⟨?_, ?_, ?_⟩
    · push_cast
      linear_combination h1
    · dsimp only; omega
    · dsimp only; omega

instance instDecL2 : DecidableRel p3Level2Adj := fun _ _ => instDecidableEqBool _ _
instance instDecL3 : DecidableRel p3Level3Adj := fun _ _ => instDecidableEqBool _ _
instance instDecP2 : DecidableRel p2SunAceAdj := fun _ _ => instDecidableEqBool _ _

def tblL2 : List TileColor := [TileColor.green, TileColor.red, TileColor.blue, TileColor.red, TileColor.blue, TileColor.green, TileColor.red, TileColor.blue, TileColor.green, TileColor.red, TileColor.blue, TileColor.red, TileColor.red, TileColor.blue, TileColor.green, TileColor.red, TileColor.blue, TileColor.green, TileColor.red, TileColor.blue]
def tblL3 : List TileColor := [TileColor.blue, TileColor.green, TileColor.red, TileColor.blue, TileColor.green, TileColor.red, TileColor.blue, TileColor.green, TileColor.blue, TileColor.red, TileColor.green, TileColor.red, TileColor.red, TileColor.blue, TileColor.red, TileColor.green, TileColor.blue, TileColor.red, TileColor.green, TileColor.green, TileColor.green, TileColor.red, TileColor.blue, TileColor.red, TileColor.green, TileColor.red, TileColor.red, TileColor.blue, TileColor.red, TileColor.green, TileColor.blue, TileColor.blue, TileColor.blue, TileColor.red, TileColor.red, TileColor.green, TileColor.blue, TileColor.green, TileColor.green, TileColor.red, TileColor.green, TileColor.blue, TileColor.blue, TileColor.red, TileColor.red, TileColor.green, TileColor.green, TileColor.red, TileColor.red, TileColor.green, TileColor.red, TileColor.blue, TileColor.green, TileColor.red, TileColor.blue, TileColor.green, TileColor.green, TileColor.red, TileColor.blue, TileColor.red]

def colL2 (v : Fin 5 × Fin 4) : TileColor := tblL2.getD (v.1.val * 4 + v.2.val) TileColor.red
def colL3 (v : Fin 5 × Fin 12) : TileColor := tblL3.getD (v.1.val * 12 + v.2.val) TileColor.red
def tblP2 : List TileColor := [TileColor.green, TileColor.blue, TileColor.red, TileColor.green, TileColor.blue, TileColor.red, TileColor.green, TileColor.red, TileColor.blue, TileColor.red]

def colP2 (v : Fin 5 × Fin 2) : TileColor := tblP2.getD (v.1.val * 2 + v.2.val) TileColor.red

lemma sumL2 (f : Fin 5 × Fin 4 → ℕ) : ∑ v, f v =
    f (0,0) + f (0,1) + f (0,2) + f (0,3) + f (1,0) + f (1,1) + f (1,2) + f (1,3) +
    f (2,0) + f (2,1) + f (2,2) + f (2,3) + f (3,0) + f (3,1) + f (3,2) + f (3,3) +
    f (4,0) + f (4,1) + f (4,2) + f (4,3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_four]
  ring

lemma sumP2 (f : Fin 5 × Fin 2 → ℕ) : ∑ v, f v =
    f (0,0) + f (0,1) + f (1,0) + f (1,1) + f (2,0) + f (2,1) + f (3,0) + f (3,1) +
    f (4,0) + f (4,1) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_two]
  ring

set_option maxHeartbeats 4000000 in
lemma sumL3 (f : Fin 5 × Fin 12 → ℕ) : ∑ v, f v =
    f (0,0) + f (0,1) + f (0,2) + f (0,3) + f (0,4) + f (0,5) + f (0,6) + f (0,7) +
    f (0,8) + f (0,9) + f (0,10) + f (0,11) +
    f (1,0) + f (1,1) + f (1,2) + f (1,3) + f (1,4) + f (1,5) + f (1,6) + f (1,7) +
    f (1,8) + f (1,9) + f (1,10) + f (1,11) +
    f (2,0) + f (2,1) + f (2,2) + f (2,3) + f (2,4) + f (2,5) + f (2,6) + f (2,7) +
    f (2,8) + f (2,9) + f (2,10) + f (2,11) +
    f (3,0) + f (3,1) + f (3,2) + f (3,3) + f (3,4) + f (3,5) + f (3,6) + f (3,7) +
    f (3,8) + f (3,9) + f (3,10) + f (3,11) +
    f (4,0) + f (4,1) + f (4,2) + f (4,3) + f (4,4) + f (4,5) + f (4,6) + f (4,7) +
    f (4,8) + f (4,9) + f (4,10) + f (4,11) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
  ring

set_option maxHeartbeats 4000000 in
lemma boundL2 (c : Fin 5 × Fin 4 → TileColor) (hc : IsProper3Coloring p3Level2Adj c) :
    3 * redCount c ≤ 25 := by
  rw [redCount_eq, sumL2]
  have e0 := edge_gen hc (1, 2) (1, 3) (by decide)
  have e1 := edge_gen hc (1, 3) (2, 1) (by decide)
  have e2 := edge_gen hc (2, 3) (3, 1) (by decide)
  have e3 := edge_gen hc (0, 1) (4, 3) (by decide)
  have e4 := edge_gen hc (3, 3) (4, 1) (by decide)
  have e5 := edge_gen hc (0, 2) (0, 3) (by decide)
  have e6 := edge_gen hc (4, 2) (4, 3) (by decide)
  have e7 := edge_gen hc (3, 2) (3, 3) (by decide)
  have e8 := edge_gen hc (2, 2) (2, 3) (by decide)
  have e9 := edge_gen hc (0, 3) (1, 1) (by decide)
  have e10 := tri_gen hc (0, 0) (0, 1) (0, 2) ⟨by decide, by decide, by decide⟩
  have e11 := tri_gen hc (1, 0) (1, 1) (1, 2) ⟨by decide, by decide, by decide⟩
  have e12 := tri_gen hc (2, 0) (2, 1) (2, 2) ⟨by decide, by decide, by decide⟩
  have e13 := tri_gen hc (3, 0) (3, 1) (3, 2) ⟨by decide, by decide, by decide⟩
  have e14 := tri_gen hc (4, 0) (4, 1) (4, 2) ⟨by decide, by decide, by decide⟩
  have e15 := (five_gen hc (0, 0) (0, 1) (4, 3) (4, 2) (4, 0) ⟨by decide, by decide, by decide, by decide, by decide⟩).2
  have e16 := (five_gen hc (0, 0) (0, 2) (0, 3) (1, 1) (1, 0) ⟨by decide, by decide, by decide, by decide, by decide⟩).2
  have e17 := (five_gen hc (1, 0) (1, 2) (1, 3) (2, 1) (2, 0) ⟨by decide, by decide, by decide, by decide, by decide⟩).2
  have e18 := (five_gen hc (2, 0) (2, 2) (2, 3) (3, 1) (3, 0) ⟨by decide, by decide, by decide, by decide, by decide⟩).2
  have e19 := (five_gen hc (3, 0) (3, 2) (3, 3) (4, 1) (4, 0) ⟨by decide, by decide, by decide, by decide, by decide⟩).2
  linarith

set_option maxHeartbeats 4000000 in
lemma boundL3 (c : Fin 5 × Fin 12 → TileColor) (hc : IsProper3Coloring p3Level3Adj c) :
    3 * redCount c ≤ 70 := by
  rw [redCount_eq, sumL3]
  have e0 := edge_gen hc (0, 2) (0, 3) (by decide)
  have e1 := edge_gen hc (1, 7) (1, 9) (by decide)
  have e2 := edge_gen hc (1, 8) (1, 9) (by decide)
  have e3 := edge_gen hc (2, 2) (2, 3) (by decide)
  have e4 := edge_gen hc (2, 8) (2, 9) (by decide)
  have e5 := edge_gen hc (3, 8) (3, 9) (by decide)
  have e6 := edge_gen hc (4, 7) (4, 9) (by decide)
  have e7 := edge_gen hc (3, 10) (3, 11) (by decide)
  have e8 := edge_gen hc (1, 2) (1, 3) (by decide)
  have e9 := edge_gen hc (3, 7) (3, 9) (by decide)
  have e10 := edge_gen hc (4, 10) (4, 11) (by decide)
  have e11 := edge_gen hc (2, 10) (2, 11) (by decide)
  have e12 := edge_gen hc (4, 2) (4, 3) (by decide)
  have e13 := edge_gen hc (4, 8) (4, 9) (by decide)
  have e14 := edge_gen hc (0, 10) (0, 11) (by decide)
  have e15 := edge_gen hc (0, 8) (0, 9) (by decide)
  have e16 := edge_gen hc (0, 7) (0, 9) (by decide)
  have e17 := edge_gen hc (2, 7) (2, 9) (by decide)
  have e18 := edge_gen hc (1, 10) (1, 11) (by decide)
  have e19 := edge_gen hc (3, 2) (3, 3) (by decide)
  have e20 := tri_gen hc (0, 0) (0, 1) (1, 0) ⟨by decide, by decide, by decide⟩
  have e21 := tri_gen hc (0, 0) (4, 0) (4, 1) ⟨by decide, by decide, by decide⟩
  have e22 := tri_gen hc (0, 2) (4, 4) (4, 6) ⟨by decide, by decide, by decide⟩
  have e23 := tri_gen hc (0, 3) (0, 4) (0, 5) ⟨by decide, by decide, by decide⟩
  have e24 := tri_gen hc (0, 4) (0, 6) (1, 2) ⟨by decide, by decide, by decide⟩
  have e25 := tri_gen hc (0, 5) (0, 8) (0, 10) ⟨by decide, by decide, by decide⟩
  have e26 := tri_gen hc (0, 6) (0, 11) (1, 7) ⟨by decide, by decide, by decide⟩
  have e27 := tri_gen hc (0, 7) (4, 6) (4, 11) ⟨by decide, by decide, by decide⟩
  have e28 := tri_gen hc (1, 0) (1, 1) (2, 0) ⟨by decide, by decide, by decide⟩
  have e29 := tri_gen hc (1, 3) (1, 4) (1, 5) ⟨by decide, by decide, by decide⟩
  have e30 := tri_gen hc (1, 4) (1, 6) (2, 2) ⟨by decide, by decide, by decide⟩
  have e31 := tri_gen hc (1, 5) (1, 8) (1, 10) ⟨by decide, by decide, by decide⟩
  have e32 := tri_gen hc (1, 6) (1, 11) (2, 7) ⟨by decide, by decide, by decide⟩
  have e33 := tri_gen hc (2, 0) (2, 1) (3, 0) ⟨by decide, by decide, by decide⟩
  have e34 := tri_gen hc (2, 3) (2, 4) (2, 5) ⟨by decide, by decide, by decide⟩
  have e35 := tri_gen hc (2, 4) (2, 6) (3, 2) ⟨by decide, by decide, by decide⟩
  have e36 := tri_gen hc (2, 5) (2, 8) (2, 10) ⟨by decide, by decide, by decide⟩
  have e37 := tri_gen hc (2, 6) (2, 11) (3, 7) ⟨by decide, by decide, by decide⟩
  have e38 := tri_gen hc (3, 0) (3, 1) (4, 0) ⟨by decide, by decide, by decide⟩
  have e39 := tri_gen hc (3, 3) (3, 4) (3, 5) ⟨by decide, by decide, by decide⟩
  have e40 := tri_gen hc (3, 4) (3, 6) (4, 2) ⟨by decide, by decide, by decide⟩
  have e41 := tri_gen hc (3, 5) (3, 8) (3, 10) ⟨by decide, by decide, by decide⟩
  have e42 := tri_gen hc (3, 6) (3, 11) (4, 7) ⟨by decide, by decide, by decide⟩
  have e43 := tri_gen hc (4, 3) (4, 4) (4, 5) ⟨by decide, by decide, by decide⟩
  have e44 := tri_gen hc (4, 5) (4, 8) (4, 10) ⟨by decide, by decide, by decide⟩
  have e45 := (five_gen hc (0, 0) (0, 1) (0, 3) (0, 2) (4, 1) ⟨by decide, by decide, by decide, by decide, by decide⟩).2
  have e46 := (five_gen hc (0, 1) (1, 0) (1, 1) (1, 3) (1, 2) ⟨by decide, by decide, by decide, by decide, by decide⟩).2
  have e47 := (five_gen hc (1, 1) (2, 0) (2, 1) (2, 3) (2, 2) ⟨by decide, by decide, by decide, by decide, by decide⟩).2
  have e48 := (five_gen hc (2, 1) (3, 0) (3, 1) (3, 3) (3, 2) ⟨by decide, by decide, by decide, by decide, by decide⟩).2
  have e49 := (five_gen hc (3, 1) (4, 0) (4, 1) (4, 3) (4, 2) ⟨by decide, by decide, by decide, by decide, by decide⟩).2
  linarith

lemma boundP2 (c : Fin 5 × Fin 2 → TileColor) (hc : IsProper3Coloring p2SunAceAdj c) :
    redCount c ≤ 4 := by
  rw [redCount_eq, sumP2]
  have t0 := tri_gen hc (0, 0) (0, 1) (1, 0) ⟨by decide, by decide, by decide⟩
  have t1 := tri_gen hc (1, 0) (1, 1) (2, 0) ⟨by decide, by decide, by decide⟩
  have t2 := tri_gen hc (2, 0) (2, 1) (3, 0) ⟨by decide, by decide, by decide⟩
  have t3 := tri_gen hc (3, 0) (3, 1) (4, 0) ⟨by decide, by decide, by decide⟩
  have t4 := tri_gen hc (4, 0) (4, 1) (0, 0) ⟨by decide, by decide, by decide⟩
  have f := (five_gen hc (0, 0) (1, 0) (2, 0) (3, 0) (4, 0)
    ⟨by decide, by decide, by decide, by decide, by decide⟩).1
  linarith

end OMA.P_mo_332562

open OMA.P_mo_332562 in
theorem OMA.solution : type_of% @OMA.S_mo_332562.main := by
  refine ⟨⟨fun adj _ hreg c hc => part1a adj hreg c hc, fun adj c hc =>
      ⟨fun a b d h => tri_gen hc a b d h, fun v₀ v₁ v₂ v₃ v₄ h => five_gen hc v₀ v₁ v₂ v₃ v₄ h⟩,
      fun adj _ hreg tris htri hm c hc => part1c adj hreg tris htri hm c hc⟩,
    fun n => pc_all n, ?_, ?_, ?_⟩
  · refine ⟨no2 _ (0, 0) (0, 1) (0, 2) ⟨by decide, by decide, by decide⟩, ⟨colL2, ?_, ?_, ?_⟩, ?_⟩
    · show ∀ u v, p3Level2Adj u v → colL2 u ≠ colL2 v
      decide +kernel
    · decide +kernel
    · decide +kernel
    · intro c hc
      have h1 := boundL2 c hc
      have h2 := red_add_nonred c
      have h3 : Fintype.card (Fin 5 × Fin 4) = 20 := rfl
      omega
  · refine ⟨no2 _ (0, 3) (0, 4) (0, 5) ⟨by decide, by decide, by decide⟩, ⟨colL3, ?_, ?_, ?_⟩, ?_⟩
    · show ∀ u v, p3Level3Adj u v → colL3 u ≠ colL3 v
      decide +kernel
    · decide +kernel
    · decide +kernel
    · intro c hc
      have h1 := boundL3 c hc
      have h2 := red_add_nonred c
      have h3 : Fintype.card (Fin 5 × Fin 12) = 60 := rfl
      omega
  · refine ⟨no2 _ (0, 0) (0, 1) (1, 0) ⟨by decide, by decide, by decide⟩,
      ⟨Finset.univ.filter (fun v => v.2 = 1), ?_, ?_⟩, ⟨colP2, ?_, ?_, ?_⟩, ?_⟩
    · show ∀ u ∈ Finset.univ.filter (fun v : Fin 5 × Fin 2 => v.2 = 1),
        ∀ v ∈ Finset.univ.filter (fun v : Fin 5 × Fin 2 => v.2 = 1), ¬ p2SunAceAdj u v
      decide +kernel
    · decide +kernel
    · show ∀ u v, p2SunAceAdj u v → colP2 u ≠ colP2 v
      decide +kernel
    · decide +kernel
    · decide +kernel
    · intro c hc
      have h1 := boundP2 c hc
      have h2 := red_add_nonred c
      have h3 : Fintype.card (Fin 5 × Fin 2) = 10 := rfl
      omega
