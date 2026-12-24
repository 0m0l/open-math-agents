-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_473013
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Card

/-!
A computable decision criterion for `Hex473013.Realized`:
a reflection word is realized by a straight segment avoiding vertices iff either it is the
identity or there exists a nonempty direction list `ds` of length at most
`12 * (|c.1| + |c.2|) + 6` transporting `ident` to `g` whose sequence of open wall segments
admits a strictly separating affine line (decided via exact integer Fourier-Motzkin elimination).
-/

namespace Mo473013Proof

open Hex473013

/-! ### Section 1: Hexagon geometry, bilinear form, and wall endpoints -/

def opp : Dir → Dir
  | .e => .w | .ne => .sw | .nw => .se
  | .w => .e | .sw => .ne | .se => .nw

def rot60 : Dir → Dir
  | .e => .ne | .ne => .nw | .nw => .w
  | .w => .sw | .sw => .se | .se => .e

def bil (u v : Grid) : ℤ :=
  (2 * u.1 + u.2) * v.1 + (u.1 + 2 * u.2) * v.2

def bilR (u : Grid) (p : Point) : ℝ :=
  (2 * (u.1 : ℝ) + (u.2 : ℝ)) * p.1 + ((u.1 : ℝ) + 2 * (u.2 : ℝ)) * p.2

def wallLeft0 : Dir → Grid
  | .e => (2, 2) | .ne => (-2, 4) | .nw => (-4, 2)
  | .w => (-2, -2) | .sw => (2, -4) | .se => (4, -2)

def wallRight0 : Dir → Grid
  | .e => (4, -2) | .ne => (2, 2) | .nw => (-2, 4)
  | .w => (-4, 2) | .sw => (-2, -2) | .se => (2, -4)

def wallLeft (c : Grid) (d : Dir) : Grid :=
  (6 * c.1 + (wallLeft0 d).1, 6 * c.2 + (wallLeft0 d).2)

def wallRight (c : Grid) (d : Dir) : Grid :=
  (6 * c.1 + (wallRight0 d).1, 6 * c.2 + (wallRight0 d).2)

def walk (c : Grid) : List Dir → Grid
  | [] => c
  | d :: ds => walk (next c d) ds

def wallEndpoints (c : Grid) : List Dir → List (Grid × Grid)
  | [] => []
  | d :: ds => (wallLeft c d, wallRight c d) :: wallEndpoints (next c d) ds

lemma level_eq_bilR (c : Grid) (d : Dir) (p : Point) :
    level c d p = bilR (step d) p - 6 * (bil (step d) c : ℝ) := by
  simp only [level, bilR, bil]
  push_cast
  ring

lemma bilR_opp (d : Dir) (p : Point) : bilR (step (opp d)) p = -bilR (step d) p := by
  cases d <;> simp [opp, step, bilR] <;> ring

lemma bilR_atTime (u : Grid) (p q : Point) (t : ℝ) :
    bilR u (atTime p q t) = (1 - t) * bilR u p + t * bilR u q := by
  simp only [bilR, atTime]
  ring

lemma bilR_add_smul (u : Grid) (p v : Point) (t : ℝ) :
    bilR u (p.1 + t * v.1, p.2 + t * v.2) = bilR u p + t * bilR u v := by
  simp only [bilR]
  ring

lemma level_sub_level (c : Grid) (d : Dir) (p q : Point) :
    level c d q - level c d p = bilR (step d) q - bilR (step d) p := by
  rw [level_eq_bilR, level_eq_bilR]
  ring

lemma level_add_smul (c : Grid) (d : Dir) (p v : Point) (t : ℝ) :
    level c d (p.1 + t * v.1, p.2 + t * v.2) = level c d p + t * bilR (step d) v := by
  rw [level_eq_bilR, level_eq_bilR, bilR_add_smul]
  ring

lemma mirror_self (c : Grid) (d : Dir) : mirror c d c = next c d := by
  cases d <;> simp [mirror, next, step]

lemma transport_fst (c : Grid) (g : Element) (ds : List Dir) (h : g.1 = c) :
    (transport c g ds).1 = walk c ds := by
  induction ds generalizing c g with
  | nil => exact h
  | cons d ds ih =>
    simp only [transport, walk]
    exact ih (next c d) (applyMirror c d g) (by simp [applyMirror, h, mirror_self])

lemma wallLeft_next_opp (c : Grid) (d : Dir) :
    wallLeft (next c d) (opp d) = wallRight c d := by
  cases d <;> apply Prod.ext <;>
    (simp [next, opp, step, wallLeft, wallRight, wallLeft0, wallRight0]; try omega)

lemma wallRight_next_opp (c : Grid) (d : Dir) :
    wallRight (next c d) (opp d) = wallLeft c d := by
  cases d <;> apply Prod.ext <;>
    (simp [next, opp, step, wallLeft, wallRight, wallLeft0, wallRight0]; try omega)

lemma openGate_iff_segment (c : Grid) (d : Dir) (x : Point) :
    OpenGate c d x ↔
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧
        x.1 = (1 - s) * ((wallRight c d).1 : ℝ) + s * ((wallLeft c d).1 : ℝ) ∧
        x.2 = (1 - s) * ((wallRight c d).2 : ℝ) + s * ((wallLeft c d).2 : ℝ) := by
  constructor
  · rintro ⟨heq, hlt⟩
    cases d
    · have h1 := hlt .ne (by decide)
      have h2 := hlt .se (by decide)
      simp only [level, step] at heq h1 h2; push_cast at heq h1 h2
      refine ⟨level c (rot60 .e) x / 6, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [level, step, rot60, wallLeft, wallRight, wallLeft0, wallRight0];
         push_cast; linarith)
    · have h1 := hlt .nw (by decide)
      have h2 := hlt .e (by decide)
      simp only [level, step] at heq h1 h2; push_cast at heq h1 h2
      refine ⟨level c (rot60 .ne) x / 6, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [level, step, rot60, wallLeft, wallRight, wallLeft0, wallRight0];
         push_cast; linarith)
    · have h1 := hlt .w (by decide)
      have h2 := hlt .ne (by decide)
      simp only [level, step] at heq h1 h2; push_cast at heq h1 h2
      refine ⟨level c (rot60 .nw) x / 6, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [level, step, rot60, wallLeft, wallRight, wallLeft0, wallRight0];
         push_cast; linarith)
    · have h1 := hlt .sw (by decide)
      have h2 := hlt .nw (by decide)
      simp only [level, step] at heq h1 h2; push_cast at heq h1 h2
      refine ⟨level c (rot60 .w) x / 6, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [level, step, rot60, wallLeft, wallRight, wallLeft0, wallRight0];
         push_cast; linarith)
    · have h1 := hlt .se (by decide)
      have h2 := hlt .w (by decide)
      simp only [level, step] at heq h1 h2; push_cast at heq h1 h2
      refine ⟨level c (rot60 .sw) x / 6, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [level, step, rot60, wallLeft, wallRight, wallLeft0, wallRight0];
         push_cast; linarith)
    · have h1 := hlt .e (by decide)
      have h2 := hlt .sw (by decide)
      simp only [level, step] at heq h1 h2; push_cast at heq h1 h2
      refine ⟨level c (rot60 .se) x / 6, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [level, step, rot60, wallLeft, wallRight, wallLeft0, wallRight0];
         push_cast; linarith)
  · rintro ⟨s, hs0, hs1, hx1, hx2⟩
    constructor
    · cases d <;>
        (simp only [level, step, wallLeft, wallRight, wallLeft0, wallRight0] at hx1 hx2 ⊢;
         push_cast at hx1 hx2 ⊢; linarith)
    · intro d' hed
      cases d <;> cases d' <;> try exact absurd rfl hed
      all_goals
        simp only [level, step, wallLeft, wallRight, wallLeft0, wallRight0] at hx1 hx2 ⊢
        push_cast at hx1 hx2 ⊢
        linarith

lemma openGate_next_opp (c : Grid) (d : Dir) (x : Point) (h : OpenGate c d x) :
    OpenGate (next c d) (opp d) x := by
  rw [openGate_iff_segment] at h ⊢
  rcases h with ⟨s, hs0, hs1, hx1, hx2⟩
  refine ⟨1 - s, by linarith, by linarith, ?_, ?_⟩
  · rw [wallRight_next_opp, wallLeft_next_opp]; linarith
  · rw [wallRight_next_opp, wallLeft_next_opp]; linarith

lemma affine_wall_diff (a b r : ℝ) (c : Grid) (d : Dir) :
    (a * ((wallLeft c d).1 : ℝ) + b * ((wallLeft c d).2 : ℝ) + r) -
    (a * ((wallRight c d).1 : ℝ) + b * ((wallRight c d).2 : ℝ) + r) =
      2 * bilR (step d) (b, -a) := by
  cases d <;>
    simp only [wallLeft, wallRight, wallLeft0, wallRight0, step, bilR,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
      Int.cast_zero] <;> ring

lemma inside_origin_zero : Inside (0, 0) (0, 0) := by
  intro d
  cases d <;> simp [level, step]

lemma realized_ident : Realized ident :=
  ⟨(0, 0), (0, 0), [], inside_origin_zero, inside_origin_zero, inside_origin_zero, rfl⟩

/-! ### Section 2: Path length upper bound -/

def lengthBound (c : Grid) : ℕ :=
  12 * (c.1.natAbs + c.2.natAbs) + 6

def wallVals (d : Dir) (c : Grid) : List Dir → List ℤ
  | [] => []
  | d' :: ds =>
      if d' = d then (bil (step d) c + 1) :: wallVals d (next c d') ds
      else wallVals d (next c d') ds

lemma wallVals_length (d : Dir) (c : Grid) (ds : List Dir) :
    (wallVals d c ds).length = ds.count d := by
  induction ds generalizing c with
  | nil => simp [wallVals]
  | cons d' ds ih =>
    by_cases h : d' = d
    · subst h; simp [wallVals, ih, List.count_cons_self]
    · simp [wallVals, h, ih]

lemma trace_wallVals (p q : Point) (d : Dir) (c : Grid) (lo : ℝ) (ds : List Dir)
    (htr : Trace p q c lo ds) :
    (wallVals d c ds).Pairwise (· < ·) ∧
    ∀ N ∈ wallVals d c ds,
      bilR (step d) p < bilR (step d) q ∧
      bilR (step d) (atTime p q lo) < 6 * (N : ℝ) ∧
      6 * (N : ℝ) < bilR (step d) q := by
  induction ds generalizing c lo with
  | nil => simp [wallVals]
  | cons d' ds ih =>
    rcases htr with ⟨t, hlt, ht1, hgate, hinc, htr'⟩
    obtain ⟨hpw, hmem⟩ := ih (next c d') t htr'
    have htail : ∀ N' ∈ wallVals d (next c d') ds,
        bilR (step d) p < bilR (step d) q ∧
        bilR (step d) (atTime p q lo) < 6 * (N' : ℝ) ∧
        6 * (N' : ℝ) < bilR (step d) q := by
      intro N' hN'
      obtain ⟨h1, h2, h3⟩ := hmem N' hN'
      refine ⟨h1, ?_, h3⟩
      have hmono : bilR (step d) (atTime p q lo) < bilR (step d) (atTime p q t) := by
        rw [bilR_atTime, bilR_atTime]
        nlinarith
      linarith
    by_cases hdd : d' = d
    · rcases hdd with rfl
      simp only [wallVals, ↓reduceIte]
      have hinc' : bilR (step d') p < bilR (step d') q := by
        have := level_sub_level c d' p q
        linarith
      have hval : bilR (step d') (atTime p q t) = 6 * ((bil (step d') c + 1 : ℤ) : ℝ) := by
        have hlv := hgate.1
        rw [level_eq_bilR] at hlv
        push_cast
        linarith
      constructor
      · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
        intro N' hN'
        have h2 := (hmem N' hN').2.1
        have h6 : (6 : ℝ) * ((bil (step d') c + 1 : ℤ) : ℝ) < 6 * (N' : ℝ) := by linarith
        have hR : ((bil (step d') c + 1 : ℤ) : ℝ) < (N' : ℝ) := by linarith
        exact_mod_cast hR
      · intro N hN
        rcases List.mem_cons.mp hN with rfl | hN'
        · refine ⟨hinc', ?_, ?_⟩
          · rw [← hval, bilR_atTime, bilR_atTime]; nlinarith
          · rw [← hval, bilR_atTime]; nlinarith
        · exact htail N hN'
    · simp only [wallVals, hdd, ↓reduceIte]
      exact ⟨hpw, htail⟩

lemma bil_le_two_natAbs (d : Dir) (c : Grid) :
    bil (step d) c ≤ 2 * ((c.1.natAbs : ℤ) + (c.2.natAbs : ℤ)) := by
  rcases c with ⟨x, y⟩
  cases x <;> cases y <;> cases d <;> simp [bil, step] <;> omega

lemma pairwise_lt_length_le {l : List ℕ} {K : ℕ}
    (hpw : l.Pairwise (· < ·)) (hbound : ∀ x ∈ l, x < K) : l.length ≤ K := by
  have hnodup : l.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hsub : l.toFinset ⊆ Finset.range K := by
    intro x hx
    exact Finset.mem_range.mpr (hbound x (List.mem_toFinset.mp hx))
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.range K).card := Finset.card_le_card hsub
    _ = K := Finset.card_range K

lemma count_dir_sum (ds : List Dir) :
    ds.length = ds.count .e + ds.count .ne + ds.count .nw +
      ds.count .w + ds.count .sw + ds.count .se := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    cases d <;> simp [ih] <;> omega

lemma trace_length_le {p q : Point} {c_end : Grid} {ds : List Dir}
    (hp : Inside (0, 0) p) (hq : Inside c_end q) (htr : Trace p q (0, 0) 0 ds) :
    ds.length ≤ lengthBound c_end := by
  have hcount : ∀ d : Dir, ds.count d ≤ 2 * (c_end.1.natAbs + c_end.2.natAbs) + 1 := by
    intro d
    obtain ⟨hpw, hmem⟩ := trace_wallVals p q d (0, 0) 0 ds htr
    have hp_lo : -6 < bilR (step d) p := by
      have h := hp (opp d)
      rw [level_eq_bilR, bilR_opp] at h
      simp [bil] at h
      linarith
    have hq_hi : bilR (step d) q < 6 * (bil (step d) c_end : ℝ) + 6 := by
      have h := hq d
      rw [level_eq_bilR] at h
      linarith
    have hN_bounds : ∀ N ∈ wallVals d (0, 0) ds,
        0 ≤ N ∧ N ≤ 2 * ((c_end.1.natAbs : ℤ) + (c_end.2.natAbs : ℤ)) := by
      intro N hN
      obtain ⟨_, hlo, hhi⟩ := hmem N hN
      have hat0 : atTime p q 0 = p := by simp [atTime]
      rw [hat0] at hlo
      have h0R : (-1 : ℤ) < (N : ℤ) := by
        have : ((-1 : ℤ) : ℝ) < (N : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hhiZ : N < bil (step d) c_end + 1 := by
        have : (N : ℝ) < ((bil (step d) c_end + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hle := bil_le_two_natAbs d c_end
      omega
    let lN := (wallVals d (0, 0) ds).map Int.toNat
    have hpwN : lN.Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine hpw.imp_of_mem ?_
      intro a b ha hb hab
      have ha0 := (hN_bounds a ha).1
      have hb0 := (hN_bounds b hb).1
      omega
    have hbdN : ∀ x ∈ lN, x < 2 * (c_end.1.natAbs + c_end.2.natAbs) + 1 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨N, hN, rfl⟩
      have hb := hN_bounds N hN
      omega
    have hlen := pairwise_lt_length_le hpwN hbdN
    rw [List.length_map, wallVals_length] at hlen
    exact hlen
  have hsum := count_dir_sum ds
  have he := hcount .e
  have hne := hcount .ne
  have hnw := hcount .nw
  have hw := hcount .w
  have hsw := hcount .sw
  have hse := hcount .se
  unfold lengthBound
  omega

/-! ### Section 3: Exact integer Fourier-Motzkin linear separability test -/

def pos1D (ws : List Grid) : Bool :=
  ws.all (fun w => decide (w.2 ≠ 0 ∨ 0 < w.1)) &&
  ws.all (fun w1 =>
    ws.all (fun w2 =>
      decide (¬(0 < w1.2 ∧ w2.2 < 0) ∨ 0 < w2.1 * w1.2 - w1.1 * w2.2)))

def pairDiffs (pts : List (Grid × Grid)) : List Grid :=
  pts.flatMap (fun p => pts.map (fun q => (p.1.1 - q.2.1, p.1.2 - q.2.2)))

def isSeparable (pts : List (Grid × Grid)) : Bool :=
  let ws := pairDiffs pts
  ws.all (fun w => decide (0 < w.2)) ||
  ws.all (fun w => decide (w.2 < 0)) ||
  pos1D ws ||
  pos1D (ws.map (fun w => (-w.1, w.2)))

lemma exists_max_of_nonempty {l : List ℝ} (hl : l ≠ []) :
    ∃ m ∈ l, ∀ x ∈ l, x ≤ m := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    by_cases ht : t = []
    · subst ht; exact ⟨a, List.mem_cons_self, fun x hx => by
        simp only [List.mem_singleton] at hx; rw [hx]⟩
    · obtain ⟨m, hm, hle⟩ := ih ht
      by_cases h : a ≤ m
      · exact ⟨m, List.mem_cons_of_mem a hm, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h
          · exact hle x hx⟩
      · exact ⟨a, List.mem_cons_self, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · linarith [hle x hx]⟩

lemma exists_min_of_nonempty {l : List ℝ} (hl : l ≠ []) :
    ∃ m ∈ l, ∀ x ∈ l, m ≤ x := by
  have hl' : l.map (fun x => -x) ≠ [] := by simp [hl]
  obtain ⟨m, hm, hle⟩ := exists_max_of_nonempty hl'
  rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
  refine ⟨y, hy, fun x hx => ?_⟩
  have := hle (-x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  linarith

lemma pos1D_iff (ws : List Grid) :
    pos1D ws = true ↔ ∃ b : ℝ, ∀ w ∈ ws, 0 < (w.1 : ℝ) + b * (w.2 : ℝ) := by
  constructor
  · intro h
    simp only [pos1D, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hzero, hpair⟩
    let posL := (ws.filter (fun w => decide (0 < w.2))).map (fun w => -(w.1 : ℝ) / (w.2 : ℝ))
    let negL := (ws.filter (fun w => decide (w.2 < 0))).map (fun w => -(w.1 : ℝ) / (w.2 : ℝ))
    have hpos_mem : ∀ w ∈ ws, 0 < w.2 → -(w.1 : ℝ) / (w.2 : ℝ) ∈ posL := by
      intro w hw hpos
      exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, decide_eq_true hpos⟩, rfl⟩
    have hneg_mem : ∀ w ∈ ws, w.2 < 0 → -(w.1 : ℝ) / (w.2 : ℝ) ∈ negL := by
      intro w hw hneg
      exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, decide_eq_true hneg⟩, rfl⟩
    by_cases hp : posL = []
    · by_cases hn : negL = []
      · refine ⟨0, fun w hw => ?_⟩
        have hw2_not_pos : ¬(0 < w.2) := fun hpos => by
          have := hpos_mem w hw hpos; rw [hp] at this; exact List.not_mem_nil this
        have hw2_not_neg : ¬(w.2 < 0) := fun hneg => by
          have := hneg_mem w hw hneg; rw [hn] at this; exact List.not_mem_nil this
        have hw2 : w.2 = 0 := by omega
        have hw1 : 0 < w.1 := by
          rcases hzero w hw with hne | hlt
          · exact absurd hw2 hne
          · exact hlt
        have hw1R : (0 : ℝ) < (w.1 : ℝ) := by exact_mod_cast hw1
        simp [hw2, hw1R]
      · obtain ⟨hi, hhi_mem, hhi_min⟩ := exists_min_of_nonempty hn
        refine ⟨hi - 1, fun w hw => ?_⟩
        by_cases hpos : 0 < w.2
        · exfalso; have := hpos_mem w hw hpos; rw [hp] at this; exact List.not_mem_nil this
        · by_cases hneg : w.2 < 0
          · have hle := hhi_min (-(w.1 : ℝ) / (w.2 : ℝ)) (hneg_mem w hw hneg)
            have hw2R : (w.2 : ℝ) < 0 := by exact_mod_cast hneg
            have hlt : hi - 1 < -(w.1 : ℝ) / (w.2 : ℝ) := by linarith
            have hmul := mul_lt_mul_of_neg_right hlt hw2R
            have hsimp : -(w.1 : ℝ) / (w.2 : ℝ) * (w.2 : ℝ) = -(w.1 : ℝ) :=
              div_mul_cancel₀ _ (ne_of_lt hw2R)
            linarith
          · have hw2 : w.2 = 0 := by omega
            have hw1 : 0 < w.1 := (hzero w hw).resolve_left (not_not.mpr hw2)
            have hw1R : (0 : ℝ) < (w.1 : ℝ) := by exact_mod_cast hw1
            simp [hw2, hw1R]
    · obtain ⟨lo, hlo_mem, hlo_max⟩ := exists_max_of_nonempty hp
      by_cases hn : negL = []
      · refine ⟨lo + 1, fun w hw => ?_⟩
        by_cases hpos : 0 < w.2
        · have hge := hlo_max (-(w.1 : ℝ) / (w.2 : ℝ)) (hpos_mem w hw hpos)
          have hw2R : (0 : ℝ) < (w.2 : ℝ) := by exact_mod_cast hpos
          have hlt : -(w.1 : ℝ) / (w.2 : ℝ) < lo + 1 := by linarith
          have hmul := mul_lt_mul_of_pos_right hlt hw2R
          have hsimp : -(w.1 : ℝ) / (w.2 : ℝ) * (w.2 : ℝ) = -(w.1 : ℝ) :=
            div_mul_cancel₀ _ (ne_of_gt hw2R)
          linarith
        · by_cases hneg : w.2 < 0
          · exfalso; have := hneg_mem w hw hneg; rw [hn] at this; exact List.not_mem_nil this
          · have hw2 : w.2 = 0 := by omega
            have hw1 : 0 < w.1 := (hzero w hw).resolve_left (not_not.mpr hw2)
            have hw1R : (0 : ℝ) < (w.1 : ℝ) := by exact_mod_cast hw1
            simp [hw2, hw1R]
      · obtain ⟨hi, hhi_mem, hhi_min⟩ := exists_min_of_nonempty hn
        have hlo_lt_hi : lo < hi := by
          rcases List.mem_map.mp hlo_mem with ⟨w1, hw1f, rfl⟩
          rcases List.mem_map.mp hhi_mem with ⟨w2, hw2f, rfl⟩
          rcases List.mem_filter.mp hw1f with ⟨hw1, hw1p⟩
          rcases List.mem_filter.mp hw2f with ⟨hw2, hw2n⟩
          have h1p : 0 < w1.2 := of_decide_eq_true hw1p
          have h2n : w2.2 < 0 := of_decide_eq_true hw2n
          have hcross : 0 < w2.1 * w1.2 - w1.1 * w2.2 :=
            (hpair w1 hw1 w2 hw2).resolve_left (not_not.mpr ⟨h1p, h2n⟩)
          have h1pR : (0 : ℝ) < (w1.2 : ℝ) := by exact_mod_cast h1p
          have h2nR : (w2.2 : ℝ) < 0 := by exact_mod_cast h2n
          have hcrossR : (0 : ℝ) < (w2.1 : ℝ) * (w1.2 : ℝ) - (w1.1 : ℝ) * (w2.2 : ℝ) := by
            exact_mod_cast hcross
          have hden : 0 < (w1.2 : ℝ) * (-(w2.2 : ℝ)) := by nlinarith
          have hdiff : -(w2.1 : ℝ) / (w2.2 : ℝ) - (-(w1.1 : ℝ) / (w1.2 : ℝ)) =
              ((w2.1 : ℝ) * (w1.2 : ℝ) - (w1.1 : ℝ) * (w2.2 : ℝ)) /
                ((w1.2 : ℝ) * (-(w2.2 : ℝ))) := by
            field_simp [ne_of_gt h1pR, ne_of_lt h2nR]
            ring
          have hpos_div : 0 < ((w2.1 : ℝ) * (w1.2 : ℝ) - (w1.1 : ℝ) * (w2.2 : ℝ)) /
              ((w1.2 : ℝ) * (-(w2.2 : ℝ))) := div_pos hcrossR hden
          linarith
        refine ⟨(lo + hi) / 2, fun w hw => ?_⟩
        by_cases hpos : 0 < w.2
        · have hge := hlo_max (-(w.1 : ℝ) / (w.2 : ℝ)) (hpos_mem w hw hpos)
          have hw2R : (0 : ℝ) < (w.2 : ℝ) := by exact_mod_cast hpos
          have hlt : -(w.1 : ℝ) / (w.2 : ℝ) < (lo + hi) / 2 := by linarith
          have hmul := mul_lt_mul_of_pos_right hlt hw2R
          have hsimp : -(w.1 : ℝ) / (w.2 : ℝ) * (w.2 : ℝ) = -(w.1 : ℝ) :=
            div_mul_cancel₀ _ (ne_of_gt hw2R)
          linarith
        · by_cases hneg : w.2 < 0
          · have hle := hhi_min (-(w.1 : ℝ) / (w.2 : ℝ)) (hneg_mem w hw hneg)
            have hw2R : (w.2 : ℝ) < 0 := by exact_mod_cast hneg
            have hlt : (lo + hi) / 2 < -(w.1 : ℝ) / (w.2 : ℝ) := by linarith
            have hmul := mul_lt_mul_of_neg_right hlt hw2R
            have hsimp : -(w.1 : ℝ) / (w.2 : ℝ) * (w.2 : ℝ) = -(w.1 : ℝ) :=
              div_mul_cancel₀ _ (ne_of_lt hw2R)
            linarith
          · have hw2 : w.2 = 0 := by omega
            have hw1 : 0 < w.1 := (hzero w hw).resolve_left (not_not.mpr hw2)
            have hw1R : (0 : ℝ) < (w.1 : ℝ) := by exact_mod_cast hw1
            simp [hw2, hw1R]
  · rintro ⟨b, hb⟩
    simp only [pos1D, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro w hw
      by_cases h0 : w.2 = 0
      · right
        have := hb w hw
        rw [h0, Int.cast_zero, mul_zero, add_zero] at this
        exact_mod_cast this
      · left; exact h0
    · intro w1 hw1 w2 hw2
      by_cases hs : 0 < w1.2 ∧ w2.2 < 0
      · right
        have h1R : (0 : ℝ) < (w1.1 : ℝ) + b * (w1.2 : ℝ) := hb w1 hw1
        have h2R : (0 : ℝ) < (w2.1 : ℝ) + b * (w2.2 : ℝ) := hb w2 hw2
        have h1p : (0 : ℝ) < (w1.2 : ℝ) := by exact_mod_cast hs.1
        have h2n : (w2.2 : ℝ) < 0 := by exact_mod_cast hs.2
        have hcomb : (0 : ℝ) < ((w1.1 : ℝ) + b * (w1.2 : ℝ)) * (-(w2.2 : ℝ)) +
            ((w2.1 : ℝ) + b * (w2.2 : ℝ)) * (w1.2 : ℝ) := by nlinarith
        have hcrossR : (0 : ℝ) < (w2.1 : ℝ) * (w1.2 : ℝ) - (w1.1 : ℝ) * (w2.2 : ℝ) := by
          linarith
        exact_mod_cast hcrossR
      · left; exact hs

lemma isSeparable_iff {pts : List (Grid × Grid)} (hpts : pts ≠ []) :
    isSeparable pts = true ↔
      ∃ a b r : ℝ, ∀ p ∈ pts,
        0 < a * (p.1.1 : ℝ) + b * (p.1.2 : ℝ) + r ∧
        a * (p.2.1 : ℝ) + b * (p.2.2 : ℝ) + r < 0 := by
  have hstep1 :
      (∃ a b r : ℝ, ∀ p ∈ pts,
        0 < a * (p.1.1 : ℝ) + b * (p.1.2 : ℝ) + r ∧
        a * (p.2.1 : ℝ) + b * (p.2.2 : ℝ) + r < 0) ↔
      ∃ a b : ℝ, ∀ w ∈ pairDiffs pts, 0 < a * (w.1 : ℝ) + b * (w.2 : ℝ) := by
    constructor
    · rintro ⟨a, b, r, h⟩
      refine ⟨a, b, fun w hw => ?_⟩
      simp only [pairDiffs, List.mem_flatMap, List.mem_map] at hw
      rcases hw with ⟨p, hp, q, hq, rfl⟩
      have h1 := (h p hp).1
      have h2 := (h q hq).2
      push_cast
      linarith
    · rintro ⟨a, b, h⟩
      let loL := pts.map (fun p => -(a * (p.1.1 : ℝ) + b * (p.1.2 : ℝ)))
      let hiL := pts.map (fun p => -(a * (p.2.1 : ℝ) + b * (p.2.2 : ℝ)))
      have hlo_ne : loL ≠ [] := by simp [loL, hpts]
      have hhi_ne : hiL ≠ [] := by simp [hiL, hpts]
      obtain ⟨lo, hlo_m, hlo_max⟩ := exists_max_of_nonempty hlo_ne
      obtain ⟨hi, hhi_m, hhi_min⟩ := exists_min_of_nonempty hhi_ne
      rcases List.mem_map.mp hlo_m with ⟨p0, hp0, rfl⟩
      rcases List.mem_map.mp hhi_m with ⟨q0, hq0, rfl⟩
      have hdiff_mem : (p0.1.1 - q0.2.1, p0.1.2 - q0.2.2) ∈ pairDiffs pts := by
        simp only [pairDiffs, List.mem_flatMap, List.mem_map]
        exact ⟨p0, hp0, q0, hq0, rfl⟩
      have hlt : -(a * (p0.1.1 : ℝ) + b * (p0.1.2 : ℝ)) <
          -(a * (q0.2.1 : ℝ) + b * (q0.2.2 : ℝ)) := by
        have := h _ hdiff_mem
        push_cast at this
        linarith
      refine ⟨a, b, (-(a * (p0.1.1 : ℝ) + b * (p0.1.2 : ℝ)) +
          -(a * (q0.2.1 : ℝ) + b * (q0.2.2 : ℝ))) / 2, fun p hp => ?_⟩
      have h1 := hlo_max (-(a * (p.1.1 : ℝ) + b * (p.1.2 : ℝ))) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have h2 := hhi_min (-(a * (p.2.1 : ℝ) + b * (p.2.2 : ℝ))) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      constructor <;> linarith
  rw [hstep1]
  have hws_ne : pairDiffs pts ≠ [] := by
    cases pts with
    | nil => contradiction
    | cons p rest =>
      intro hnil
      have : (p.1.1 - p.2.1, p.1.2 - p.2.2) ∈ pairDiffs (p :: rest) := by
        simp only [pairDiffs, List.mem_flatMap, List.mem_map]
        exact ⟨p, List.mem_cons_self, p, List.mem_cons_self, rfl⟩
      rw [hnil] at this
      exact List.not_mem_nil this
  constructor
  · intro h
    simp only [isSeparable, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rcases h with ((hpos | hneg) | h1) | h2
    · refine ⟨0, 1, fun w hw => ?_⟩
      have : (0 : ℝ) < (w.2 : ℝ) := by exact_mod_cast hpos w hw
      linarith
    · refine ⟨0, -1, fun w hw => ?_⟩
      have : (w.2 : ℝ) < 0 := by exact_mod_cast hneg w hw
      linarith
    · obtain ⟨b, hb⟩ := (pos1D_iff _).mp h1
      exact ⟨1, b, fun w hw => by simpa using hb w hw⟩
    · obtain ⟨b, hb⟩ := (pos1D_iff _).mp h2
      refine ⟨-1, b, fun w hw => ?_⟩
      have := hb (-w.1, w.2) (List.mem_map.mpr ⟨w, hw, rfl⟩)
      push_cast at this
      linarith
  · rintro ⟨a, b, hab⟩
    simp only [isSeparable, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
    · right
      rw [pos1D_iff]
      refine ⟨b / (-a), fun w' hw' => ?_⟩
      rcases List.mem_map.mp hw' with ⟨w, hw, rfl⟩
      have hpos := hab w hw
      have hna : 0 < -a := by linarith
      have hdiv : 0 < (a * (w.1 : ℝ) + b * (w.2 : ℝ)) / (-a) := div_pos hpos hna
      have heq : (a * (w.1 : ℝ) + b * (w.2 : ℝ)) / (-a) =
          ((-w.1 : ℤ) : ℝ) + b / (-a) * (w.2 : ℝ) := by
        push_cast
        field_simp [ne_of_lt ha_neg]
        ring
      linarith
    · left; left
      rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
      · right
        intro w hw
        have := hab w hw
        have : (w.2 : ℝ) < 0 := by nlinarith
        exact_mod_cast this
      · exfalso
        cases hw : pairDiffs pts with
        | nil => exact hws_ne hw
        | cons w _ =>
          have := hab w (by rw [hw]; exact List.mem_cons_self)
          linarith
      · left
        intro w hw
        have := hab w hw
        have : (0 : ℝ) < (w.2 : ℝ) := by nlinarith
        exact_mod_cast this
    · left; right
      rw [pos1D_iff]
      refine ⟨b / a, fun w hw => ?_⟩
      have hpos := hab w hw
      have hdiv : 0 < (a * (w.1 : ℝ) + b * (w.2 : ℝ)) / a := div_pos hpos ha_pos
      have heq : (a * (w.1 : ℝ) + b * (w.2 : ℝ)) / a = (w.1 : ℝ) + b / a * (w.2 : ℝ) := by
        field_simp [ne_of_gt ha_pos]
      linarith

/-! ### Section 4: Equivalence between `Trace` and linear separability of wall endpoints -/

lemma trace_imp_separable {p q : Point} {c : Grid} {lo : ℝ} {ds : List Dir}
    (htr : Trace p q c lo ds) :
    ∀ lr ∈ wallEndpoints c ds,
      0 < (-(q.2 - p.2)) * (lr.1.1 : ℝ) + (q.1 - p.1) * (lr.1.2 : ℝ) +
          (p.1 * q.2 - p.2 * q.1) ∧
      (-(q.2 - p.2)) * (lr.2.1 : ℝ) + (q.1 - p.1) * (lr.2.2 : ℝ) +
          (p.1 * q.2 - p.2 * q.1) < 0 := by
  induction ds generalizing c lo with
  | nil => simp [wallEndpoints]
  | cons d ds ih =>
    rcases htr with ⟨t, _, _, hgate, hinc, htr'⟩
    intro lr hlr
    rcases List.mem_cons.mp hlr with rfl | hlr'
    · obtain ⟨s, hs0, hs1, hx1, hx2⟩ := (openGate_iff_segment c d (atTime p q t)).mp hgate
      set a : ℝ := -(q.2 - p.2)
      set b : ℝ := q.1 - p.1
      set r : ℝ := p.1 * q.2 - p.2 * q.1
      have hphi_x : a * (atTime p q t).1 + b * (atTime p q t).2 + r = 0 := by
        simp only [a, b, r, atTime]; ring
      have hdiff :
          (a * ((wallLeft c d).1 : ℝ) + b * ((wallLeft c d).2 : ℝ) + r) -
          (a * ((wallRight c d).1 : ℝ) + b * ((wallRight c d).2 : ℝ) + r) > 0 := by
        rw [affine_wall_diff]
        have hv : bilR (step d) (b, -a) = level c d q - level c d p := by
          rw [level_sub_level]
          simp only [a, b, bilR]
          ring
        linarith
      have hcomb :
          (1 - s) * (a * ((wallRight c d).1 : ℝ) + b * ((wallRight c d).2 : ℝ) + r) +
          s * (a * ((wallLeft c d).1 : ℝ) + b * ((wallLeft c d).2 : ℝ) + r) = 0 := by
        have : (1 - s) * (a * ((wallRight c d).1 : ℝ) + b * ((wallRight c d).2 : ℝ) + r) +
            s * (a * ((wallLeft c d).1 : ℝ) + b * ((wallLeft c d).2 : ℝ) + r) =
            a * ((1 - s) * ((wallRight c d).1 : ℝ) + s * ((wallLeft c d).1 : ℝ)) +
            b * ((1 - s) * ((wallRight c d).2 : ℝ) + s * ((wallLeft c d).2 : ℝ)) + r := by ring
        rw [this, ← hx1, ← hx2]
        exact hphi_x
      constructor <;> nlinarith
    · exact ih htr' lr hlr'

lemma exists_eps_inside_back (c : Grid) (d : Dir) (x v : Point)
    (hgate : OpenGate c d x) (hpos : 0 < bilR (step d) v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε → Inside c (x.1 - δ * v.1, x.2 - δ * v.2) := by
  let M : ℝ := |bilR (step .e) v| + |bilR (step .ne) v| + |bilR (step .nw) v| + 1
  have hM_pos : 0 < M := by
    have h1 := abs_nonneg (bilR (step .e) v)
    have h2 := abs_nonneg (bilR (step .ne) v)
    have h3 := abs_nonneg (bilR (step .nw) v)
    linarith
  have hM_bound : ∀ d' : Dir, |bilR (step d') v| ≤ M := by
    intro d'
    have h1 := abs_nonneg (bilR (step .e) v)
    have h2 := abs_nonneg (bilR (step .ne) v)
    have h3 := abs_nonneg (bilR (step .nw) v)
    cases d'
    · dsimp only [M]; linarith
    · dsimp only [M]; linarith
    · dsimp only [M]; linarith
    · have : bilR (step .w) v = -bilR (step .e) v := by simpa [opp] using bilR_opp .e v
      rw [this, abs_neg]; dsimp only [M]; linarith
    · have : bilR (step .sw) v = -bilR (step .ne) v := by simpa [opp] using bilR_opp .ne v
      rw [this, abs_neg]; dsimp only [M]; linarith
    · have : bilR (step .se) v = -bilR (step .nw) v := by simpa [opp] using bilR_opp .nw v
      rw [this, abs_neg]; dsimp only [M]; linarith
  let gap : Dir → ℝ := fun d' => if d' = d then 1 else 6 - level c d' x
  have hgap_pos : ∀ d' : Dir, 0 < gap d' := by
    intro d'
    dsimp only [gap]
    split_ifs with hed
    · linarith
    · linarith [hgate.2 d' hed]
  let g : ℝ := min (gap .e) (min (gap .ne) (min (gap .nw) (min (gap .w) (min (gap .sw) (gap .se)))))
  have hg_pos : 0 < g := by
    simp only [g, lt_min_iff]
    exact ⟨hgap_pos .e, hgap_pos .ne, hgap_pos .nw, hgap_pos .w, hgap_pos .sw, hgap_pos .se⟩
  have hg_le : ∀ d' : Dir, g ≤ gap d' := by
    intro d'
    cases d' <;> simp only [g]
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  refine ⟨g / (2 * M), by positivity, fun δ hδ0 hδe d' => ?_⟩
  have hlv : level c d' (x.1 - δ * v.1, x.2 - δ * v.2) = level c d' x - δ * bilR (step d') v := by
    have hpt : (x.1 - δ * v.1, x.2 - δ * v.2) = (x.1 + (-δ) * v.1, x.2 + (-δ) * v.2) := by
      apply Prod.ext <;> ring
    rw [hpt, level_add_smul]
    ring
  rw [hlv]
  by_cases hed : d' = d
  · subst hed
    rw [hgate.1]
    nlinarith
  · have hge : g ≤ 6 - level c d' x := by
      have := hg_le d'
      simp only [gap, hed, ↓reduceIte] at this
      exact this
    have habs : -bilR (step d') v ≤ M := by
      have := neg_le_abs (bilR (step d') v)
      linarith [hM_bound d']
    have hδM : δ * M ≤ g / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hδe (le_of_lt hM_pos)
      have hsimp : g / (2 * M) * M = g / 2 := by field_simp [ne_of_gt hM_pos]
      linarith
    have : -δ * bilR (step d') v ≤ δ * M := by nlinarith
    linarith

lemma exists_eps_inside_fwd (c : Grid) (d : Dir) (x v : Point)
    (hgate : OpenGate c d x) (hpos : 0 < bilR (step d) v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      Inside (next c d) (x.1 + δ * v.1, x.2 + δ * v.2) := by
  have hgate' := openGate_next_opp c d x hgate
  have hpos' : 0 < bilR (step (opp d)) (-v.1, -v.2) := by
    rw [bilR_opp]
    have : bilR (step d) (-v.1, -v.2) = -bilR (step d) v := by simp [bilR]; ring
    linarith
  obtain ⟨ε, hε0, hε⟩ := exists_eps_inside_back (next c d) (opp d) x (-v.1, -v.2) hgate' hpos'
  refine ⟨ε, hε0, fun δ hδ0 hδe => ?_⟩
  have hpt : (x.1 + δ * v.1, x.2 + δ * v.2) = (x.1 - δ * (-v.1), x.2 - δ * (-v.2)) := by
    apply Prod.ext <;> ring
  rw [hpt]
  exact hε δ hδ0 hδe

section LineReconstruction

variable (a b r : ℝ)

noncomputable def lineCrossPt (c : Grid) (d : Dir) : Point :=
  let phiL := a * ((wallLeft c d).1 : ℝ) + b * ((wallLeft c d).2 : ℝ) + r
  let phiR := a * ((wallRight c d).1 : ℝ) + b * ((wallRight c d).2 : ℝ) + r
  let s := (-phiR) / (phiL - phiR)
  ((1 - s) * ((wallRight c d).1 : ℝ) + s * ((wallLeft c d).1 : ℝ),
   (1 - s) * ((wallRight c d).2 : ℝ) + s * ((wallLeft c d).2 : ℝ))

noncomputable def lineBase : Point :=
  (-a * r / (a ^ 2 + b ^ 2), -b * r / (a ^ 2 + b ^ 2))

noncomputable def lineCrossTau (c : Grid) (d : Dir) : ℝ :=
  let x := lineCrossPt a b r c d
  let p0 := lineBase a b r
  (b * (x.1 - p0.1) - a * (x.2 - p0.2)) / (a ^ 2 + b ^ 2)

lemma lineCross_spec {c : Grid} {d : Dir}
    (hL : 0 < a * ((wallLeft c d).1 : ℝ) + b * ((wallLeft c d).2 : ℝ) + r)
    (hR : a * ((wallRight c d).1 : ℝ) + b * ((wallRight c d).2 : ℝ) + r < 0) :
    OpenGate c d (lineCrossPt a b r c d) ∧
    0 < bilR (step d) (b, -a) ∧
    0 < a ^ 2 + b ^ 2 ∧
    lineCrossPt a b r c d =
      ((lineBase a b r).1 + lineCrossTau a b r c d * b,
       (lineBase a b r).2 + lineCrossTau a b r c d * (-a)) := by
  set phiL := a * ((wallLeft c d).1 : ℝ) + b * ((wallLeft c d).2 : ℝ) + r
  set phiR := a * ((wallRight c d).1 : ℝ) + b * ((wallRight c d).2 : ℝ) + r
  have hdiff : 0 < phiL - phiR := by linarith
  have hbil : 0 < bilR (step d) (b, -a) := by
    have := affine_wall_diff a b r c d
    linarith
  have hden : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle
    have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    rw [ha0, hb0] at hbil
    simp [bilR] at hbil
  set s := (-phiR) / (phiL - phiR)
  have hs0 : 0 < s := div_pos (by linarith) hdiff
  have hs1 : s < 1 := by
    rw [div_lt_one hdiff]
    linarith
  have hgate : OpenGate c d (lineCrossPt a b r c d) :=
    (openGate_iff_segment c d _).mpr ⟨s, hs0, hs1, rfl, rfl⟩
  have hphi_x : a * (lineCrossPt a b r c d).1 + b * (lineCrossPt a b r c d).2 + r = 0 := by
    simp only [lineCrossPt]
    have : a * ((1 - s) * ((wallRight c d).1 : ℝ) + s * ((wallLeft c d).1 : ℝ)) +
        b * ((1 - s) * ((wallRight c d).2 : ℝ) + s * ((wallLeft c d).2 : ℝ)) + r =
        (1 - s) * phiR + s * phiL := by
      simp only [phiL, phiR]; ring
    rw [this]
    simp only [s]
    field_simp [ne_of_gt hdiff]
    ring
  have hphi_p0 : a * (lineBase a b r).1 + b * (lineBase a b r).2 + r = 0 := by
    simp only [lineBase]
    field_simp [ne_of_gt hden]
    ring
  have horth : a * ((lineCrossPt a b r c d).1 - (lineBase a b r).1) +
      b * ((lineCrossPt a b r c d).2 - (lineBase a b r).2) = 0 := by linarith
  refine ⟨hgate, hbil, hden, ?_⟩
  apply Prod.ext
  · simp only [lineCrossTau]
    field_simp [ne_of_gt hden]
    have hid : (lineCrossPt a b r c d).1 * (a ^ 2 + b ^ 2) -
        ((lineBase a b r).1 * (a ^ 2 + b ^ 2) +
          (b * ((lineCrossPt a b r c d).1 - (lineBase a b r).1) -
            a * ((lineCrossPt a b r c d).2 - (lineBase a b r).2)) * b) =
        a * (a * ((lineCrossPt a b r c d).1 - (lineBase a b r).1) +
          b * ((lineCrossPt a b r c d).2 - (lineBase a b r).2)) := by ring
    rw [horth, mul_zero] at hid
    linarith
  · simp only [lineCrossTau]
    field_simp [ne_of_gt hden]
    have hid : (lineCrossPt a b r c d).2 * (a ^ 2 + b ^ 2) -
        ((lineBase a b r).2 * (a ^ 2 + b ^ 2) +
          (b * ((lineCrossPt a b r c d).1 - (lineBase a b r).1) -
            a * ((lineCrossPt a b r c d).2 - (lineBase a b r).2)) * (-a)) =
        b * (a * ((lineCrossPt a b r c d).1 - (lineBase a b r).1) +
          b * ((lineCrossPt a b r c d).2 - (lineBase a b r).2)) := by ring
    rw [horth, mul_zero] at hid
    linarith

lemma lineCrossTau_lt_next {c : Grid} {d d' : Dir}
    (hL : 0 < a * ((wallLeft c d).1 : ℝ) + b * ((wallLeft c d).2 : ℝ) + r)
    (hR : a * ((wallRight c d).1 : ℝ) + b * ((wallRight c d).2 : ℝ) + r < 0)
    (hL' : 0 < a * ((wallLeft (next c d) d').1 : ℝ) + b * ((wallLeft (next c d) d').2 : ℝ) + r)
    (hR' : a * ((wallRight (next c d) d').1 : ℝ) + b * ((wallRight (next c d) d').2 : ℝ) + r < 0) :
    lineCrossTau a b r c d < lineCrossTau a b r (next c d) d' := by
  obtain ⟨hgate, hbil, _, hpt⟩ := lineCross_spec a b r hL hR
  obtain ⟨hgate', hbil', _, hpt'⟩ := lineCross_spec a b r hL' hR'
  have hgate_opp := openGate_next_opp c d _ hgate
  have hne : opp d ≠ d' := by
    intro heq
    rw [← heq, bilR_opp] at hbil'
    linarith
  have hlv1 : level (next c d) (opp d) (lineCrossPt a b r c d) = 6 := hgate_opp.1
  have hlv2 : level (next c d) (opp d) (lineCrossPt a b r (next c d) d') < 6 :=
    hgate'.2 (opp d) hne
  rw [hpt] at hlv1
  rw [hpt'] at hlv2
  have heq1 := level_add_smul (next c d) (opp d) (lineBase a b r) (b, -a) (lineCrossTau a b r c d)
  have heq2 := level_add_smul (next c d) (opp d) (lineBase a b r) (b, -a) (lineCrossTau a b r (next c d) d')
  rw [bilR_opp] at heq1 heq2
  dsimp only at heq1 heq2
  nlinarith

lemma trace_of_lineCross {c : Grid} {ds : List Dir} {τ_start τ_end τ_lo : ℝ}
    (hse : τ_start < τ_end)
    (hend : Inside (walk c ds)
      ((lineBase a b r).1 + τ_end * b, (lineBase a b r).2 + τ_end * (-a)))
    (hsep : ∀ lr ∈ wallEndpoints c ds,
      0 < a * (lr.1.1 : ℝ) + b * (lr.1.2 : ℝ) + r ∧
      a * (lr.2.1 : ℝ) + b * (lr.2.2 : ℝ) + r < 0)
    (hfirst : ∀ d ds', ds = d :: ds' → τ_lo < lineCrossTau a b r c d)
    (hlast : ∀ d ds', ds = d :: ds' → lineCrossTau a b r c d < τ_end)
    (htail_end : ∀ c' d', (wallLeft c' d', wallRight c' d') ∈ wallEndpoints c ds →
      lineCrossTau a b r c' d' < τ_end) :
    Trace ((lineBase a b r).1 + τ_start * b, (lineBase a b r).2 + τ_start * (-a))
          ((lineBase a b r).1 + τ_end * b, (lineBase a b r).2 + τ_end * (-a))
          c ((τ_lo - τ_start) / (τ_end - τ_start)) ds := by
  induction ds generalizing c τ_lo with
  | nil => exact hend
  | cons d ds ih =>
    have hcur := hsep (wallLeft c d, wallRight c d) (by simp [wallEndpoints])
    obtain ⟨hgate, hbil, _, hpt⟩ := lineCross_spec a b r hcur.1 hcur.2
    set τ := lineCrossTau a b r c d
    have hlo_lt : τ_lo < τ := hfirst d ds rfl
    have hτ_lt : τ < τ_end := hlast d ds rfl
    have hden : 0 < τ_end - τ_start := by linarith
    refine ⟨(τ - τ_start) / (τ_end - τ_start), ?_, ?_, ?_, ?_, ?_⟩
    · exact div_lt_div_of_pos_right (by linarith) hden
    · rw [div_lt_one hden]; linarith
    · have hat : atTime
          ((lineBase a b r).1 + τ_start * b, (lineBase a b r).2 + τ_start * (-a))
          ((lineBase a b r).1 + τ_end * b, (lineBase a b r).2 + τ_end * (-a))
          ((τ - τ_start) / (τ_end - τ_start)) = lineCrossPt a b r c d := by
        rw [hpt]
        apply Prod.ext <;> simp only [atTime] <;> field_simp [ne_of_gt hden] <;> ring
      rw [hat]
      exact hgate
    · have heq1 := level_add_smul c d (lineBase a b r) (b, -a) τ_start
      have heq2 := level_add_smul c d (lineBase a b r) (b, -a) τ_end
      dsimp only at heq1 heq2
      nlinarith
    · refine ih hend
        (fun lr hlr => hsep lr (List.mem_cons_of_mem _ hlr))
        (fun d' ds' hds => by
          subst hds
          have hnxt := hsep (wallLeft (next c d) d', wallRight (next c d) d')
            (by simp [wallEndpoints])
          exact lineCrossTau_lt_next a b r hcur.1 hcur.2 hnxt.1 hnxt.2)
        (fun d' ds' hds => by
          subst hds
          exact htail_end (next c d) d' (by simp [wallEndpoints]))
        (fun c' d' hmem => htail_end c' d' (List.mem_cons_of_mem _ hmem))

end LineReconstruction

lemma last_wall_exists (c : Grid) (d : Dir) (ds : List Dir) :
    ∃ (c_last : Grid) (d_last : Dir),
      next c_last d_last = walk c (d :: ds) ∧
      (wallLeft c_last d_last, wallRight c_last d_last) ∈ wallEndpoints c (d :: ds) ∧
      ∀ a b r : ℝ,
        (∀ lr ∈ wallEndpoints c (d :: ds),
          0 < a * (lr.1.1 : ℝ) + b * (lr.1.2 : ℝ) + r ∧
          a * (lr.2.1 : ℝ) + b * (lr.2.2 : ℝ) + r < 0) →
        ∀ c' d', (wallLeft c' d', wallRight c' d') ∈ wallEndpoints c (d :: ds) →
          lineCrossTau a b r c' d' ≤ lineCrossTau a b r c_last d_last := by
  induction ds generalizing c d with
  | nil =>
    refine ⟨c, d, rfl, by simp [wallEndpoints], fun a b r hsep c' d' hmem => ?_⟩
    simp only [wallEndpoints, List.mem_singleton, Prod.mk.injEq] at hmem
    have hL : wallLeft c' d' = wallLeft c d := hmem.1
    have hR : wallRight c' d' = wallRight c d := hmem.2
    simp only [lineCrossTau, lineCrossPt, hL, hR]
    exact le_rfl
  | cons d2 ds ih =>
    obtain ⟨cl, dl, hwalk, hmem, hmax⟩ := ih (next c d) d2
    refine ⟨cl, dl, hwalk, List.mem_cons_of_mem _ hmem, fun a b r hsep c' d' hmem' => ?_⟩
    have hsep' : ∀ lr ∈ wallEndpoints (next c d) (d2 :: ds),
        0 < a * (lr.1.1 : ℝ) + b * (lr.1.2 : ℝ) + r ∧
        a * (lr.2.1 : ℝ) + b * (lr.2.2 : ℝ) + r < 0 :=
      fun lr hlr => hsep lr (List.mem_cons_of_mem _ hlr)
    rcases List.mem_cons.mp hmem' with heq | htail
    · have hL : wallLeft c' d' = wallLeft c d := (Prod.mk.inj heq).1
      have hR : wallRight c' d' = wallRight c d := (Prod.mk.inj heq).2
      have htau_eq : lineCrossTau a b r c' d' = lineCrossTau a b r c d := by
        simp only [lineCrossTau, lineCrossPt, hL, hR]
      rw [htau_eq]
      have h1 := hsep (wallLeft c d, wallRight c d) (by simp [wallEndpoints])
      have h2 := hsep (wallLeft (next c d) d2, wallRight (next c d) d2) (by simp [wallEndpoints])
      have hlt := lineCrossTau_lt_next a b r h1.1 h1.2 h2.1 h2.2
      have hle := hmax a b r hsep' (next c d) d2 (by simp [wallEndpoints])
      linarith
    · exact hmax a b r hsep' c' d' htail

lemma separable_imp_realized {ds : List Dir} {g : Element}
    (hne : ds ≠ []) (htr : transport (0, 0) ident ds = g)
    (hsep_bool : isSeparable (wallEndpoints (0, 0) ds) = true) :
    Realized g := by
  cases ds with
  | nil => contradiction
  | cons d ds' =>
    have hpts_ne : wallEndpoints (0, 0) (d :: ds') ≠ [] := by simp [wallEndpoints]
    obtain ⟨a, b, r, hsep⟩ := (isSeparable_iff hpts_ne).mp hsep_bool
    have hfirst_sep := hsep (wallLeft (0, 0) d, wallRight (0, 0) d) (by simp [wallEndpoints])
    obtain ⟨hgate1, hbil1, _, hpt1⟩ := lineCross_spec a b r hfirst_sep.1 hfirst_sep.2
    obtain ⟨cl, dl, hwalk_l, hmem_l, hmax_l⟩ := last_wall_exists (0, 0) d ds'
    have hlast_sep := hsep (wallLeft cl dl, wallRight cl dl) hmem_l
    obtain ⟨hgatel, hbill, _, hptl⟩ := lineCross_spec a b r hlast_sep.1 hlast_sep.2
    obtain ⟨ε1, hε1_pos, hε1⟩ :=
      exists_eps_inside_back (0, 0) d (lineCrossPt a b r (0, 0) d) (b, -a) hgate1 hbil1
    obtain ⟨ε2, hε2_pos, hε2⟩ :=
      exists_eps_inside_fwd cl dl (lineCrossPt a b r cl dl) (b, -a) hgatel hbill
    let ε : ℝ := min ε1 ε2
    have hε_pos : 0 < ε := lt_min hε1_pos hε2_pos
    let τ1 := lineCrossTau a b r (0, 0) d
    let τl := lineCrossTau a b r cl dl
    have hτ1_le : τ1 ≤ τl := hmax_l a b r hsep (0, 0) d (by simp [wallEndpoints])
    let τ_start := τ1 - ε
    let τ_end := τl + ε
    have hse : τ_start < τ_end := by linarith
    let p : Point := ((lineBase a b r).1 + τ_start * b, (lineBase a b r).2 + τ_start * (-a))
    let q : Point := ((lineBase a b r).1 + τ_end * b, (lineBase a b r).2 + τ_end * (-a))
    have hp : Inside (0, 0) p := by
      have hp_eq : p = ((lineCrossPt a b r (0, 0) d).1 - ε * b,
          (lineCrossPt a b r (0, 0) d).2 - ε * (-a)) := by
        rw [hpt1]; apply Prod.ext <;> simp only [p, τ_start, τ1] <;> ring
      rw [hp_eq]
      exact hε1 ε hε_pos (min_le_left _ _)
    have hq_walk : Inside (walk (0, 0) (d :: ds')) q := by
      have hq_eq : q = ((lineCrossPt a b r cl dl).1 + ε * b,
          (lineCrossPt a b r cl dl).2 + ε * (-a)) := by
        rw [hptl]; apply Prod.ext <;> simp only [q, τ_end, τl] <;> ring
      rw [← hwalk_l, hq_eq]
      exact hε2 ε hε_pos (min_le_right _ _)
    have hg1 : g.1 = walk (0, 0) (d :: ds') := by
      rw [← htr]
      exact transport_fst (0, 0) ident (d :: ds') rfl
    have hq : Inside g.1 q := by rwa [hg1]
    have htrace : Trace p q (0, 0) 0 (d :: ds') := by
      have h0 : (0 : ℝ) = (τ_start - τ_start) / (τ_end - τ_start) := by simp
      rw [h0]
      exact trace_of_lineCross a b r hse hq_walk hsep
        (fun d0 ds0 heq => by
          cases heq
          dsimp only [τ_start, τ1]; linarith)
        (fun d0 ds0 heq => by
          cases heq
          dsimp only [τ_end, τl]; linarith)
        (fun c' d' hmem => by
          have := hmax_l a b r hsep c' d' hmem
          dsimp only [τ_end, τl]; linarith)
    exact ⟨p, q, d :: ds', hp, hq, htrace, htr⟩

/-! ### Section 5: Computable decision procedure and `Primrec` proof -/

def allDirs : List Dir := [.e, .ne, .nw, .w, .sw, .se]

def allWords : ℕ → List (List Dir)
  | 0 => [[]]
  | n + 1 =>
    let prev := allWords n
    prev ++ prev.flatMap (fun ds => allDirs.map (fun d => d :: ds))

lemma mem_allDirs (d : Dir) : d ∈ allDirs := by
  cases d <;> simp [allDirs]

lemma mem_allWords_of_length_le {ds : List Dir} {n : ℕ} (h : ds.length ≤ n) :
    ds ∈ allWords n := by
  induction n generalizing ds with
  | zero =>
    cases ds with
    | nil => simp [allWords]
    | cons _ _ => simp at h
  | succ n ih =>
    cases ds with
    | nil =>
      simp only [allWords, List.mem_append]
      exact Or.inl (ih (Nat.zero_le n))
    | cons d ds' =>
      simp only [allWords, List.mem_append, List.mem_flatMap, List.mem_map]
      right
      refine ⟨ds', ih (by simp at h; omega), d, mem_allDirs d, rfl⟩

def decideRealized (g : Element) : Bool :=
  decide (g = ident) ||
  (allWords (lengthBound g.1)).any (fun ds =>
    !ds.isEmpty &&
    decide (transport (0, 0) ident ds = g) &&
    isSeparable (wallEndpoints (0, 0) ds))

lemma decideRealized_iff (g : Element) : decideRealized g = true ↔ Realized g := by
  constructor
  · intro h
    simp only [decideRealized, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with rfl | ⟨ds, _, ⟨hne_empty, htr⟩, hsep⟩
    · exact realized_ident
    · have hne : ds ≠ [] := by
        cases ds with
        | nil => simp at hne_empty
        | cons _ _ => exact List.cons_ne_nil _ _
      exact separable_imp_realized hne htr hsep
  · rintro ⟨p, q, ds, hp, hq, htr, htrans⟩
    simp only [decideRealized, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true, Bool.not_eq_true']
    cases ds with
    | nil =>
      left
      simp only [transport] at htrans
      exact htrans.symm
    | cons d ds' =>
      right
      have hlen : (d :: ds').length ≤ lengthBound g.1 := trace_length_le hp hq htr
      refine ⟨d :: ds', mem_allWords_of_length_le hlen, ⟨rfl, htrans⟩, ?_⟩
      have hpts_ne : wallEndpoints (0, 0) (d :: ds') ≠ [] := by simp [wallEndpoints]
      rw [isSeparable_iff hpts_ne]
      exact ⟨-(q.2 - p.2), q.1 - p.1, p.1 * q.2 - p.2 * q.1, trace_imp_separable htr⟩

/-! #### Primcodable instances and primitive recursiveness -/

local instance intPrimcodable : Primcodable ℤ :=
  Primcodable.ofEquiv ℕ Equiv.intEquivNat

def dirToFin : Dir → Fin 6
  | .e => 0 | .ne => 1 | .nw => 2 | .w => 3 | .sw => 4 | .se => 5

def finToDir : Fin 6 → Dir
  | ⟨0, _⟩ => .e | ⟨1, _⟩ => .ne | ⟨2, _⟩ => .nw
  | ⟨3, _⟩ => .w | ⟨4, _⟩ => .sw | ⟨5, _⟩ => .se

def dirEquivFin6 : Dir ≃ Fin 6 where
  toFun := dirToFin
  invFun := finToDir
  left_inv d := by cases d <;> rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl

local instance dirPrimcodable : Primcodable Dir :=
  Primcodable.ofEquiv (Fin 6) dirEquivFin6

local instance dirFinite : Finite Dir :=
  Finite.of_equiv (Fin 6) dirEquivFin6.symm

lemma primrec_int_ofNat : Primrec Int.ofNat := by
  refine Primrec.encode_iff.mp ?_
  exact Primrec.nat_double.of_eq (fun n => by
    change 2 * n = Equiv.intEquivNat (Int.ofNat n)
    rfl)

lemma primrec_int_negSucc : Primrec Int.negSucc := by
  refine Primrec.encode_iff.mp ?_
  exact Primrec.nat_double_succ.of_eq (fun n => by
    change 2 * n + 1 = Equiv.intEquivNat (Int.negSucc n)
    rfl)

lemma primrec_int_casesOn {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → ℤ} {g h : α → ℕ → σ}
    (hf : Primrec f) (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec (fun a => Int.casesOn (motive := fun _ => σ) (f a) (g a) (h a)) := by
  have henc : Primrec (fun a => Encodable.encode (f a)) := Primrec.encode.comp hf
  have hcond := Primrec.cond (Primrec.nat_bodd.comp henc)
    (hh.comp Primrec.id (Primrec.nat_div2.comp henc))
    (hg.comp Primrec.id (Primrec.nat_div2.comp henc))
  refine hcond.of_eq (fun a => ?_)
  cases hz : f a with
  | ofNat n =>
    change (bif (Encodable.encode (Int.ofNat n)).bodd then h a (Encodable.encode (Int.ofNat n)).div2
      else g a (Encodable.encode (Int.ofNat n)).div2) = g a n
    have he : Encodable.encode (Int.ofNat n) = 2 * n := rfl
    rw [he]
    simp [Nat.bodd_mul, Nat.div2_val]
  | negSucc n =>
    change (bif (Encodable.encode (Int.negSucc n)).bodd then h a (Encodable.encode (Int.negSucc n)).div2
      else g a (Encodable.encode (Int.negSucc n)).div2) = h a n
    have he : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
    rw [he]
    have hb : Nat.bodd (2 * n + 1) = true := by
      rw [Nat.bodd_succ, Nat.bodd_mul]; simp
    have hd : Nat.div2 (2 * n + 1) = n := by
      rw [Nat.div2_val]; omega
    rw [hb, hd]
    rfl

lemma primrec_int_natAbs : Primrec Int.natAbs := by
  have h := primrec_int_casesOn (f := id) Primrec.id
    Primrec₂.right (Primrec.succ.comp₂ Primrec₂.right)
  exact h.of_eq (fun z => by cases z <;> rfl)

lemma primrec_int_neg : Primrec (fun z : ℤ => -z) := by
  have h := primrec_int_casesOn (f := id) Primrec.id
    (Primrec.nat_casesOn Primrec.snd (Primrec.const (0 : ℤ))
      (primrec_int_negSucc.comp₂ Primrec₂.right)).to₂
    (primrec_int_ofNat.comp₂ (Primrec.succ.comp₂ Primrec₂.right))
  refine h.of_eq (fun z => ?_)
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

lemma primrec_int_subNatNat : Primrec₂ Int.subNatNat := by
  have h := Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (primrec_int_negSucc.comp
      (Primrec.pred.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)))
  refine h.to₂.of_eq (fun m n => ?_)
  change (if n ≤ m then Int.ofNat (m - n) else Int.negSucc ((n - m).pred)) = Int.subNatNat m n
  unfold Int.subNatNat
  split_ifs with hle
  · have h0 : n - m = 0 := Nat.sub_eq_zero_of_le hle
    simp [h0]
  · have hpos : 0 < n - m := Nat.sub_pos_of_lt (Nat.lt_of_not_ge hle)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    simp [hk]

lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h1 : Primrec₂ (fun (z2 : ℤ) (m : ℕ) => (Int.ofNat m) + z2) := by
    have := primrec_int_casesOn (f := Prod.fst) Primrec.fst
      (primrec_int_ofNat.comp₂ (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
      (primrec_int_subNatNat.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)).to₂
    refine this.to₂.of_eq (fun z2 m => ?_)
    cases z2 with
    | ofNat n => rfl
    | negSucc n => rfl
  have h2 : Primrec₂ (fun (z2 : ℤ) (m : ℕ) => (Int.negSucc m) + z2) := by
    have := primrec_int_casesOn (f := Prod.fst) Primrec.fst
      (primrec_int_subNatNat.comp Primrec.snd (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))).to₂
      (primrec_int_negSucc.comp₂
        (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)
    refine this.to₂.of_eq (fun z2 m => ?_)
    cases z2 with
    | ofNat n => rfl
    | negSucc n =>
      change Int.negSucc (m + n + 1) = Int.negSucc m + Int.negSucc n
      omega
  have h := primrec_int_casesOn (f := Prod.fst) Primrec.fst
    (h1.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
    (h2.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  refine h.to₂.of_eq (fun z1 z2 => ?_)
  cases z1 <;> rfl

lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)).to₂.of_eq
    (fun a b => by omega)

lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h1 : Primrec₂ (fun (z2 : ℤ) (m : ℕ) => (Int.ofNat m) * z2) := by
    have := primrec_int_casesOn (f := Prod.fst) Primrec.fst
      (primrec_int_ofNat.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
      (primrec_int_neg.comp (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))).to₂
    refine this.to₂.of_eq (fun z2 m => ?_)
    cases z2 with
    | ofNat n => rfl
    | negSucc n =>
      change -((m * (n + 1) : ℕ) : ℤ) = (m : ℤ) * Int.negSucc n
      rw [Int.negSucc_eq]
      push_cast
      ring
  have h2 : Primrec₂ (fun (z2 : ℤ) (m : ℕ) => (Int.negSucc m) * z2) := by
    have := primrec_int_casesOn (f := Prod.fst) Primrec.fst
      (primrec_int_neg.comp (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))).to₂
      (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.succ.comp Primrec.snd))).to₂
    refine this.to₂.of_eq (fun z2 m => ?_)
    cases z2 with
    | ofNat n =>
      change -(((m + 1) * n : ℕ) : ℤ) = Int.negSucc m * (n : ℤ)
      rw [Int.negSucc_eq]
      push_cast
      ring
    | negSucc n =>
      change (((m + 1) * (n + 1) : ℕ) : ℤ) = Int.negSucc m * Int.negSucc n
      rw [Int.negSucc_eq, Int.negSucc_eq]
      push_cast
      ring
  have h := primrec_int_casesOn (f := Prod.fst) Primrec.fst
    (h1.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
    (h2.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  refine h.to₂.of_eq (fun z1 z2 => ?_)
  cases z1 <;> rfl

lemma primrec_int_lt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) := by
  have h1 : Primrec₂ (fun (z2 : ℤ) (m : ℕ) => decide ((Int.ofNat m) < z2)) := by
    have := primrec_int_casesOn (f := Prod.fst) Primrec.fst
      (Primrec.nat_lt.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
      (Primrec.const false).to₂
    refine this.to₂.of_eq (fun z2 m => ?_)
    cases z2 with
    | ofNat n => simp
    | negSucc n =>
      change false = decide ((m : ℤ) < Int.negSucc n)
      symm
      rw [decide_eq_false_iff_not]
      omega
  have h2 : Primrec₂ (fun (z2 : ℤ) (m : ℕ) => decide ((Int.negSucc m) < z2)) := by
    have := primrec_int_casesOn (f := Prod.fst) Primrec.fst
      (Primrec.const true).to₂
      (Primrec.nat_lt.decide.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
    refine this.to₂.of_eq (fun z2 m => ?_)
    cases z2 with
    | ofNat n =>
      change true = decide (Int.negSucc m < (n : ℤ))
      symm
      rw [decide_eq_true_iff]
      omega
    | negSucc n =>
      change decide (n < m) = decide (Int.negSucc m < Int.negSucc n)
      by_cases h : n < m
      · simp [h]; omega
      · simp [h]; omega
  have h := primrec_int_casesOn (f := Prod.fst) Primrec.fst
    (h1.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
    (h2.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec₂.primrecRel (h.to₂.of_eq (fun z1 z2 => by cases z1 <;> rfl))

lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have hfold := Primrec.list_foldr hf (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine hfold.of_eq (fun a => ?_)
  induction f a with
  | nil => rfl
  | cons b l ih => simp [List.all_cons, ih]

lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).any (p a)) := by
  have hfold := Primrec.list_foldr hf (Primrec.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine hfold.of_eq (fun a => ?_)
  induction f a with
  | nil => rfl
  | cons b l ih => simp [List.any_cons, ih]

lemma primrec_list_isEmpty {α : Type*} [Primcodable α] : Primrec (@List.isEmpty α) :=
  (Primrec.list_casesOn Primrec.id (Primrec.const true) (Primrec.const false).to₂).of_eq
    (fun l => by cases l <;> rfl)

lemma primrec_step : Primrec step := Primrec.dom_finite step
lemma primrec_wallLeft0 : Primrec wallLeft0 := Primrec.dom_finite wallLeft0
lemma primrec_wallRight0 : Primrec wallRight0 := Primrec.dom_finite wallRight0

lemma primrec_next : Primrec₂ next :=
  Primrec.pair
    (primrec_int_add.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (primrec_step.comp Primrec.snd)))
    (primrec_int_add.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp (primrec_step.comp Primrec.snd)))

lemma primrec_wallLeft : Primrec₂ wallLeft :=
  Primrec.pair
    (primrec_int_add.comp
      (primrec_int_mul.comp (Primrec.const (6 : ℤ)) (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (primrec_wallLeft0.comp Primrec.snd)))
    (primrec_int_add.comp
      (primrec_int_mul.comp (Primrec.const (6 : ℤ)) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (primrec_wallLeft0.comp Primrec.snd)))

lemma primrec_wallRight : Primrec₂ wallRight :=
  Primrec.pair
    (primrec_int_add.comp
      (primrec_int_mul.comp (Primrec.const (6 : ℤ)) (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (primrec_wallRight0.comp Primrec.snd)))
    (primrec_int_add.comp
      (primrec_int_mul.comp (Primrec.const (6 : ℤ)) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (primrec_wallRight0.comp Primrec.snd)))

lemma primrec_mirror : Primrec (fun x : (Grid × Dir) × Grid => mirror x.1.1 x.1.2 x.2) := by
  have hu1 : Primrec (fun x : (Grid × Dir) × Grid => (step x.1.2).1) :=
    Primrec.fst.comp (primrec_step.comp (Primrec.snd.comp Primrec.fst))
  have hu2 : Primrec (fun x : (Grid × Dir) × Grid => (step x.1.2).2) :=
    Primrec.snd.comp (primrec_step.comp (Primrec.snd.comp Primrec.fst))
  have hc1 : Primrec (fun x : (Grid × Dir) × Grid => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hc2 : Primrec (fun x : (Grid × Dir) × Grid => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hp1 : Primrec (fun x : (Grid × Dir) × Grid => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hp2 : Primrec (fun x : (Grid × Dir) × Grid => x.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hk : Primrec (fun x : (Grid × Dir) × Grid =>
      1 - ((2 * (step x.1.2).1 + (step x.1.2).2) * (x.2.1 - x.1.1.1) +
           ((step x.1.2).1 + 2 * (step x.1.2).2) * (x.2.2 - x.1.1.2))) :=
    primrec_int_sub.comp (Primrec.const (1 : ℤ))
      (primrec_int_add.comp
        (primrec_int_mul.comp
          (primrec_int_add.comp (primrec_int_mul.comp (Primrec.const (2 : ℤ)) hu1) hu2)
          (primrec_int_sub.comp hp1 hc1))
        (primrec_int_mul.comp
          (primrec_int_add.comp hu1 (primrec_int_mul.comp (Primrec.const (2 : ℤ)) hu2))
          (primrec_int_sub.comp hp2 hc2)))
  exact Primrec.pair
    (primrec_int_add.comp hp1 (primrec_int_mul.comp hk hu1))
    (primrec_int_add.comp hp2 (primrec_int_mul.comp hk hu2))

def transportPt (c p : Grid) : List Dir → Grid
  | [] => p
  | d :: ds => transportPt (next c d) (mirror c d p) ds

lemma transport_eq_pts (c : Grid) (g : Element) (ds : List Dir) :
    transport c g ds =
      (transportPt c g.1 ds, transportPt c g.2.1 ds, transportPt c g.2.2 ds) := by
  induction ds generalizing c g with
  | nil => rfl
  | cons d ds ih =>
    simp only [transport, transportPt, applyMirror]
    exact ih (next c d) (mirror c d g.1, mirror c d g.2.1, mirror c d g.2.2)

lemma transportPt_eq_foldl (c p : Grid) (ds : List Dir) :
    transportPt c p ds =
      (ds.foldl (fun st d => (next st.1 d, mirror st.1 d st.2)) (c, p)).2 := by
  induction ds generalizing c p with
  | nil => rfl
  | cons d ds ih => exact ih (next c d) (mirror c d p)

lemma primrec_const_grid {α : Type*} [Primcodable α] (x y : ℤ) :
    Primrec (fun _ : α => ((x, y) : Grid)) :=
  Primrec.pair (Primrec.const x) (Primrec.const y)

lemma primrec_const_ident {α : Type*} [Primcodable α] :
    Primrec (fun _ : α => ident) :=
  Primrec.pair (primrec_const_grid 0 0)
    (Primrec.pair (primrec_const_grid 1 0) (primrec_const_grid 0 1))

lemma primrec_const_allDirs {α : Type*} [Primcodable α] :
    Primrec (fun _ : α => allDirs) :=
  Primrec.list_cons.comp (Primrec.const Dir.e)
    (Primrec.list_cons.comp (Primrec.const Dir.ne)
      (Primrec.list_cons.comp (Primrec.const Dir.nw)
        (Primrec.list_cons.comp (Primrec.const Dir.w)
          (Primrec.list_cons.comp (Primrec.const Dir.sw)
            (Primrec.list_cons.comp (Primrec.const Dir.se)
              (Primrec.const ([] : List Dir)))))))

lemma primrec_transportPt (x y : ℤ) :
    Primrec (fun ds : List Dir => transportPt (0, 0) (x, y) ds) := by
  have h1 : Primrec (fun p : (Grid × Grid) × Dir => next p.1.1 p.2) :=
    primrec_next.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have harg : Primrec (fun p : (Grid × Grid) × Dir => ((p.1.1, p.2), p.1.2)) :=
    Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.snd.comp Primrec.fst)
  have h2 : Primrec (fun p : (Grid × Grid) × Dir => mirror p.1.1 p.2 p.1.2) :=
    primrec_mirror.comp harg
  have hstep : Primrec (fun p : (Grid × Grid) × Dir => (next p.1.1 p.2, mirror p.1.1 p.2 p.1.2)) :=
    Primrec.pair h1 h2
  have hinit : Primrec (fun _ : List Dir => (((0, 0) : Grid), ((x, y) : Grid))) :=
    Primrec.pair (primrec_const_grid 0 0) (primrec_const_grid x y)
  have hfold := Primrec.list_foldl (f := id) Primrec.id hinit (hstep.comp Primrec.snd).to₂
  exact (Primrec.snd.comp hfold).of_eq (fun ds => (transportPt_eq_foldl (0, 0) (x, y) ds).symm)

lemma primrec_transport0 : Primrec (fun ds : List Dir => transport (0, 0) ident ds) :=
  (Primrec.pair (primrec_transportPt 0 0)
    (Primrec.pair (primrec_transportPt 1 0) (primrec_transportPt 0 1))).of_eq
      (fun ds => (transport_eq_pts (0, 0) ident ds).symm)

lemma wallEndpoints_eq_foldl (c : Grid) (ds : List Dir) :
    wallEndpoints c ds =
      (ds.foldl (fun st d => (next st.1 d, (wallLeft st.1 d, wallRight st.1 d) :: st.2))
        (c, [])).2.reverse := by
  suffices ∀ (acc : List (Grid × Grid)),
      (ds.foldl (fun st d => (next st.1 d, (wallLeft st.1 d, wallRight st.1 d) :: st.2))
        (c, acc)).2.reverse = acc.reverse ++ wallEndpoints c ds by
    simpa using (this []).symm
  induction ds generalizing c with
  | nil => intro acc; simp [wallEndpoints]
  | cons d ds ih =>
    intro acc
    simp only [List.foldl_cons, wallEndpoints]
    rw [ih (next c d) ((wallLeft c d, wallRight c d) :: acc)]
    simp [List.reverse_cons]

lemma primrec_wallEndpoints0 : Primrec (fun ds : List Dir => wallEndpoints (0, 0) ds) := by
  have hstep : Primrec (fun p : (Grid × List (Grid × Grid)) × Dir =>
      (next p.1.1 p.2, (wallLeft p.1.1 p.2, wallRight p.1.1 p.2) :: p.1.2)) :=
    Primrec.pair
      (primrec_next.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.list_cons.comp
        (Primrec.pair
          (primrec_wallLeft.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
          (primrec_wallRight.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
  have hfold := Primrec.list_foldl (f := id) Primrec.id
    (Primrec.const (((0, 0) : Grid), ([] : List (Grid × Grid))))
    (hstep.comp Primrec.snd).to₂
  exact (Primrec.list_reverse.comp (Primrec.snd.comp hfold)).of_eq
    (fun ds => (wallEndpoints_eq_foldl (0, 0) ds).symm)

lemma primrec_pairDiffs : Primrec pairDiffs :=
  Primrec.list_flatMap Primrec.id
    (Primrec.list_map Primrec.fst
      (Primrec.pair
        (primrec_int_sub.comp
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (primrec_int_sub.comp
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂).to₂

lemma primrec_pos1D : Primrec pos1D := by
  have hp1 : Primrec₂ (fun (_ : List Grid) (w : Grid) => decide (w.2 ≠ 0 ∨ 0 < w.1)) :=
    (PrimrecPred.or
      (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (0 : ℤ))).not
      (primrec_int_lt.comp (Primrec.const (0 : ℤ)) (Primrec.fst.comp Primrec.snd))).decide
  have hinner : Primrec₂ (fun (w1 w2 : Grid) =>
      decide (¬(0 < w1.2 ∧ w2.2 < 0) ∨ 0 < w2.1 * w1.2 - w1.1 * w2.2)) :=
    (PrimrecPred.or
      (PrimrecPred.and
        (primrec_int_lt.comp (Primrec.const (0 : ℤ)) (Primrec.snd.comp Primrec.fst))
        (primrec_int_lt.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (0 : ℤ)))).not
      (primrec_int_lt.comp (Primrec.const (0 : ℤ))
        (primrec_int_sub.comp
          (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
          (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))).decide
  have hp2 : Primrec₂ (fun (ws : List Grid) (w1 : Grid) =>
      ws.all (fun w2 => decide (¬(0 < w1.2 ∧ w2.2 < 0) ∨ 0 < w2.1 * w1.2 - w1.1 * w2.2))) :=
    (primrec_list_all Primrec.fst
      (hinner.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact Primrec.and.comp
    (primrec_list_all Primrec.id hp1)
    (primrec_list_all Primrec.id hp2)

lemma primrec_isSeparable : Primrec isSeparable := by
  have hpos : Primrec (fun ws : List Grid => ws.all (fun w => decide (0 < w.2))) :=
    primrec_list_all Primrec.id
      (primrec_int_lt.comp (Primrec.const (0 : ℤ)) (Primrec.snd.comp Primrec.snd)).decide
  have hneg : Primrec (fun ws : List Grid => ws.all (fun w => decide (w.2 < 0))) :=
    primrec_list_all Primrec.id
      (primrec_int_lt.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (0 : ℤ))).decide
  have hflip : Primrec (fun ws : List Grid => ws.map (fun w => (-w.1, w.2))) :=
    Primrec.list_map Primrec.id
      (Primrec.pair (primrec_int_neg.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.or.comp
    (Primrec.or.comp
      (Primrec.or.comp hpos hneg)
      primrec_pos1D)
    (primrec_pos1D.comp hflip)).comp primrec_pairDiffs

lemma primrec_lengthBound : Primrec lengthBound :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 12)
      (Primrec.nat_add.comp
        (primrec_int_natAbs.comp Primrec.fst)
        (primrec_int_natAbs.comp Primrec.snd)))
    (Primrec.const 6)

lemma primrec_allWords : Primrec allWords := by
  have hstep : Primrec₂ (fun (_ : ℕ) (prev : List (List Dir)) =>
      prev ++ prev.flatMap (fun ds => allDirs.map (fun d => d :: ds))) :=
    (Primrec.list_append.comp Primrec.snd
      (Primrec.list_flatMap Primrec.snd
        (Primrec.list_map primrec_const_allDirs
          (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂)).to₂
  exact (Primrec.nat_rec₁ [[]] hstep).of_eq (fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [allWords, ih])

lemma primrec_decideRealized : Primrec decideRealized := by
  have h1 : Primrec (fun g : Element => decide (g = ident)) :=
    (Primrec.eq.comp Primrec.id primrec_const_ident).decide
  have hpred : Primrec₂ (fun (g : Element) (ds : List Dir) =>
      !ds.isEmpty && decide (transport (0, 0) ident ds = g) &&
        isSeparable (wallEndpoints (0, 0) ds)) :=
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.not.comp (primrec_list_isEmpty.comp Primrec.snd))
        (Primrec.eq.comp (primrec_transport0.comp Primrec.snd) Primrec.fst).decide)
      (primrec_isSeparable.comp (primrec_wallEndpoints0.comp Primrec.snd))).to₂
  have h2 : Primrec (fun g : Element =>
      (allWords (lengthBound g.1)).any (fun ds =>
        !ds.isEmpty && decide (transport (0, 0) ident ds = g) &&
          isSeparable (wallEndpoints (0, 0) ds))) :=
    primrec_list_any (primrec_allWords.comp (primrec_lengthBound.comp Primrec.fst)) hpred
  exact Primrec.or.comp h1 h2

def decisionTest (n : ℕ) : Bool :=
  match Encodable.decode (α := Element) n with
  | some g => decideRealized g
  | none => false

lemma computable_decisionTest : Computable decisionTest := by
  have hp : Primrec decisionTest :=
    (Primrec.option_casesOn (Primrec.decode (α := Element))
      (Primrec.const false)
      (primrec_decideRealized.comp Primrec.snd).to₂).of_eq (fun n => by
        unfold decisionTest
        cases Encodable.decode (α := Element) n <;> rfl)
  exact hp.to_comp

lemma decisionTest_correct (g : Element) (_ : InW g) :
    decisionTest (Encodable.encode g) = true ↔ Realized g := by
  have hdec : Encodable.decode (α := Element) (Encodable.encode g) = some g :=
    Encodable.encodek g
  simp only [decisionTest, hdec]
  exact decideRealized_iff g

end Mo473013Proof

theorem OMA.solution : type_of% @OMA.S_mo_473013.main :=
  ⟨⟨Mo473013Proof.decisionTest,
    Mo473013Proof.computable_decisionTest,
    Mo473013Proof.decisionTest_correct⟩⟩
