import OMAStatements.S_pythagorean_lattice_distance
import Mathlib

open OMA.S_pythagorean_lattice_distance SimpleGraph

namespace PythagoreanWalk

private abbrev G := pythagoreanGraph

private lemma edge {a b x y r : ℤ} (hx : a ≠ x) (hy : b ≠ y)
    (h : (a - x)^2 + (b - y)^2 = r^2) : G.Adj (a,b) (x,y) :=
  ⟨hx, hy, r.natAbs, by simpa only [Int.natCast_natAbs, sq_abs] using h⟩

-- A Pell solution supplies the two parameters u + av and cv of a triple.
private lemma twoSteps {a b c t : ℤ} (hb : 0 ≤ b) (ha : |c| ≤ a)
    (ht : b ≤ t ∨ t < 0)
    (hd : a^2 + 2*b*c - c^2 = 2*c*t)
    (hp : 0 < 2*c*t) (hn : ¬ IsSquare (2*c*t)) :
    G.edist (0,0) (a,b) ≤ 2 := by
  obtain ⟨p, hu, hv⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hp hn
  let u := p.x
  let v := p.y
  let m := u + a*v
  let x := -(2*c*t)*v*m
  let y := t*(m^2 - (c*v)^2)
  let r := t*(m^2 + (c*v)^2)
  have hm : |c*v| + 1 < m := by
    rw [abs_mul, abs_of_pos hv]
    dsimp [m, u, v]
    linarith [mul_le_mul_of_nonneg_right ha hv.le]
  have hm' : 0 < m := by linarith [abs_nonneg (c*v)]
  have hx : x < 0 := by
    dsimp only [x]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hv) hm'
  have hy : 1 < m^2 - (c*v)^2 := by
    nlinarith [sq_abs (c*v), abs_nonneg (c*v)]
  have hyy : b < y ∨ y < 0 := by
    dsimp only [y]
    rcases ht with ht|ht
    · have ht' : 0 < t := by
        have : t ≠ 0 := by intro h; rw [h, mul_zero] at hp; omega
        omega
      left
      nlinarith
    · right
      exact mul_neg_of_neg_of_pos ht (by omega)
  have h1 : x^2 + y^2 = r^2 := by dsimp only [x,y,r]; ring
  have he : m^2 - 2*a*v*m - (2*b*c - c^2)*v^2 = 1 := by
    dsimp only [m, u, v]
    linear_combination p.prop - p.y^2 * hd
  have h2 : (a-x)^2 + (b-y)^2 = (b-c-r)^2 := by
    have hl : 2*(a*x + b*y - (b-c)*r) = 2*c*t := by
      dsimp only [x,y,r]
      linear_combination 2*c*t * he
    linear_combination hd - hl + h1
  have e₁ : G.Adj (0,0) (x,y) := edge hx.ne' (by omega) (by simpa using h1)
  have e₂ : G.Adj (a,b) (x,y) := edge (by linarith [abs_nonneg c]) (by omega) h2
  exact le_trans (SimpleGraph.edist_triangle (v := (x,y))) (by
    rw [edist_eq_one_iff_adj.mpr e₁, edist_eq_one_iff_adj.mpr e₂.symm,
      one_add_one_eq_two])

private lemma gap {d n : ℤ} (h : n^2 < d) (h' : d < (n+1)^2) :
    ¬ IsSquare d := by
  rintro ⟨z, rfl⟩
  rcases le_or_gt |z| n with hz|hz
  · nlinarith [sq_abs z, abs_nonneg z]
  · have : n + 1 ≤ |z| := by omega
    nlinarith [sq_abs z, abs_nonneg z, sq_nonneg n]

private def exceptional (a b : ℤ) := (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b ≤ 1)

-- Choose c according to the parity of a so that the Pell discriminant
-- is positive and lies strictly between consecutive squares.
private lemma shortWalk {a b : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hle : b ≤ a)
    (h : ¬ exceptional a b) : G.edist (0,0) (a,b) ≤ 2 := by
  unfold exceptional at h
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk' : 1 ≤ k := by omega
    by_cases h1 : b = 1
    · have h2 : 2 ≤ k := by omega
      subst b
      refine twoSteps (c := -2) (t := 2-k^2) hb (by norm_num; omega)
        (by right; nlinarith) (by rw [hk]; ring) (by nlinarith) ?_
      by_cases he : k = 2
      · subst k
        exact gap (n := 2) (by norm_num) (by norm_num)
      · have : 3 ≤ k := by omega
        exact gap (n := a-1) (by rw [hk]; nlinarith) (by rw [hk]; nlinarith)
    · have ht : 0 < b+k^2-1 := by
        by_cases he : k = 1
        · subst k
          norm_num
          omega
        · have : 2 ≤ k := by omega
          nlinarith
      refine twoSteps (c := 2) (t := b+k^2-1) hb (by norm_num; omega)
        (by left; nlinarith) (by rw [hk]; ring) (by linarith) ?_
      rcases lt_or_gt_of_ne h1 with hl|hl
      · have : 2 ≤ k := by omega
        exact gap (n := a-1) (by rw [hk]; nlinarith) (by rw [hk]; nlinarith)
      · rcases le_or_gt b (k+1) with hbk|hbk
        · have : 2 ≤ b := by omega
          exact gap (n := a) (by rw [hk]; nlinarith) (by rw [hk]; nlinarith)
        · have : k+2 ≤ b := by omega
          exact gap (n := a+1) (by rw [hk]; nlinarith) (by rw [hk]; nlinarith)
  · have hk' : 0 ≤ k := by omega
    have ht : 0 < b+2*k*(k+1) := by
      by_cases he : k = 0
      · subst k
        simp
        omega
      · have : 1 ≤ k := by omega
        nlinarith
    refine twoSteps (c := 1) (t := b+2*k*(k+1)) hb (by norm_num; omega)
      (by left; nlinarith) (by rw [hk]; ring) (by linarith) ?_
    by_cases h0 : b = 0
    · exact gap (n := a-1) (by rw [hk]; nlinarith) (by rw [hk]; nlinarith)
    · have : 1 ≤ b := by omega
      exact gap (n := a) (by rw [hk]; nlinarith) (by rw [hk]; nlinarith)

private lemma leg_lt {x y r : ℤ} (hr : 0 ≤ r) (hy : y ≠ 0)
    (h : x^2 + y^2 = r^2) : x < r := by
  by_contra! hle
  nlinarith [sq_pos_of_ne_zero hy]

-- With the longer edge first, its excess in length is less than a+b.
private lemma obstruction {a b x y r s : ℤ} (hb : 0 ≤ b) (h : exceptional a b)
    (hs : 0 ≤ s) (hrs : s ≤ r) (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : a-x ≠ 0) (hv : b-y ≠ 0)
    (h₁ : x^2 + y^2 = r^2) (h₂ : (a-x)^2 + (b-y)^2 = s^2) : False := by
  have ha : 0 < a := by unfold exceptional at h; omega
  have hr := hs.trans hrs
  have h₃ : (x-a)^2 + (y-b)^2 = s^2 := by
    rwa [sub_sq_comm x, sub_sq_comm y]
  have hxr := leg_lt hr hy h₁
  have hyr := leg_lt hr hx ((add_comm _ _).trans h₁)
  have hxs := leg_lt hs (show y-b ≠ 0 by omega) h₃
  have hys := leg_lt hs (show x-a ≠ 0 by omega) ((add_comm _ _).trans h₃)
  have hd : r-s < a+b := by
    by_contra! hh
    nlinarith [mul_lt_mul_of_pos_left (show x+(x-a) < r+s by omega) ha,
      mul_le_mul_of_nonneg_left (show y+(y-b) ≤ r+s by omega) hb,
      mul_le_mul_of_nonneg_right hh (show 0 ≤ r+s by omega)]
  have he : (r-s)*(r+s) = 2*a*x + 2*b*y - a^2 - b^2 := by
    linear_combination h₂ - h₁
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,hb'⟩
  · rw [show r-s = 0 by omega] at he
    omega
  interval_cases b
  · have he' : r-s = 0 ∨ r-s = 1 := by omega
    rcases he' with he'|he' <;> rw [he'] at he
    · have hxx : x = 1 := by omega
      subst x
      exact gap (n := |y|) (d := r^2) (by nlinarith [sq_abs y])
        (by nlinarith [sq_abs y, abs_pos.mpr hy]) ⟨r, sq r⟩
    · omega
  · have he' : r-s = 0 ∨ r-s = 1 ∨ r-s = 2 := by omega
    rcases he' with he'|he'|he' <;> rw [he'] at he
    · omega
    · have hrr : r = 2*x + y - 2 := by omega
      rw [hrr] at h₁
      have hmul : (x-1)*(3*x+4*y-5) = 1 := by linear_combination -h₁
      have heq := Int.eq_of_mul_eq_one hmul
      rw [← heq, ← sq] at hmul
      have := sq_eq_sq_iff_eq_or_eq_neg.mp (show (x-1)^2 = (1:ℤ)^2 by simpa using hmul)
      omega
    · omega

private lemma far {a b : ℤ} (hb : 0 ≤ b) (h : exceptional a b) :
    2 < G.edist (0,0) (a,b) := by
  have ha : 0 < a := by unfold exceptional at h; omega
  rw [two_lt_edist_iff]
  refine ⟨fun he => ha.ne (congrArg Prod.fst he), ?_, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  · rintro ⟨_, hy, n, hn⟩
    change (0 : ℤ) ≠ b at hy
    have hab : a = 2 ∧ b = 1 := by unfold exceptional at h; omega
    obtain ⟨rfl,rfl⟩ := hab
    exact gap (n := 2) (d := (n : ℤ)^2) (by norm_num at hn; omega)
      (by norm_num at hn; omega) ⟨_, sq _⟩
  · rintro ⟨x,y⟩ hw
    obtain ⟨⟨hx,hy,r,hr⟩,⟨hu,hv,s,hs⟩⟩ := (G.mem_commonNeighbors).mp hw
    change (0 : ℤ) ≠ x at hx
    change (0 : ℤ) ≠ y at hy
    change a ≠ x at hu
    change b ≠ y at hv
    have hr' : x^2 + y^2 = (r : ℤ)^2 := by simpa using hr
    change (a-x)^2 + (b-y)^2 = (s : ℤ)^2 at hs
    rcases le_total (s : ℤ) r with hsr|hrs
    · exact obstruction hb h (by omega) hsr hx.symm hy.symm
        (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv) hr' hs
    · exact obstruction hb h (by omega) hrs (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv)
        (by omega) (by omega) hs (by simpa using hr')

private lemma sorted (a b : ℤ) (hb : 0 ≤ b) (hle : b ≤ a) :
    G.edist (0,0) (a,b) = 3 ↔
      inOrbit (a,b) 1 0 ∨ inOrbit (a,b) 2 0 ∨ inOrbit (a,b) 2 1 := by
  have he : (inOrbit (a,b) 1 0 ∨ inOrbit (a,b) 2 0 ∨ inOrbit (a,b) 2 1) ↔
      exceptional a b := by
    simp only [inOrbit, exceptional]
    omega
  rw [he]
  constructor
  · intro hd
    by_contra hn
    by_cases ha : 0 < a
    · have hle' := shortWalk ha hb hle hn
      rw [hd] at hle'
      norm_num at hle'
    · have ha' : a = 0 := by omega
      have hb' : b = 0 := by omega
      subst a b
      simp at hd
  · intro h
    have h' : G.edist (0,0) (a+4,b+3) ≤ 2 :=
      shortWalk (by omega) (by omega) (by omega) (by unfold exceptional; omega)
    have e : G.Adj (a+4,b+3) (a,b) := edge (r := 5) (by omega) (by omega) (by ring)
    apply le_antisymm
    · refine le_trans (SimpleGraph.edist_triangle (v := (a+4,b+3))) ?_
      rw [edist_eq_one_iff_adj.mpr e]
      exact add_le_add h' (le_refl 1)
    · exact Order.add_one_le_of_lt (far hb h)

private lemma preserve (f : G →g G) (hf : Function.Involutive f)
    (h0 : f (0,0) = (0,0)) (p : ℤ × ℤ) :
    G.edist (0,0) (f p) = G.edist (0,0) p := by
  have aux (q : ℤ × ℤ) : G.edist (0,0) (f q) ≤ G.edist (0,0) q := by
    by_cases h : G.edist (0,0) q = ⊤
    · rw [h]
      exact le_top
    obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top h
    have hle := (w.map f).edist_le
    rwa [Walk.length_map, hw, h0] at hle
  exact le_antisymm (aux p) (by simpa only [hf p] using aux (f p))

private lemma swapDist (a b : ℤ) : G.edist (0,0) (b,a) = G.edist (0,0) (a,b) := by
  let f : G →g G := ⟨Prod.swap, by
    rintro ⟨x,y⟩ ⟨u,v⟩ ⟨hx,hy,n,hn⟩
    exact ⟨hy,hx,n,(add_comm _ _).trans hn⟩⟩
  exact preserve f (fun _ => rfl) rfl (a,b)

private lemma absDist (a b : ℤ) : G.edist (0,0) (|a|,b) = G.edist (0,0) (a,b) := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
  rw [abs_of_nonpos ha]
  let f : G →g G := ⟨fun p => (-p.1,p.2), by
    rintro ⟨x,y⟩ ⟨u,v⟩ ⟨hx,hy,n,hn⟩
    refine ⟨(fun e => hx (neg_injective e)),hy,n,?_⟩
    change (-x - -u)^2 + (y-v)^2 = (n : ℤ)^2
    rw [neg_sub_neg, sub_sq_comm u]
    exact hn⟩
  apply preserve f _ _ (a,b)
  · rintro ⟨x,y⟩
    change (- -x,y) = (x,y)
    rw [neg_neg]
  · change (-(0 : ℤ),(0 : ℤ)) = (0,0)
    rw [neg_zero]

private lemma classify (a b : ℤ) :
    G.edist (0,0) (a,b) = 3 ↔
      inOrbit (a,b) 1 0 ∨ inOrbit (a,b) 2 0 ∨ inOrbit (a,b) 2 1 := by
  rw [← absDist a b, ← swapDist |a| b, ← absDist b |a|]
  rcases le_total |a| |b| with h|h
  · simpa only [inOrbit, Int.natAbs_abs, and_comm, or_comm, or_left_comm, or_assoc] using
      sorted |b| |a| (abs_nonneg _) h
  · rw [swapDist]
    simpa only [inOrbit, Int.natAbs_abs] using sorted |a| |b| (abs_nonneg _) h

end PythagoreanWalk

theorem OMA.solution : type_of% @OMA.S_pythagorean_lattice_distance.main := by
  rintro ⟨a,b⟩
  exact PythagoreanWalk.classify a b
