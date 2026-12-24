import OMAReductions.R_mo_143656_R2_H2_R1

-- Reduction mo-143656.R2.H2.R1.H3.R1 of step mo-143656.R2.H2.R1.H3
-- Credit: @dywsy21

/-!
The triple overlap as a list-coloring problem

Parent: mo-143656.R2.H2.R1.H3

Delete the common triangle and call the remaining vertex set R. The two
vertices that protrude from the two full fibers are u and v, called the
tips. On R the i-fiber of u and the j-fiber of v are singletons. The three
t-fibers meeting the triangle leave disjoint cliques W r of size two or
three, called rows. In a coloring c of R, the list A c r consists of the
colors absent from the row and the tips. A transversal colors the triangle.

The main simplification is that even O, obtained by deleting both tips
from R, must require all six colors. Here is how this is proved.

* In deletion_six, if removing one tip saved a color, put that color on
  the tip alone. Alternating paths to it are then direct edges. The rows
  are forced into a three by three array. Recoloring two entries forces
  extra common neighbors in prescribed layers. Counting their slots in
  no_grid rules out the array.
* In outside_six, a coloring of O omitting d must display each old color
  at both tips. The tips must meet, since otherwise both could receive d
  and some row entry could also receive d. Their common line now displays
  two colors, and their separate lines display the other three. Moving
  two nonadjacent entries to d gives the list constraints in split_lists.
  The mixed lists are excluded in uniform_rows. For the uniform pattern,
  no_uniform moves two or three entries simultaneously.

The residual questions separate the two Hall inequalities that can fail.
H1 asks for three available colors in total, with no prescribed allocation
to rows. Each pair of rows can already be colored separately, and two_lock
gives restrictions on the alternating paths in these colorings. H2 asks
for a coloring retaining this total while avoiding the rigid pair of rows
described by wide_lock. The latter configuration would require five
two-color connections per common color, entirely in R. Here a frozen
vertex sees every color in its closed neighborhood, since E has loops.
-/

namespace OMA.R_mo_143656_R2_H2_R1_H3_R1
namespace TripleOverlap
open Finset

section Moves

variable {V : Type} {R : Finset V} {u v : V}
  {W : Fin 3 → Finset V} {E : V → V → Prop}

/-- To extend over three vertices, reserve colors at two of them and
use the spare color at the remaining vertex. -/
lemma place_three
    {c : V → Fin 6} {p q : Fin 6}
    (block : ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ p ∧ f r ≠ q ∧ ∀ w ∈ W r, c w ≠ f r) → False)
    {r s : Fin 3} (rs : r ≠ s) {a b d : Fin 6} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (au : a ≠ p) (av : a ≠ q) (bu : b ≠ p) (bv : b ≠ q)
    (du : d ≠ p) (dv : d ≠ q)
    (fa : ∀ w ∈ W r, c w ≠ a) (fb : ∀ w ∈ W s, c w ≠ b)
    (fd : ∀ l, l ≠ r → l ≠ s → ∀ w ∈ W l, c w ≠ d) : False := by
  let f := fun l => if l = r then a else if l = s then b else d
  apply block f
  · intro i j h
    dsimp [f] at h
    split_ifs at h <;> omega
  · intro l
    dsimp [f]
    split_ifs with h k
    · subst l
      exact ⟨au, av, fa⟩
    · subst l
      exact ⟨bu, bv, fb⟩
    · exact ⟨du, dv, fd l h k⟩

/-- A proper coloring persists if one paints an independent set
with a color absent from its neighborhood. -/
lemma paint (sym : ∀ x y, E x y → E y x)
    {c : V → Fin 6} (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (d : Fin 6) (Z : V → Prop) [DecidablePred Z]
    (ind : ∀ x ∈ R, ∀ y ∈ R, Z x → Z y → E x y → x = y)
    (free : ∀ x ∈ R, Z x → ∀ y ∈ R, E x y → c y ≠ d) :
    (R : Set V).Pairwise (fun x y => E x y →
      (if Z x then d else c x) ≠ (if Z y then d else c y)) := by
  intro x hx y hy ne edge
  split_ifs with px py py
  · exact (ne (ind x hx y hy px py edge)).elim
  · exact (free x hx px y hy edge).symm
  · exact free y hy py x hx (sym x y edge)
  · exact hc hx hy ne edge

/-- If the spare color can be used anywhere in the three outer cliques,
every other color beyond the two common neighbors occurs in every clique. -/
lemma complete_rows [DecidableEq V] (sym : ∀ x y, E x y → E y x)
    (apart : ∀ {r s w}, w ∈ W r → w ∈ W s → r = s)
    (out : ∀ r, u ∉ W r ∧ v ∉ W r)
    (block : ∀ c : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ c u ∧ f r ≠ c v ∧ ∀ w ∈ W r, c w ≠ f r) → False)
    {c : V → Fin 6} (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    {d : Fin 6} (du : d ≠ c u) (dv : d ≠ c v)
    (fresh : ∀ r, ∀ x ∈ W r, c x ≠ d ∧ ∀ y ∈ R, E x y → c y ≠ d)
    (r : Fin 3) (a : Fin 6) (ad : a ≠ d) (au : a ≠ c u) (av : a ≠ c v) :
    a ∈ (W r).image c := by
  by_contra miss
  obtain ⟨s, rs⟩ := (by decide : ∀ r : Fin 3, ∃ s, r ≠ s) r
  obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,d,c u,c v} : Finset (Fin 6)).card < univ.card from
     card_le_four.trans_lt (by simp))
  simp only [mem_insert, mem_singleton, not_or] at hb
  let Z (x : V) := x ∈ W s ∧ c x = b
  have hp := paint sym hc d Z
    (by
      intro x hx y hy zx zy e
      by_contra n
      exact hc hx hy n e (zx.2.trans zy.2.symm))
    (fun _ _ h => (fresh s _ h.1).2)
  let g (x : V) := if Z x then d else c x
  have keep (w : V) (h : w ∉ W s) : g w = c w := if_neg fun z => h z.1
  have gu := keep u (out s).1
  have gv := keep v (out s).2
  apply place_three (c := g) (block g hp) rs (Ne.symm hb.1) ad hb.2.1
  · rwa [gu]
  · rwa [gv]
  · rw [gu]; exact hb.2.2.1
  · rw [gv]; exact hb.2.2.2
  · rwa [gu]
  · rwa [gv]
  · intro w hw
    rw [keep w (fun h => rs (apart hw h))]
    exact fun e => miss (mem_image.mpr ⟨w, hw, e⟩)
  · intro w hw
    dsimp [g]
    split
    · exact Ne.symm hb.2.1
    · exact fun e => ‹¬ Z w› ⟨hw, e⟩
  · intro l _ ls w hw
    rw [keep w (fun h => ls (apart hw h))]
    exact (fresh l w hw).1

/-- Free two different colors in two different rows. Move y to h and x to p.
All blockers of p at x move to h as well. The last row keeps color d. -/
lemma free_two [DecidableEq V] (sym : ∀ x y, E x y → E y x)
    (inside : ∀ r, W r ⊆ R)
    (clique : ∀ r, ∀ x ∈ W r, ∀ y ∈ W r, E x y)
    (apart : ∀ {r s w}, w ∈ W r → w ∈ W s → r = s)
    (out : ∀ r, u ∉ W r ∧ v ∉ W r)
    (hu : u ∈ R) (hv : v ∈ R)
    (block : ∀ c : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ c u ∧ f r ≠ c v ∧ ∀ w ∈ W r, c w ≠ f r) → False)
    {c : V → Fin 6} (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    {d : Fin 6} (du : d ≠ c u) (dv : d ≠ c v)
    (fresh : ∀ r, ∀ x ∈ W r, c x ≠ d)
    {r s : Fin 3} (rs : r ≠ s) {x y : V} (hx : x ∈ W r) (hy : y ∈ W s)
    (xy : c x ≠ c y) (xu : c x ≠ c u) (xv : c x ≠ c v)
    (yu : c y ≠ c u) (yv : c y ≠ c v)
    (h p : Fin 6) (ex : h ≠ c x) (ey : h ≠ c y) (px : p ≠ c x) (py : p ≠ c y)
    (yf : ∀ z ∈ R, E y z → c z ≠ h)
    (non : p = h → ¬ E x y ∧ ∀ w ∈ R, E x w → c w ≠ h)
    (safe : ∀ z ∈ R, E x z → c z = p → z ≠ u ∧ z ≠ v ∧ (∀ l, z ∉ W l) ∧
      ¬ E y z ∧ ∀ w ∈ R, E z w → c w ≠ h) : False := by
  classical
  let Z (z : V) := z = y ∨ E x z ∧ c z = p
  have zx (z : V) (hz : z ∈ R) (hzZ : Z z) (ne : z ≠ y) :
      z ≠ u ∧ z ≠ v ∧ (∀ l, z ∉ W l) ∧ ¬ E y z ∧ ∀ w ∈ R, E z w → c w ≠ h := by
    have q := Or.resolve_left hzZ ne
    exact safe z hz q.1 q.2
  have ind : ∀ a ∈ R, ∀ b ∈ R, Z a → Z b → E a b → a = b := by
    intro a ha b hb za zb edge
    by_cases ay : a = y
    · subst a
      by_contra ne
      exact (zx b hb zb (Ne.symm ne)).2.2.2.1 edge
    by_cases by' : b = y
    · subst b
      exact ((zx a ha za ay).2.2.2.1 (sym a y edge)).elim
    by_contra ne
    exact hc ha hb ne edge ((Or.resolve_left za ay).2.trans (Or.resolve_left zb by').2.symm)
  have free : ∀ z ∈ R, Z z → ∀ w ∈ R, E z w → c w ≠ h := by
    intro z hz h
    by_cases e : z = y
    · subst z
      exact yf
    exact (zx z hz h e).2.2.2.2
  let g (z : V) := if Z z then h else c z
  have hg := paint sym hc h Z ind free
  have avail (w : V) (hw : w ∈ R) (edge : E x w) : g w ≠ p := by
    dsimp [g]
    split
    next h =>
      intro eq
      rcases h with rfl | ⟨_, h⟩
      · exact (non eq.symm).1 edge
      · exact (non eq.symm).2 w hw edge (h.trans eq.symm)
    next h => exact fun eq => h (.inr ⟨edge, eq⟩)
  let k (z : V) := if z = x then p else g z
  have hk := paint (c := g) sym hg p (fun z => z = x)
    (fun _ _ _ _ ax bx _ => ax.trans bx.symm) (by rintro _ _ rfl; exact avail)
  have ku : k u = c u := by
    have n : u ≠ x := fun e => (out r).1 (e.symm ▸ hx)
    have m : u ≠ y := fun e => (out s).1 (e.symm ▸ hy)
    have t : ¬ Z u := fun h => (zx u hu h m).1 rfl
    simp only [k, g, if_neg n, if_neg t]
  have kv : k v = c v := by
    have n : v ≠ x := fun e => (out r).2 (e.symm ▸ hx)
    have m : v ≠ y := fun e => (out s).2 (e.symm ▸ hy)
    have t : ¬ Z v := fun h => (zx v hv h m).2.1 rfl
    simp only [k, g, if_neg n, if_neg t]
  have xd := fresh r x hx
  have yd := fresh s y hy
  apply place_three (c := k) (block k hk) rs xy xd yd
  · rwa [ku]
  · rwa [kv]
  · rwa [ku]
  · rwa [kv]
  · rwa [ku]
  · rwa [kv]
  · intro z hz
    dsimp [k, g]
    split_ifs with e m
    · exact px
    · exact ex
    · exact hc (inside r hz) (inside r hx) e (clique r z hz x hx)
  · intro z hz
    dsimp [k, g]
    split_ifs with e m
    · exact py
    · exact ey
    · exact hc (inside s hz) (inside s hy) (fun h => m (.inl h)) (clique s z hz y hy)
  · intro l lr ls z hz
    have n : z ≠ x := fun e => lr (apart hz (e.symm ▸ hx))
    have m : z ≠ y := fun e => ls (apart hz (e.symm ▸ hy))
    have t : ¬ Z z := fun h => (zx z (inside l hz) h m).2.2.1 l hz
    simp only [k, g, if_neg n, if_neg t]
    exact fresh l z hz

end Moves

lemma avoid_two (A B : Fin 3 → Prop)
    (oneA : ∀ i j, A i → A j → i = j) (oneB : ∀ i j, B i → B j → i = j) :
    ∃ r, ¬ A r ∧ ¬ B r := by
  have limit (P : Fin 3 → Prop) (one : ∀ i j, P i → P j → i = j) :
      ∃ j, ∀ i, P i → i = j := by
    by_cases ex : ∃ i, P i
    · obtain ⟨i, pi⟩ := ex
      exact ⟨i, fun j pj => one j i pj pi⟩
    · exact ⟨0, fun i pi => (ex ⟨i, pi⟩).elim⟩
  obtain ⟨i, first⟩ := limit A oneA
  obtain ⟨j, second⟩ := limit B oneB
  obtain ⟨k, hi, hj⟩ := (by decide : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j) i j
  exact ⟨k, fun a => hi (first _ a), fun b => hj (second _ b)⟩

set_option maxHeartbeats 1100000 in
/-- In an obstruction, a spare color away from the two common vertices
must occur next to an outer clique, or next to a neighbor of that clique
carrying a common color. In particular the exterior requires six colors. -/
lemma spare_color {V : Type} [DecidableEq V] {R : Finset V} {u v : V}
    {W : Fin 3 → Finset V} {E : V → V → Prop} (I J : V → V)
    (sym : ∀ x y, E x y → E y x)
    (edgeI : ∀ x y, I x = I y → E x y) (edgeJ : ∀ x y, J x = J y → E x y)
    (cap : ∀ x, (R.filter (fun w => I w = I x)).card ≤ 4)
    (inside : ∀ r, W r ⊆ R) (small : ∀ r, (W r).card ≤ 3)
    (clique : ∀ r, ∀ x ∈ W r, ∀ y ∈ W r, E x y)
    (apart : ∀ {r s w}, w ∈ W r → w ∈ W s → r = s)
    (out : ∀ r, u ∉ W r ∧ v ∉ W r)
    (cross : ∀ r, ∀ x ∈ W r, ∀ y ∈ R, E x y → y ∈ W r ∨ I x = I y ∨ J x = J y)
    (hu : u ∈ R) (hv : v ∈ R)
    (onlyU : ∀ r, ∀ x ∈ W r, E x u → J x = J u)
    (onlyV : ∀ r, ∀ x ∈ W r, E x v → I x = I v)
    (block : ∀ c : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ c u ∧ f r ≠ c v ∧ ∀ w ∈ W r, c w ≠ f r) → False)
    {c : V → Fin 6} (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    {d : Fin 6} (du : d ≠ c u) (dv : d ≠ c v)
    (fresh : ∀ r, ∀ x ∈ W r, c x ≠ d ∧ ∀ y ∈ R, E x y → c y ≠ d)
    (next : ∀ r, ∀ x ∈ W r, ∀ y ∈ R, E x y → (c y = c u ∨ c y = c v) →
      ∀ z ∈ R, E y z → c z ≠ d) : False := by
  let D := ({d, c u, c v} : Finset (Fin 6))ᶜ
  have memD (b) : b ∈ D ↔ b ≠ d ∧ b ≠ c u ∧ b ≠ c v := by
    simp [D]
  have large : 3 ≤ D.card := by
    have h : ({d,c u,c v} : Finset (Fin 6)).card ≤ 3 := card_le_three
    dsimp only [D]
    rw [card_compl, Fintype.card_fin]
    omega
  have rows (r) : (W r).image c = D := by
    symm
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨ad, au, av⟩ := (memD a).mp ha
      exact complete_rows sym apart out block hc du dv fresh r a ad au av
    · exact card_image_le.trans ((small r).trans large)
  have uv : c u ≠ c v := by
    intro e
    have h : D.card ≤ 3 := (rows 0) ▸ (card_image_le.trans (small 0))
    have low : ({d,c v} : Finset (Fin 6)).card ≤ 2 := card_le_two
    have twin : ({d,c u,c v} : Finset (Fin 6)) = {d,c v} := by ext w; simp [e]
    dsimp only [D] at h
    rw [twin, card_compl, Fintype.card_fin] at h
    omega
  obtain ⟨a, b, k, ha, hb, hk, ab, ak, bk⟩ := two_lt_card_iff.mp large
  have occurs (p) (hp : p ∈ D) (r) : ∃ x ∈ W r, c x = p :=
    mem_image.mp (by rwa [rows])
  choose X wx ca using occurs a ha
  have unique (i j) (e : E (X i) (X j)) : i = j := by
    by_cases eq : X i = X j
    · exact apart (wx i) (eq.symm ▸ wx j)
    exact (hc (inside _ (wx i)) (inside _ (wx j)) eq e ((ca i).trans (ca j).symm)).elim
  obtain ⟨r, awayU, awayV⟩ := avoid_two (fun i => E (X i) u) (fun i => E (X i) v)
    (fun i j a' b' => unique i j
      (edgeJ _ _ ((onlyU i _ (wx i) a').trans (onlyU j _ (wx j) b').symm)))
    (fun i j a' b' => unique i j
      (edgeI _ _ ((onlyV i _ (wx i) a').trans (onlyV j _ (wx j) b').symm)))
  obtain ⟨_, au, av⟩ := (memD _).mp ha
  have xU : c (X r) ≠ c u := (ca r) ▸ au
  have xV : c (X r) ≠ c v := (ca r) ▸ av
  -- Both occurrences in the other rows must touch X r, one in each layer.
  have forced (p : Fin 6) (hp : p ∈ D) (ap : a ≠ p) :
      ∃ s, r ≠ s ∧ ∃ y ∈ W s, c y = p ∧ I (X r) = I y ∧ J (X r) ≠ J y := by
    have near (s) (rs : r ≠ s) (y) (hy : y ∈ W s) (yp : c y = p) :
        I (X r) = I y ∨ J (X r) = J y := by
      have adj : E (X r) y := by
        by_contra non
        obtain ⟨pd, pu, pv⟩ := (memD _).mp hp
        exact free_two sym inside clique apart out hu hv block hc du dv (fun q w hw => (fresh q w hw).1) rs (wx r) hy
          (by rwa [ca, yp]) xU xV (by rwa [yp]) (by rwa [yp]) d d
          (fresh r _ (wx r)).1.symm (fresh s _ hy).1.symm
          (fresh r _ (wx r)).1.symm (fresh s _ hy).1.symm
          (fresh s _ hy).2 (fun _ => ⟨non, (fresh r _ (wx r)).2⟩)
          (fun z hz e ez => ((fresh r _ (wx r)).2 z hz e ez).elim)
      exact (cross _ _ (wx r) _ (inside _ hy) adj).resolve_left (fun h => rs (apart h hy))
    obtain ⟨s, l, rs, rl, sl⟩ :=
      (by decide : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k) r
    obtain ⟨y, hy, yp⟩ := occurs p hp s
    obtain ⟨z, hz, zp⟩ := occurs p hp l
    have yz : J y ≠ J z := by
      intro e
      exact hc (inside s hy) (inside l hz) (fun h => sl (apart hy (h.symm ▸ hz)))
        (edgeJ _ _ e) (yp.trans zp.symm)
    by_cases h : J (X r) = J y
    · have n : J (X r) ≠ J z := fun e => yz (h.symm.trans e)
      exact ⟨l, rl, z, hz, zp, (near l rl z hz zp).resolve_right n, n⟩
    exact ⟨s, rs, y, hy, yp, (near s rs y hy yp).resolve_right h, h⟩
  obtain ⟨s, rs, y, hy, yb, iy, jy⟩ := forced b hb ab
  obtain ⟨l, _, z, hz, zk, iz, _⟩ := forced k hk ak
  -- The first layer already sees three colors. One common color is absent.
  let A := (R.filter (fun w => I w = I (X r))).image c
  have aa : a ∈ A := mem_image.mpr ⟨_, mem_filter.mpr ⟨inside r (wx r), rfl⟩, ca r⟩
  have ba : b ∈ A := mem_image.mpr ⟨_, mem_filter.mpr ⟨inside s hy, iy.symm⟩, yb⟩
  have ka : k ∈ A := mem_image.mpr ⟨_, mem_filter.mpr ⟨inside l hz, iz.symm⟩, zk⟩
  obtain ⟨_, bu, bv⟩ := (memD _).mp hb
  obtain ⟨_, ku, kv⟩ := (memD _).mp hk
  have spare : ∃ p, (p = c u ∨ p = c v) ∧ p ∉ A := by
    by_contra none
    have ua : c u ∈ A := Classical.byContradiction fun h => none ⟨_, .inl rfl, h⟩
    have va : c v ∈ A := Classical.byContradiction fun h => none ⟨_, .inr rfl, h⟩
    have sub : ({a,b,k,c u,c v} : Finset (Fin 6)) ⊆ A := by
      simp [insert_subset_iff, aa, ba, ka, ua, va]
    have bound := (card_le_card sub).trans (card_image_le.trans (cap (X r)))
    simp [ab, ak, au, av, bk, bu, bv, ku, kv, uv] at bound
  obtain ⟨p, hp, miss⟩ := spare
  have pd : p ≠ d := hp.elim (fun h => h.symm ▸ du.symm) (fun h => h.symm ▸ dv.symm)
  have avoid (q) (hq : q ∈ D) : p ≠ q := by
    obtain ⟨_, qu, qv⟩ := (memD _).mp hq
    exact hp.elim (fun e h => qu (h.symm.trans e)) (fun e h => qv (h.symm.trans e))
  apply free_two sym inside clique apart out hu hv block hc du dv (fun q w hw => (fresh q w hw).1) rs (wx r) hy
    (by rwa [ca, yb]) xU xV (by rwa [yb]) (by rwa [yb]) d p
    (fresh r _ (wx r)).1.symm (fresh s _ hy).1.symm
    (by rw [ca]; exact avoid _ ha) (by rw [yb]; exact avoid _ hb) (fresh s _ hy).2 (fun h => (pd h).elim)
  intro w hw xw wp
  have off (j) : w ∉ W j := by
    intro h
    apply avoid (c w) _ wp.symm
    rw [← rows j]
    exact mem_image_of_mem _ h
  have noI : I (X r) ≠ I w := fun e =>
    miss (mem_image.mpr ⟨_, mem_filter.mpr ⟨hw, e.symm⟩, wp⟩)
  have onJ := ((cross _ _ (wx r) _ hw xw).resolve_left (off r)).resolve_left noI
  refine ⟨fun h => awayU (h ▸ xw), fun h => awayV (h ▸ xw), off, ?_,
    next r _ (wx r) _ hw xw (wp.symm ▸ hp)⟩
  intro e
  rcases cross s _ hy _ hw e with h | h | h
  · exact off s h
  · exact noI (iy.trans h)
  · exact jy (onJ.trans h.symm)

section Chains
open OMA.R_mo_143656_R2_H2_R1

variable {V : Type} {R : Finset V} {E : V → V → Prop}
    {W : Fin 3 → Finset V} {u v : V}

/-- The exchange takes place entirely outside the triangle. Fix color b at
the third row. For every unused color p the two other rows are joined
in the graph on colors a and p. -/
lemma pair_chain (sym : ∀ x y, E x y → E y x)
    (block : ∀ c : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ c u ∧ f r ≠ c v ∧ ∀ w ∈ W r, c w ≠ f r) → False)
    {c : V → Fin 6} (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    {r s : Fin 3} (rs : r ≠ s)
    {a b : Fin 6} (ab : a ≠ b) (au : a ≠ c u) (av : a ≠ c v) (bu : b ≠ c u) (bv : b ≠ c v)
    (first : ∀ x ∈ W r, c x ≠ a) (second : ∀ y ∈ W s, c y ≠ a)
    (last : ∀ t, t ≠ r → t ≠ s → ∀ z ∈ W t, c z ≠ b)
    (p : Fin 6) (pa : p ≠ a) (pb : p ≠ b) (pu : p ≠ c u) (pv : p ≠ c v) :
    ∃ x ∈ W r, ∃ y ∈ W s, c x = p ∧ c y = p ∧
      Relation.ReflTransGen (fun z w => z ∈ R ∧ w ∈ R ∧ E z w ∧
        (c z = a ∨ c z = p) ∧ (c w = a ∨ c w = p)) x y := by
  classical
  let arc (x y : V) := x ∈ R ∧ y ∈ R ∧ E x y ∧
    (c x = a ∨ c x = p) ∧ (c y = a ∨ c y = p)
  let U : Set V := {z | ∃ x ∈ W r, c x = p ∧ Relation.ReflTransGen arc x z}
  have step (x y : V) (e : arc x y) : x ∈ U → y ∈ U := by
    rintro ⟨w, hw, cw, path⟩
    exact ⟨w, hw, cw, path.tail e⟩
  let g (x) := if x ∈ U then Equiv.swap a p (c x) else c x
  have hg : (R : Set V).Pairwise (fun x y => E x y → g x ≠ g y) :=
    exchange_proper (R : Set V) E c a p U hc (fun x hx y hy e ax ay =>
      ⟨step x y ⟨hx, hy, e, ax, ay⟩, step y x ⟨hy, hx, sym x y e, ay, ax⟩⟩)
  have fix (z) (za : a ≠ c z) (zp : p ≠ c z) : g z = c z := by
    simp [g, Equiv.swap_apply_of_ne_of_ne za.symm zp.symm]
  by_contra miss
  have gu := fix u au pu
  have gv := fix v av pv
  apply place_three (block g hg) rs pa pb ab
  · rwa [gu]
  · rwa [gv]
  · rwa [gu]
  · rwa [gv]
  · rwa [gu]
  · rwa [gv]
  · intro x hx eq
    dsimp [g] at eq
    split at eq
    · exact first x hx ((Equiv.swap a p).injective (eq.trans (Equiv.swap_apply_left _ _).symm))
    · exact ‹x ∉ U› ⟨x, hx, eq, .refl⟩
  · intro y hy eq
    dsimp [g] at eq
    split at eq
    next h =>
      obtain ⟨x, hx, cx, path⟩ := h
      exact miss ⟨x, hx, y, hy, cx,
        (Equiv.swap a p).injective (eq.trans (Equiv.swap_apply_right _ _).symm), path⟩
    next => exact second y hy eq
  · intro t tr ts z hz eq
    dsimp [g] at eq
    split at eq
    · exact last t tr ts z hz ((Equiv.swap a p).injective
        (eq.trans (Equiv.swap_apply_of_ne_of_ne ab.symm pb.symm).symm))
    · exact last t tr ts z hz eq

end Chains

section Geometry
variable {V : Type} [DecidableEq V] {S Q : Finset V} {L : Fin 3 → V → V}

/-- A full fiber through the triangle has just one other vertex.
Essentiality forces this vertex off all three third-coordinate labels. -/
lemma tip {i j t : Fin 3} (ji : j ≠ i) (ti : t ≠ i)
    (essential : ∀ z ∈ S, ∀ h, 1 < (S.filter (fun w => L h w = L h z)).card →
      ∃ w ∈ S, w ≠ z ∧ L h w = L h z ∧ ∀ l, L l w = L l z → l = h)
    (x : V) (three : Q.card = 3)
    (sub : Q ⊆ S.filter (fun w => L i w = L i x))
    (share : ∀ z ∈ Q, L j z = L j x)
    (four : (S.filter (fun w => L i w = L i x)).card = 4) :
    ∃ u ∈ S \ Q, L i u = L i x ∧
      (∀ w ∈ S \ Q, L i w = L i x → w = u) ∧ ∀ z ∈ Q, L t u ≠ L t z := by
  let A := S.filter (fun w => L i w = L i x)
  have one : (A \ Q).card = 1 := by
    dsimp only [A]
    rw [card_sdiff_of_subset sub, four, three]
  obtain ⟨u, hu⟩ := card_eq_one.mp one
  have mem : u ∈ A \ Q := hu.symm ▸ mem_singleton_self u
  obtain ⟨m, off⟩ := mem_sdiff.mp mem
  obtain ⟨us, ui⟩ := mem_filter.mp m
  have sole (w) (hw : w ∈ S \ Q) (e : L i w = L i x) : w = u := by
    obtain ⟨ws, wq⟩ := mem_sdiff.mp hw
    have mw : w ∈ A \ Q := mem_sdiff.mpr ⟨mem_filter.mpr ⟨ws, e⟩, wq⟩
    rw [hu] at mw
    exact mem_singleton.mp mw
  refine ⟨u, mem_sdiff.mpr ⟨us, off⟩, ui, sole, ?_⟩
  intro z hz
  obtain ⟨zs, zi⟩ := mem_filter.mp (sub hz)
  have size : 1 < (S.filter (fun w => L i w = L i z)).card := by
    rw [zi, four]
    decide
  obtain ⟨w, ws, _, wi, only⟩ := essential z zs i size
  have wq : w ∉ Q := by
    intro h
    exact ji (only j ((share w h).trans (share z hz).symm))
  have wu := sole w (mem_sdiff.mpr ⟨ws, wq⟩) (wi.trans zi)
  exact fun e => ti (only t (wu.symm ▸ e))

end Geometry

section Exterior

variable {V : Type} [DecidableEq V] {E : V → V → Prop}

lemma assemble {S Q : Finset V} (q : Fin 3 ≃ Q)
    (sym : ∀ x y, E x y → E y x)
    (bad : ∀ c : V → Fin 6, (S : Set V).Pairwise (fun x y => E x y → c x ≠ c y) → False)
    {c : V → Fin 6} (hc : (↑(S \ Q) : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    {f : Fin 3 → Fin 6} (inj : Function.Injective f)
    (away : ∀ r, ∀ w ∈ S \ Q, E (q r) w → f r ≠ c w) : False := by
  let g (x : V) := if h : x ∈ Q then f (q.symm ⟨x, h⟩) else c x
  have left (x) (h : x ∈ Q) : g x = f (q.symm ⟨x, h⟩) := dif_pos h
  have right (x) (h : x ∉ Q) : g x = c x := dif_neg h
  have cross (x) (hx : x ∈ Q) (y) (hy : y ∈ S \ Q) (e : E x y) : g x ≠ g y := by
    rw [left x hx, right y (mem_sdiff.mp hy).2]
    exact away _ y hy (by simpa using e)
  apply bad g
  intro x hx y hy ne e
  by_cases a : x ∈ Q
  · by_cases b : y ∈ Q
    · rw [left x a, left y b]
      exact fun h => ne (congrArg Subtype.val (q.symm.injective (inj h)))
    · exact cross x a y (mem_sdiff.mpr ⟨hy, b⟩) e
  by_cases b : y ∈ Q
  · exact (cross y b x (mem_sdiff.mpr ⟨hx, a⟩) (sym x y e)).symm
  rw [right x a, right y b]
  exact hc (mem_sdiff.mpr ⟨hx, a⟩) (mem_sdiff.mpr ⟨hy, b⟩) ne e

set_option maxHeartbeats 1700000 in
/-- Delete the common triangle. The graph left behind has two specified
singleton fibers, three disjoint marked fibers, and proper colorings realizing
each pair of requests. It needs six colors even near the marked fibers. -/
lemma exterior (L : Fin 3 → V → V) (S : Finset V) (x : V) (i j t : Fin 3)
    (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
    (inj : Function.Injective (fun v h => L h v))
    (cap : ∀ h y, (S.filter (fun w => L h w = L h y)).card ≤ 4)
    (essential : ∀ z ∈ S, ∀ h, 1 < (S.filter (fun w => L h w = L h z)).card →
      ∃ w ∈ S, w ≠ z ∧ L h w = L h z ∧ ∀ l, L l w = L l z → l = h)
    (three : (S.filter (fun w => L i w = L i x) ∩
      S.filter (fun w => L j w = L j x)).card = 3)
    (fi : 3 < (S.filter (fun w => L i w = L i x)).card)
    (fj : 3 < (S.filter (fun w => L j w = L j x)).card)
    (low : ∀ z ∈ S, 6 ≤ ((S.erase z).filter (fun w => ∃ h, L h z = L h w)).card)
    (bad : ∀ c : V → Fin 6, (S : Set V).Pairwise (fun y z =>
      (∃ h, L h y = L h z) → c y ≠ c z) → False)
    (del : ∀ z ∈ S, ∃ c : V → Fin 6, (↑(S.erase z) : Set V).Pairwise
      (fun a b => (∃ h, L h a = L h b) → c a ≠ c b)) :
    ∃ (R : Finset V) (u v : V) (T : Fin 3 → V),
      let E := fun a b => ∃ h, L h a = L h b
      let W := fun r => R.filter (fun w => L t w = T r)
      let P := fun c : V → Fin 6 => (R : Set V).Pairwise (fun y z => E y z → c y ≠ c z)
      let A := fun (c : V → Fin 6) (r : Fin 3) (a : Fin 6) => a ≠ c u ∧ a ≠ c v ∧ ∀ w ∈ W r, c w ≠ a
      R ⊆ S ∧ u ∈ R ∧ v ∈ R ∧ u ≠ v ∧ Function.Injective T ∧
      (∀ w ∈ R, L i w = L i u → w = u) ∧ (∀ w ∈ R, L j w = L j v → w = v) ∧
      (∀ r, u ∉ W r ∧ v ∉ W r) ∧ (∀ r, 2 ≤ (W r).card ∧ (W r).card ≤ 3) ∧
      (∀ c, P c → ∀ f : Fin 3 → Fin 6, Function.Injective f → (∀ r, A c r (f r)) → False) ∧
      (∀ z ∈ R, ∃ c : V → Fin 6,
        (↑(R.erase z) : Set V).Pairwise (fun a b => E a b → c a ≠ c b) ∧
        ∃ f : Fin 3 → Fin 6, Function.Injective f ∧
          ∀ r, ∀ w ∈ R.erase z, (w = u ∨ w = v ∨ w ∈ W r) → f r ≠ c w) ∧
      (∀ r s, r ≠ s → ∃ c, P c ∧ ∃ a b, a ≠ b ∧ A c r a ∧ A c s b) ∧
      (∀ c, P c → ∀ d, d ≠ c u → d ≠ c v →
        (∀ r, ∀ y ∈ W r, c y ≠ d ∧ ∀ z ∈ R, E y z → c z ≠ d) →
        (∀ r, ∀ y ∈ W r, ∀ z ∈ R, E y z → (c z = c u ∨ c z = c v) →
          ∀ w ∈ R, E z w → c w ≠ d) → False) := by
  classical
  let F := fun h => S.filter (fun w => L h w = L h x)
  let Q := F i ∩ F j
  have size : Q.card = 3 := three
  have fourI : (F i).card = 4 := le_antisymm (cap i x) fi
  have fourJ : (F j).card = 4 := le_antisymm (cap j x) fj
  have sub : Q ⊆ S := fun _ h => (mem_filter.mp (mem_inter.mp h).1).1
  have qi (z) (hz : z ∈ Q) : L i z = L i x := (mem_filter.mp (mem_inter.mp hz).1).2
  have qj (z) (hz : z ∈ Q) : L j z = L j x := (mem_filter.mp (mem_inter.mp hz).2).2
  let q : Fin 3 ≃ Q := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using size)).symm
  let T := fun r => L t (q r)
  have distinct : Function.Injective T := by
    intro r s h
    apply q.injective
    apply Subtype.ext
    apply inj
    funext l
    rcases (show l = i ∨ l = j ∨ l = t by omega) with e | e | e
    · subst l; exact (qi _ (q r).2).trans (qi _ (q s).2).symm
    · subst l; exact (qj _ (q r).2).trans (qj _ (q s).2).symm
    · subst l; exact h
  let R := S \ Q
  have sr : R ⊆ S := sdiff_subset
  let E := fun a b => ∃ h, L h a = L h b
  have sym (a b) : E a b → E b a := by rintro ⟨h, e⟩; exact ⟨h, e.symm⟩
  let W := fun r => R.filter (fun w => L t w = T r)
  obtain ⟨u, hu, ui, soleI, ut⟩ := tip ij.symm ti essential x size inter_subset_left qj fourI
  obtain ⟨v, hv, vj, soleJ, vt⟩ := tip ij tj essential x size inter_subset_right qi fourJ
  have uv : u ≠ v := by
    intro e
    apply (mem_sdiff.mp hu).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sr hu, ui⟩, mem_filter.mpr ⟨sr hu, e.symm ▸ vj⟩⟩
  have si (w) (hw : w ∈ R) (e : L i w = L i u) : w = u := soleI w hw (e.trans ui)
  have sj (w) (hw : w ∈ R) (e : L j w = L j v) : w = v := soleJ w hw (e.trans vj)
  have out (r) : u ∉ W r ∧ v ∉ W r :=
    ⟨fun h => ut _ (q r).2 (mem_filter.mp h).2, fun h => vt _ (q r).2 (mem_filter.mp h).2⟩
  have inside (r) : W r ⊆ R := filter_subset _ _
  have apart {r s w} (a : w ∈ W r) (b : w ∈ W s) : r = s :=
    distinct ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have clique (r) (y) (hy : y ∈ W r) (z) (hz : z ∈ W r) : E y z :=
    ⟨t, (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm⟩
  have cross (r) (y) (hy : y ∈ W r) (z) (hz : z ∈ R) (e : E y z) :
      z ∈ W r ∨ L i y = L i z ∨ L j y = L j z := by
    obtain ⟨h, eq⟩ := e
    rcases (show h = i ∨ h = j ∨ h = t by omega) with d | d | d
    · subst h; exact .inr (.inl eq)
    · subst h; exact .inr (.inr eq)
    · subst h; exact .inl (mem_filter.mpr ⟨hz, eq.symm.trans (mem_filter.mp hy).2⟩)
  have near (r) (w) (hw : w ∈ R) : E (q r) w ↔ w = u ∨ w = v ∨ w ∈ W r := by
    constructor
    · rintro ⟨h, eq⟩
      rcases (show h = i ∨ h = j ∨ h = t by omega) with d | d | d
      · subst h; exact .inl (soleI w hw (eq.symm.trans (qi _ (q r).2)))
      · subst h; exact .inr (.inl (soleJ w hw (eq.symm.trans (qj _ (q r).2))))
      · subst h; exact .inr (.inr (mem_filter.mpr ⟨hw, eq.symm⟩))
    · rintro (rfl | rfl | wq)
      · exact ⟨i, (qi _ (q r).2).trans ui.symm⟩
      · exact ⟨j, (qj _ (q r).2).trans vj.symm⟩
      · exact ⟨t, (mem_filter.mp wq).2.symm⟩
  have bounds (r) : 2 ≤ (W r).card ∧ (W r).card ≤ 3 := by
    have hq : (q r).val ∈ S := sub (q r).2
    have left : (S.erase (q r).val).filter (E (q r)) ⊆
        (Q.erase (q r).val) ∪ {u,v} ∪ W r := by
      intro w hw
      obtain ⟨he, e⟩ := mem_filter.mp hw
      obtain ⟨ne, ws⟩ := mem_erase.mp he
      by_cases z : w ∈ Q
      · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨ne, z⟩))
      rcases (near r w (mem_sdiff.mpr ⟨ws, z⟩)).mp e with a | a | a
      · subst w; simp
      · subst w; simp
      · exact mem_union_right _ a
    have sum := (low _ hq).trans ((card_le_card left).trans (card_union_le _ _))
    have cost := (card_union_le (Q.erase (q r).val) {u,v}).trans
      (Nat.add_le_add_left (show ({u,v} : Finset V).card ≤ 2 from card_le_two) _)
    rw [card_erase_of_mem (q r).property, size] at cost
    let B := S.filter (fun w => L t w = L t (q r))
    have mb : (q r).val ∈ B := mem_filter.mpr ⟨hq, rfl⟩
    have right : W r ⊆ B.erase (q r).val := by
      intro w hw
      obtain ⟨wr, eq⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp wr).2 (e.symm ▸ (q r).2),
        mem_filter.mpr ⟨sr wr, eq⟩⟩
    have upper := card_le_card right
    rw [card_erase_of_mem mb] at upper
    have : B.card ≤ 4 := cap t (q r)
    omega
  let P := fun c : V → Fin 6 => (R : Set V).Pairwise (fun y z => E y z → c y ≠ c z)
  let A := fun (c : V → Fin 6) (r : Fin 3) (a : Fin 6) =>
    a ≠ c u ∧ a ≠ c v ∧ ∀ w ∈ W r, c w ≠ a
  have block (c) (hc : P c) (f) (hf : Function.Injective f) (h : ∀ r, A c r (f r)) : False := by
    apply assemble q sym bad hc hf
    intro r w hw ew
    rcases (near _ _ hw).mp ew with d | d | d
    · subst w; exact (h r).1
    · subst w; exact (h r).2.1
    · exact ((h r).2.2 w d).symm
  refine ⟨R, u, v, T, sr, hu, hv, uv, distinct, si, sj, out, bounds, block, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨c,hc⟩ := del z (sr hz)
    have rest (w) (hw : w ∈ R.erase z) : w ∈ S.erase z :=
      mem_erase.mpr ⟨(mem_erase.mp hw).1,sr (mem_of_mem_erase hw)⟩
    have remain (r) : (q r).val ∈ S.erase z :=
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp hz).2 (e ▸ (q r).2),sub (q r).2⟩
    refine ⟨c,fun w hw y hy => hc (rest w hw) (rest y hy),fun r => c (q r),?_,?_⟩
    · intro r s eq
      by_contra ne
      exact hc (remain r) (remain s) (fun e => ne (q.injective (Subtype.ext e)))
        ⟨i,(qi _ (q r).2).trans (qi _ (q s).2).symm⟩ eq
    · intro r w hw ew
      have wr := mem_of_mem_erase hw
      exact hc (remain r) (rest _ hw) (fun e => (mem_sdiff.mp wr).2 (e ▸ (q r).2))
        ((near r w wr).mpr ew)
  · intro r s rs
    obtain ⟨l, lr, ls⟩ := (by decide : ∀ r s : Fin 3, ∃ l, l ≠ r ∧ l ≠ s) r s
    obtain ⟨c, hc⟩ := del _ (sub (q l).2)
    have rest (w) (hw : w ∈ R) : w ∈ S.erase (q l).val :=
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp hw).2 (e.symm ▸ (q l).2), sr hw⟩
    have inQ (h) (n : l ≠ h) : (q h).val ∈ S.erase (q l).val :=
      mem_erase.mpr ⟨fun e => n (q.injective (Subtype.ext e.symm)), sub (q h).2⟩
    have valid (h) (n : l ≠ h) : A c h (c (q h)) := by
      have ex (w) (hw : w ∈ R) (e : E (q h) w) : c (q h) ≠ c w :=
        hc (inQ h n) (rest w hw) (fun d => (mem_sdiff.mp hw).2 (d ▸ (q h).2)) e
      exact ⟨ex _ hu ((near h _ hu).mpr (.inl rfl)), ex _ hv ((near h _ hv).mpr (.inr (.inl rfl))),
        fun w hw => (ex w (inside _ hw) ((near h _ (inside _ hw)).mpr (.inr (.inr hw)))).symm⟩
    exact ⟨c, fun y hy z hz => hc (rest y hy) (rest z hz), c (q r), c (q s),
      hc (inQ _ lr) (inQ _ ls) (fun e => rs (q.injective (Subtype.ext e)))
        ⟨i, (qi _ (q r).2).trans (qi _ (q s).2).symm⟩, valid r lr, valid s ls⟩
  · intro c hc d du dv fresh next
    refine spare_color (L i) (L j) sym (fun _ _ e => ⟨i,e⟩) (fun _ _ e => ⟨j,e⟩)
      (fun y => (card_le_card (filter_subset_filter _ sr)).trans (cap i y))
      inside (fun r => (bounds r).2) clique apart out cross hu hv ?_ ?_ block hc du dv fresh next
    · intro r y hy e
      rcases cross r y hy _ hu e with a | a | a
      · exact ((out r).1 a).elim
      · exact ((out r).1 ((si y (inside _ hy) a) ▸ hy)).elim
      · exact a
    · intro r y hy e
      rcases cross r y hy _ hv e with a | a | a
      · exact ((out r).2 a).elim
      · exact a
      · exact ((out r).2 ((sj y (inside _ hy) a) ▸ hy)).elim

end Exterior

section Tip
open OMA.R_mo_143656_R2_H2_R1
variable {V : Type} {R : Finset V} {E : V → V → Prop}
    {W : Fin 3 → Finset V} {u v : V}

/-- Keep two of the requests fixed. If p is not a common color and the
first row omits the color of u, some occurrence of p in this row lies in
the same two-color component as u. -/
lemma anchor_chain (sym : ∀ x y, E x y → E y x)
    (block : ∀ c : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ c u ∧ f r ≠ c v ∧ ∀ w ∈ W r, c w ≠ f r) → False)
    {c : V → Fin 6} (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    {r s : Fin 3} (rs : r ≠ s)
    {a b : Fin 6} (ab : a ≠ b) (au : a ≠ c u) (av : a ≠ c v) (bu : b ≠ c u) (bv : b ≠ c v)
    (uv : c u ≠ c v) (first : ∀ x ∈ W r, c x ≠ c u) (second : ∀ y ∈ W s, c y ≠ a)
    (last : ∀ t, t ≠ r → t ≠ s → ∀ z ∈ W t, c z ≠ b)
    (p : Fin 6) (pa : p ≠ a) (pb : p ≠ b) (pu : p ≠ c u) (pv : p ≠ c v) :
    ∃ x ∈ W r, c x = p ∧ Relation.ReflTransGen (fun z w => z ∈ R ∧ w ∈ R ∧ E z w ∧
       (c z = c u ∨ c z = p) ∧ (c w = c u ∨ c w = p)) x u := by
  classical
  let arc (x y : V) := x ∈ R ∧ y ∈ R ∧ E x y ∧
    (c x = c u ∨ c x = p) ∧ (c y = c u ∨ c y = p)
  let U : Set V := {z | ∃ x ∈ W r, c x = p ∧ Relation.ReflTransGen arc x z}
  have step (x y : V) (e : arc x y) : x ∈ U → y ∈ U := by
    rintro ⟨w, hw, cw, path⟩
    exact ⟨w, hw, cw, path.tail e⟩
  let g (x) := if x ∈ U then Equiv.swap (c u) p (c x) else c x
  have hg : (R : Set V).Pairwise (fun x y => E x y → g x ≠ g y) :=
    exchange_proper (R : Set V) E c (c u) p U hc (fun x hx y hy e ax ay =>
      ⟨step x y ⟨hx, hy, e, ax, ay⟩, step y x ⟨hy, hx, sym x y e, ay, ax⟩⟩)
  by_contra miss
  have gu : g u = c u := if_neg (show u ∉ U from miss)
  have gv : g v = c v := by simp [g, Equiv.swap_apply_of_ne_of_ne uv.symm pv.symm]
  have fixed (w : V) (q : Fin 6) (qu : q ≠ c u) (qp : q ≠ p) (n : c w ≠ q) : g w ≠ q := by
    dsimp [g]
    split
    · exact fun e => n ((Equiv.swap (c u) p).injective
        (e.trans (Equiv.swap_apply_of_ne_of_ne qu qp).symm))
    · exact n
  apply place_three (block g hg) rs pa pb ab
  · rwa [gu]
  · rwa [gv]
  · rwa [gu]
  · rwa [gv]
  · rwa [gu]
  · rwa [gv]
  · intro x hx eq
    dsimp [g] at eq
    split at eq
    · exact first x hx ((Equiv.swap (c u) p).injective (eq.trans (Equiv.swap_apply_left _ _).symm))
    · exact ‹x ∉ U› ⟨x, hx, eq, .refl⟩
  · exact fun y hy => fixed y a au pa.symm (second y hy)
  · exact fun t tr ts z hz => fixed z b bu pb.symm (last t tr ts z hz)

/-- A path to the unique occurrence of a color must reach it in one step. -/
lemma direct {c : V → Fin 6} (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (unique : ∀ x ∈ R, c x = c u → x = u)
    {p : Fin 6} {x : V} (cx : c x = p) (pu : p ≠ c u)
    (path : Relation.ReflTransGen (fun z w => z ∈ R ∧ w ∈ R ∧ E z w ∧
       (c z = c u ∨ c z = p) ∧ (c w = c u ∨ c w = p)) x u) : E x u := by
  let edge (z w : V) := z ∈ R ∧ w ∈ R ∧ E z w ∧
       (c z = c u ∨ c z = p) ∧ (c w = c u ∨ c w = p)
  have go (y) (walk : Relation.ReflTransGen edge x y) : y = x ∨ E x u := by
    induction walk with
    | refl => exact Or.inl rfl
    | @tail w z _ step ih =>
      rcases ih with h | h
      · subst w
        obtain ⟨hx, hz, e, _, cz⟩ := step
        rcases cz with cu | cp
        · exact .inr ((unique z hz cu) ▸ e)
        · exact .inl (by
            by_contra ne
            exact hc hx hz (Ne.symm ne) e (cx.trans cp.symm))
      · exact .inr h
  exact (go u path).resolve_left fun h => pu (cx.symm.trans (congrArg c h.symm))

set_option maxHeartbeats 500000 in
/-- When u is the only vertex of its color, the two other requests
can never be simultaneously satisfied. -/
lemma one_option (sym : ∀ x y, E x y → E y x)
    (out : ∀ r, u ∉ W r ∧ v ∉ W r)
    (inside : ∀ r, W r ⊆ R)
    (apart : ∀ {r s w}, w ∈ W r → w ∈ W s → r = s)
    (small : ∀ r, (W r).card ≤ 3)
    (onlyU : ∀ r, ∀ x ∈ W r, E x u → ∀ s, ∀ y ∈ W s, E y u → E x y)
    (block : ∀ c : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ c u ∧ f r ≠ c v ∧ ∀ w ∈ W r, c w ≠ f r) → False)
    {c : V → Fin 6} (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (uv : c u ≠ c v) (unique : ∀ x ∈ R, c x = c u → x = u) :
    ∃ d, d ≠ c u ∧ d ≠ c v ∧ ∀ r, (W r).image c = ({d,c u,c v} : Finset (Fin 6))ᶜ := by
  let A (r : Fin 3) (a : Fin 6) := a ≠ c u ∧ a ≠ c v ∧ ∀ w ∈ W r, c w ≠ a
  have avail (r) : ∃ a, A r a := by
    let D := ({c u,c v} : Finset (Fin 6)) ∪ (W r).image c
    have bd : D.card ≤ 2 + 3 :=
      (card_union_le _ _).trans (Nat.add_le_add card_le_two (card_image_le.trans (small r)))
    obtain ⟨a, _, h⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < (univ : Finset (Fin 6)).card from bd.trans_lt (by simp))
    simp only [D, mem_union, mem_insert, mem_singleton, not_or] at h
    exact ⟨a, h.1.1, h.1.2, fun w hw e => h.2 (mem_image.mpr ⟨w, hw, e⟩)⟩
  have paired {r s t : Fin 3} (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t) {a b : Fin 6}
      (ha : A r a) (hb : A s b) (ht : A t a) (ab : a ≠ b) : False := by
    obtain ⟨p, _, hp⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a,b,c u,c v} : Finset (Fin 6)).card < (univ : Finset (Fin 6)).card from
        card_le_four.trans_lt (by simp))
    simp only [mem_insert, mem_singleton, not_or] at hp
    have mark (l m : Fin 3) (ls : l ≠ s) (lm : l ≠ m) (ms : m ≠ s) (hm : A m a) :
        ∃ x ∈ W l, c x = p ∧ E x u := by
      have no (y) (hy : y ∈ W l) : c y ≠ c u :=
        fun e => (out l).1 ((unique y (inside l hy) e) ▸ hy)
      obtain ⟨x, hx, xp, chain⟩ := anchor_chain sym block hc ls ab.symm hb.1 hb.2.1
        ha.1 ha.2.1 uv no hb.2.2 (fun z zl zs => by
          have eq : z = m := by omega
          exact eq.symm ▸ hm.2.2) p hp.2.1 hp.1 hp.2.2.1 hp.2.2.2
      exact ⟨x, hx, xp, direct hc unique xp hp.2.2.1 chain⟩
    obtain ⟨x, hx, xp, xu⟩ := mark t r st.symm rt.symm rs ha
    obtain ⟨y, hy, yp, yu⟩ := mark r t rs rt st.symm ht
    exact hc (inside t hx) (inside r hy) (fun e => rt (apart hy (e ▸ hx)))
      (onlyU t x hx xu r y hy yu) (xp.trans yp.symm)
  have agree {r s : Fin 3} (rs : r ≠ s) {a b : Fin 6} (ha : A r a) (hb : A s b) : a = b := by
    by_contra ab
    obtain ⟨t, tr, ts⟩ := (by decide : ∀ r s : Fin 3, ∃ t, t ≠ r ∧ t ≠ s) r s
    obtain ⟨d, hd⟩ := avail t
    by_cases da : d = a
    · exact paired rs tr.symm ts.symm ha hb (da ▸ hd) ab
    by_cases db : d = b
    · exact paired rs.symm ts.symm tr.symm hb ha (db ▸ hd) (Ne.symm ab)
    apply place_three (block c hc) rs ab (Ne.symm da) (Ne.symm db) ha.1 ha.2.1 hb.1 hb.2.1 hd.1 hd.2.1
      ha.2.2 hb.2.2
    intro z zr zs
    have : z = t := by omega
    exact this.symm ▸ hd.2.2
  obtain ⟨d, hd⟩ := avail 0
  have same (r a) (ha : A r a) : a = d := by
    by_cases h : r = 0
    · subst r
      obtain ⟨p, hp⟩ := avail 1
      exact (agree (by decide : (0 : Fin 3) ≠ 1) ha hp).trans
        (agree (by decide : (1 : Fin 3) ≠ 0) hp hd)
    exact agree h ha hd
  refine ⟨d, hd.1, hd.2.1, fun r => ?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro p hp
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hp
    by_contra miss
    exact hp.1 (same r p ⟨hp.2.1, hp.2.2, fun w hw e => miss (mem_image.mpr ⟨_, hw, e⟩)⟩)
  · have sz : ({d,c u,c v} : Finset (Fin 6)).card ≤ 3 := card_le_three
    apply (card_image_le.trans (small r)).trans
    rw [card_compl, Fintype.card_fin]
    omega
end Tip

section Singleton

variable {V : Type} {R : Finset V} {E : V → V → Prop}
    {W : Fin 3 → Finset V} {u v : V} {c : V → Fin 6}

/-- Suppose precisely x and u have the color of u. A two-color path
from a nonneighbor of u to u must pass through a common neighbor. -/
lemma bridge
    (hc : (R : Set V).Pairwise (fun y z => E y z → c y ≠ c z))
    {x : V} (xu : c x = c u) (uniq : ∀ z ∈ R, c z = c u → z = x ∨ z = u)
    {p : Fin 6} (pu : p ≠ c u) {y : V} (yp : c y = p) (away : ¬ E y u)
    (walk : Relation.ReflTransGen (fun z w => z ∈ R ∧ w ∈ R ∧ E z w ∧
       (c z = c u ∨ c z = p) ∧ (c w = c u ∨ c w = p)) y u)
    (ne : x ≠ u) : ∃ z ∈ R, c z = p ∧ E x z ∧ E z u := by
  by_contra no
  let edge (z w : V) := z ∈ R ∧ w ∈ R ∧ E z w ∧
       (c z = c u ∨ c z = p) ∧ (c w = c u ∨ c w = p)
  have go (a) (h : Relation.ReflTransGen edge y a) : a = x ∨ c a = p ∧ ¬ E a u := by
    induction h with
    | refl => exact .inr ⟨yp, away⟩
    | @tail z w _ e ih =>
      obtain ⟨hz, hw, ezw, _, cw⟩ := e
      by_cases zw : z = w
      · exact zw ▸ ih
      have diff := hc hz hw zw ezw
      rcases ih with h | ⟨cp, n⟩
      · subst z
        have wp := cw.resolve_left (fun wu => diff (xu.trans wu.symm))
        exact .inr ⟨wp, fun e => no ⟨w, hw, wp, ezw, e⟩⟩
      · have wu := cw.resolve_right (fun wp => diff (cp.trans wp.symm))
        exact .inl ((uniq w hw wu).resolve_right fun eq => n (eq ▸ ezw))
  exact pu ((go u walk).resolve_left ne.symm).1.symm

/-- Use the color of the singleton at one outer vertex x. The other
two rows must still link every other private color back to u. -/
lemma third_neighbor [DecidableEq V] (sym : ∀ x y, E x y → E y x)
    (inside : ∀ r, W r ⊆ R)
    (apart : ∀ {r s w}, w ∈ W r → w ∈ W s → r = s)
    (out : ∀ r, u ∉ W r ∧ v ∉ W r)
    (clique : ∀ r, ∀ x ∈ W r, ∀ y ∈ W r, E x y)
    (block : ∀ c : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ c u ∧ f r ≠ c v ∧ ∀ w ∈ W r, c w ≠ f r) → False)
    (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (uv : c u ≠ c v) (unique : ∀ x ∈ R, c x = c u → x = u)
    {d : Fin 6} (du : d ≠ c u) (dv : d ≠ c v)
    (fresh : ∀ r, ∀ x ∈ W r, c x ≠ d)
    {r s : Fin 3} (rs : r ≠ s) {x : V} (hx : x ∈ W r) (away : ¬ E x u)
    (xu : c x ≠ c u) (xv : c x ≠ c v)
    {p : Fin 6} (pd : p ≠ d) (pu : p ≠ c u) (pv : p ≠ c v) (px : p ≠ c x)
    (avoid : ∀ z ∈ W s, c z = p → ¬ E z u) :
    ∃ z ∈ R, c z = p ∧ E x z ∧ E z u := by
  let g (y) := if y = x then c u else c y
  have hg : (R : Set V).Pairwise (fun a b => E a b → g a ≠ g b) :=
    paint sym hc (c u) (fun y => y = x) (fun _ _ _ _ e f _ => e.trans f.symm)
      (by
        rintro _ _ rfl y hy edge eq
        exact away ((unique y hy eq) ▸ edge))
  have ux : u ≠ x := fun h => (out r).1 (h.symm ▸ hx)
  have vx : v ≠ x := fun h => (out r).2 (h.symm ▸ hx)
  have gu : g u = c u := if_neg ux
  have gv : g v = c v := if_neg vx
  have gx : g x = g u := (if_pos rfl : g x = c u).trans gu.symm
  have uniq (z) (hz : z ∈ R) (e : g z = g u) : z = x ∨ z = u := by
    by_cases h : z = x
    · exact .inl h
    · exact .inr (unique z hz (by simpa only [g, if_neg h, if_neg ux] using e))
  have no (y) (hy : y ∈ W s) : g y ≠ g u := by
    intro e
    rcases uniq _ (inside _ hy) e with h | h
    · exact rs (apart hx (h ▸ hy))
    · exact (out s).1 (h ▸ hy)
  obtain ⟨t, tr, ts⟩ := (by decide : ∀ i j : Fin 3, ∃ t, t ≠ i ∧ t ≠ j) r s
  have dgood (y) (hy : y ∈ W t) : g y ≠ d := by
    have ne : y ≠ x := fun h => tr (apart (h ▸ hy) hx)
    exact (show g y = c y from if_neg ne).symm ▸ fresh t y hy
  have xgood (l) (ls : l ≠ s) (lt : l ≠ t) (y) (hy : y ∈ W l) : g y ≠ c x := by
    have lr : l = r := by omega
    subst l
    dsimp [g]
    split
    · exact xu.symm
    next n => exact hc (inside _ hy) (inside _ hx) n (clique r y hy x hx)
  have pu' : p ≠ g u := by rwa [gu]
  obtain ⟨y, hy, yp, path⟩ := anchor_chain sym block hg ts.symm (fresh r x hx).symm
    (by rwa [gu]) (by rwa [gv]) (by rwa [gu]) (by rwa [gv]) (by rwa [gu, gv])
    no dgood xgood p pd px pu' (by rwa [gv])
  have back (z) (e : g z = p) : c z = p := by
    dsimp [g] at e
    split at e
    · exact (pu e.symm).elim
    · exact e
  obtain ⟨z, hz, zp, xz, zu⟩ := bridge hg gx uniq pu' yp (avoid y hy (back y yp)) path ux.symm
  exact ⟨z, hz, back z zp, xz, zu⟩

/-- Three distinct neighbors of the same color exhaust the three layers.
Each of the neighbors shares exactly one layer with the center. -/
lemma three_contacts (L : Fin 3 → V → V)
    (edges : ∀ x y, E x y ↔ ∃ i, L i x = L i y)
    (hc : (R : Set V).Pairwise (fun a b => E a b → c a ≠ c b))
    {x y z w : V} {p : Fin 6}
    (hy : y ∈ R) (hz : z ∈ R) (hw : w ∈ R)
    (cy : c y = p) (cz : c z = p) (cw : c w = p)
    (xy : E x y) (xz : E x z) (xw : E x w)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    (∀ i, ∃ a ∈ R, c a = p ∧ L i x = L i a) ∧
    ∀ a ∈ R, c a = p → E x a → (a = y ∨ a = z ∨ a = w) ∧
      ∀ i j, L i x = L i a → L j x = L j a → i = j := by
  have unique (a b) (ha : a ∈ R) (hb : b ∈ R) (ca : c a = p) (cb : c b = p)
      (i) (la : L i x = L i a) (lb : L i x = L i b) : a = b := by
    by_contra n
    exact hc ha hb n ((edges a b).mpr ⟨i, la.symm.trans lb⟩) (ca.trans cb.symm)
  obtain ⟨i, li⟩ := (edges x y).mp xy
  obtain ⟨j, lj⟩ := (edges x z).mp xz
  obtain ⟨k, lk⟩ := (edges x w).mp xw
  have ij : i ≠ j := fun h => yz (unique _ _ hy hz cy cz i li (h.symm ▸ lj))
  have ik : i ≠ k := fun h => yw (unique _ _ hy hw cy cw i li (h.symm ▸ lk))
  have jk : j ≠ k := fun h => zw (unique _ _ hz hw cz cw j lj (h.symm ▸ lk))
  have all (m : Fin 3) : m = i ∨ m = j ∨ m = k := by omega
  constructor
  · intro m
    rcases all m with rfl | rfl | rfl
    · exact ⟨y, hy, cy, li⟩
    · exact ⟨z, hz, cz, lj⟩
    · exact ⟨w, hw, cw, lk⟩
  · intro a ha ca adj
    have key (m) (hm : L m x = L m a) :
        (m = i ∧ a = y) ∨ (m = j ∧ a = z) ∨ (m = k ∧ a = w) := by
      rcases all m with h | h | h
      · exact .inl ⟨h, unique _ _ ha hy ca cy i (h ▸ hm) li⟩
      · exact .inr (.inl ⟨h, unique _ _ ha hz ca cz j (h ▸ hm) lj⟩)
      · exact .inr (.inr ⟨h, unique _ _ ha hw ca cw k (h ▸ hm) lk⟩)
    obtain ⟨m, hm⟩ := (edges x a).mp adj
    constructor
    · rcases key m hm with h | h | h
      · exact .inl h.2
      · exact .inr (.inl h.2)
      · exact .inr (.inr h.2)
    · intro m n lm ln
      have km := key m lm
      have kn := key n ln
      grind

end Singleton

set_option maxHeartbeats 1500000 in
/-- The nine marked vertices are indexed by their row and their color.
In each column at most one vertex touches u. All the others of different
colors must be adjacent, even across rows. -/
lemma grid {V : Type} [DecidableEq V] {R : Finset V} {E : V → V → Prop}
    {W : Fin 3 → Finset V} {u v : V} {c : V → Fin 6}
    (sym : ∀ x y, E x y → E y x)
    (hu : u ∈ R) (hv : v ∈ R)
    (inside : ∀ r, W r ⊆ R)
    (apart : ∀ {r s w}, w ∈ W r → w ∈ W s → r = s)
    (out : ∀ r, u ∉ W r ∧ v ∉ W r) (small : ∀ r, (W r).card ≤ 3)
    (clique : ∀ r, ∀ x ∈ W r, ∀ y ∈ W r, E x y)
    (onlyU : ∀ r, ∀ x ∈ W r, E x u → ∀ s, ∀ y ∈ W s, E y u → E x y)
    (block : ∀ c : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ c u ∧ f r ≠ c v ∧ ∀ w ∈ W r, c w ≠ f r) → False)
    (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (uv : c u ≠ c v) (unique : ∀ x ∈ R, c x = c u → x = u) :
    ∃ (d : Fin 6) (B : Fin 3 → Fin 6) (X : Fin 3 → Fin 3 → V) (f : Fin 3 → Fin 3),
      d ≠ c u ∧ d ≠ c v ∧ Function.Injective B ∧
      (∀ b, B b ≠ d ∧ B b ≠ c u ∧ B b ≠ c v) ∧
      (∀ r, ∀ y ∈ W r, c y ≠ d ∧ c y ≠ c v) ∧
      (∀ r b, X r b ∈ W r) ∧ (∀ r b, c (X r b) = B b) ∧
      (∀ r b, E (X r b) u → r = f b) ∧
      (∀ r a s b, a ≠ b → ¬ E (X r a) u → ¬ E (X s b) u → E (X r a) (X s b)) ∧
      (∀ r a, r ≠ f a → ∀ b, a ≠ b → ∃ z ∈ R, c z = B b ∧ E (X r a) z ∧ E z u) ∧
      (∀ r a s b, r ≠ s → a ≠ b → s ≠ f b → ∀ p, p = d ∨ p = c v →
        ∃ z ∈ R, c z = p ∧ E (X r a) z ∧ (z = v ∨ E z u ∨ E (X s b) z)) := by
  obtain ⟨d, du, dv, row⟩ := one_option sym out inside apart small onlyU block hc uv unique
  let D := ({d,c u,c v} : Finset (Fin 6))ᶜ
  have size : D.card = 3 := by simp [D, card_compl, du, dv, uv]
  let e : Fin 3 ≃ D := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using size)).symm
  let B (b) := (e b).val
  have inj : Function.Injective B := fun _ _ h => e.injective (Subtype.ext h)
  have colors (b) : B b ≠ d ∧ B b ≠ c u ∧ B b ≠ c v := by
    have h : B b ∈ D := (e b).2
    simpa [D] using h
  have occ (r b) : ∃ x ∈ W r, c x = B b := by
    apply mem_image.mp
    rw [row]
    exact (e b).2
  choose X inW col using occ
  have avoid (r) (y) (hy : y ∈ W r) : c y ≠ d ∧ c y ≠ c v := by
    have h : c y ∈ D := by
      dsimp only [D]
      rw [← row r]
      exact mem_image_of_mem c hy
    simp only [D, mem_compl, mem_insert, mem_singleton, not_or] at h
    exact ⟨h.1, h.2.2⟩
  have fresh (r) (y) (hy : y ∈ W r) := (avoid r y hy).1
  have cU (r b) : c (X r b) ≠ c u := by rw [col]; exact (colors b).2.1
  have cV (r b) : c (X r b) ≠ c v := by rw [col]; exact (colors b).2.2
  have free (x) (n : ¬ E x u) (z) (hz : z ∈ R) (e : E x z) : c z ≠ c u :=
    fun h => n ((unique _ hz h) ▸ e)
  have chooseRow (b) : ∃ l, ∀ r, E (X r b) u → r = l := by
    by_cases h : ∃ s, E (X s b) u
    · obtain ⟨s, p⟩ := h
      refine ⟨s, fun r q => apart (inW r b) ?_⟩
      have eq : X r b = X s b := by
        by_contra n
        exact hc (inside r (inW r b)) (inside s (inW s b)) n
          (onlyU r _ (inW r b) q s _ (inW s b) p) ((col r b).trans (col s b).symm)
      exact eq.symm ▸ inW s b
    exact ⟨0, fun r q => (h ⟨r,q⟩).elim⟩
  choose f mark using chooseRow
  refine ⟨d, B, X, f, du, dv, inj, colors, avoid, inW, col, fun r b => mark b r, ?_, ?_, ?_⟩
  · intro r a s b ab nx ny
    by_cases rs : r = s
    · subst s; exact clique _ _ (inW r a) _ (inW r b)
    by_contra non
    exact free_two sym inside clique apart out hu hv block hc du dv fresh rs (inW r a) (inW s b)
      (by rw [col, col]; exact inj.ne ab) (cU r a) (cV r a) (cU s b) (cV s b)
      (c u) (c u) (cU r a).symm (cU s b).symm (cU r a).symm (cU s b).symm
      (free _ ny) (fun _ => ⟨non, free _ nx⟩) (fun z hz h q => (free _ nx z hz h q).elim)
  · intro r a ra b ab
    obtain ⟨s, sr, sb⟩ := (by decide : ∀ r l : Fin 3, ∃ s, s ≠ r ∧ s ≠ l) r (f b)
    obtain ⟨bd, bu, bv⟩ := colors b
    apply third_neighbor sym inside apart out clique block hc uv unique du dv fresh sr.symm
      (inW r a) (fun h => ra (mark a r h)) (cU r a) (cV r a) bd bu bv
      (by rw [col]; exact inj.ne ab.symm)
    intro z hz eq ez
    have id : z = X s b := by
      by_contra n
      exact hc (inside _ hz) (inside _ (inW s b)) n (clique s _ hz _ (inW s b))
        (eq.trans (col s b).symm)
    exact sb (mark b s (id ▸ ez))
  · intro r a s b rs ab sb p hp
    have pu : p ≠ c u := hp.elim (fun h => h.symm ▸ du) (fun h => h.symm ▸ uv.symm)
    have off (l) (y) (hy : y ∈ W l) : p ≠ c y := by
      obtain ⟨yd, yv⟩ := avoid l _ hy
      exact hp.elim (fun e h => yd (h.symm.trans e)) (fun e h => yv (h.symm.trans e))
    by_contra miss
    apply free_two sym inside clique apart out hu hv block hc du dv fresh rs (inW r a) (inW s b)
      (by rw [col, col]; exact inj.ne ab) (cU r a) (cV r a) (cU s b) (cV s b)
      (c u) p (cU r a).symm (cU s b).symm (off _ _ (inW r a)) (off _ _ (inW s b))
      (free _ (fun h => sb (mark b s h))) (fun e => (pu e).elim)
    intro z hz ez zp
    have clear : ¬ (z = v ∨ E z u ∨ E (X s b) z) := fun h => miss ⟨z, hz, zp, ez, h⟩
    obtain ⟨zv, zu, yz⟩ := (show z ≠ v ∧ ¬ E z u ∧ ¬ E (X s b) z by
      simpa only [not_or] using clear)
    exact ⟨fun h => pu (zp.symm.trans (congrArg c h)), zv,
      fun l h => off l z h zp.symm, yz, free z zu⟩

lemma fourth_color (C : Finset (Fin 6)) (cap : C.card ≤ 4) {B : Fin 3 → Fin 6}
    (inj : Function.Injective B) (all : ∀ a, B a ∈ C) {p q : Fin 6}
    (hp : p ∈ C) (hq : q ∈ C) (bp : ∀ a, B a ≠ p) (bq : ∀ a, B a ≠ q) : p = q := by
  let A := univ.image B
  have sub : A ⊆ C := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact all i
  have size : A.card = 3 := by simp [A, card_image_of_injective _ inj]
  have small : (C \ A).card ≤ 1 := by rw [card_sdiff_of_subset sub, size]; omega
  have mem (b : Fin 6) (hb : b ∈ C) (n : ∀ i, B i ≠ b) : b ∈ C \ A := by
    apply mem_sdiff.mpr
    refine ⟨hb, ?_⟩
    intro h
    obtain ⟨i, _, e⟩ := mem_image.mp h
    exact n i e
  exact card_le_one.mp small _ (mem _ hp bp) _ (mem _ hq bq)

/-- There is either a row chosen exactly once, or two entirely unchosen rows. -/
lemma select_rows (f : Fin 3 → Fin 3) :
    ∃ a b k r s, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ r ≠ f a ∧ r ≠ f b ∧
      r ≠ s ∧ s ≠ f k ∧ (r = f k ∨ (s ≠ f a ∧ s ≠ f b)) := by
  have case1 (a b k : Fin 3) (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
      (ka : f k ≠ f a) (kb : f k ≠ f b) :
      ∃ r s, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ r ≠ f a ∧ r ≠ f b ∧
        r ≠ s ∧ s ≠ f k ∧ (r = f k ∨ (s ≠ f a ∧ s ≠ f b)) := by
    obtain ⟨s, ne⟩ := (by decide : ∀ i : Fin 3, ∃ j, j ≠ i) (f k)
    exact ⟨f k, s, ab, ak, bk, ka, kb, ne.symm, ne, .inl rfl⟩
  by_cases u : f 0 = f 1
  · by_cases v : f 2 = f 0
    · obtain ⟨r, s, rs, ri, si⟩ :=
        (by decide : ∀ i : Fin 3, ∃ r s, r ≠ s ∧ r ≠ i ∧ s ≠ i) (f 0)
      exact ⟨0,1,2,r,s,by decide,by decide,by decide,ri,u ▸ ri,rs,v.symm ▸ si,
        .inr ⟨si, u ▸ si⟩⟩
    exact ⟨0,1,2,case1 0 1 2 (by decide) (by decide) (by decide) v (by omega)⟩
  by_cases v : f 2 = f 0
  · exact ⟨0,2,1,case1 0 2 1 (by decide) (by decide) (by decide) (by omega) (by omega)⟩
  exact ⟨1,2,0,case1 1 2 0 (by decide) (by decide) (by decide) u (by omega)⟩

section Contacts

variable {V : Type} {R : Finset V} {E : V → V → Prop} {u : V} {c : V → Fin 6}
    {B : Fin 3 → Fin 6} {X : Fin 3 → Fin 3 → V} {f : Fin 3 → Fin 3}

set_option maxHeartbeats 800000 in
/-- Every column has exactly one contact with u. Each of its other two
members needs the three private colors in each of its layers. -/
lemma saturated (L : Fin 3 → V → V) (t : Fin 3)
    (edges : ∀ x y, E x y ↔ ∃ h, L h x = L h y)
    (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (inside : ∀ r b, X r b ∈ R) (col : ∀ r b, c (X r b) = B b)
    (row : ∀ r a s b, L t (X r a) = L t (X s b) ↔ r = s)
    (mark : ∀ r b, E (X r b) u → r = f b)
    (meet : ∀ r a s b, a ≠ b → ¬ E (X r a) u → ¬ E (X s b) u → E (X r a) (X s b))
    (common : ∀ r a, r ≠ f a → ∀ b, a ≠ b → ∃ z ∈ R, c z = B b ∧ E (X r a) z ∧ E z u) :
    (∀ b, E (X (f b) b) u) ∧
    (∀ r a, r ≠ f a → ∀ h b, ∃ z ∈ R, c z = B b ∧ L h (X r a) = L h z) ∧
    (∀ r a, r ≠ f a → ∀ s b, a ≠ b → ∀ h l,
      L h (X r a) = L h (X s b) → L l (X r a) = L l (X s b) → h = l) := by
  have step (r a) (ra : r ≠ f a) (b) (ab : a ≠ b) :
      E (X (f b) b) u ∧
      (∀ h, ∃ z ∈ R, c z = B b ∧ L h (X r a) = L h z) ∧
      ∀ s h l, L h (X r a) = L h (X s b) → L l (X r a) = L l (X s b) → h = l := by
    obtain ⟨s, m, sm, sb, mb⟩ :=
      (by decide : ∀ i : Fin 3, ∃ s m, s ≠ m ∧ s ≠ i ∧ m ≠ i) (f b)
    have au : ¬ E (X r a) u := fun e => ra (mark _ _ e)
    have su : ¬ E (X s b) u := fun e => sb (mark _ _ e)
    have mu : ¬ E (X m b) u := fun e => mb (mark _ _ e)
    obtain ⟨w, hw, cw, ew, wu⟩ := common r a ra b ab
    have rows (j k) (e : X j b = X k b) : j = k :=
      (row j b k b).mp (congrArg (L t) e)
    have facts := three_contacts L edges hc (inside s b) (inside m b) hw (col s b) (col m b) cw
      (meet r a s b ab au su) (meet r a m b ab au mu) ew (fun e => sm (rows s m e))
      (fun e => su (e.symm ▸ wu)) (fun e => mu (e.symm ▸ wu))
    refine ⟨?_, facts.1, ?_⟩
    · by_contra n
      rcases (facts.2 _ (inside (f b) b) (col (f b) b) (meet r a _ b ab au n)).1 with h | h | h
      · exact sb (rows _ _ h.symm)
      · exact mb (rows _ _ h.symm)
      · exact n (h.symm ▸ wu)
    · intro z h l hh hl
      exact (facts.2 _ (inside z b) (col z b) ((edges _ _).mpr ⟨h, hh⟩)).2 h l hh hl
  refine ⟨?_, ?_, ?_⟩
  · intro b
    obtain ⟨a, ab⟩ := (by decide : ∀ i : Fin 3, ∃ j, j ≠ i) b
    obtain ⟨r, ra⟩ := (by decide : ∀ i : Fin 3, ∃ j, j ≠ i) (f a)
    exact (step r a ra b ab).1
  · intro r a ra h b
    by_cases e : a = b
    · subst b; exact ⟨_, inside r a, col r a, rfl⟩
    exact (step r a ra b e).2.1 h
  · exact fun r a ra s b ab => (step r a ra b ab).2.2 s

/-- For the selected rows, both non-row layers of the two selected
vertices contain a nonneighbor of u with another color in another row. -/
lemma directions {L : Fin 3 → V → V} {t : Fin 3}
    (edges : ∀ x y, E x y ↔ ∃ h, L h x = L h y)
    (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (inside : ∀ r b, X r b ∈ R) (col : ∀ r b, c (X r b) = B b)
    (row : ∀ r a s b, L t (X r a) = L t (X s b) ↔ r = s)
    (link : ∀ r a s b, r ≠ f a → s ≠ f b → a ≠ b → E (X r a) (X s b))
    (single : ∀ r a, r ≠ f a → ∀ s b, a ≠ b → ∀ h l,
      L h (X r a) = L h (X s b) → L l (X r a) = L l (X s b) → h = l)
    {a b k r s : Fin 3} (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (ra : r ≠ f a) (rs : r ≠ s) (sk : s ≠ f k)
    (mode : r = f k ∨ s ≠ f b)
    (h : Fin 3) (ht : h ≠ t) :
    ∃ m l, r ≠ m ∧ a ≠ l ∧ m ≠ f l ∧ L h (X r a) = L h (X m l) := by
  obtain ⟨i, ei⟩ := (edges _ _).mp (link r a s k ra sk ak)
  have it : i ≠ t := fun e => rs ((row r a s k).mp (e ▸ ei))
  by_cases hi : h = i
  · exact ⟨s, k, rs, ak, sk, hi.symm ▸ ei⟩
  rcases mode with rk | sb
  · obtain ⟨m, mr, ms⟩ := (by decide : ∀ r s : Fin 3, ∃ m, m ≠ r ∧ m ≠ s) r s
    have mk : m ≠ f k := rk ▸ mr
    obtain ⟨j, ej⟩ := (edges _ _).mp (link r a m k ra mk ak)
    have jt : j ≠ t := fun e => mr ((row r a m k).mp (e ▸ ej)).symm
    have ji : j ≠ i := by
      intro e
      subst j
      exact hc (inside m k) (inside s k) (fun z => ms ((row _ _ _ _).mp (congrArg (L t) z)))
        ((edges _ _).mpr ⟨i, ej.symm.trans ei⟩) ((col m k).trans (col s k).symm)
    have hj : h = j := by omega
    exact ⟨m, k, mr.symm, ak, mk, hj.symm ▸ ej⟩
  · obtain ⟨j, ej⟩ := (edges _ _).mp (link r a s b ra sb ab)
    have jt : j ≠ t := fun e => rs ((row r a s b).mp (e ▸ ej))
    have ji : j ≠ i := by
      intro e
      subst j
      exact it (single s b sb s k bk i t (ej.symm.trans ei) ((row _ _ _ _).mpr rfl))
    have hj : h = j := by omega
    exact ⟨s, b, rs, ab, sb, hj.symm ▸ ej⟩
end Contacts

set_option maxHeartbeats 1900000 in
/-- The fourth slot in each non-row layer is forced to carry d or the
color of v. The choice of layer for d propagates across a shared label.
Two vertices in one row then need distinct d-neighbors that both meet u.
There is only one layer where such a neighbor of u could lie. -/
lemma no_grid {V : Type} [DecidableEq V] {R : Finset V} {E : V → V → Prop}
    {u v : V} {c : V → Fin 6} {d : Fin 6} {B : Fin 3 → Fin 6}
    {X : Fin 3 → Fin 3 → V} {f : Fin 3 → Fin 3}
    (L : Fin 3 → V → V) {i j t : Fin 3} (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
    (cap : ∀ h x, (R.filter (fun z => L h z = L h x)).card ≤ 4)
    (edges : ∀ x y, E x y ↔ ∃ h, L h x = L h y)
    (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (hu : u ∈ R) (alone : ∀ z ∈ R, L i z = L i u → z = u)
    (port : ∀ r b, E (X r b) u → L j (X r b) = L j u)
    (du : d ≠ c u) (dv : d ≠ c v) (inj : Function.Injective B)
    (cols : ∀ b, B b ≠ d ∧ B b ≠ c u ∧ B b ≠ c v)
    (avoid : ∀ r a, ∀ z ∈ R, L t (X r a) = L t z → c z ≠ d ∧ c z ≠ c v)
    (inside : ∀ r b, X r b ∈ R) (col : ∀ r b, c (X r b) = B b)
    (row : ∀ r a s b, L t (X r a) = L t (X s b) ↔ r = s)
    (mark : ∀ r b, E (X r b) u → r = f b)
    (meet : ∀ r a s b, a ≠ b → ¬ E (X r a) u → ¬ E (X s b) u → E (X r a) (X s b))
    (common : ∀ r a, r ≠ f a → ∀ b, a ≠ b → ∃ z ∈ R, c z = B b ∧ E (X r a) z ∧ E z u)
    (obstacle : ∀ r a s b, r ≠ s → a ≠ b → s ≠ f b → ∀ p, p = d ∨ p = c v →
        ∃ z ∈ R, c z = p ∧ E (X r a) z ∧ (z = v ∨ E z u ∨ E (X s b) z)) : False := by
  obtain ⟨touch, hasB, single⟩ := saturated L t edges hc inside col row mark meet common
  let onLine (x : V) (h : Fin 3) (p : Fin 6) := ∃ z ∈ R, c z = p ∧ L h x = L h z
  have extra (x h) (bs : ∀ a, onLine x h (B a)) (p q)
      (ep : onLine x h p) (eq : onLine x h q)
      (bp : ∀ a, B a ≠ p) (bq : ∀ a, B a ≠ q) : p = q := by
    let C := (R.filter (fun z => L h z = L h x)).image c
    have inC (a) (ha : onLine x h a) : a ∈ C := by
      obtain ⟨z, hz, cz, lz⟩ := ha
      exact mem_image.mpr ⟨_, mem_filter.mpr ⟨hz, lz.symm⟩, cz⟩
    exact fourth_color C (card_image_le.trans (cap h x)) inj (fun a => inC _ (bs a))
      (inC _ ep) (inC _ eq) bp bq
  have atU (z) (hz : z ∈ R) (zd : c z = d) (zu : E z u) : L t u = L t z := by
    obtain ⟨h, he⟩ := (edges _ _).mp zu
    rcases (show h = i ∨ h = j ∨ h = t by omega) with m | m | m
    · subst h
      exact (du (zd.symm.trans (congrArg c (alone z hz he)))).elim
    · subst h
      have bs (a) : onLine u j (B a) :=
        ⟨_, inside (f a) a, col (f a) a, (port _ _ (touch a)).symm⟩
      exact (du (extra u j bs d (c u) ⟨z, hz, zd, he.symm⟩ ⟨u, hu, rfl, rfl⟩
        (fun a => (cols a).1) (fun a => (cols a).2.1))).elim
    · subst h; exact he.symm
  have incompatible (r a) (ra : r ≠ f a) (h) (hd : onLine (X r a) h d)
      (hv : onLine (X r a) h (c v)) : False :=
    dv (extra _ _ (hasB r a ra h) _ _ hd hv (fun b => (cols b).1) (fun b => (cols b).2.2))
  have witness (r a) (p) (hp : p = d ∨ p = c v) :
      ∃ h, h ≠ t ∧ onLine (X r a) h p := by
    obtain ⟨b, ab⟩ := (by decide : ∀ a : Fin 3, ∃ b, a ≠ b) a
    obtain ⟨s, sr, sb⟩ := (by decide : ∀ r l : Fin 3, ∃ s, s ≠ r ∧ s ≠ l) r (f b)
    obtain ⟨z, hz, zp, ez, _⟩ := obstacle _ _ _ _ sr.symm ab sb p hp
    obtain ⟨h, lz⟩ := (edges _ _).mp ez
    refine ⟨h, ?_, z, hz, zp, lz⟩
    intro e
    subst h
    exact hp.elim (fun q => (avoid r a z hz lz).1 (zp.trans q))
      (fun q => (avoid r a z hz lz).2 (zp.trans q))
  have link (r a s b) (ra : r ≠ f a) (sb : s ≠ f b) (ab : a ≠ b) : E (X r a) (X s b) :=
    meet r a s b ab (fun h => ra (mark _ _ h)) (fun h => sb (mark _ _ h))
  have transport (r a s b) (ra : r ≠ f a) (sb : s ≠ f b) (rs : r ≠ s) (ab : a ≠ b)
      (h) (ht : h ≠ t) (hd : onLine (X r a) h d) : onLine (X s b) h d := by
    obtain ⟨l, el⟩ := (edges _ _).mp (link r a s b ra sb ab)
    have lt : l ≠ t := fun e => rs ((row r a s b).mp (e ▸ el))
    have move (p) (hp : onLine (X r a) l p) : onLine (X s b) l p := by
      obtain ⟨z, hz, zp, ez⟩ := hp
      exact ⟨z, hz, zp, el.symm.trans ez⟩
    by_cases lh : l = h
    · subst l; exact move _ hd
    obtain ⟨m, mt, mv⟩ := witness r a (c v) (.inr rfl)
    have mh : m ≠ h := fun e => incompatible r a ra h hd (e ▸ mv)
    have ml : m = l := by omega
    subst m
    obtain ⟨n, nt, nd⟩ := witness s b d (.inl rfl)
    have nl : n ≠ l := fun e => incompatible s b sb l (e ▸ nd) (move _ mv)
    have nh : n = h := by omega
    exact nh ▸ nd
  have obtainD (r a) (ra : r ≠ f a) (h) (ht : h ≠ t) (hd : onLine (X r a) h d)
      (dirs : ∀ m, m ≠ t → ∃ s b, r ≠ s ∧ a ≠ b ∧ s ≠ f b ∧ L m (X r a) = L m (X s b)) :
      ∃ z ∈ R, c z = d ∧ L h (X r a) = L h z ∧ L t u = L t z := by
    obtain ⟨m, mt, mv⟩ := witness r a (c v) (.inr rfl)
    have mh : m ≠ h := fun e => incompatible r a ra h hd (e ▸ mv)
    obtain ⟨s, b, rs, ab, sb, em⟩ := dirs m mt
    obtain ⟨z, hz, zd, ez, obst⟩ := obstacle r a s b rs ab sb d (.inl rfl)
    have forced (l) (e : L l (X r a) = L l z) : l = h := by
      have lt : l ≠ t := fun eq => (avoid r a _ hz (eq ▸ e)).1 zd
      have lm : l ≠ m := fun eq => incompatible r a ra m ⟨z, hz, zd, eq ▸ e⟩ mv
      omega
    obtain ⟨l, el⟩ := (edges _ _).mp ez
    refine ⟨z, hz, zd, (forced l el) ▸ el, atU _ hz zd ?_⟩
    rcases obst with rfl | e | e
    · exact (dv zd.symm).elim
    · exact e
    · obtain ⟨n, en⟩ := (edges _ _).mp e
      have nt : n ≠ t := fun eq => (avoid s b _ hz (eq ▸ en)).1 zd
      have nm : n ≠ m := fun eq => mh (forced m (em.trans (eq ▸ en)))
      have nh : n = h := by omega
      have lh : l = h := forced l el
      subst l; subst n
      exact (mh (single r a ra s b ab m h em (el.trans en.symm))).elim
  obtain ⟨a, b, k, r, s, ab, ak, bk, ra, rb, rs, sk, mode⟩ := select_rows f
  obtain ⟨h, ht, ha⟩ := witness r a d (.inl rfl)
  have hs := transport r a s k ra sk rs ak h ht ha
  have hb := transport s k r b sk rb rs.symm bk.symm h ht hs
  obtain ⟨x, hx, xd, ax, ux⟩ := obtainD r a ra h ht ha
    (directions edges hc inside col row link single ab ak bk ra rs sk (mode.imp_right And.right))
  obtain ⟨y, hy, yd, by', uy⟩ := obtainD r b rb h ht hb
    (directions edges hc inside col row link single ab.symm bk ak rb rs sk (mode.imp_right And.left))
  have xy : x = y := by
    by_contra n
    exact hc hx hy n ((edges _ _).mpr ⟨t, ux.symm.trans uy⟩) (xd.trans yd.symm)
  subst y
  exact ht (single r a ra r b ab h t (ax.trans by'.symm) ((row _ _ _ _).mpr rfl))

set_option maxHeartbeats 700000 in
/-- Even after one of the two common neighbors is also deleted, a
proper coloring of the remaining graph uses the whole palette. -/
lemma deletion_six {V : Type} [DecidableEq V] (L : Fin 3 → V → V) (R : Finset V)
    (u v : V) (i j t : Fin 3) (T : Fin 3 → V) (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
    (cap : ∀ h x, (R.filter (fun z => L h z = L h x)).card ≤ 4)
    (hu : u ∈ R) (hv : v ∈ R) (uv : u ≠ v) (distinct : Function.Injective T)
    (si : ∀ z ∈ R, L i z = L i u → z = u) :
    let E := fun x y => ∃ h, L h x = L h y
    let W := fun r => R.filter (fun w => L t w = T r)
    (∀ r, u ∉ W r ∧ v ∉ W r) → (∀ r, (W r).card ≤ 3) →
    (∀ c : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ c u ∧ f r ≠ c v ∧ ∀ w ∈ W r, c w ≠ f r) → False) →
    ∀ c : V → Fin 6, (↑(R.erase u) : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
    ∀ p, ∃ z ∈ R.erase u, c z = p := by
  intro E W out small block c hc p
  by_contra missing
  have sym (x y) : E x y → E y x := by rintro ⟨h, e⟩; exact ⟨h, e.symm⟩
  let g (z : V) := if z = u then p else c z
  have gu : g u = p := if_pos rfl
  have unique (z) (hz : z ∈ R) (e : g z = g u) : z = u := by
    by_contra n
    apply missing
    exact ⟨z, mem_erase.mpr ⟨n, hz⟩, (show g z = c z from if_neg n).symm.trans (e.trans gu)⟩
  have diff : g u ≠ g v := fun h => uv (unique v hv h.symm).symm
  have proper : (R : Set V).Pairwise (fun x y => E x y → g x ≠ g y) := by
    intro x hx y hy ne e
    by_cases xu : x = u
    · subst x; exact fun eq => ne (unique y hy eq.symm).symm
    by_cases yu : y = u
    · subst y; exact fun eq => ne (unique x hx eq)
    simpa only [g, if_neg xu, if_neg yu] using
      hc (mem_erase.mpr ⟨xu, hx⟩) (mem_erase.mpr ⟨yu, hy⟩) ne e
  have inside (r) : W r ⊆ R := filter_subset _ _
  have apart {r s w} (a : w ∈ W r) (b : w ∈ W s) : r = s :=
    distinct ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have clique (r) (x) (hx : x ∈ W r) (y) (hy : y ∈ W r) : E x y :=
    ⟨t, (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  have port (r) (x) (hx : x ∈ W r) (e : E x u) : L j x = L j u := by
    obtain ⟨h, he⟩ := e
    rcases (show h = i ∨ h = j ∨ h = t by omega) with z | z | z
    · subst h; exact ((out r).1 ((si x (inside _ hx) he) ▸ hx)).elim
    · subst h; exact he
    · subst h
      exact ((out r).1 (mem_filter.mpr ⟨hu, he.symm.trans (mem_filter.mp hx).2⟩)).elim
  obtain ⟨d, B, X, f, du, dv, inj, cols, avoid, inW, col, mark, meet, common, obst⟩ :=
    grid sym hu hv inside apart out small clique
      (fun r x hx e s y hy a => ⟨j, (port r x hx e).trans (port s y hy a).symm⟩)
      block proper diff unique
  have line (r a) : L t (X r a) = T r := (mem_filter.mp (inW r a)).2
  refine no_grid L ij ti tj cap (fun _ _ => Iff.rfl) proper hu si
    (fun r b => port r _ (inW r b)) du dv inj cols ?_ (fun r b => inside _ (inW r b))
    col ?_ mark meet common obst
  · intro r a z hz e
    exact avoid r z (mem_filter.mpr ⟨hz, e.symm.trans (line r a)⟩)
  · intro r a s b
    rw [line, line, distinct.eq_iff]

section Entries
variable {V : Type} {R O : Finset V} {E : V → V → Prop} {u v : V}
    {W : Fin 3 → Finset V} {c : V → Fin 6}

/-- Each row excludes at most five colors even after the tips are set. -/
lemma option_exists (W : Finset V) (size : W.card ≤ 3) (c : V → Fin 6) (p q : Fin 6) :
    ∃ a, a ≠ p ∧ a ≠ q ∧ ∀ w ∈ W, c w ≠ a := by
  let D := ({p,q} : Finset (Fin 6)) ∪ W.image c
  have bd : D.card ≤ 2 + 3 :=
    (card_union_le _ _).trans (Nat.add_le_add card_le_two (card_image_le.trans size))
  obtain ⟨a, _, h⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < (univ : Finset (Fin 6)).card from bd.trans_lt (by simp))
  simp only [D, mem_union, mem_insert, mem_singleton, not_or] at h
  exact ⟨a, h.1.1, h.1.2, fun w hw e => h.2 (mem_image.mpr ⟨w, hw, e⟩)⟩

/-- With d available in at least two rows, a matching of size two
avoiding d always suffices. Move one color to the last row if necessary. -/
lemma two_places {p q d : Fin 6}
    (block : ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ p ∧ f r ≠ q ∧ ∀ w ∈ W r, c w ≠ f r) → False)
    (small : ∀ r, (W r).card ≤ 3)
    (dp : d ≠ p) (dq : d ≠ q)
    (rare : ∀ r s x y, x ∈ W r → y ∈ W s → c x = d → c y = d → r = s)
    {r s : Fin 3} (rs : r ≠ s) {a b : Fin 6} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q)
    (fa : ∀ w ∈ W r, c w ≠ a) (fb : ∀ w ∈ W s, c w ≠ b) : False := by
  obtain ⟨t, tr, ts⟩ := (by decide : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j) r s
  by_cases h : ∃ x ∈ W t, c x = d
  · obtain ⟨x, hx, xd⟩ := h
    obtain ⟨e, ep, eq, fe⟩ := option_exists (W t) (small t) c p q
    have ed : e ≠ d := fun he => fe x hx (xd.trans he.symm)
    by_cases eb : e = b
    · subst e
      exact place_three block tr ab.symm bd ad bp bq ap aq dp dq fe fa
        (fun l lt _ y hy yd => lt (rare _ _ _ _ hy hx yd xd))
    exact place_three block ts eb ed bd ep eq bp bq dp dq fe fb
      (fun l lt _ y hy yd => lt (rare _ _ _ _ hy hx yd xd))
  · apply place_three block rs ab ad bd ap aq bp bq dp dq fa fb
    intro l lr ls y hy yd
    have lt : l = t := by omega
    exact h ⟨y, lt ▸ hy, yd⟩

/-- If the two tips have the same color, every row needs three colors
other than that common color. -/
lemma full_row {p : Fin 6}
    (block : ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ p ∧ f r ≠ p ∧ ∀ w ∈ W r, c w ≠ f r) → False)
    (small : ∀ r, (W r).card ≤ 3) (r) :
    3 ≤ (((W r).image c).erase p).card := by
  obtain ⟨s, t, sr, tr, st⟩ := (by decide : ∀ i : Fin 3, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k) r
  obtain ⟨a, ap, _, fa⟩ := option_exists (W s) (small s) c p p
  obtain ⟨b, bp, ba, fb⟩ := option_exists (W t) (small t) c p a
  by_contra! bad
  have bound := card_union_le ({a,b,p} : Finset (Fin 6)) (((W r).image c).erase p)
  obtain ⟨d, _, hd⟩ := exists_mem_notMem_of_card_lt_card
    (bound.trans_lt (show _ < (univ : Finset (Fin 6)).card by
      have : ({a,b,p} : Finset (Fin 6)).card ≤ 3 := card_le_three
      rw [card_univ, Fintype.card_fin]; omega))
  simp only [mem_union, mem_insert, mem_singleton, not_or] at hd
  obtain ⟨⟨da, db, dp⟩, miss⟩ := hd
  apply place_three block st ba.symm (Ne.symm da) (Ne.symm db) ap ap bp bp dp dp fa fb
  intro l ls lt y hy yd
  have lr : l = r := by omega
  exact miss (mem_erase.mpr ⟨dp, mem_image.mpr ⟨y, lr ▸ hy, yd⟩⟩)

lemma add_one [DecidableEq V] (sym : ∀ x y, E x y → E y x) (u : V)
    (hc : (↑(R.erase u) : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (p : Fin 6) (free : ∀ z ∈ R.erase u, E u z → c z ≠ p) :
    (R : Set V).Pairwise (fun x y => E x y →
      (if x = u then p else c x) ≠ (if y = u then p else c y)) := by
  intro x hx y hy ne e
  by_cases xu : x = u
  · subst x
    simpa [ne.symm] using (free y (mem_erase.mpr ⟨ne.symm, hy⟩) e).symm
  by_cases yu : y = u
  · subst y
    simpa [ne] using free x (mem_erase.mpr ⟨ne, hx⟩) (sym x u e)
  simpa only [if_neg xu, if_neg yu] using
    hc (mem_erase.mpr ⟨xu, hx⟩) (mem_erase.mpr ⟨yu, hy⟩) ne e

/-- Regard both common vertices as uncolored. -/
lemma add_tips [DecidableEq V]
    (sym : ∀ x y, E x y → E y x) (uv : u ≠ v)
    (rest : O = (R.erase u).erase v)
    (out : ∀ r, u ∉ W r ∧ v ∉ W r)
    (block : ∀ c : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ c u ∧ f r ≠ c v ∧ ∀ w ∈ W r, c w ≠ f r) → False)
    (hc : (O : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    {p q : Fin 6} (pq : E u v → p ≠ q)
    (pu : ∀ z ∈ O, E u z → c z ≠ p) (qv : ∀ z ∈ O, E v z → c z ≠ q) :
    ∀ f : Fin 3 → Fin 6, Function.Injective f →
      (∀ r, f r ≠ p ∧ f r ≠ q ∧ ∀ w ∈ W r, c w ≠ f r) → False := by
  subst O
  let g (x : V) := if x = v then q else c x
  have hg := add_one sym v hc q qv
  have free (z) (hz : z ∈ R.erase u) (ez : E u z) : g z ≠ p := by
    dsimp [g]
    split
    next e => subst z; exact (pq ez).symm
    next e => exact pu z (mem_erase.mpr ⟨e, hz⟩) ez
  let k (x : V) := if x = u then p else g x
  have hk := add_one (c := g) sym u hg p free
  intro f hf ok
  apply block k hk f hf
  intro r
  obtain ⟨fp, fq, fw⟩ := ok r
  have ku : k u = p := if_pos rfl
  have kv : k v = q := by simp [k, g, uv.symm]
  rw [ku, kv]
  refine ⟨fp, fq, fun w hw => ?_⟩
  have wu : w ≠ u := fun h => (out r).1 (h ▸ hw)
  have wv : w ≠ v := fun h => (out r).2 (h ▸ hw)
  simpa only [k, g, if_neg wu, if_neg wv] using fw w hw

lemma all_neighbors [DecidableEq V]
    (sym : ∀ x y, E x y → E y x) (u : V)
    (six : ∀ g : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → g x ≠ g y) →
      ∀ p, ∃ z ∈ R, g z = p)
    (hc : (↑(R.erase u) : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    {d : Fin 6} (fresh : ∀ z ∈ R.erase u, c z ≠ d)
    (p : Fin 6) (pd : p ≠ d) : ∃ z ∈ R.erase u, E u z ∧ c z = p := by
  by_contra miss
  obtain ⟨z, hz, eq⟩ := six _ (add_one sym u hc p
    (fun w hw ew ep => miss ⟨w, hw, ew, ep⟩)) d
  split at eq
  · exact pd eq
  next ne => exact fresh _ (mem_erase.mpr ⟨ne, hz⟩) eq
end Entries

/-- A palette of five outside the whole five-vertex configuration forces
the two tips to be adjacent. Otherwise give both the spare color. -/
lemma tips_meet {V : Type} [DecidableEq V] {O P Q : Finset V} {E : V → V → Prop}
    {W : Fin 3 → Finset V} {u v : V} {c : V → Fin 6} {d : Fin 6}
    (sym : ∀ x y, E x y → E y x)
    (pp : P.card ≤ 3) (qq : Q.card ≤ 3)
    (small : ∀ r, (W r).card ≤ 3)
    (apart : ∀ {r s w}, w ∈ W r → w ∈ W s → r = s)
    (pu : ∀ r, ∀ w ∈ W r, E u w → w ∈ P)
    (qv : ∀ r, ∀ w ∈ W r, E v w → w ∈ Q)
    (stop : ∀ g : V → Fin 6, (O : Set V).Pairwise (fun x y => E x y → g x ≠ g y) →
       ∀ p q, (E u v → p ≠ q) → (∀ z ∈ O, E u z → g z ≠ p) → (∀ z ∈ O, E v z → g z ≠ q) →
       ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ p ∧ f r ≠ q ∧ ∀ w ∈ W r, g w ≠ f r) → False)
    (hc : (O : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (fresh : ∀ x ∈ O, c x ≠ d) : E u v := by
  by_contra n
  have same : E u v → d ≠ d := fun e => (n e).elim
  have exactSize (r) : (W r).card = 3 := by
    have bd := full_row (stop c hc d d same (fun z hz _ => fresh z hz)
      (fun z hz _ => fresh z hz)) small r
    exact le_antisymm (small r) (bd.trans (card_erase_le.trans card_image_le))
  have disj : (↑(univ : Finset (Fin 3)) : Set _).PairwiseDisjoint W := by
    intro r _ s _ ne
    exact disjoint_left.mpr fun _ a b => ne (apart a b)
  have nine : (univ.biUnion W).card = 9 := by
    rw [card_biUnion disj]
    simp [exactSize]
  have cost := (card_union_le P Q).trans (Nat.add_le_add pp qq)
  obtain ⟨x, hx, off⟩ := exists_mem_notMem_of_card_lt_card
    (cost.trans_lt (show 3 + 3 < (univ.biUnion W).card by rw [nine]; decide))
  obtain ⟨r, _, xr⟩ := mem_biUnion.mp hx
  let g (y) := if y = x then d else c y
  have hg := paint sym hc d (fun z => z = x) (fun _ _ _ _ a b _ => a.trans b.symm)
    (fun _ _ _ z hz _ => fresh z hz)
  have ug (z) (hz : z ∈ O) (e : E u z) : g z ≠ d := by
    have h : z ≠ x := fun m => off (mem_union_left _ (pu _ _ xr (m ▸ e)))
    simpa only [g, if_neg h] using fresh z hz
  have vg (z) (hz : z ∈ O) (e : E v z) : g z ≠ d := by
    have h : z ≠ x := fun m => off (mem_union_right _ (qv _ _ xr (m ▸ e)))
    simpa only [g, if_neg h] using fresh z hz
  have bd := full_row (stop g hg d d same ug vg) small r
  have sub : ((W r).image g).erase d ⊆ ((W r).erase x).image c := by
    intro a ha
    obtain ⟨ad, ag⟩ := mem_erase.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ag
    have ne : y ≠ x := fun e => ad (if_pos e)
    exact mem_image.mpr ⟨y, mem_erase.mpr ⟨ne, hy⟩, (if_neg ne).symm⟩
  have := bd.trans ((card_le_card sub).trans card_image_le)
  rw [card_erase_of_mem xr, exactSize] at this
  omega

/-- If every color p in the triple has a compatible partner in the pair,
two disjoint requests avoiding both partners force an extension. Thus
every row misses exactly the same two colors, including one from the pair. -/
lemma split_lists {A B : Finset (Fin 6)} (two : A.card = 2) (three : B.card = 3)
    (disj : ∀ a ∈ A, a ∉ B) (M : Fin 3 → Finset (Fin 6))
    (low : ∀ r, 2 ≤ (M r).card) (sub : ∀ r, M r ⊆ A ∪ B)
    (hit : ∀ p ∈ B, ∃ a ∈ A, ∀ r s, r ≠ s → ∀ x ∈ M r, ∀ y ∈ M s, x ≠ y →
      x = a ∨ x = p ∨ y = a ∨ y = p) :
    (∀ r, M r = A) ∨ ∃ a ∈ A, ∃ x ∈ B, ∀ r, M r = {x,a} := by
  by_cases ex : ∃ r, ∃ x ∈ M r, x ∈ B
  · right
    obtain ⟨r, x, xr, xb⟩ := ex
    obtain ⟨p, hp, px⟩ := exists_mem_ne (show 1 < B.card by omega) x
    obtain ⟨a, ha, cover⟩ := hit p hp
    have xa : x ≠ a := fun e => disj a ha (e ▸ xb)
    have force (l s) (ls : l ≠ s) (xl : x ∈ M l) : M s = {x,a} := by
      apply eq_of_subset_of_card_le _ (card_le_two.trans (low s))
      intro y hy
      by_cases e : x = y
      · exact mem_insert.mpr (.inl (e.symm))
      have ya : y = a ∨ y = p :=
        ((cover l s ls x xl y hy e).resolve_left xa).resolve_left px.symm
      rcases ya with h | h
      · exact mem_insert.mpr (.inr (mem_singleton.mpr h))
      subst y
      obtain ⟨q, hq, qn⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x,p} : Finset (Fin 6)).card < B.card from card_le_two.trans_lt (by omega))
      simp only [mem_insert, mem_singleton, not_or] at qn
      obtain ⟨b, hb, hb'⟩ := hit q hq
      have nx : x ≠ b := fun m => disj b hb (m ▸ xb)
      have np : p ≠ b := fun m => disj b hb (m ▸ hp)
      exact (qn.2 (((((hb' l s ls x xl p hy e).resolve_left nx).resolve_left
        (Ne.symm qn.1)).resolve_left np).symm)).elim
    refine ⟨a, ha, x, xb, fun l => ?_⟩
    by_cases rl : r = l
    · subst l
      obtain ⟨s, rs⟩ := (by decide : ∀ r : Fin 3, ∃ s, r ≠ s) r
      exact force s r rs.symm (by rw [force r s rs xr]; exact mem_insert_self _ _)
    exact force r l rl xr
  · left
    intro r
    exact eq_of_subset_of_card_le (fun y hy => (mem_union.mp (sub r hy)).resolve_right
      (fun b => ex ⟨r, y, hy, b⟩)) (two.le.trans (low r))

section Repaint
variable {V : Type} {O : Finset V} {u v : V} {E : V → V → Prop}
    {W : Fin 3 → Finset V} {c : V → Fin 6} {d : Fin 6}

/-- Move selected entries to the sixth color. Record the two implications
needed for using a new color or an old color at one of the three rows. -/
lemma repaint (sym : ∀ x y, E x y → E y x)
    (inside : ∀ r, W r ⊆ O)
    (stop : ∀ g : V → Fin 6, (O : Set V).Pairwise (fun x y => E x y → g x ≠ g y) →
       ∀ p q, p ≠ q → (∀ z ∈ O, E u z → g z ≠ p) → (∀ z ∈ O, E v z → g z ≠ q) →
       ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ p ∧ f r ≠ q ∧ ∀ w ∈ W r, g w ≠ f r) → False)
    (hc : (O : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (fresh : ∀ z ∈ O, c z ≠ d)
    (Z : V → Prop) [DecidablePred Z]
    (ind : ∀ x y, Z x → Z y → E x y → x = y)
    {p q : Fin 6} (pq : p ≠ q) (pd : p ≠ d)
    (pu : ∀ z ∈ O, E u z → c z = p → Z z)
    (qv : ∀ z ∈ O, E v z → c z = q → Z z)
    (qd : q = d → ∀ z, Z z → ¬ E v z) :
    ∃ g : V → Fin 6, (∀ r, ∀ w ∈ W r, g w = d → Z w) ∧
      (∀ r a, a ≠ d → (∀ w ∈ W r, c w = a → Z w) → ∀ w ∈ W r, g w ≠ a) ∧
      (∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ p ∧ f r ≠ q ∧ ∀ w ∈ W r, g w ≠ f r) → False) := by
  let g (z) := if Z z then d else c z
  have hg := paint sym hc d Z (fun x _ y _ => ind x y) (fun _ _ _ x hx _ => fresh x hx)
  refine ⟨g, ?_, ?_, stop g hg p q pq ?_ ?_⟩
  · intro r w hw h
    by_contra n
    exact fresh w (inside _ hw) ((show g w = c w from if_neg n).symm.trans h)
  · intro r a ad use w hw ew
    dsimp [g] at ew
    split at ew
    · exact ad ew.symm
    · exact ‹¬ Z w› (use w hw ew)
  · intro z hz ez h
    dsimp [g] at h
    split at h
    · exact pd h.symm
    · exact ‹¬ Z z› (pu z hz ez h)
  · intro z hz ez h
    dsimp [g] at h
    split at h
    · exact qd h.symm z ‹Z z› ez
    · exact ‹¬ Z z› (qv z hz ez h)

lemma independent_two (sym : ∀ x y, E x y → E y x) {x y : V} (xy : ¬ E x y) :
    ∀ z w, (z = x ∨ z = y) → (w = x ∨ w = y) → E z w → z = w := by
  rintro _ _ (rfl | rfl) (rfl | rfl) h
  · rfl
  · exact (xy h).elim
  · exact (xy (sym _ _ h)).elim
  · rfl

/-- An available pair of colors at the tips has to meet every matching
of two old colors on the rows, if the blockers can be moved to d and
one of them is off the rows. -/
lemma pair_test [DecidableEq V] (sym : ∀ x y, E x y → E y x)
    (inside : ∀ r, W r ⊆ O) (small : ∀ r, (W r).card ≤ 3)
    (apart : ∀ {r s w}, w ∈ W r → w ∈ W s → r = s)
    (stop : ∀ g : V → Fin 6, (O : Set V).Pairwise (fun x y => E x y → g x ≠ g y) →
       ∀ p q, p ≠ q → (∀ z ∈ O, E u z → g z ≠ p) → (∀ z ∈ O, E v z → g z ≠ q) →
       ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ p ∧ f r ≠ q ∧ ∀ w ∈ W r, g w ≠ f r) → False)
    (hc : (O : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (fresh : ∀ z ∈ O, c z ≠ d)
    {p q : Fin 6} (pq : p ≠ q) (pd : p ≠ d) (qd : q ≠ d)
    {x y : V} (xy : ¬ E x y) (off : ∀ r, y ∉ W r)
    (pu : ∀ z ∈ O, E u z → c z = p → z = x)
    (qv : ∀ z ∈ O, E v z → c z = q → z = y)
    {r s : Fin 3} (rs : r ≠ s) {a b : Fin 6}
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (ap : a ≠ p) (aq : a ≠ q) (bp : b ≠ p) (bq : b ≠ q)
    (fa : ∀ w ∈ W r, c w ≠ a) (fb : ∀ w ∈ W s, c w ≠ b) : False := by
  obtain ⟨g, rare, free, blocked⟩ := repaint sym inside stop hc fresh
    (fun z => z = x ∨ z = y) (independent_two sym xy) pq pd
    (fun z h e eq => .inl (pu z h e eq)) (fun z h e eq => .inr (qv z h e eq))
    (fun h => (qd h).elim)
  have same (l) (z) (hz : z ∈ W l) (ez : g z = d) : x ∈ W l :=
    ((rare l z hz ez).resolve_right (fun h => off l (h ▸ hz))) ▸ hz
  exact two_places blocked small pd.symm qd.symm
    (fun l k z w hz hw ez ew => apart (same l z hz ez) (same k w hw ew)) rs ab ad bd
    ap aq bp bq (free r a ad (fun w h e => (fa w h e).elim))
      (free s b bd (fun w h e => (fb w h e).elim))

/-- A blocker in a clique is the only vertex of its color there. -/
lemma only_color
    (hc : (O : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    {x y : V} (hx : x ∈ O) (hy : y ∈ O) (e : E x y) (h : c x = c y) : x = y :=
  by_contra fun n => hc hx hy n e h

end Repaint

/-- If all five old colors occur at one tip, its two remaining lines
are full, and every old color occurs exactly once on these two lines. -/
lemma side_palette {V : Type} [DecidableEq V] {O H P : Finset V} {u : V}
    {E : V → V → Prop} {c : V → Fin 6} {d : Fin 6}
    (hc : H.card ≤ 2) (pc : P.card ≤ 3)
    (sub : H ∪ P ⊆ O)
    (near : ∀ z ∈ O, E u z ↔ z ∈ H ∪ P)
    (fresh : ∀ z ∈ O, c z ≠ d)
    (all : ∀ p, p ≠ d → ∃ z ∈ O, E u z ∧ c z = p) :
    (H.image c).card = 2 ∧ (P.image c).card = 3 ∧
    (P.image c = univ.erase d \ H.image c) ∧
    (∀ x ∈ O, E u x → ∀ y ∈ O, E u y → c x = c y → x = y) := by
  let C := (univ : Finset (Fin 6)).erase d
  have five : C.card = 5 := by simp [C]
  have cover : (H ∪ P).image c = C := by
    ext a
    constructor
    · intro h
      obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      exact mem_erase.mpr ⟨fresh _ (sub hz), mem_univ _⟩
    · intro h
      obtain ⟨z, hz, e, col⟩ := all a (mem_erase.mp h).1
      exact mem_image.mpr ⟨z, (near z hz).mp e, col⟩
  have inj : Set.InjOn c (↑(H ∪ P) : Set V) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [cover, five]
    exact (card_union_le H P).trans (Nat.add_le_add hc pc)
  rw [image_union] at cover
  have smallH := card_image_le (f := c) (s := H) |>.trans hc
  have smallP := card_image_le (f := c) (s := P) |>.trans pc
  have cost := card_union_add_card_inter (H.image c) (P.image c)
  rw [cover, five] at cost
  have empty : H.image c ∩ P.image c = ∅ := card_eq_zero.mp (by omega)
  refine ⟨by omega, by omega, ?_, fun x hx ex y hy ey h =>
    inj ((near x hx).mp ex) ((near y hy).mp ey) h⟩
  ext a
  change a ∈ P.image c ↔ a ∈ C \ H.image c
  rw [← cover, mem_sdiff, mem_union]
  exact ⟨fun h => ⟨.inr h, fun k => notMem_empty a (empty ▸ mem_inter.mpr ⟨k,h⟩)⟩,
    fun h => h.1.resolve_left h.2⟩

lemma independent_three {V : Type} {E : V → V → Prop} (sym : ∀ x y, E x y → E y x) {x y z : V}
    (xy : ¬ E x y) (xz : ¬ E x z) (yz : ¬ E y z) :
    ∀ a b, (a = x ∨ a = y ∨ a = z) → (b = x ∨ b = y ∨ b = z) → E a b → a = b := by
  rintro _ _ (rfl | rfl | rfl) (rfl | rfl | rfl) h
  · rfl
  · exact (xy h).elim
  · exact (xz h).elim
  · exact (xy (sym _ _ h)).elim
  · rfl
  · exact (yz h).elim
  · exact (xz (sym _ _ h)).elim
  · exact (yz (sym _ _ h)).elim
  · rfl

section Five
variable {V : Type} [DecidableEq V] {O : Finset V} {E : V → V → Prop} {u v : V}
    {W : Fin 3 → Finset V} {c : V → Fin 6} {d : Fin 6} {I J K : V → V} {T : Fin 3 → V}
    {H P Q : Fin 6 → V} {A B : Finset (Fin 6)}

set_option maxHeartbeats 1400000 in
/-- Every row has exactly the three colors from the separate lines.
The alternative from the list calculation would give two forced
intersections with a common-line color. They let us free that color
on a row without interfering with the tips. -/
lemma uniform_rows
    (edges : ∀ x y, E x y ↔ I x = I y ∨ J x = J y ∨ K x = K y)
    (distinct : Function.Injective T)
    (rows : ∀ r w, w ∈ W r ↔ w ∈ O ∧ K w = T r)
    (out : ∀ r, K u ≠ T r)
    (up : ∀ z ∈ O, E u z ↔ J z = J u ∨ K z = K u)
    (vq : ∀ z ∈ O, E v z ↔ I z = I v ∨ K z = K u)
    (inj : ∀ x y, I x = I y → J x = J y → K x = K y → x = y)
    (small : ∀ r, (W r).card ≤ 3)
    (stop : ∀ g : V → Fin 6, (O : Set V).Pairwise (fun x y => E x y → g x ≠ g y) →
       ∀ p q, p ≠ q → (∀ z ∈ O, E u z → g z ≠ p) → (∀ z ∈ O, E v z → g z ≠ q) →
       ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ p ∧ f r ≠ q ∧ ∀ w ∈ W r, g w ≠ f r) → False)
    (hc : (O : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (fresh : ∀ z ∈ O, c z ≠ d)
    (two : A.card = 2) (three : B.card = 3)
    (disj : ∀ a ∈ A, a ∉ B)
    (shade : ∀ z ∈ O, K z = K u → c z ∈ A)
    (side : ∀ z ∈ O, J z = J u ∨ I z = I v → c z ∈ B)
    (uniqU : ∀ x ∈ O, E u x → ∀ y ∈ O, E u y → c x = c y → x = y)
    (uniqV : ∀ x ∈ O, E v x → ∀ y ∈ O, E v y → c x = c y → x = y)
    (hA : ∀ a ∈ A, H a ∈ O ∧ K (H a) = K u ∧ c (H a) = a)
    (pB : ∀ p ∈ B, P p ∈ O ∧ J (P p) = J u ∧ c (P p) = p)
    (qB : ∀ p ∈ B, Q p ∈ O ∧ I (Q p) = I v ∧ c (Q p) = p)
    (cover : A ∪ B = univ.erase d) :
    ∀ r, (W r).image c = B := by
  have sym (x y) (h : E x y) : E y x := by
    rw [edges] at h ⊢
    exact h.imp Eq.symm (Or.imp Eq.symm Eq.symm)
  have inside (r) : W r ⊆ O := fun w h => ((rows r w).mp h).1
  have label (r w) (h : w ∈ W r) : K w = T r := ((rows r w).mp h).2
  have apart {r s w} (h : w ∈ W r) (k : w ∈ W s) : r = s :=
    distinct ((label _ _ h).symm.trans (label _ _ k))
  have off (a) (ha : a ∈ A) (r) : H a ∉ W r :=
    fun h => out r ((hA a ha).2.1.symm.trans (label _ _ h))
  have different (a) (ha : a ∈ A) (p) (hp : p ∈ B) : a ≠ p := fun h => disj a ha (h ▸ hp)
  have pfree (p) (hp : p ∈ B) : p ≠ d :=
    (pB p hp).2.2 ▸ fresh _ (pB p hp).1
  have afree (a) (ha : a ∈ A) : a ≠ d :=
    (hA a ha).2.2 ▸ fresh _ (hA a ha).1
  have nearP (p) (hp : p ∈ B) : E u (P p) :=
    (up _ (pB p hp).1).mpr (.inl (pB p hp).2.1)
  have nearQ (p) (hp : p ∈ B) : E v (Q p) :=
    (vq _ (qB p hp).1).mpr (.inl (qB p hp).2.1)
  have onlyP (p) (hp : p ∈ B) (z) (hz : z ∈ O) (e : E u z) (eq : c z = p) : z = P p :=
    uniqU _ hz e _ (pB p hp).1 (nearP _ hp) (eq.trans (pB p hp).2.2.symm)
  have onlyQ (p) (hp : p ∈ B) (z) (hz : z ∈ O) (e : E v z) (eq : c z = p) : z = Q p :=
    uniqV _ hz e _ (qB p hp).1 (nearQ _ hp) (eq.trans (qB p hp).2.2.symm)
  have onlyH (a) (ha : a ∈ A) (z) (hz : z ∈ O) (e : E u z ∨ E v z) (eq : c z = a) :
      z = H a := by
    obtain ⟨hh, hk, he⟩ := hA a ha
    rcases e with e | e
    · exact uniqU _ hz e _ hh ((up _ hh).mpr (.inr hk)) (eq.trans he.symm)
    · exact uniqV _ hz e _ hh ((vq _ hh).mpr (.inr hk)) (eq.trans he.symm)
  have otherI (a) (ha : a ∈ A) : I (H a) ≠ I v :=
    fun e => disj _ ha ((hA a ha).2.2 ▸ side _ (hA a ha).1 (.inr e))
  have otherJ (a) (ha : a ∈ A) : J (H a) ≠ J u :=
    fun e => disj _ ha ((hA a ha).2.2 ▸ side _ (hA a ha).1 (.inl e))
  have otherK (z) (hz : z ∈ O) (b : c z ∈ B) : K z ≠ K u :=
    fun h => disj _ (shade z hz h) b
  have forceI (p) (hp : p ∈ B) (a) (ha : a ∈ A) (e : E (P p) (H a)) :
      I (P p) = I (H a) := by
    rcases (edges _ _).mp e with h | h | h
    · exact h
    · exact (otherJ _ ha (h.symm.trans (pB p hp).2.1)).elim
    · exact (otherK _ (pB p hp).1 (by rwa [(pB p hp).2.2]) (h.trans (hA a ha).2.1)).elim
  have forceJ (p) (hp : p ∈ B) (a) (ha : a ∈ A) (e : E (Q p) (H a)) :
      J (Q p) = J (H a) := by
    rcases (edges _ _).mp e with h | h | h
    · exact (otherI _ ha (h.symm.trans (qB p hp).2.1)).elim
    · exact h
    · exact (otherK _ (qB p hp).1 (by rwa [(qB p hp).2.2]) (h.trans (hA a ha).2.1)).elim
  let M (r) := (univ.erase d) \ (W r).image c
  have mem (r a) : a ∈ M r ↔ a ≠ d ∧ ∀ w ∈ W r, c w ≠ a := by
    simp [M]
  have low (r) : 2 ≤ (M r).card := by
    have h := card_image_le (f := c) |>.trans (small r)
    have five : ((univ : Finset (Fin 6)).erase d).card = 5 := by simp
    exact le_trans (by omega) (le_card_sdiff ((W r).image c) (univ.erase d))
  have sub (r) : M r ⊆ A ∪ B := by rw [cover]; exact sdiff_subset
  have touch (p) (hp : p ∈ B) (a) (ha : a ∈ A)
      (r s) (rs : r ≠ s) (x) (hx : x ∈ M r) (y) (hy : y ∈ M s)
      (xy : x ≠ y) (xa : x ≠ a) (xp : x ≠ p) (ya : y ≠ a) (yp : y ≠ p) :
      E (P p) (H a) ∧ E (Q p) (H a) := by
    obtain ⟨xd, fx⟩ := (mem r x).mp hx
    obtain ⟨yd, fy⟩ := (mem s y).mp hy
    have pa := (different a ha p hp).symm
    constructor
    · by_contra ne
      exact pair_test sym inside small apart stop hc fresh pa (pfree p hp) (afree a ha)
        ne (off a ha) (onlyP p hp) (fun z hz e => onlyH a ha z hz (.inr e))
        rs xy xd yd xp xa yp ya fx fy
    · by_contra ne
      exact pair_test (u := v) (v := u) sym inside small apart
        (fun g hg m n mn gm gn f hf ok => stop g hg n m mn.symm gn gm f hf
          (fun l => ⟨(ok l).2.1, (ok l).1, (ok l).2.2⟩))
        hc fresh pa (pfree p hp) (afree a ha)
        ne (off a ha) (onlyQ p hp) (fun z hz e => onlyH a ha z hz (.inl e))
        rs xy xd yd xp xa yp ya fx fy
  have hit (p) (hp : p ∈ B) : ∃ a ∈ A, ∀ r s, r ≠ s → ∀ x ∈ M r, ∀ y ∈ M s, x ≠ y →
      x = a ∨ x = p ∨ y = a ∨ y = p := by
    have safe : ∃ a ∈ A, ¬ (E (P p) (H a) ∧ E (Q p) (H a)) := by
      by_contra! h
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
      obtain ⟨b, hb, ba⟩ := exists_mem_ne (show 1 < A.card by omega) a
      have eq := inj (H b) (H a)
        ((forceI _ hp _ hb (h _ hb).1).symm.trans (forceI _ hp _ ha (h _ ha).1))
        ((forceJ _ hp _ hb (h _ hb).2).symm.trans (forceJ _ hp _ ha (h _ ha).2))
        ((hA b hb).2.1.trans (hA a ha).2.1.symm)
      exact ba ((hA b hb).2.2.symm.trans ((congrArg c eq).trans (hA a ha).2.2))
    obtain ⟨a, ha, forbid⟩ := safe
    refine ⟨a, ha, fun r s rs x hx y hy xy => ?_⟩
    by_contra! no
    exact forbid (touch p hp a ha r s rs x hx y hy xy no.1 no.2.1 no.2.2.1 no.2.2.2)
  rcases split_lists two three disj M low sub hit with all | ⟨a, ha, q, hq, all⟩
  · intro r
    ext p
    constructor
    · intro h
      obtain ⟨z,hz,hc'⟩ := mem_image.mp h
      have same : p ∈ A ∪ B := by
        rw [cover]
        exact mem_erase.mpr ⟨hc' ▸ fresh _ (inside _ hz), mem_univ _⟩
      refine (mem_union.mp same).resolve_left (fun pa => ?_)
      have : p ∈ M r := by rwa [all r]
      exact ((mem _ _).mp this).2 z hz hc'
    · intro hp
      by_contra h
      have m : p ∈ M r := mem_sdiff.mpr ⟨mem_erase.mpr ⟨pfree _ hp, mem_univ _⟩, h⟩
      rw [all] at m
      exact disj _ m hp
  · obtain ⟨b, hb, ba⟩ := exists_mem_ne (show 1 < A.card by omega) a
    obtain ⟨p, hp, pq⟩ := exists_mem_ne (show 1 < B.card by omega) q
    have qa := (different a ha q hq).symm
    have qb := (different b hb q hq).symm
    have ap := different a ha p hp
    have bp := different b hb p hp
    have qm (r) : q ∈ M r := by simp [all]
    have am (r) : a ∈ M r := by simp [all]
    have contact := (touch p hp b hb 0 1 (by decide) _ (qm 0) _ (am 1)
      qa qb pq.symm ba.symm ap).1
    have sameI := forceI p hp b hb contact
    have noV : ¬ E v (P p) := by
      intro e
      rcases (vq _ (pB p hp).1).mp e with h | h
      · exact otherI _ hb (sameI.symm.trans h)
      · exact otherK _ (pB p hp).1 (by rwa [(pB p hp).2.2]) h
    obtain ⟨r, away, _⟩ := avoid_two (fun l => K (P p) = T l) (fun _ => False)
      (fun l k x y => distinct (x.symm.trans y)) (fun _ _ h => h.elim)
    have present : b ∈ (W r).image c := by
      by_contra miss
      have bm : b ∈ M r := mem_sdiff.mpr ⟨mem_erase.mpr ⟨afree _ hb, mem_univ _⟩, miss⟩
      simp [all, ba, qb.symm] at bm
    obtain ⟨w, hw, cw⟩ := mem_image.mp present
    have wn := inside _ hw
    have far : w ≠ H b := fun h => off b hb r (h ▸ hw)
    have wv : ¬ E v w := fun e => far (onlyH b hb w wn (.inr e) cw)
    have pw : ¬ E (P p) w := by
      intro e
      rcases (edges _ _).mp e with h | h | h
      · exact far (only_color hc wn (hA b hb).1 ((edges _ _).mpr (.inl (h.symm.trans sameI)))
          (cw.trans (hA b hb).2.2.symm))
      · exact far (onlyH b hb w wn (.inl ((up w wn).mpr (.inl (h.symm.trans (pB p hp).2.1)))) cw)
      · exact away (h.trans (label _ _ hw))
    obtain ⟨g, _, free, blocked⟩ := repaint sym inside stop hc fresh (fun z => z = P p ∨ z = w)
      (independent_two sym pw) (pfree _ hp) (pfree _ hp)
      (fun z hz e h => .inl (onlyP p hp z hz e h))
      (fun z hz _ h => (fresh z hz h).elim) (by rintro _ _ (rfl|rfl) <;> assumption)
    obtain ⟨s, rs⟩ := (by decide : ∀ r : Fin 3, ∃ s, r ≠ s) r
    exfalso
    refine place_three blocked rs qb.symm ba qa bp (afree _ hb) pq.symm (pfree _ hq) ap
      (afree _ ha) (free _ _ (afree _ hb) ?_) (free _ _ (pfree _ hq) ?_) ?_
    · intro z hz eq
      exact .inr (only_color hc (inside _ hz) wn
        ((edges _ _).mpr (.inr (.inr ((label _ _ hz).trans (label _ _ hw).symm)))) (eq.trans cw.symm))
    · exact fun z hz eq => (((mem _ _).mp (qm _)).2 z hz eq).elim
    · intro l _ _
      exact free l a (afree a ha) (fun z hz eq => (((mem _ _).mp (am _)).2 z hz eq).elim)

set_option maxHeartbeats 1800000 in
/-- Exclude the last pattern. Either two blockers of different colors
can be moved together, or some color has the same blocker on both sides.
Such a common blocker cannot lie on a row. -/
lemma no_uniform
    (edges : ∀ x y, E x y ↔ I x = I y ∨ J x = J y ∨ K x = K y)
    (distinct : Function.Injective T)
    (rows : ∀ r w, w ∈ W r ↔ w ∈ O ∧ K w = T r)
    (out : ∀ r, K u ≠ T r)
    (up : ∀ z ∈ O, E u z ↔ J z = J u ∨ K z = K u)
    (vq : ∀ z ∈ O, E v z ↔ I z = I v ∨ K z = K u)
    (stop : ∀ g : V → Fin 6, (O : Set V).Pairwise (fun x y => E x y → g x ≠ g y) →
       ∀ p q, p ≠ q → (∀ z ∈ O, E u z → g z ≠ p) → (∀ z ∈ O, E v z → g z ≠ q) →
       ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ p ∧ f r ≠ q ∧ ∀ w ∈ W r, g w ≠ f r) → False)
    (hc : (O : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (fresh : ∀ z ∈ O, c z ≠ d)
    (two : A.card = 2) (three : B.card = 3)
    (disj : ∀ a ∈ A, a ∉ B)
    (shade : ∀ z ∈ O, K z = K u → c z ∈ A)
    (side : ∀ z ∈ O, J z = J u ∨ I z = I v → c z ∈ B)
    (uniqU : ∀ x ∈ O, E u x → ∀ y ∈ O, E u y → c x = c y → x = y)
    (uniqV : ∀ x ∈ O, E v x → ∀ y ∈ O, E v y → c x = c y → x = y)
    (hA : ∀ a ∈ A, H a ∈ O ∧ K (H a) = K u ∧ c (H a) = a)
    (pB : ∀ p ∈ B, P p ∈ O ∧ J (P p) = J u ∧ c (P p) = p)
    (qB : ∀ p ∈ B, Q p ∈ O ∧ I (Q p) = I v ∧ c (Q p) = p)
    (allU : ∀ g : V → Fin 6, (O : Set V).Pairwise (fun x y => E x y → g x ≠ g y) →
      (∀ z ∈ O, g z ≠ d) → ∀ p, p ≠ d → ∃ z ∈ O, E u z ∧ g z = p)
    (uniform : ∀ r, (W r).image c = B) : False := by
  have sym (x y) (h : E x y) : E y x := by
    rw [edges] at h ⊢
    exact h.imp Eq.symm (Or.imp Eq.symm Eq.symm)
  have inside (r) : W r ⊆ O := fun w h => ((rows r w).mp h).1
  have label (r w) (h : w ∈ W r) : K w = T r := ((rows r w).mp h).2
  have apart {r s w} (h : w ∈ W r) (k : w ∈ W s) : r = s :=
    distinct ((label _ _ h).symm.trans (label _ _ k))
  have off (a) (ha : a ∈ A) (r) : H a ∉ W r :=
    fun h => out r ((hA a ha).2.1.symm.trans (label _ _ h))
  have different (a) (ha : a ∈ A) (p) (hp : p ∈ B) : a ≠ p := fun h => disj a ha (h ▸ hp)
  have pfree (p) (hp : p ∈ B) : p ≠ d :=
    (pB p hp).2.2 ▸ fresh _ (pB p hp).1
  have afree (a) (ha : a ∈ A) : a ≠ d :=
    (hA a ha).2.2 ▸ fresh _ (hA a ha).1
  have nearP (p) (hp : p ∈ B) : E u (P p) :=
    (up _ (pB p hp).1).mpr (.inl (pB p hp).2.1)
  have nearQ (p) (hp : p ∈ B) : E v (Q p) :=
    (vq _ (qB p hp).1).mpr (.inl (qB p hp).2.1)
  have onlyP (p) (hp : p ∈ B) (z) (hz : z ∈ O) (e : E u z) (eq : c z = p) : z = P p :=
    uniqU _ hz e _ (pB p hp).1 (nearP _ hp) (eq.trans (pB p hp).2.2.symm)
  have onlyQ (p) (hp : p ∈ B) (z) (hz : z ∈ O) (e : E v z) (eq : c z = p) : z = Q p :=
    uniqV _ hz e _ (qB p hp).1 (nearQ _ hp) (eq.trans (qB p hp).2.2.symm)
  have rowB (r w) (hw : w ∈ W r) : c w ∈ B := by
    rw [← uniform r]
    exact mem_image_of_mem _ hw
  have noA (a) (ha : a ∈ A) (r w) (hw : w ∈ W r) : c w ≠ a :=
    fun e => disj _ ha (e ▸ rowB r w hw)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b, hb, ba⟩ := exists_mem_ne (show 1 < A.card by omega) a
  have adjacent (p) (hp : p ∈ B) (q) (hq : q ∈ B) (pq : p ≠ q) : E (P p) (Q q) := by
    by_contra n
    obtain ⟨g, rare, free, blocked⟩ := repaint sym inside stop hc fresh
      (fun z => z = P p ∨ z = Q q) (independent_two sym n) pq (pfree _ hp)
      (fun z hz e eq => .inl (onlyP p hp z hz e eq)) (fun z hz e eq => .inr (onlyQ q hq z hz e eq))
      (fun h => (pfree q hq h).elim)
    obtain ⟨r, rp, rq⟩ := avoid_two (fun j => P p ∈ W j) (fun j => Q q ∈ W j)
      (fun _ _ => apart) (fun _ _ => apart)
    obtain ⟨s, rs⟩ := (by decide : ∀ r : Fin 3, ∃ s, r ≠ s) r
    refine place_three blocked rs (afree _ ha).symm (afree _ hb).symm ba.symm
      (pfree _ hp).symm (pfree _ hq).symm (different _ ha _ hp) (different _ ha _ hq)
      (different _ hb _ hp) (different _ hb _ hq) ?_ ?_ ?_
    · intro w hw h
      rcases rare _ _ hw h with e | e
      · exact rp (e ▸ hw)
      · exact rq (e ▸ hw)
    · exact free s a (afree _ ha) (fun w hw e => (noA _ ha _ _ hw e).elim)
    · exact fun l _ _ => free l b (afree _ hb) (fun w hw e => (noA _ hb _ _ hw e).elim)
  have common : ∃ p ∈ B, P p = Q p := by
    by_contra! apartPQ
    have same (p) (hp : p ∈ B) (q) (hq : q ∈ B) (pq : p ≠ q) : K (P p) = K (Q q) := by
      rcases (edges _ _).mp (adjacent p hp q hq pq) with e | e | e
      · obtain ⟨z,_,k⟩ := pB p hp
        exact (apartPQ p hp (onlyQ p hp _ z
          ((vq _ z).mpr (.inl (e.trans (qB q hq).2.1))) k)).elim
      · obtain ⟨z,_,k⟩ := qB q hq
        exact (apartPQ q hq (onlyP q hq _ z
          ((up _ z).mpr (.inl (e.symm.trans (pB p hp).2.1))) k).symm).elim
      · exact e
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨q,hq,qp⟩ := exists_mem_ne (show 1 < B.card by omega) p
    obtain ⟨l,hl,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({p,q} : Finset (Fin 6)).card < B.card from card_le_two.trans_lt (by omega))
    simp only [mem_insert, mem_singleton, not_or] at ne
    have eq := (same p hp l hl (Ne.symm ne.1)).trans
      ((same q hq l hl (Ne.symm ne.2)).symm.trans (same q hq p hp qp))
    exact apartPQ p hp (only_color hc (pB p hp).1 (qB p hp).1
      ((edges _ _).mpr (.inr (.inr eq))) ((pB p hp).2.2.trans (qB p hp).2.2.symm))
  have unmarked (p) (hp : p ∈ B) (same : P p = Q p) (r) : P p ∉ W r := by
    intro h
    have fb (z) (hz : z ∈ O) (e : E (P p) z) : c z ∈ B := by
      rcases (edges _ _).mp e with k | k | k
      · rw [same] at k
        exact side _ hz (.inr (k.symm.trans (qB p hp).2.1))
      · exact side _ hz (.inl (k.symm.trans (pB p hp).2.1))
      · exact rowB r z ((rows r z).mpr ⟨hz,k.symm.trans (label r _ h)⟩)
    let g (z) := if z = P p then a else c z
    have hg := paint sym hc a (fun z => z = P p) (fun _ _ _ _ h k _ => h.trans k.symm)
      (by rintro _ _ rfl z hz e eq; exact disj a ha (eq ▸ fb z hz e))
    have fg (z) (hz : z ∈ O) : g z ≠ d := by
      dsimp [g]; split
      · exact afree _ ha
      · exact fresh z hz
    obtain ⟨z,hz,ez,col⟩ := allU g hg fg p (pfree _ hp)
    dsimp [g] at col
    split at col
    · exact different a ha p hp col
    · exact ‹z ≠ P p› (onlyP _ hp z hz ez col)
  have avoid (p) (hp : p ∈ B) (F G : V → V)
      (eF : ∀ x y, F x = F y → E x y) (eG : ∀ x y, G x = G y → E x y) (z : V) :
      ∃ r, ∃ w ∈ W r, c w = p ∧ F w ≠ F z ∧ G w ≠ G z := by
    have get (r) : ∃ w ∈ W r, c w = p := mem_image.mp (by rwa [uniform])
    choose X ww col using get
    have one (L : V → V) (eL : ∀ x y, L x = L y → E x y)
        (r s) (hr : L (X r) = L z) (hs : L (X s) = L z) : r = s := by
      have eq := only_color hc (inside _ (ww r)) (inside _ (ww s))
        (eL _ _ (hr.trans hs.symm)) ((col r).trans (col s).symm)
      exact apart (ww r) (show X r ∈ W s by rw [eq]; exact ww s)
    obtain ⟨r, f, g⟩ := avoid_two (fun l => F (X l) = F z) (fun l => G (X l) = G z)
      (one F eF) (one G eG)
    exact ⟨r, X r, ww r, col r, f, g⟩
  have away (p) (hp : p ∈ B) (same : P p = Q p) (r w) (hw : w ∈ W r) (cw : c w = p) :
      ¬ E u w ∧ ¬ E v w := by
    refine ⟨fun e => unmarked p hp same r ((onlyP p hp w (inside _ hw) e cw) ▸ hw), ?_⟩
    exact fun e => unmarked p hp same r (((onlyQ p hp w (inside _ hw) e cw).trans same.symm) ▸ hw)
  have ei (x y) (e : I x = I y) : E x y := (edges _ _).mpr (.inl e)
  have ej (x y) (e : J x = J y) : E x y := (edges _ _).mpr (.inr (.inl e))
  have ek (x y) (e : K x = K y) : E x y := (edges _ _).mpr (.inr (.inr e))
  have one (r w) (hw : w ∈ W r) (z) (hz : z ∈ W r) (h : c z = c w) : z = w :=
    only_color hc (inside _ hz) (inside _ hw) (ek _ _ ((label _ _ hz).trans (label _ _ hw).symm)) h
  obtain ⟨p,hp,same⟩ := common
  obtain ⟨q,hq,qp⟩ := exists_mem_ne (show 1 < B.card by omega) p
  by_cases fixedQ : P q = Q q
  · obtain ⟨r,w,hw,cw,ni,nj⟩ := avoid q hq I J ei ej (H a)
    have nw := away q hq fixedQ r w hw cw
    have ip : I (P p) = I v := by rw [same]; exact (qB p hp).2.1
    have jp := (pB p hp).2.1
    have kp (l) : K (P p) ≠ T l :=
      fun h => unmarked p hp same l ((rows l _).mpr ⟨(pB p hp).1,h⟩)
    have ph : ¬ E (P p) (H a) := by
      intro e
      obtain ⟨hh,hk,he⟩ := hA a ha
      rcases (edges _ _).mp e with k | k | k
      · exact disj a ha (he ▸ side _ hh (.inr (k.symm.trans ip)))
      · exact disj a ha (he ▸ side _ hh (.inl (k.symm.trans jp)))
      · exact disj p ((pB p hp).2.2 ▸ shade _ (pB p hp).1 (k.trans hk)) hp
    have pw : ¬ E (P p) w := by
      intro e
      rcases (edges _ _).mp e with k | k | k
      · exact nw.2 ((vq _ (inside _ hw)).mpr (.inl (k.symm.trans ip)))
      · exact nw.1 ((up _ (inside _ hw)).mpr (.inl (k.symm.trans jp)))
      · exact kp r (k.trans (label _ _ hw))
    have wh : ¬ E (H a) w := by
      intro e
      rcases (edges _ _).mp e with k | k | k
      · exact ni k.symm
      · exact nj k.symm
      · exact out r ((hA a ha).2.1.symm.trans (k.trans (label _ _ hw)))
    obtain ⟨g, rare, free, blocked⟩ := repaint sym inside stop hc fresh
      (fun z => z = P p ∨ z = H a ∨ z = w) (independent_three sym ph pw wh)
      (different a ha p hp).symm (pfree _ hp) (fun z hz e h => .inl (onlyP p hp z hz e h))
      (fun z hz e h => .inr (.inl (uniqV _ hz e _ (hA a ha).1
        ((vq _ (hA a ha).1).mpr (.inr (hA a ha).2.1)) (h.trans (hA a ha).2.2.symm))))
      (fun h => (afree a ha h).elim)
    obtain ⟨s, rs⟩ := (by decide : ∀ r : Fin 3, ∃ s, r ≠ s) r
    refine place_three blocked rs (different _ hb _ hq).symm (pfree _ hq) (afree _ hb)
      qp (different _ ha _ hq).symm (different _ hb _ hp) ba (pfree _ hp).symm (afree _ ha).symm
      (free r q (pfree _ hq) ?_) (free s b (afree _ hb) ?_) ?_
    · intro z hz eq
      exact .inr (.inr (one _ _ hw z hz (eq.trans cw.symm)))
    · exact fun z hz eq => (noA _ hb _ _ hz eq).elim
    · intro l lr _ z hz eq
      rcases rare _ _ hz eq with h | h | h
      · exact unmarked p hp same l (h ▸ hz)
      · exact off _ ha l (h ▸ hz)
      · exact lr (apart (show w ∈ W l from h ▸ hz) hw)
  · obtain ⟨r,w,hw,cw,ni,nk⟩ := avoid p hp I K ei ek (P q)
    have nw := away p hp same r w hw cw
    have qv : ¬ E v (P q) :=
      fun e => fixedQ (onlyQ q hq _ (pB q hq).1 e (pB q hq).2.2)
    have qw : ¬ E (P q) w := by
      intro e
      rcases (edges _ _).mp e with k | k | k
      · exact ni k.symm
      · exact nw.1 ((up _ (inside _ hw)).mpr (.inl (k.symm.trans (pB q hq).2.1)))
      · exact nk k.symm
    obtain ⟨g, _, free, blocked⟩ := repaint sym inside stop hc fresh
      (fun z => z = P q ∨ z = w) (independent_two sym qw) (pfree _ hq) (pfree _ hq)
      (fun z hz e h => .inl (onlyP q hq z hz e h))
      (fun z hz _ h => (fresh z hz h).elim) (by
        intro _ z h
        rcases h with h | h
        · exact h.symm ▸ qv
        · exact h.symm ▸ nw.2)
    obtain ⟨s, rs⟩ := (by decide : ∀ r : Fin 3, ∃ s, r ≠ s) r
    refine place_three blocked rs (different _ ha _ hp).symm (different _ hb _ hp).symm ba.symm
      qp.symm (pfree _ hp) (different _ ha _ hq) (afree _ ha) (different _ hb _ hq) (afree _ hb)
      (free r p (pfree _ hp) ?_) (free s a (afree _ ha) ?_) ?_
    · exact fun z hz eq => .inr (one _ _ hw z hz (eq.trans cw.symm))
    · exact fun z hz eq => (noA _ ha _ _ hz eq).elim
    · exact fun l _ _ => free l b (afree _ hb) (fun z hz eq => (noA _ hb _ _ hz eq).elim)
end Five

set_option maxHeartbeats 1800000 in
/-- The five-vertex obstruction is reducible whenever deleting all five
allows even a single coloring omitting a color. -/
lemma outside_six {V : Type} [DecidableEq V] (L : Fin 3 → V → V) (R : Finset V)
    (u v : V) (i j t : Fin 3) (T : Fin 3 → V) (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
    (inj : Function.Injective (fun z h => L h z))
    (cap : ∀ h x, (R.filter (fun z => L h z = L h x)).card ≤ 4)
    (hu : u ∈ R) (hv : v ∈ R) (uv : u ≠ v) (distinct : Function.Injective T)
    (si : ∀ z ∈ R, L i z = L i u → z = u) (sj : ∀ z ∈ R, L j z = L j v → z = v) :
    let E := fun x y => ∃ h, L h x = L h y
    let W := fun r => R.filter (fun w => L t w = T r)
    let O := (R.erase u).erase v
    (∀ r, u ∉ W r ∧ v ∉ W r) → (∀ r, (W r).card ≤ 3) →
    (∀ c : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ c u ∧ f r ≠ c v ∧ ∀ w ∈ W r, c w ≠ f r) → False) →
    ∀ c : V → Fin 6, (O : Set V).Pairwise (fun x y => E x y → c x ≠ c y) →
    ∀ d, ∃ z ∈ O, c z = d := by
  intro E W O out small block c hc d
  by_contra missing
  have fresh (z) (hz : z ∈ O) : c z ≠ d := fun e => missing ⟨z, hz, e⟩
  have sym (x y) : E x y → E y x := by rintro ⟨h,e⟩; exact ⟨h,e.symm⟩
  have first := deletion_six L R u v i j t T ij ti tj cap hu hv uv distinct si out small block
  have second := deletion_six L R v u j i t T ij.symm tj ti cap hv hu uv.symm distinct sj
    (fun r => ⟨(out r).2,(out r).1⟩) small
    (fun g hg f hf ok => block g hg f hf (fun r => ⟨(ok r).2.1,(ok r).1,(ok r).2.2⟩))
  have allU (g : V → Fin 6) (hg : (O : Set V).Pairwise (fun x y => E x y → g x ≠ g y))
      (fg : ∀ z ∈ O, g z ≠ d) : ∀ p, p ≠ d → ∃ z ∈ O, E u z ∧ g z = p := by
    have swap : O = (R.erase v).erase u := erase_right_comm
    rw [swap] at hg fg ⊢
    exact all_neighbors sym u second hg fg
  have allV : ∀ p, p ≠ d → ∃ z ∈ O, E v z ∧ c z = p :=
    all_neighbors sym v first hc fresh
  have edges (x y) : E x y ↔ L i x = L i y ∨ L j x = L j y ∨ L t x = L t y := by
    constructor
    · rintro ⟨h,e⟩
      rcases (show h = i ∨ h = j ∨ h = t by omega) with rfl|rfl|rfl
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
    · rintro (e|e|e)
      · exact ⟨i,e⟩
      · exact ⟨j,e⟩
      · exact ⟨t,e⟩
  have unique (x y) (ei : L i x = L i y) (ej : L j x = L j y) (et : L t x = L t y) :
      x = y := by
    apply inj
    funext h
    rcases (show h = i ∨ h = j ∨ h = t by omega) with rfl|rfl|rfl <;> assumption
  have rest (z) (hz : z ∈ O) : z ∈ R := mem_of_mem_erase (mem_of_mem_erase hz)
  have rows (r w) : w ∈ W r ↔ w ∈ O ∧ L t w = T r := by
    refine ⟨fun h => ⟨?_,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨rest _ h.1,h.2⟩⟩
    exact mem_erase.mpr ⟨fun e => (out r).2 (e ▸ h), mem_erase.mpr
      ⟨fun e => (out r).1 (e ▸ h), (mem_filter.mp h).1⟩⟩
  have ot (r) : L t u ≠ T r := fun e => (out r).1 (mem_filter.mpr ⟨hu,e⟩)
  have ov (r) : L t v ≠ T r := fun e => (out r).2 (mem_filter.mpr ⟨hv,e⟩)
  have apart {r s w} (a : w ∈ W r) (b : w ∈ W s) : r = s :=
    distinct ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have up (z) (hz : z ∈ O) : E u z ↔ L j z = L j u ∨ L t z = L t u := by
    have ne : L i z ≠ L i u := fun e =>
      (mem_erase.mp (mem_of_mem_erase hz)).1 (si z (rest _ hz) e)
    rw [edges, or_iff_right ne.symm]
    exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
  have vq' (z) (hz : z ∈ O) : E v z ↔ L i z = L i v ∨ L t z = L t v := by
    have ne : L j z ≠ L j v := fun e => (mem_erase.mp hz).1 (sj z (rest _ hz) e)
    rw [edges, or_iff_right ne.symm]
    exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
  let U := O.filter (fun z => L j z = L j u)
  let V' := O.filter (fun z => L i z = L i v)
  have sideBound (h y) (hy : y ∈ R) (omitY : y ∉ O) :
      (O.filter (fun z => L h z = L h y)).card ≤ 3 := by
    have sub : O.filter (fun z => L h z = L h y) ⊆
        (R.filter (fun z => L h z = L h y)).erase y := by
      intro z hz
      obtain ⟨zo,eq⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨fun e => omitY (e ▸ zo),mem_filter.mpr ⟨rest z zo,eq⟩⟩
    have bd := card_le_card sub
    have ym : y ∈ R.filter (fun z => L h z = L h y) := mem_filter.mpr ⟨hy,rfl⟩
    rw [card_erase_of_mem ym] at bd
    have := cap h y
    omega
  have bu : U.card ≤ 3 := sideBound j u hu (by simp [O])
  have bv : V'.card ≤ 3 := sideBound i v hv (by simp [O])
  have stop (g : V → Fin 6) (hg : (O : Set V).Pairwise (fun x y => E x y → g x ≠ g y))
      (p q) (pq : E u v → p ≠ q) (gp : ∀ z ∈ O, E u z → g z ≠ p)
      (gq : ∀ z ∈ O, E v z → g z ≠ q) :=
    add_tips sym uv (show O = (R.erase u).erase v from rfl) out block hg pq gp gq
  have meet : E u v := by
    apply tips_meet sym bu bv small apart _ _ stop hc fresh
    · intro r w hw e
      obtain ⟨ho,k⟩ := (rows r w).mp hw
      exact mem_filter.mpr ⟨ho, ((up w ho).mp e).resolve_right (fun l => ot r (l.symm.trans k))⟩
    · intro r w hw e
      obtain ⟨ho,k⟩ := (rows r w).mp hw
      exact mem_filter.mpr ⟨ho, ((vq' w ho).mp e).resolve_right (fun l => ov r (l.symm.trans k))⟩
  have same : L t v = L t u := by
    rcases (edges _ _).mp meet with h|h|h
    · exact (uv (si v hv h.symm).symm).elim
    · exact (uv (sj u hu h)).elim
    · exact h.symm
  have vq (z) (hz : z ∈ O) : E v z ↔ L i z = L i v ∨ L t z = L t u := by
    rw [vq' z hz, same]
  let D := O.filter (fun z => L t z = L t u)
  have bd : D.card ≤ 2 := by
    let F := R.filter (fun z => L t z = L t u)
    have sub : D ⊆ (F.erase u).erase v := by
      intro z h
      obtain ⟨zo,e⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨(mem_erase.mp zo).1,mem_erase.mpr
        ⟨(mem_erase.mp (mem_of_mem_erase zo)).1,mem_filter.mpr ⟨rest _ zo,e⟩⟩⟩
    have bound := card_le_card sub
    have vm : v ∈ F.erase u := mem_erase.mpr ⟨uv.symm,mem_filter.mpr ⟨hv,same⟩⟩
    have um : u ∈ F := mem_filter.mpr ⟨hu,rfl⟩
    rw [card_erase_of_mem vm, card_erase_of_mem um] at bound
    have : F.card ≤ 4 := cap t u
    omega
  have affU (z) (hz : z ∈ O) : E u z ↔ z ∈ D ∪ U := by
    simp only [up z hz,D,U,mem_union,mem_filter,hz,true_and,or_comm]
  have affV (z) (hz : z ∈ O) : E v z ↔ z ∈ D ∪ V' := by
    simp only [vq z hz,D,V',mem_union,mem_filter,hz,true_and,or_comm]
  obtain ⟨two,three,eqU,uniqU⟩ := side_palette bd bu
    (union_subset (filter_subset _ _) (filter_subset _ _)) affU fresh (allU c hc fresh)
  obtain ⟨_,_,eqV,uniqV⟩ := side_palette bd bv
    (union_subset (filter_subset _ _) (filter_subset _ _)) affV fresh allV
  let A := D.image c
  let B := U.image c
  have eq : V'.image c = B := eqV.trans eqU.symm
  have disj (a) (ha : a ∈ A) : a ∉ B := by
    intro h
    exact (mem_sdiff.mp (eqU ▸ (show a ∈ U.image c from h) :
      a ∈ univ.erase d \ D.image c)).2 ha
  have cover : A ∪ B = univ.erase d := by
    ext a
    rw [mem_union]
    change a ∈ A ∨ a ∈ U.image c ↔ _
    rw [eqU, mem_sdiff]
    by_cases ha : a ∈ A
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      exact iff_of_true (.inl (mem_image_of_mem _ hz))
        (mem_erase.mpr ⟨fresh _ (mem_filter.mp hz).1,mem_univ _⟩)
    · exact ⟨fun h => (h.resolve_left ha).1, fun h => .inr ⟨h,ha⟩⟩
  have shade (z) (hz : z ∈ O) (e : L t z = L t u) : c z ∈ A :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hz,e⟩)
  have side (z) (hz : z ∈ O) (e : L j z = L j u ∨ L i z = L i v) : c z ∈ B := by
    rcases e with e|e
    · exact mem_image_of_mem _ (mem_filter.mpr ⟨hz,e⟩)
    · rw [← eq]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hz,e⟩)
  let _ : Nonempty V := ⟨u⟩
  have rep (h y) (C : Finset (Fin 6)) (eqC : (O.filter (fun z => L h z = L h y)).image c = C)
      (p) (hp : p ∈ C) : ∃ z, z ∈ O ∧ L h z = L h y ∧ c z = p := by
    rw [← eqC] at hp
    obtain ⟨z,hz,col⟩ := mem_image.mp hp
    exact ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2,col⟩
  choose! H hO hK hC using rep t u A rfl
  choose! P pO pJ pC using rep j u B rfl
  choose! Q qO qI qC using rep i v B eq
  have hA (a) (ha : a ∈ A) := And.intro (hO a ha) (And.intro (hK a ha) (hC a ha))
  have pB (p) (hp : p ∈ B) := And.intro (pO p hp) (And.intro (pJ p hp) (pC p hp))
  have qB (p) (hp : p ∈ B) := And.intro (qO p hp) (And.intro (qI p hp) (qC p hp))
  have uniform := uniform_rows edges distinct rows ot up vq unique small
    (fun g hg p q pq => stop g hg p q (fun _ => pq)) hc fresh two three disj shade side
    uniqU uniqV hA pB qB cover
  exact no_uniform edges distinct rows ot up vq (fun g hg p q pq => stop g hg p q (fun _ => pq))
    hc fresh two three disj shade side uniqU uniqV hA pB qB allU uniform

/-- Three nonempty lists with a union of size at least three admit a
transversal unless two of the lists are the same singleton. -/
lemma hall_three (A : Fin 3 → Finset (Fin 6)) (pos : ∀ r, (A r).Nonempty)
    (wide : 3 ≤ (univ.biUnion A).card)
    (block : ∀ f : Fin 3 → Fin 6, Function.Injective f → (∀ r, f r ∈ A r) → False) :
    ∃ r s, r ≠ s ∧ ∃ a, A r = {a} ∧ A s = {a} := by
  by_contra miss
  have hall (B : Finset (Fin 3)) : B.card ≤ (B.biUnion A).card := by
    by_cases h : B = univ
    · subst B
      simpa using wide
    have bd := card_lt_card (ssubset_univ_iff.mpr h)
    rw [card_univ, Fintype.card_fin] at bd
    by_cases e : B = ∅
    · simp [e]
    obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr e
    have sub (s) (hs : s ∈ B) : A s ⊆ B.biUnion A :=
      fun _ hc => mem_biUnion.mpr ⟨s,hs,hc⟩
    have lower := card_pos.mpr (pos r) |>.trans_le (card_le_card (sub r hr))
    by_contra! bad
    obtain ⟨s,hs,sr⟩ := exists_mem_ne (show 1 < B.card by omega) r
    obtain ⟨a,ea⟩ := card_eq_one.mp (show (B.biUnion A).card = 1 by omega)
    have sing (x) (hx : x ∈ B) : A x = {a} := by
      rw [← ea]
      exact eq_of_subset_of_card_le (sub x hx)
        (by have := card_pos.mpr (pos x); omega)
    exact miss ⟨s,r,sr,a,sing _ hs,sing _ hr⟩
  obtain ⟨f,hf,ok⟩ := (all_card_le_biUnion_card_iff_exists_injective A).mp hall
  exact block f hf ok

section Lock
variable {V : Type} {R : Finset V} {W : Fin 3 → Finset V} {E : V → V → Prop}
    {u v : V} {c : V → Fin 6}

/-- A singleton list forces both tip colors to be different and the
row to contain precisely the other three colors. -/
lemma singleton_row {A : Finset (Fin 6)} (size : A.card ≤ 3) {p q a : Fin 6}
    (sing : ({p,q} ∪ A)ᶜ = {a}) :
    p ≠ q ∧ a ≠ p ∧ a ≠ q ∧ A = ({a,p,q} : Finset (Fin 6))ᶜ := by
  have miss : a ∉ ({p,q} ∪ A : Finset (Fin 6)) := mem_compl.mp (by rw [sing]; simp)
  simp only [mem_union, mem_insert, mem_singleton, not_or] at miss
  have enough : 5 ≤ ({p,q} ∪ A : Finset (Fin 6)).card := by
    have h := congrArg card sing
    rw [card_compl,Fintype.card_fin,card_singleton] at h
    omega
  have pq : p ≠ q := by
    intro e
    subst p
    have bd := enough.trans (card_union_le _ _)
    simp only [insert_eq_of_mem (mem_singleton_self q),card_singleton] at bd
    omega
  obtain ⟨⟨ap,aq⟩,_⟩ := miss
  have sz : (({a,p,q} : Finset (Fin 6))ᶜ).card = 3 := by simp [card_compl,ap,aq,pq]
  refine ⟨pq, ap, aq, (eq_of_subset_of_card_le ?_ (size.trans sz.ge)).symm⟩
  intro b hb
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at hb
  by_contra no
  have h : b ∈ ({p,q} ∪ A : Finset (Fin 6))ᶜ := by
    simp [hb.2.1,hb.2.2,no]
  rw [sing] at h
  exact hb.1 (mem_singleton.mp h)

/-- In a row where changing the color of a single entry suffices to
extend, every entry must see every color, counting its own loop. -/
lemma frozen [DecidableEq V] (sym : ∀ x y, E x y → E y x)
    (inside : ∀ r, W r ⊆ R)
    (clique : ∀ r, ∀ x ∈ W r, ∀ y ∈ W r, E x y)
    (apart : ∀ {r s w}, w ∈ W r → w ∈ W s → r = s)
    (out : ∀ r, u ∉ W r ∧ v ∉ W r)
    (block : ∀ g : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → g x ≠ g y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ g u ∧ f r ≠ g v ∧ ∀ w ∈ W r, g w ≠ f r) → False)
    (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    {r s : Fin 3} (rs : r ≠ s) {a b : Fin 6} (ab : a ≠ b)
    (au : a ≠ c u) (av : a ≠ c v) (bu : b ≠ c u) (bv : b ≠ c v)
    (second : ∀ y ∈ W s, c y ≠ a)
    (last : ∀ t, t ≠ r → t ≠ s → ∀ z ∈ W t, c z ≠ b)
    {x : V} (hx : x ∈ W r) (pa : c x ≠ a) (pb : c x ≠ b) (pu : c x ≠ c u) (pv : c x ≠ c v)
    (d : Fin 6) : ∃ z ∈ R, E x z ∧ c z = d := by
  by_contra no
  have fresh (z) (hz : z ∈ R) (e : E x z) : c z ≠ d := fun h => no ⟨z, hz, e, h⟩
  have pd := fresh x (inside _ hx) (clique _ _ hx _ hx)
  let g (z) := if z = x then d else c z
  have hg := paint sym hc d (fun z => z = x) (fun _ _ _ _ h k _ => h.trans k.symm)
    (by rintro _ _ rfl; exact fresh)
  have gu : g u = c u := if_neg (fun e : u = x => (out r).1 (e.symm ▸ hx))
  have gv : g v = c v := if_neg (fun e : v = x => (out r).2 (e.symm ▸ hx))
  apply place_three (c := g) (block g hg) rs pa pb ab
  · rwa [gu]
  · rwa [gv]
  · rwa [gu]
  · rwa [gv]
  · rwa [gu]
  · rwa [gv]
  · intro w hw
    dsimp [g]
    split
    · exact pd.symm
    · exact hc (inside _ hw) (inside _ hx) ‹w ≠ x› (clique _ _ hw _ hx)
  · intro w hw
    have n : w ≠ x := fun e => rs (apart hx (e ▸ hw))
    simpa only [g,if_neg n] using second w hw
  · intro t tr ts w hw
    have n : w ≠ x := fun e => tr (apart (show x ∈ W t from e ▸ hw) hx)
    simpa only [g,if_neg n] using last t tr ts w hw

set_option maxHeartbeats 1100000 in
/-- Whenever the total list has size three or more, a failure to extend
forces a pair of full rows. Each of the six entries is frozen. For each
of their three colors there are alternating paths between the rows and
from each row to both tips, all in the graph outside the triangle. -/
lemma wide_lock [DecidableEq V] (sym : ∀ x y, E x y → E y x)
    (inside : ∀ r, W r ⊆ R)
    (clique : ∀ r, ∀ x ∈ W r, ∀ y ∈ W r, E x y)
    (apart : ∀ {r s w}, w ∈ W r → w ∈ W s → r = s)
    (out : ∀ r, u ∉ W r ∧ v ∉ W r)
    (small : ∀ r, (W r).card ≤ 3)
    (block : ∀ g : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → g x ≠ g y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ g u ∧ f r ≠ g v ∧ ∀ w ∈ W r, g w ≠ f r) → False)
    (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y)) :
    let A := fun r => ({c u,c v} ∪ (W r).image c)ᶜ
    let C := fun a p => Relation.ReflTransGen (fun z w => z ∈ R ∧ w ∈ R ∧ E z w ∧
      (c z = a ∨ c z = p) ∧ (c w = a ∨ c w = p))
    3 ≤ (univ.biUnion A).card →
    ∃ r s, r ≠ s ∧ ∃ a, c u ≠ c v ∧ a ≠ c u ∧ a ≠ c v ∧
      let D := ({a,c u,c v} : Finset (Fin 6))ᶜ
      (W r).image c = D ∧ (W s).image c = D ∧
      ∀ p ∈ D, ∃ x ∈ W r, ∃ y ∈ W s, c x = p ∧ c y = p ∧ C a p x y ∧
        ∀ z ∈ ({x,y} : Finset V), C (c u) p z u ∧ C (c v) p z v ∧
          ∀ d, ∃ w ∈ R, E z w ∧ c w = d := by
  intro A C wide
  have mem (r a) : a ∈ A r ↔ a ≠ c u ∧ a ≠ c v ∧ ∀ w ∈ W r, c w ≠ a := by
    simp [A]
  have pos (r) : (A r).Nonempty := by
    obtain ⟨a,h⟩ := option_exists _ (small r) c (c u) (c v)
    exact ⟨a,(mem r a).mpr h⟩
  obtain ⟨r,s,rs,a,ar,as'⟩ := hall_three A pos wide
    (fun f hf h => block c hc f hf (fun l => (mem _ _).mp (h l)))
  obtain ⟨uv,au,av,dr⟩ := singleton_row (card_image_le.trans (small r)) ar
  obtain ⟨_,_,_,ds⟩ := singleton_row (card_image_le.trans (small s)) as'
  have fr := ((mem r a).mp (by simp [ar])).2.2
  have fs := ((mem s a).mp (by simp [as'])).2.2
  refine ⟨r,s,rs,a,uv,au,av,dr,ds,?_⟩
  intro p hp
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at hp
  obtain ⟨pa,pu,pv⟩ := hp
  obtain ⟨b,hb,ne⟩ := exists_mem_notMem_of_card_lt_card (card_le_two.trans_lt
    (show 2 < (univ.biUnion A).card from wide) : ({a,p} : Finset (Fin 6)).card < _)
  simp only [mem_insert,mem_singleton,not_or] at ne
  obtain ⟨ba,bp⟩ := ne
  obtain ⟨t,_,bt⟩ := mem_biUnion.mp hb
  have tr : t ≠ r := by rintro rfl; rw [ar] at bt; exact ba (mem_singleton.mp bt)
  have ts : t ≠ s := by rintro rfl; rw [as'] at bt; exact ba (mem_singleton.mp bt)
  obtain ⟨bu,bv,ft⟩ := (mem _ _).mp bt
  have last (l : Fin 3) (lr : l ≠ r) (ls : l ≠ s) : ∀ w ∈ W l, c w ≠ b := by
    have : l = t := by omega
    exact this.symm ▸ ft
  obtain ⟨x,hx,y,hy,cx,cy,path⟩ := pair_chain sym block hc rs (Ne.symm ba) au av bu bv fr fs last
    p pa (Ne.symm bp) pu pv
  have ends (i j) (ij : i ≠ j) (di : (W i).image c = ({a,c u,c v} : Finset (Fin 6))ᶜ)
      (second : ∀ w ∈ W j, c w ≠ a)
      (third : ∀ k, k ≠ i → k ≠ j → ∀ w ∈ W k, c w ≠ b)
      (z) (hz : z ∈ W i) (cz : c z = p) :
      C (c u) p z u ∧ C (c v) p z v ∧ ∀ d, ∃ w ∈ R, E z w ∧ c w = d := by
    have no (w) (hw : w ∈ W i) : c w ≠ c u ∧ c w ≠ c v := by
      have h := mem_image_of_mem c hw
      rw [di] at h
      simp only [mem_compl,mem_insert,mem_singleton,not_or] at h
      exact h.2
    obtain ⟨z₁,h₁,c₁,p₁⟩ := anchor_chain sym block hc ij (Ne.symm ba) au av bu bv uv
      (fun w h => (no w h).1) second third p pa (Ne.symm bp) pu pv
    obtain ⟨z₂,h₂,c₂,p₂⟩ := anchor_chain (u := v) (v := u) sym
      (fun g hg f hf ok => block g hg f hf (fun l => ⟨(ok l).2.1,(ok l).1,(ok l).2.2⟩))
      hc ij (Ne.symm ba) av au bv bu uv.symm (fun w h => (no w h).2) second third p pa (Ne.symm bp) pv pu
    have e₁ := only_color hc (inside _ h₁) (inside _ hz) (clique _ _ h₁ _ hz) (c₁.trans cz.symm)
    have e₂ := only_color hc (inside _ h₂) (inside _ hz) (clique _ _ h₂ _ hz) (c₂.trans cz.symm)
    refine ⟨e₁ ▸ p₁,e₂ ▸ p₂,?_⟩
    exact frozen sym inside clique apart out block hc ij (Ne.symm ba) au av bu bv second third hz
      (by rwa [cz]) (by rw [cz]; exact (Ne.symm bp)) (by rwa [cz]) (by rwa [cz])
  refine ⟨x,hx,y,hy,cx,cy,path,?_⟩
  intro z hz
  rcases mem_insert.mp hz with eq | h
  · subst z
    exact ends _ _ rs dr fs last _ hx cx
  · have eq := mem_singleton.mp h
    subst z
    exact ends _ _ rs.symm ds fr (fun k ks kr => last k kr ks) _ hy cy
end Lock

set_option maxHeartbeats 900000 in
/-- For each choice of a row to omit, take a coloring realizing the other
two rows. Every unused color has a frozen representative in the omitted
row. Whenever a request can be transferred there, the corresponding
alternating path already exists outside the triangle. -/
lemma two_lock {V : Type} [DecidableEq V] {R : Finset V} {W : Fin 3 → Finset V}
    {E : V → V → Prop} {u v : V}
    (sym : ∀ x y, E x y → E y x)
    (inside : ∀ r, W r ⊆ R)
    (clique : ∀ r, ∀ x ∈ W r, ∀ y ∈ W r, E x y)
    (apart : ∀ {r s w}, w ∈ W r → w ∈ W s → r = s)
    (out : ∀ r, u ∉ W r ∧ v ∉ W r)
    (block : ∀ g : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → g x ≠ g y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ g u ∧ f r ≠ g v ∧ ∀ w ∈ W r, g w ≠ f r) → False)
    (pairs : ∀ s t, s ≠ t → ∃ c : V → Fin 6,
      (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) ∧
      ∃ a b, a ≠ b ∧ (a ≠ c u ∧ a ≠ c v ∧ ∀ w ∈ W s, c w ≠ a) ∧
        (b ≠ c u ∧ b ≠ c v ∧ ∀ w ∈ W t, c w ≠ b)) :
    let A := fun (c : V → Fin 6) r => ({c u,c v} ∪ (W r).image c)ᶜ
    ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      ∃ c : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y) ∧
        ∃ a b, a ≠ b ∧ a ∈ A c s ∧ b ∈ A c t ∧
        let C := fun q p => Relation.ReflTransGen (fun z w => z ∈ R ∧ w ∈ R ∧ E z w ∧
          (c z = q ∨ c z = p) ∧ (c w = q ∨ c w = p))
        ∀ p : Fin 6, p ∉ ({a,b,c u,c v} : Finset (Fin 6)) →
          ∃ x ∈ W r, c x = p ∧ (∀ d, ∃ w ∈ R, E x w ∧ c w = d) ∧
            (a ∈ A c r → ∃ y ∈ W s, c y = p ∧ C a p x y) ∧
            (b ∈ A c r → ∃ y ∈ W t, c y = p ∧ C b p x y) ∧
            (c u ≠ c v → ∀ z ∈ ({u,v} : Finset V), c z ∉ (W r).image c → C (c z) p x z) := by
  intro A r s t rs rt st
  obtain ⟨c,hc,a,b,ab,⟨au,av,fs⟩,bu,bv,ft⟩ := pairs s t st
  have mem (l d) : d ∈ A c l ↔ d ≠ c u ∧ d ≠ c v ∧ ∀ w ∈ W l, c w ≠ d := by simp [A]
  refine ⟨c,hc,a,b,ab,(mem _ _).mpr ⟨au,av,fs⟩,(mem _ _).mpr ⟨bu,bv,ft⟩,?_⟩
  intro C p hp
  simp only [mem_insert,mem_singleton,not_or] at hp
  obtain ⟨pa,pb,pu,pv⟩ := hp
  have last (l : Fin 3) (lr : l ≠ r) (ls : l ≠ s) : ∀ w ∈ W l, c w ≠ b := by
    have : l = t := by omega
    exact this.symm ▸ ft
  have first (l : Fin 3) (lr : l ≠ r) (lt : l ≠ t) : ∀ w ∈ W l, c w ≠ a := by
    have : l = s := by omega
    exact this.symm ▸ fs
  have present : ∃ x ∈ W r, c x = p := by
    by_contra miss
    exact place_three (block c hc) rs pa pb ab pu pv au av bu bv
      (fun x hx h => miss ⟨x,hx,h⟩) fs last
  obtain ⟨x,hx,cx⟩ := present
  have one (z) (hz : z ∈ W r) (cz : c z = p) : z = x :=
    only_color hc (inside _ hz) (inside _ hx) (clique _ _ hz _ hx) (cz.trans cx.symm)
  refine ⟨x,hx,cx,frozen sym inside clique apart out block hc rs ab au av bu bv fs last hx
    (by rwa [cx]) (by rwa [cx]) (by rwa [cx]) (by rwa [cx]),?_,?_,?_⟩
  · intro h
    obtain ⟨z,hz,y,hy,cz,cy,path⟩ := pair_chain sym block hc rs ab au av bu bv
      ((mem _ _).mp h).2.2 fs last p pa pb pu pv
    exact ⟨y,hy,cy,one z hz cz ▸ path⟩
  · intro h
    obtain ⟨z,hz,y,hy,cz,cy,path⟩ := pair_chain sym block hc rt ab.symm bu bv au av
      ((mem _ _).mp h).2.2 ft first p pb pa pu pv
    exact ⟨y,hy,cy,one z hz cz ▸ path⟩
  · intro uv z hz miss
    have no (w) (hw : w ∈ W r) : c w ≠ c z := fun h => miss (mem_image.mpr ⟨w,hw,h⟩)
    rcases mem_insert.mp hz with h|h
    · subst z
      obtain ⟨y,hy,cy,path⟩ := anchor_chain sym block hc rs ab au av bu bv uv no fs last p pa pb pu pv
      exact one y hy cy ▸ path
    · have h' := mem_singleton.mp h
      subst z
      obtain ⟨y,hy,cy,path⟩ := anchor_chain (u := v) (v := u) sym
        (fun g hg f hf ok => block g hg f hf (fun k => ⟨(ok k).2.1,(ok k).1,(ok k).2.2⟩))
        hc rs ab av au bv bu uv.symm no fs last p pa pb pv pu
      exact one y hy cy ▸ path

set_option maxHeartbeats 700000 in
/-- If the tips agree in any coloring, all nine row entries are frozen,
and each row carries the same three colors. -/
lemma equal_tips {V : Type} [DecidableEq V] {R : Finset V} {W : Fin 3 → Finset V}
    {E : V → V → Prop} {u v : V}
    (sym : ∀ x y, E x y → E y x)
    (inside : ∀ r, W r ⊆ R)
    (clique : ∀ r, ∀ x ∈ W r, ∀ y ∈ W r, E x y)
    (apart : ∀ {r s w}, w ∈ W r → w ∈ W s → r = s)
    (out : ∀ r, u ∉ W r ∧ v ∉ W r)
    (small : ∀ r, (W r).card ≤ 3)
    (block : ∀ g : V → Fin 6, (R : Set V).Pairwise (fun x y => E x y → g x ≠ g y) →
      ∀ f : Fin 3 → Fin 6, Function.Injective f →
       (∀ r, f r ≠ g u ∧ f r ≠ g v ∧ ∀ w ∈ W r, g w ≠ f r) → False)
    (c : V → Fin 6) (hc : (R : Set V).Pairwise (fun x y => E x y → c x ≠ c y))
    (uv : c u = c v) :
    ∃ B : Finset (Fin 6), B.card = 3 ∧ c u ∉ B ∧ ∀ r, (W r).image c = B ∧
      ∀ x ∈ W r, ∀ d, ∃ z ∈ R, E x z ∧ c z = d := by
  let A (r) := ({c u,c v} ∪ (W r).image c)ᶜ
  let D := univ.biUnion A
  have few : D.card ≤ 2 := by
    by_contra! h
    obtain ⟨_,_,_,_,ne,_⟩ := wide_lock sym inside clique apart out small block hc h
    exact ne uv
  have eq (r) : (W r).image c = (insert (c u) D)ᶜ := by
    have sub : (insert (c u) D)ᶜ ⊆ (W r).image c := by
      intro p hp
      simp only [mem_compl,mem_insert,not_or] at hp
      by_contra no
      apply hp.2
      refine mem_biUnion.mpr ⟨r,mem_univ _,?_⟩
      simp [A, ← uv, hp.1, no]
    have cost := card_insert_le (c u) D
    have large : 3 ≤ ((insert (c u) D)ᶜ).card := by rw [card_compl,Fintype.card_fin]; omega
    exact (eq_of_subset_of_card_le sub ((card_image_le.trans (small r)).trans large)).symm
  let B := (insert (c u) D)ᶜ
  have size : B.card = 3 := by
    have cost := card_insert_le (c u) D
    have bd : B.card ≤ 3 := by rw [show B = _ from (eq 0).symm]; exact card_image_le.trans (small 0)
    have large : 3 ≤ B.card := by dsimp [B]; rw [card_compl,Fintype.card_fin]; omega
    exact le_antisymm bd large
  have off : c u ∉ B := by simp [B]
  obtain ⟨a,_,na⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert (c u) B).card < univ.card by
      apply (card_insert_le _ _).trans_lt
      simp [size])
  obtain ⟨b,_,nb⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert a (insert (c u) B)).card < univ.card by
      apply (card_insert_le _ _).trans_lt
      have := card_insert_le (c u) B
      rw [card_univ,Fintype.card_fin]
      omega)
  simp only [mem_insert,not_or] at na nb
  have member (r x) (hx : x ∈ W r) : c x ∈ B := by
    rw [show B = _ from (eq r).symm]
    exact mem_image_of_mem _ hx
  refine ⟨B,size,off,fun r => ⟨eq r,?_⟩⟩
  intro x hx
  obtain ⟨s,rs⟩ := (by decide : ∀ r : Fin 3, ∃ s, r ≠ s) r
  have pU : c x ≠ c u := fun h => off (h ▸ member r x hx)
  exact frozen sym inside clique apart out block hc rs (Ne.symm nb.1) na.1 (by rw [← uv]; exact na.1)
    nb.2.1 (by rw [← uv]; exact nb.2.1)
    (fun w hw h => na.2 (h ▸ member _ _ hw)) (fun _ _ _ w hw h => nb.2.2 (h ▸ member _ _ hw))
    hx (fun h => na.2 (h ▸ member _ _ hx)) (fun h => nb.2.2 (h ▸ member _ _ hx)) pU (by rwa [← uv])

end TripleOverlap

open Finset

/-- Enlarge the union of the available lists to at least three colors.
The three witnesses for pairs of rows may use different colorings. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (L : Fin 3 → V → V) (R : Finset V)
    (u v : V) (i j t : Fin 3) (T : Fin 3 → V),
    i ≠ j → t ≠ i → t ≠ j → Function.Injective (fun x h => L h x) →
    (∀ h y, (R.filter (fun w => L h w = L h y)).card ≤ 4) →
    u ∈ R → v ∈ R → u ≠ v → Function.Injective T →
    (∀ w ∈ R, L i w = L i u → w = u) → (∀ w ∈ R, L j w = L j v → w = v) →
    let W := fun r => R.filter (fun w => L t w = T r)
    let E := fun x y => ∃ h, L h x = L h y
    let P := fun (S : Finset V) (c : V → Fin 6) =>
      (S : Set V).Pairwise (fun x y => E x y → c x ≠ c y)
    let A := fun (c : V → Fin 6) r => ({c u,c v} ∪ (W r).image c)ᶜ
    let O := (R.erase u).erase v
    (∀ r, u ∉ W r ∧ v ∉ W r) → (∀ r, 2 ≤ (W r).card ∧ (W r).card ≤ 3) →
    (∀ g, P O g → ∀ d, ∃ z ∈ O, g z = d) →
    (∀ z ∈ R, ∃ c, P (R.erase z) c ∧ ∃ f : Fin 3 → Fin 6, Function.Injective f ∧
      ∀ r, ∀ w ∈ R.erase z, (w = u ∨ w = v ∨ w ∈ W r) → f r ≠ c w) →
    (∀ c, P R c → c u = c v → ∃ B : Finset (Fin 6), B.card = 3 ∧ c u ∉ B ∧
      ∀ r, (W r).image c = B ∧ ∀ x ∈ W r, ∀ d, ∃ z ∈ R, E x z ∧ c z = d) →
    (∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      ∃ c, P R c ∧ ∃ a b, a ≠ b ∧ a ∈ A c s ∧ b ∈ A c t ∧
        let C := fun q p => Relation.ReflTransGen (fun z w => z ∈ R ∧ w ∈ R ∧ E z w ∧
          (c z = q ∨ c z = p) ∧ (c w = q ∨ c w = p))
        ∀ p : Fin 6, p ∉ ({a,b,c u,c v} : Finset (Fin 6)) →
          ∃ x ∈ W r, c x = p ∧ (∀ d, ∃ w ∈ R, E x w ∧ c w = d) ∧
            (a ∈ A c r → ∃ y ∈ W s, c y = p ∧ C a p x y) ∧
            (b ∈ A c r → ∃ y ∈ W t, c y = p ∧ C b p x y) ∧
            (c u ≠ c v → ∀ z ∈ ({u,v} : Finset V), c z ∉ (W r).image c → C (c z) p x z)) →
    (∀ c, P R c → ∀ d, d ≠ c u → d ≠ c v →
      (∀ r, ∀ y ∈ W r, c y ≠ d ∧ ∀ z ∈ R, E y z → c z ≠ d) →
      (∀ r, ∀ y ∈ W r, ∀ z ∈ R, E y z → (c z = c u ∨ c z = c v) →
        ∀ w ∈ R, E z w → c w ≠ d) → False) →
    ∃ c, P R c ∧ 3 ≤ (univ.biUnion (A c)).card

/-- Keeping at least three available colors overall, find a coloring
without a pair of identical full rows satisfying all the frozen-entry
and alternating-path conditions. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (L : Fin 3 → V → V) (R : Finset V)
    (u v : V) (i j t : Fin 3) (T : Fin 3 → V),
    i ≠ j → t ≠ i → t ≠ j → Function.Injective (fun x h => L h x) →
    (∀ h y, (R.filter (fun w => L h w = L h y)).card ≤ 4) →
    u ∈ R → v ∈ R → u ≠ v → Function.Injective T →
    (∀ w ∈ R, L i w = L i u → w = u) → (∀ w ∈ R, L j w = L j v → w = v) →
    let W := fun r => R.filter (fun w => L t w = T r)
    let E := fun x y => ∃ h, L h x = L h y
    let P := fun (S : Finset V) (c : V → Fin 6) =>
      (S : Set V).Pairwise (fun x y => E x y → c x ≠ c y)
    let A := fun (c : V → Fin 6) r => ({c u,c v} ∪ (W r).image c)ᶜ
    let O := (R.erase u).erase v
    (∀ r, u ∉ W r ∧ v ∉ W r) → (∀ r, 2 ≤ (W r).card ∧ (W r).card ≤ 3) →
    (∀ g, P O g → ∀ d, ∃ z ∈ O, g z = d) →
    (∀ z ∈ R, ∃ c, P (R.erase z) c ∧ ∃ f : Fin 3 → Fin 6, Function.Injective f ∧
      ∀ r, ∀ w ∈ R.erase z, (w = u ∨ w = v ∨ w ∈ W r) → f r ≠ c w) →
    (∀ c, P R c → c u = c v → ∃ B : Finset (Fin 6), B.card = 3 ∧ c u ∉ B ∧
      ∀ r, (W r).image c = B ∧ ∀ x ∈ W r, ∀ d, ∃ z ∈ R, E x z ∧ c z = d) →
    (∀ r s, r ≠ s → ∃ c, P R c ∧ ∃ a b, a ≠ b ∧ a ∈ A c r ∧ b ∈ A c s) →
    (∀ c, P R c → ∀ d, d ≠ c u → d ≠ c v →
      (∀ r, ∀ y ∈ W r, c y ≠ d ∧ ∀ z ∈ R, E y z → c z ≠ d) →
      (∀ r, ∀ y ∈ W r, ∀ z ∈ R, E y z → (c z = c u ∨ c z = c v) →
        ∀ w ∈ R, E z w → c w ≠ d) → False) →
    (∃ c, P R c ∧ 3 ≤ (univ.biUnion (A c)).card) →
    ∃ c, P R c ∧ 3 ≤ (univ.biUnion (A c)).card ∧
      let C := fun a p => Relation.ReflTransGen (fun z w => z ∈ R ∧ w ∈ R ∧ E z w ∧
        (c z = a ∨ c z = p) ∧ (c w = a ∨ c w = p))
      ¬ ∃ r s, r ≠ s ∧ ∃ a, c u ≠ c v ∧ a ≠ c u ∧ a ≠ c v ∧
        let D := ({a,c u,c v} : Finset (Fin 6))ᶜ
        (W r).image c = D ∧ (W s).image c = D ∧
        ∀ p ∈ D, ∃ x ∈ W r, ∃ y ∈ W s, c x = p ∧ c y = p ∧ C a p x y ∧
          ∀ z ∈ ({x,y} : Finset V), C (c u) p z u ∧ C (c v) p z v ∧
            ∀ d, ∃ w ∈ R, E z w ∧ c w = d

theorem main : H1 → H2 → OMA.R_mo_143656_R2_H2_R1.H3 := by
  intro h₁ h₂ k L inj S x i j hx ij F E N P cap essential three fi fj _ _ low _ del paths
  have bad (c : Fin (4*k) → Fin 6)
      (hc : (S : Set _).Pairwise (fun y z => E y z → c y ≠ c z)) : False := by
    have valid : P x c := fun y hy z hz => hc (mem_of_mem_erase hy) (mem_of_mem_erase hz)
    obtain ⟨b,_,nb⟩ := exists_mem_ne (show 1 < (univ : Finset (Fin 6)).card by simp) (c x)
    obtain ⟨y,hy,_,_,e,_,col,_⟩ := paths x hx c valid (c x) b nb.symm
    exact hc hx (mem_of_mem_erase hy) (Ne.symm (mem_erase.mp hy).1) e col.symm
  obtain ⟨t,ti,tj⟩ := (by decide : ∀ i j : Fin 3, ∃ t, t ≠ i ∧ t ≠ j) i j
  obtain ⟨R,u,v,T,sr,hu,hv,uv,distinct,si,sj,out,bounds,block,deleted,pairs,spare⟩ :=
    TripleOverlap.exterior L S x i j t ij ti tj inj cap essential three fi fj low bad del
  have capR (h y) : (R.filter (fun z => L h z = L h y)).card ≤ 4 :=
    (card_le_card (filter_subset_filter _ sr)).trans (cap h y)
  let W := fun r => R.filter (fun w => L t w = T r)
  have inside (r) : W r ⊆ R := filter_subset _ _
  have apart {r s w} (a : w ∈ W r) (b : w ∈ W s) : r = s :=
    distinct ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have clique (r) (y) (hy : y ∈ W r) (z) (hz : z ∈ W r) : E y z :=
    ⟨t, (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm⟩
  have sym (y z) : E y z → E z y := by rintro ⟨h,e⟩; exact ⟨h,e.symm⟩
  have small (r) := (bounds r).2
  have six := TripleOverlap.outside_six L R u v i j t T ij ti tj inj capR hu hv uv distinct si sj
    out small block
  have same := TripleOverlap.equal_tips sym inside clique apart out small block
  have locked := TripleOverlap.two_lock sym inside clique apart out block pairs
  have wide := h₁ _ L R u v i j t T ij ti tj inj capR hu hv uv distinct si sj out bounds six deleted same
    locked spare
  obtain ⟨c,hc,broad,no⟩ := h₂ _ L R u v i j t T ij ti tj inj capR hu hv uv distinct si sj
    out bounds six deleted same (by
      intro r s rs
      obtain ⟨g,hg,a,b,ab,ha,hb⟩ := pairs r s rs
      refine ⟨g,hg,a,b,ab,?_,?_⟩
      · simpa using ha
      · simpa using hb) spare wide
  exact no (TripleOverlap.wide_lock sym inside clique apart out small block hc broad)

end OMA.R_mo_143656_R2_H2_R1_H3_R1
