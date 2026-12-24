import OMAReductions.R_oeis_a285521_R1
import Mathlib
-- Credit: @oneski

/-! The determinant tests partition the interior columns into two convex chains. Starting at the minimum on each chain gives lower bounds on its endpoint heights. An adaptive decision tree eliminates assignments whose lower bounds are incompatible. Interval propagation on the two surviving assignments fixes every height. -/

/-! Slope-bound certificate for the 24-column, height-23 two-chain search.
Every prefix retains the fixed endpoints 0 and 23. Thus each pruning test
is a test on a subsequence of the final chain. -/
namespace Convex24Masks

def chain (k m side : Nat) : List Nat :=
  0 :: ((List.range k).filterMap fun j =>
    if (m / 2^j) % 2 = side then some (j+1) else none) ++ [23]

def riseAux : List Nat → Nat → Nat → Nat → Nat → Nat
  | [], _, _, _, y => y
  | x :: xs, prev, dy, dx, y =>
    let w := x - prev
    let d := dy*w/dx+1
    if y+d > 23 then y+d else riseAux xs x d w (y+d)

def rise (xs : List Nat) (first : Nat) : Nat :=
  match xs with
  | a :: b :: rest => riseAux rest b first (b-a) first
  | _ => 0

def bound (xs : List Nat) (a : Nat) : Nat :=
  if xs.length = 2 then 0 else
  (List.range xs.length).foldl (fun best b =>
    [0,1].foldl (fun best side =>
      let left := (xs.take (b+1)).reverse.map (fun x => 23-x)
      let right := xs.drop b
      if rise left side ≤ a then min best (rise right (1-side)) else best) best) 24

def pairs (k m : Nat) : List (Nat × Nat) :=
  let c := chain k m 0
  let d := chain k m 1
  (List.range 24).flatMap fun a =>
    let f := bound c a
    let g := bound d (23-a)
    ((List.range 24).filter fun z => f ≤ z && z+g ≤ 23).map (a, ·)

end Convex24Masks

namespace Convex24Masks

/-- A stepwise certificate describing a true outward chain. Heights are
measured above its minimum, so the total at every point is at most 23. -/
inductive Outward : List Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | nil (prev dy dx h z : Nat) (hz : h ≤ z) : Outward [] prev dy dx h z
  | cons {xs : List Nat} {x prev dy dx h z e : Nat}
      (hdx : 0 < dx) (hs : dy * (x-prev) < e * dx)
      (hcap : h+e ≤ 23)
      (tail : Outward xs x e (x-prev) (h+e) z) :
      Outward (x::xs) prev dy dx h z

theorem riseAux_le_of_outward {xs : List Nat} {prev dy dx h z : Nat}
    (hc : Outward xs prev dy dx h z) :
    ∀ (d t : Nat), d ≤ dy → t ≤ h → riseAux xs prev d dx t ≤ z := by
  induction hc with
  | nil prev dy dx h z hz =>
    intro d t hd ht
    simpa [riseAux] using (le_trans ht hz)
  | @cons xs x prev dy dx h z e hdx hs hcap tail ih =>
    intro d t hd ht
    have hd' : d * (x-prev) / dx + 1 ≤ e := by
      have hm := Nat.mul_le_mul_right (x-prev) hd
      have := (Nat.div_lt_iff_lt_mul hdx).2 (lt_of_le_of_lt hm hs)
      omega
    simp only [riseAux]
    rw [if_neg (by omega)]
    exact ih _ _ hd' (by omega)

theorem fold_le_start {α : Type*} (f : Nat → α → Nat)
    (hf : ∀ a b, f a b ≤ a) (l : List α) (a : Nat) :
    l.foldl f a ≤ a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => exact le_trans (ih _) (hf a b)

theorem fold_le_member {α : Type*} (f : Nat → α → Nat)
    (hf : ∀ a b, f a b ≤ a) (l : List α) (b : α) (hb : b ∈ l)
    (z : Nat) (hz : ∀ a, f a b ≤ z) (a : Nat) : l.foldl f a ≤ z := by
  induction l generalizing a with
  | nil => simp at hb
  | cons c l ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_trans (fold_le_start f hf l _) (hz a)
    · exact ih hb _

theorem bound_le_of_split (xs : List Nat) (a b side z : Nat)
    (hb : b < xs.length) (hside : side ∈ [0,1])
    (hl : rise ((xs.take (b+1)).reverse.map (fun x => 23-x)) side ≤ a)
    (hr : rise (xs.drop b) (1-side) ≤ z) : bound xs a ≤ z := by
  unfold bound
  split
  · exact Nat.zero_le _
  · refine fold_le_member _ ?_ _ b (List.mem_range.mpr hb) z ?_ 24
    · intro best i
      apply fold_le_start
      intro best side
      dsimp
      split
      · exact Nat.min_le_left _ _
      · rfl
    · intro best
      refine fold_le_member _ ?_ _ side hside z ?_ best
      · intro best side
        dsimp
        split
        · exact Nat.min_le_left _ _
        · rfl
      · intro best
        dsimp
        rw [if_pos hl]
        exact le_trans (Nat.min_le_right _ _) hr

/-- Alignment of the executable `rise` call with its first edge. -/
theorem rise_le_of_outward {a b : Nat} {rest : List Nat}
    {first dy h z : Nat}
    (hc : Outward rest b dy (b-a) h z)
    (hd : first ≤ dy) (hh : first ≤ h) :
    rise (a::b::rest) first ≤ z := by
  exact riseAux_le_of_outward hc first first hd hh

/-- The two possible integer seeds at an interior minimum. -/
theorem seeds_at_minimum {l m r u v : Nat}
    (hl : m ≤ l) (hr : m ≤ r) (hu : 0 < u) (hv : 0 < v)
    (hs : ((m : ℤ)-l)*v < ((r : ℤ)-m)*u) :
    ∃ side ∈ [0,1], side ≤ l-m ∧ 1-side ≤ r-m := by
  by_cases h : m < l
  · exact ⟨1, by simp, by omega, by omega⟩
  · have he : l = m := by omega
    have hp : m < r := by
      subst l
      by_contra h
      have : r = m := by omega
      subst r
      simp at hs
    exact ⟨0, by simp, by omega, by omega⟩

/-- Reflection turns descending coordinates into ascending coordinates with
exactly the same positive edge widths. -/
theorem reflected_width {a b : Nat} (hab : a ≤ b) (hb : b ≤ 23) :
    (23-a)-(23-b) = b-a := by omega

/-- Build an executable recurrence certificate on an already increasing
outward portion of a convex chain. -/
theorem outward_of_sorted (y : Nat → Nat) (U : List Nat)
    (hmono : ∀ a ∈ U, ∀ b ∈ U, a < b → y a ≤ y b)
    (hslope : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c →
      ((y b : ℤ)-y a)*((c : ℤ)-b) <
        ((y c : ℤ)-y b)*((b : ℤ)-a))
    (hcap : ∀ a ∈ U, y a ≤ 23) (z : Nat)
    (hz : ∀ a ∈ U, y a ≤ z)
    (rest : List Nat) (p q : Nat)
    (horder : (p::q::rest).Pairwise (· < ·))
    (hmem : ∀ a ∈ p::q::rest, a ∈ U) :
    Outward rest q (y q-y p) (q-p) (y q) z := by
  induction rest generalizing p q with
  | nil => exact Outward.nil _ _ _ _ _ (hz q (hmem q (by simp)))
  | cons x rest ih =>
    have hp : p ∈ U := hmem p (by simp)
    have hq : q ∈ U := hmem q (by simp)
    have hx : x ∈ U := hmem x (by simp)
    have hpq : p < q := (List.pairwise_cons.mp horder).1 q (by simp)
    have htail := (List.pairwise_cons.mp horder).2
    have hqx : q < x := (List.pairwise_cons.mp htail).1 x (by simp)
    have hypq := hmono p hp q hq hpq
    have hyqx := hmono q hq x hx hqx
    have hs := hslope p hp q hq x hx hpq hqx
    have hs' : (y q-y p)*(x-q) < (y x-y q)*(q-p) := by
      have h1 : ((y q-y p : Nat) : ℤ) = (y q : ℤ)-y p := Int.natCast_sub hypq
      have h2 : ((y x-y q : Nat) : ℤ) = (y x : ℤ)-y q := Int.natCast_sub hyqx
      have h3 : ((x-q : Nat) : ℤ) = (x : ℤ)-q := Int.natCast_sub (by omega)
      have h4 : ((q-p : Nat) : ℤ) = (q : ℤ)-p := Int.natCast_sub (by omega)
      exact_mod_cast (show (((y q-y p)*(x-q) : Nat) : ℤ) <
        (((y x-y q)*(q-p) : Nat) : ℤ) by simpa [h1,h2,h3,h4] using hs)
    have he : y q + (y x-y q) = y x := by omega
    apply Outward.cons (e := y x-y q) (by omega) hs'
    · rw [he]; exact hcap x hx
    · rw [he]
      exact ih q x htail (fun a ha => hmem a (by simp only [List.mem_cons] at ha ⊢; tauto))

/-- Strict convexity forces the right side of a minimum to increase. -/
theorem monotone_right_of_minimum (y : Nat → Nat) (U : List Nat)
    (m : Nat) (hm : m ∈ U)
    (hmin : ∀ a ∈ U, y m ≤ y a)
    (hslope : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c →
      ((y b : ℤ)-y a)*((c : ℤ)-b) <
        ((y c : ℤ)-y b)*((b : ℤ)-a))
    (b c : Nat) (hb : b ∈ U) (hc : c ∈ U)
    (hmb : m ≤ b) (hbc : b < c) : y b ≤ y c := by
  by_cases he : m = b
  · subst b; exact hmin c hc
  · have hmb' : m < b := by omega
    have hs := hslope m hm b hb c hc hmb' hbc
    have hmin' : (y m : ℤ) ≤ y b := by exact_mod_cast hmin b hb
    have hw : (0 : ℤ) ≤ (c : ℤ)-b := by omega
    have hw' : (0 : ℤ) ≤ (b : ℤ)-m := by omega
    have hleft := mul_nonneg (sub_nonneg.mpr hmin') hw
    by_contra hn
    have hy : (y c : ℤ)-y b ≤ 0 := by omega
    have hright := mul_nonpos_of_nonpos_of_nonneg hy hw'
    omega

theorem exists_minimum_vertex (xs : List Nat) (y : Nat → Nat)
    (hne : xs ≠ []) : ∃ m ∈ xs, ∀ a ∈ xs, y m ≤ y a := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases hxs : xs = []
    · subst xs; exact ⟨a, by simp, by simp⟩
    · obtain ⟨m, hm, hmin⟩ := ih hxs
      by_cases h : y a ≤ y m
      · refine ⟨a, by simp, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · exact le_trans h (hmin b hb)
      · refine ⟨m, by simp [hm], ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · exact hmin b hb

theorem exists_minimum_index (xs : List Nat) (y : Nat → Nat)
    (hne : xs ≠ []) :
    ∃ (b : Nat) (hb : b < xs.length), ∀ a ∈ xs, y xs[b] ≤ y a := by
  obtain ⟨m, hm, hmin⟩ := exists_minimum_vertex xs y hne
  obtain ⟨b, hb, he⟩ := List.getElem_of_mem hm
  exact ⟨b, hb, by simpa [he] using hmin⟩

/-- A public wrapper for a whole outward list. The first-edge hypothesis is
vacuous for lists of length zero or one, as in the executable definition. -/
theorem rise_le_of_sorted (xs : List Nat) (y : Nat → Nat) (first z : Nat)
    (horder : xs.Pairwise (· < ·))
    (hmono : ∀ a ∈ xs, ∀ b ∈ xs, a < b → y a ≤ y b)
    (hslope : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a < b → b < c →
      ((y b : ℤ)-y a)*((c : ℤ)-b) <
        ((y c : ℤ)-y b)*((b : ℤ)-a))
    (hcap : ∀ a ∈ xs, y a ≤ 23)
    (hz : ∀ a ∈ xs, y a ≤ z)
    (hf : ∀ a b rest, xs = a::b::rest → first ≤ y b-y a) :
    rise xs first ≤ z := by
  cases xs with
  | nil => simp [rise]
  | cons a xs =>
    cases xs with
    | nil => simp [rise]
    | cons b rest =>
      have hd := hf a b rest rfl
      exact rise_le_of_outward
        (outward_of_sorted y (a::b::rest) hmono hslope hcap z hz
          rest a b horder (fun _ h => h)) hd
        (le_trans hd (Nat.sub_le _ _))

end Convex24Masks

namespace Convex24Masks

def LeftFlank (xs : List Nat) (b : Nat) : List Nat :=
  (xs.take (b+1)).reverse.map (fun x => 23-x)

def StrictSlopes (y : Nat → Nat) (U : List Nat) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a < b → b < c →
    ((y b : ℤ)-y a)*((c : ℤ)-b) < ((y c : ℤ)-y b)*((b : ℤ)-a)

theorem reflect_mem {xs : List Nat} {b a : Nat}
    (hbound : ∀ x ∈ xs, x ≤ 23) (ha : a ∈ LeftFlank xs b) :
    23-a ∈ xs ∧ a ≤ 23 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  have hx' : x ∈ xs := List.mem_of_mem_take (List.mem_reverse.mp hx)
  have h := hbound x hx'
  simpa [Nat.sub_sub_self h] using And.intro hx' (Nat.sub_le 23 x)

theorem reflect_slopes (y : Nat → Nat) (xs : List Nat) (b : Nat)
    (hbound : ∀ x ∈ xs, x ≤ 23) (hs : StrictSlopes y xs) :
    StrictSlopes (fun a => y (23-a)) (LeftFlank xs b) := by
  intro a ha c hc d hd hac hcd
  obtain ⟨ha', ha23⟩ := reflect_mem hbound ha
  obtain ⟨hc', hc23⟩ := reflect_mem hbound hc
  obtain ⟨hd', hd23⟩ := reflect_mem hbound hd
  have h1 : 23-d < 23-c := by omega
  have h2 : 23-c < 23-a := by omega
  have hh := hs _ hd' _ hc' _ ha' h1 h2
  have ea : ((23-a : Nat) : ℤ) = 23-(a : ℤ) := Int.natCast_sub ha23
  have ec : ((23-c : Nat) : ℤ) = 23-(c : ℤ) := Int.natCast_sub hc23
  have ed : ((23-d : Nat) : ℤ) = 23-(d : ℤ) := Int.natCast_sub hd23
  dsimp
  rw [ea, ec, ed] at hh
  nlinarith

/-- Convex values decrease towards any global minimum from the left. -/
theorem monotone_left_of_minimum (y : Nat → Nat) (U : List Nat)
    (m : Nat) (hm : m ∈ U) (hmin : ∀ a ∈ U, y m ≤ y a)
    (hs : StrictSlopes y U) (a c : Nat) (ha : a ∈ U) (hc : c ∈ U)
    (hac : a < c) (hcm : c ≤ m) : y c ≤ y a := by
  by_cases he : c = m
  · subst c; exact hmin a ha
  have hcm' : c < m := by omega
  have hh := hs a ha c hc m hm hac hcm'
  have hmin' : (y m : ℤ) ≤ y c := by exact_mod_cast hmin c hc
  have w1 : (0 : ℤ) ≤ (c : ℤ)-a := by omega
  have w2 : (0 : ℤ) ≤ (m : ℤ)-c := by omega
  have hright := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmin') w1
  by_contra hn
  have hya : (0 : ℤ) ≤ (y c : ℤ)-y a := by omega
  have hleft := mul_nonneg hya w2
  omega

theorem reflect_sorted (xs : List Nat) (b : Nat)
    (hbound : ∀ x ∈ xs, x ≤ 23) (hs : xs.Pairwise (· < ·)) :
    (LeftFlank xs b).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_reverse.mpr
  apply (hs.take).imp_of_mem
  intro a c ha hc hac
  have ha' := hbound a (List.mem_of_mem_take ha)
  have hc' := hbound c (List.mem_of_mem_take hc)
  omega

theorem left_original_le (xs : List Nat) (b : Nat) (hb : b < xs.length)
    (hbound : ∀ x ∈ xs, x ≤ 23) (hs : xs.Pairwise (· < ·))
    (a : Nat) (ha : a ∈ LeftFlank xs b) : 23-a ≤ xs[b] := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, hj, he⟩ := List.mem_take_iff_getElem.mp (List.mem_reverse.mp hx)
  have hx23 := hbound x (List.mem_of_mem_take (List.mem_reverse.mp hx))
  rw [Nat.sub_sub_self hx23, ← he]
  by_cases h : j = b
  · subst j; rfl
  · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp hs) j b (by omega) hb (by omega))

/-- All geometric obligations for applying the rise bound to the reflected prefix. -/
theorem left_geometry (y : Nat → Nat) (xs : List Nat) (b : Nat)
    (hb : b < xs.length) (hbound : ∀ x ∈ xs, x ≤ 23)
    (horder : xs.Pairwise (· < ·)) (hs : StrictSlopes y xs)
    (hmin : ∀ a ∈ xs, y xs[b] ≤ y a) (hzero : 0 ∈ xs) :
    (LeftFlank xs b).Pairwise (· < ·) ∧
    StrictSlopes (fun a => y (23-a)) (LeftFlank xs b) ∧
    (∀ a ∈ LeftFlank xs b, ∀ c ∈ LeftFlank xs b,
      a < c → y (23-a) ≤ y (23-c)) ∧
    (∀ a ∈ LeftFlank xs b, y (23-a) ≤ y 0) := by
  refine ⟨reflect_sorted xs b hbound horder, reflect_slopes y xs b hbound hs, ?_, ?_⟩
  · intro a ha c hc hac
    obtain ⟨ha', ha23⟩ := reflect_mem hbound ha
    obtain ⟨hc', hc23⟩ := reflect_mem hbound hc
    exact monotone_left_of_minimum y xs xs[b] (List.getElem_mem hb) hmin hs
      (23-c) (23-a) hc' ha' (by omega)
      (left_original_le xs b hb hbound horder a ha)
  · intro a ha
    obtain ⟨ha', ha23⟩ := reflect_mem hbound ha
    by_cases he : 23-a = 0
    · rw [he]
    · exact monotone_left_of_minimum y xs xs[b] (List.getElem_mem hb) hmin hs
        0 (23-a) hzero ha' (by omega)
        (left_original_le xs b hb hbound horder a ha)

theorem leftFlank_head (xs : List Nat) (b : Nat) (hb : b < xs.length) :
    LeftFlank xs b = (23-xs[b]) :: ((xs.take b).reverse.map (fun x => 23-x)) := by
  unfold LeftFlank
  rw [List.take_succ_eq_append_getElem hb]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]

theorem leftFlank_head_two (xs : List Nat) (b : Nat) (hb : b+1 < xs.length) :
    LeftFlank xs (b+1) = (23-xs[b+1]) :: (23-xs[b]) ::
      ((xs.take b).reverse.map (fun x => 23-x)) := by
  rw [leftFlank_head xs (b+1) hb]
  rw [List.take_succ_eq_append_getElem (show b < xs.length by omega)]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]

theorem rightFlank_head_two (xs : List Nat) (b : Nat) (hb : b+1 < xs.length) :
    xs.drop b = xs[b] :: xs[b+1] :: xs.drop (b+2) := by
  rw [List.drop_eq_getElem_cons (show b < xs.length by omega),
    List.drop_eq_getElem_cons hb]


end Convex24Masks

namespace Convex24Masks

theorem right_geometry (y : Nat → Nat) (xs : List Nat) (b : Nat)
    (hb : b < xs.length) (hbound : ∀ x ∈ xs, x ≤ 23)
    (horder : xs.Pairwise (· < ·)) (hs : StrictSlopes y xs)
    (hmin : ∀ a ∈ xs, y xs[b] ≤ y a) (hlast : 23 ∈ xs) :
    (xs.drop b).Pairwise (· < ·) ∧ StrictSlopes y (xs.drop b) ∧
    (∀ a ∈ xs.drop b, ∀ c ∈ xs.drop b, a < c → y a ≤ y c) ∧
    (∀ a ∈ xs.drop b, y a ≤ y 23) := by
  have hd : (xs.drop b).Pairwise (· < ·) := horder.drop
  have hcoord : ∀ a ∈ xs.drop b, xs[b] ≤ a := by
    rw [List.drop_eq_getElem_cons hb] at hd ⊢
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · exact le_of_lt ((List.pairwise_cons.mp hd).1 a ha)
  have hm : xs[b] ∈ xs := List.getElem_mem hb
  have hmono : ∀ a ∈ xs.drop b, ∀ c ∈ xs.drop b, a < c → y a ≤ y c := by
    intro a ha c hc hac
    exact monotone_right_of_minimum y xs xs[b] hm hmin hs a c
      (List.mem_of_mem_drop ha) (List.mem_of_mem_drop hc) (hcoord a ha) hac
  refine ⟨horder.drop, ?_, hmono, ?_⟩
  · intro a ha c hc d hd hac hcd
    exact hs a (List.mem_of_mem_drop ha) c (List.mem_of_mem_drop hc)
      d (List.mem_of_mem_drop hd) hac hcd
  · intro a ha
    have ha' := List.mem_of_mem_drop ha
    by_cases he : a = 23
    · subst a; rfl
    · exact monotone_right_of_minimum y xs xs[b] hm hmin hs a 23 ha' hlast
        (hcoord a ha) (by have := hbound a ha'; omega)

theorem split_seeds (y : Nat → Nat) (xs : List Nat) (b : Nat)
    (hb : b < xs.length) (hbound : ∀ x ∈ xs, x ≤ 23)
    (horder : xs.Pairwise (· < ·)) (hs : StrictSlopes y xs)
    (hmin : ∀ a ∈ xs, y xs[b] ≤ y a) :
    ∃ side ∈ [0,1],
      (∀ a c rest, LeftFlank xs b = a::c::rest → side ≤ y (23-c)-y (23-a)) ∧
      (∀ a c rest, xs.drop b = a::c::rest → 1-side ≤ y c-y a) := by
  cases b with
  | zero =>
    refine ⟨1, by simp, ?_, ?_⟩
    · intro a c rest he
      rw [leftFlank_head xs 0 hb] at he
      simp at he
    · intro a c rest he; simp
  | succ k =>
    by_cases hn : k+2 < xs.length
    · have hk : k < xs.length := by omega
      have hkp : k+1 < xs.length := by omega
      have hp : xs[k] < xs[k+1] :=
        (List.pairwise_iff_getElem.mp horder) k (k+1) hk hkp (by omega)
      have hq : xs[k+1] < xs[k+2] :=
        (List.pairwise_iff_getElem.mp horder) (k+1) (k+2) hkp hn (by omega)
      have ht := hs xs[k] (List.getElem_mem hk) xs[k+1] (List.getElem_mem hkp)
        xs[k+2] (List.getElem_mem hn) hp hq
      have hw1 : ((xs[k+1]-xs[k] : Nat) : ℤ) = (xs[k+1] : ℤ)-xs[k] :=
        Int.natCast_sub (by omega)
      have hw2 : ((xs[k+2]-xs[k+1] : Nat) : ℤ) = (xs[k+2] : ℤ)-xs[k+1] :=
        Int.natCast_sub (by omega)
      obtain ⟨side, hside, hl, hr⟩ := seeds_at_minimum
        (hmin _ (List.getElem_mem hk)) (hmin _ (List.getElem_mem hn))
        (show 0 < xs[k+1]-xs[k] by omega) (show 0 < xs[k+2]-xs[k+1] by omega)
        (by simpa [hw1,hw2] using ht)
      refine ⟨side, hside, ?_, ?_⟩
      · intro a c rest he
        rw [leftFlank_head_two xs k hkp] at he
        have ha := (List.cons.inj he).1
        have hc := (List.cons.inj (List.cons.inj he).2).1
        subst a; subst c
        simpa [Nat.sub_sub_self (hbound _ (List.getElem_mem hk)),
          Nat.sub_sub_self (hbound _ (List.getElem_mem hkp))] using hl
      · intro a c rest he
        rw [rightFlank_head_two xs (k+1) hn] at he
        have ha := (List.cons.inj he).1
        have hc := (List.cons.inj (List.cons.inj he).2).1
        subst a; subst c
        exact hr
    · refine ⟨0, by simp, ?_, ?_⟩
      · intro a c rest he; exact Nat.zero_le _
      · intro a c rest he
        rw [List.drop_eq_getElem_cons hb] at he
        have hd : xs.drop (k+1+1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hd] at he
        simp at he

/-- The actual executable pruning bound is valid for every bounded strict
convex subchain containing the two fixed endpoints. -/
theorem bound_sound (xs : List Nat) (y : Nat → Nat)
    (horder : xs.Pairwise (· < ·))
    (hfirst : xs.head? = some 0) (hlast : xs.getLast? = some 23)
    (hbound : ∀ x ∈ xs, x ≤ 23) (hcap : ∀ x ∈ xs, y x ≤ 23)
    (hs : StrictSlopes y xs) : bound xs (y 0) ≤ y 23 := by
  have hzero := List.mem_of_head? hfirst
  have hend := List.mem_of_getLast? hlast
  have hne : xs ≠ [] := by intro he; simp [he] at hfirst
  obtain ⟨b, hb, hmin⟩ := exists_minimum_index xs y hne
  obtain ⟨side, hside, hfl, hfr⟩ := split_seeds y xs b hb hbound horder hs hmin
  obtain ⟨hlorder, hlslope, hlmono, hlz⟩ :=
    left_geometry y xs b hb hbound horder hs hmin hzero
  obtain ⟨hrorder, hrslope, hrmono, hrz⟩ :=
    right_geometry y xs b hb hbound horder hs hmin hend
  have hl : rise (LeftFlank xs b) side ≤ y 0 := by
    apply rise_le_of_sorted _ (fun a => y (23-a)) side (y 0)
      hlorder hlmono hlslope _ hlz hfl
    intro a ha
    exact hcap _ (reflect_mem hbound ha).1
  have hr : rise (xs.drop b) (1-side) ≤ y 23 := by
    apply rise_le_of_sorted _ y (1-side) (y 23)
      hrorder hrmono hrslope _ hrz hfr
    intro a ha
    exact hcap a (List.mem_of_mem_drop ha)
  exact bound_le_of_split xs (y 0) b side (y 23) hb hside hl hr


end Convex24Masks

/-! Bridge from the actual determinant tests of the reduction to two labeled
strict convex chains. Endpoints are deliberately included in both chains. -/
namespace Convex24Bridge

def Tests (n : ℕ) (f : ℕ → ℕ) (i : ℕ) (s : ℤ) : Prop :=
  ∀ j ∈ Finset.Icc 1 n, j < i → ∀ k ∈ Finset.Icc 1 n, i < k →
    s * ((f i : ℤ) - f j) * ((k : ℤ) - i) < s * ((f k : ℤ) - f i) * ((i : ℤ) - j)

def Corners (n : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 n, 1 ≤ f i) ∧ ∀ i ∈ Finset.Icc 1 n, Tests n f i 1 ∨ Tests n f i (-1)

def Small (v : Fin 24 → Fin 25) (i : ℕ) : ℕ :=
  if h : i-1 < 24 then (v ⟨i-1,h⟩).val else 0

def sign (b : Bool) : ℤ := if b then 1 else -1

/-- Every ordered triple has strictly increasing slopes after applying its sign.
The cross-multiplied formulation uses integers and positive index gaps. -/
def StrictChain (f : ℕ → ℕ) (s : ℤ) (C : Finset ℕ) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c →
    s * ((f b : ℤ) - f a) * ((c : ℤ) - b) <
      s * ((f c : ℤ) - f b) * ((b : ℤ) - a)

noncomputable def chain (n : ℕ) (label : ℕ → Bool) (side : Bool) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun i => i = 1 ∨ i = n ∨ label i = side)

/-- A single labeling covers the interval; the two chains overlap only at the
endpoints, and both endpoints occur on both chains. -/
theorem corners_to_chains {n : ℕ} {f : ℕ → ℕ} (hn : 1 ≤ n)
    (hf : Corners n f) :
    ∃ label : ℕ → Bool,
      (∀ i ∈ Finset.Icc 1 n, Tests n f i (sign (label i))) ∧
      (∀ side, 1 ∈ chain n label side ∧ n ∈ chain n label side) ∧
      chain n label true ∪ chain n label false = Finset.Icc 1 n ∧
      (∀ i, i ∈ chain n label true ∩ chain n label false ↔ i = 1 ∨ i = n) ∧
      (∀ side, StrictChain f (sign side) (chain n label side)) := by
  classical
  let label : ℕ → Bool := fun i => decide (Tests n f i 1)
  have ht (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : Tests n f i (sign (label i)) := by
    rcases hf.2 i hi with hp | hm
    · simpa [label, sign, hp] using hp
    · by_cases hp : Tests n f i 1
      · simpa [label, sign, hp] using hp
      · simpa [label, sign, hp] using hm
  refine ⟨label, ht, ?_, ?_, ?_, ?_⟩
  · intro side
    simp [chain, hn]
  · ext i
    simp only [Finset.mem_union, chain, Finset.mem_filter]
    constructor
    · tauto
    · intro hi
      cases h : label i <;> simp [hi, h]
  · intro i
    simp only [Finset.mem_inter, chain, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hi, h⟩, ⟨_, h'⟩⟩
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rcases h' with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · rw [h] at h'; cases h'
    · rintro (rfl | rfl) <;> simp [hn]
  · intro side a ha b hb c hc hab hbc
    obtain ⟨ha, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hbl⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc, _⟩ := Finset.mem_filter.mp hc
    have hlabel : label b = side := by
      rcases hbl with h | h | h
      · have := (Finset.mem_Icc.mp ha).1; omega
      · have := (Finset.mem_Icc.mp hc).2; omega
      · exact h
    have h := ht b hb
    rw [hlabel] at h
    exact h a ha hab c hc hbc

/-- The bridge specialized to exactly the finite profile representation in H3. -/
theorem small24_to_chains (v : Fin 24 → Fin 25) (h : Corners 24 (Small v)) :
    ∃ label : ℕ → Bool,
      (∀ side, 1 ∈ chain 24 label side ∧ 24 ∈ chain 24 label side) ∧
      chain 24 label true ∪ chain 24 label false = Finset.Icc 1 24 ∧
      (∀ side, StrictChain (Small v) (sign side) (chain 24 label side)) := by
  obtain ⟨label, _, he, hu, _, hs⟩ := corners_to_chains (by omega : 1 ≤ 24) h
  exact ⟨label, he, hu, hs⟩

end Convex24Bridge

namespace Convex24Encode
def encode (label : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => if label (k+2) then encode label k else encode label k + 2^k

theorem encode_lt (label : ℕ → Bool) (k : ℕ) : encode label k < 2^k := by
  induction k with
  | zero => simp [encode]
  | succ k ih => rw [encode,pow_succ];split <;> omega

theorem digit (label : ℕ → Bool) {j k : ℕ} (hj : j < k) :
    encode label k / 2^j % 2 = if label (j+2) then 0 else 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hk := encode_lt label k
    by_cases he : j = k
    · subst j
      rw [encode]
      split <;> simp_all [Nat.div_eq_of_lt hk, Nat.add_div_right, pow_pos]
    · have hjk : j < k := by omega
      have hi := ih hjk
      rw [encode]
      split
      · exact hi
      · obtain ⟨d,hd⟩ : ∃ d, k=j+(d+1) := ⟨k-j-1,by omega⟩
        rw [show 2^k = 2^(d+1)*2^j by rw [←pow_add];congr 1;omega,
          Nat.add_mul_div_right _ _ (by positivity),pow_succ]
        omega

theorem determinant {n : ℕ} {f : ℕ → ℕ} {i j k : ℕ} {s : ℤ}
    (ht : Convex24Bridge.Tests n f (j+1) s) (hij : i<j) (hjk : j<k) (hn : k<n) :
    s * (((k:ℤ)-i)*((f (j+1):ℤ)-1)) <
    s * (((k:ℤ)-j)*((f (i+1):ℤ)-1) + ((j:ℤ)-i)*((f (k+1):ℤ)-1)) := by
  have h := ht (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)
    (k+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)
  push_cast at h
  linarith only [h]
end Convex24Encode

namespace Convex24Connect
open Convex24Masks Convex24Encode Convex24Bridge

private theorem member {k m s x : ℕ} :
    x ∈ Convex24Masks.chain k m s ↔ x=0 ∨ x=23 ∨ ∃ j<k, x=j+1 ∧ m/2^j%2=s := by
  simp [Convex24Masks.chain,List.mem_filterMap]
  grind

theorem sorted {k m s : ℕ} (hk : k≤22) :
    (Convex24Masks.chain k m s).Pairwise (· < ·) := by
  unfold Convex24Masks.chain
  rw [List.pairwise_append,List.pairwise_cons]
  refine ⟨⟨?_, ?_⟩, by simp, ?_⟩
  · simp [List.mem_filterMap]; grind
  · apply List.Pairwise.filterMap _ _ List.pairwise_lt_range
    grind
  · simp [List.mem_filterMap]; grind


def Good (xs : List ℕ) (y : ℕ → ℕ) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a<b → b<c →
    ((y b:ℤ)-y a)*((c:ℤ)-b) < ((y c:ℤ)-y b)*((b:ℤ)-a)

def BoundSound : Prop := ∀ (xs : List ℕ) (y : ℕ → ℕ),
  xs.Pairwise (· < ·) → xs.head?=some 0 → xs.getLast?=some 23 →
  (∀ x ∈ xs, x≤23) → (∀ x ∈ xs, y x≤23) → Good xs y →
  bound xs (y 0) ≤ y 23

def Y (v : Fin 24 → Fin 25) (i : ℕ) := (v ⟨i%24,Nat.mod_lt _ (by decide)⟩).val - 1

private theorem small_at (v : Fin 24 → Fin 25) (i : ℕ) (hi : i<24) :
    Small v (i+1) = (v ⟨i,hi⟩).val := by simp [Convex24Bridge.Small,hi]

theorem Y_le (v : Fin 24 → Fin 25) (i : ℕ) : Y v i ≤ 23 := by
  unfold Y
  have := (v ⟨i%24,Nat.mod_lt _ (by decide)⟩).isLt
  omega

theorem Y_cast {v : Fin 24 → Fin 25} (hf : Corners 24 (Small v)) {i : ℕ} (hi : i<24) :
    (Y v i:ℤ) = (Small v (i+1):ℤ) - 1 := by
  have h := hf.1 (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  rw [small_at _ _ hi] at *
  simp only [Y,Nat.mod_eq_of_lt hi]
  omega

theorem chord {v : Fin 24 → Fin 25} (hf : Corners 24 (Small v)) {label : ℕ → Bool}
    (ht : ∀ i ∈ Finset.Icc 1 24, Tests 24 (Small v) i (sign (label i))) {i j k : ℕ}
    (hij : i<j) (hjk : j<k) (hk : k<24) :
    sign (label (j+1)) * (((k:ℤ)-i)*(Y v j:ℤ)) <
    sign (label (j+1)) * (((k:ℤ)-j)*(Y v i:ℤ)+((j:ℤ)-i)*(Y v k:ℤ)) := by
  rw [Y_cast hf (by omega : j<24),Y_cast hf (by omega : i<24),Y_cast hf hk]
  exact determinant (ht (j+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)) hij hjk hk

theorem prefixPairs (boundOK : BoundSound) {v : Fin 24 → Fin 25} (hf : Corners 24 (Small v))
    {label : ℕ → Bool} (ht : ∀ i ∈ Finset.Icc 1 24, Tests 24 (Small v) i (sign (label i)))
    {k : ℕ} (hk : k≤22) :
    (Y v 0,Y v 23) ∈ pairs k (encode label k) := by
  let m := encode label k
  have hs (s : ℕ) (hs : s≤1) :
      let y := fun i => if s=0 then Y v i else 23-Y v i
      bound (Convex24Masks.chain k m s) (y 0) ≤ y 23 := by
    dsimp only
    apply boundOK _ (fun i => if s=0 then Y v i else 23-Y v i) (sorted hk) rfl (List.getLast?_concat)
    · intro x hx;rcases member.mp hx with h|h|⟨j,hj,rfl,_⟩ <;> omega
    · intro x _; split <;> first | exact Y_le v x | omega
    · intro a ha b hb c hc hab hbc
      have lim {x} (hx : x ∈ Convex24Masks.chain k m s) : x ≤ 23 := by
        rcases member.mp hx with h|h|⟨j,hj,rfl,_⟩ <;> omega
      have htop := lim hc
      obtain ⟨j,hj,rfl,bit⟩ : ∃ j<k,b=j+1 ∧ m/2^j%2=s := by
        rcases member.mp hb with h|h|h <;> first | exact h | omega
      rw [show m=encode label k by rfl,digit label hj] at bit
      have h := chord hf ht hab hbc (by omega)
      have ia := Y_le v a
      have ib := Y_le v (j+1)
      have ic := Y_le v c
      cases hl : label (j+2) <;> simp [hl] at bit <;> subst s <;> simp [sign,hl] at h ⊢
      all_goals push_cast [Nat.cast_sub ia,Nat.cast_sub ib,Nat.cast_sub ic] <;> linarith only [h]
  have h0 := hs 0 (by decide)
  have h1 := hs 1 (by decide)
  simp only [one_ne_zero,↓reduceIte] at h0 h1
  dsimp [m] at h0 h1
  simp only [pairs,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    Bool.and_eq_true,decide_eq_true_eq,Prod.mk.injEq]
  exact ⟨_,by have := Y_le v 0;omega,_,⟨by have := Y_le v 23;omega,h0,by have := Y_le v 23;omega⟩,rfl,rfl⟩

end Convex24Connect

namespace Convex24SparseGeo
open Convex24Masks Convex24Connect Convex24Bridge

def columns (s : Nat) : List Nat :=
  0 :: ((List.range 22).filterMap fun j => if s.testBit j then some (j+1) else none) ++ [23]

theorem member {s x : Nat} : x ∈ columns s ↔
    x=0 ∨ x=23 ∨ ∃ j<22, x=j+1 ∧ s.testBit j=true := by
  simp [columns, List.mem_filterMap]
  grind

theorem sorted (s : Nat) : (columns s).Pairwise (· < ·) := by
  unfold columns
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨⟨?_, ?_⟩, by simp, ?_⟩
  · simp [List.mem_filterMap]; grind
  · apply List.Pairwise.filterMap _ _ List.pairwise_lt_range
    grind
  · simp [List.mem_filterMap]; grind

def Chords (y : Nat → Nat) (label : Nat → Bool) : Prop :=
  ∀ i j k : Nat, i<j → j<k → k<24 →
    sign (label (j+1)) * (((k:ℤ)-i)*(y j:ℤ)) <
    sign (label (j+1)) * (((k:ℤ)-j)*(y i:ℤ)+((j:ℤ)-i)*(y k:ℤ))

/-- A sparse mask selects only vertices carrying the indicated sign. -/
theorem bound_of_chords (y : Nat → Nat) (label : Nat → Bool)
    (hcap : ∀ i, y i ≤ 23) (ht : Chords y label)
    (s : Nat) (side : Bool)
    (hmask : ∀ j<22, s.testBit j=true → label (j+2)=side) :
    let z := fun i => if side then y i else 23-y i
    bound (columns s) (z 0) ≤ z 23 := by
  dsimp only
  apply bound_sound _ (fun i => if side then y i else 23-y i) (sorted s) rfl
    (List.getLast?_concat)
  · intro x hx; rcases member.mp hx with h|h|⟨j,hj,rfl,_⟩ <;> omega
  · intro x _; cases side <;> simp <;> have := hcap x <;> omega
  · intro a ha b hb c hc hab hbc
    have hc' : c ≤ 23 := by
      rcases member.mp hc with h|h|⟨j,hj,rfl,_⟩ <;> omega
    obtain ⟨j,hj,rfl,hbit⟩ : ∃ j<22, b=j+1 ∧ s.testBit j=true := by
      rcases member.mp hb with h|h|h <;> first | exact h | omega
    have hl := hmask j hj hbit
    have h := ht a (j+1) c hab hbc (by omega)
    have ia := hcap a
    have ib := hcap (j+1)
    have ic := hcap c
    cases side <;> simp [hl, sign] at h ⊢
    all_goals push_cast [Nat.cast_sub ia, Nat.cast_sub ib, Nat.cast_sub ic] <;> linarith only [h]

theorem bounds_of_chord (y : Nat → Nat) (label : Nat → Bool)
    (hcap : ∀ i, y i ≤ 23) (ht : Chords y label) {l u : Nat}
    (hl : ∀ j<22, l.testBit j=true → label (j+2)=true)
    (hu : ∀ j<22, u.testBit j=true → label (j+2)=false) :
    bound (columns l) (y 0) ≤ y 23 ∧
    bound (columns u) (23-y 0) ≤ 23-y 23 := by
  exact ⟨bound_of_chords y label hcap ht l true hl,
    bound_of_chords y label hcap ht u false hu⟩

/-- Reflecting both heights and labels preserves the abstract chord condition. -/
theorem chords_reflect (y : Nat → Nat) (label : Nat → Bool)
    (hcap : ∀ i, y i ≤ 23) (ht : Chords y label) :
    Chords (fun i => 23-y i) (fun i => !(label i)) := by
  intro i j k hij hjk hk
  have h := ht i j k hij hjk hk
  have hi := hcap i
  have hj := hcap j
  have hk' := hcap k
  cases hl : label (j+1) <;> simp [hl, sign] at h ⊢
  all_goals push_cast [Nat.cast_sub hi, Nat.cast_sub hj, Nat.cast_sub hk'] <;> linarith only [h]


theorem bounds {v : Fin 24 → Fin 25} (hf : Corners 24 (Small v))
    {label : Nat → Bool}
    (ht : ∀ i ∈ Finset.Icc 1 24, Tests 24 (Small v) i (sign (label i)))
    {l u : Nat}
    (hl : ∀ j<22, l.testBit j=true → label (j+2)=true)
    (hu : ∀ j<22, u.testBit j=true → label (j+2)=false) :
    bound (columns l) (Y v 0) ≤ Y v 23 ∧
    bound (columns u) (23-Y v 0) ≤ 23-Y v 23 := by
  apply bounds_of_chord (Y v) label (Y_le v) _ hl hu
  intro i j k hij hjk hk
  exact chord hf ht hij hjk hk

/-- The reflected labeling exchanges the roles of the two sparse masks. -/
theorem bounds_reflected {v : Fin 24 → Fin 25} (hf : Corners 24 (Small v))
    {label : Nat → Bool}
    (ht : ∀ i ∈ Finset.Icc 1 24, Tests 24 (Small v) i (sign (label i)))
    {l u : Nat}
    (hl : ∀ j<22, l.testBit j=true → label (j+2)=false)
    (hu : ∀ j<22, u.testBit j=true → label (j+2)=true) :
    bound (columns l) (23-Y v 0) ≤ 23-Y v 23 ∧
    bound (columns u) (Y v 0) ≤ Y v 23 := by
  obtain ⟨hu', hl'⟩ := bounds hf ht hu hl
  exact ⟨hl', hu'⟩

end Convex24SparseGeo

namespace Convex24Tree
open Convex24Masks Convex24SparseGeo

theorem bound_anti (xs : List ℕ) {a b : ℕ} (hab : a ≤ b) : bound xs b ≤ bound xs a := by
  unfold bound
  split
  · rfl
  apply List.foldl_rel (r := fun p q : Nat => p ≤ q) (Nat.le_refl _)
  intro i hi p q hpq
  apply List.foldl_rel (r := fun p q : Nat => p ≤ q) hpq
  intro s hs u v huv
  dsimp
  split <;> split <;> omega

def cutCheck (l u : Nat) : List Nat → Nat → Bool
  | [], lo => decide (24 ≤ lo)
  | b :: rest, lo =>
    decide (23 < bound (columns l) b + bound (columns u) (23-lo)) &&
    cutCheck l u rest (b+1)

theorem cut_excludes {l u a z : Nat} (ha : a ≤ 23) (hz : z ≤ 23)
    (hl : bound (columns l) a ≤ z) (hu : bound (columns u) (23-a) ≤ 23-z) :
    ∀ (cuts : List Nat) (i : Nat), i ≤ a → cutCheck l u cuts i = false := by
  intro cuts
  induction cuts with
  | nil => intro i hi; simp [cutCheck]; omega
  | cons b rest ih =>
    intro i hi
    simp only [cutCheck]
    by_cases hb : a ≤ b
    · have := bound_anti (columns l) hb
      have := bound_anti (columns u) (show 23-a ≤ 23-i by omega)
      simp [show ¬ 23 < bound (columns l) b + bound (columns u) (23-i) by omega]
    · simp [ih _ (by omega : b+1 ≤ a)]

inductive Tree where
  | leaf
  | fork (j : Nat) (left right : Tree)

def leaves : Tree → Nat → Nat → List (Nat × Nat)
  | .leaf,l,u => [(l,u)]
  | .fork j left right,l,u => leaves left (l ||| 2^j) u ++ leaves right l (u ||| 2^j)

def Least (label : Nat → Bool) (l u : Nat) : Prop :=
  (∀ j<22, l.testBit j = true → label (j+2)=true) ∧
  (∀ j<22, u.testBit j = true → label (j+2)=false)

private theorem extendBit {f : Nat → Bool} {b : Bool} {m i : Nat}
    (h : ∀ j<22, m.testBit j = true → f (j+2)=b) (hi : f (i+2)=b) :
    ∀ j<22, (m ||| 2^i).testBit j = true → f (j+2)=b := by
  intro j hj ht
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ht
  rcases ht with h'|rfl
  · exact h j hj h'
  · exact hi

theorem walk {label : Nat → Bool} (t : Tree) (l u : Nat) (h : Least label l u) :
    ∃ p ∈ leaves t l u, Least label p.1 p.2 := by
  induction t generalizing l u with
  | leaf => exact ⟨(l,u),by simp [leaves],h⟩
  | fork j t t' ih ih' =>
    cases hj : label (j+2)
    · obtain ⟨p,hp,hl⟩ := ih' l (u ||| 2^j) ⟨h.1,extendBit h.2 hj⟩
      exact ⟨p,List.mem_append_right _ hp,hl⟩
    · obtain ⟨p,hp,hl⟩ := ih (l ||| 2^j) u ⟨extendBit h.1 hj,h.2⟩
      exact ⟨p,List.mem_append_left _ hp,hl⟩

abbrev Entry := (Nat × Nat) × List Nat

def ok (r : Entry) : Bool :=
  (r.1 == (1464677,2729626)) || cutCheck r.1.1 r.1.2 r.2 0

theorem cert_of_tree (t : Tree) (rs : List Entry)
    (hls : leaves t 2048 0 = rs.map Prod.fst) (hc : rs.all ok = true)
    (label : Nat → Bool) (y : Nat → Nat) (cap : ∀ i, y i ≤ 23)
    (ht : Chords y label) (h13 : label 13 = true) : Least label 1464677 2729626 := by
  have h0 : Least label 2048 0 := by
    constructor
    · intro j hj h
      change (2^11 : Nat).testBit j = true at h
      simp only [Nat.testBit_two_pow,decide_eq_true_eq] at h
      subst j; exact h13
    · simp
  obtain ⟨p, hp, ls⟩ := walk t 2048 0 h0
  rw [hls,List.mem_map] at hp
  obtain ⟨⟨⟨l,u⟩,cuts⟩,hr,rfl⟩ := hp
  obtain ⟨hl,hu⟩ := bounds_of_chord y label cap ht ls.1 ls.2
  have hh := List.all_eq_true.mp hc _ hr
  have hn := cut_excludes (cap 0) (cap 23) hl hu cuts 0 (Nat.zero_le _)
  simp [ok,hn] at hh
  obtain ⟨rfl,rfl⟩ := hh
  exact ls
end Convex24Tree

set_option maxHeartbeats 4000000 in
section
namespace Convex24
theorem fixed0 (f : ℕ → ℤ) (bounds : ∀ i, 0 ≤ f i ∧ f i ≤ 23) (left : f 0 = 11) (right : f 23 = 12)
    (c0_2_4 : 4 * f 2 < 2 * f 0 + 2 * f 4)
    (c0_2_5 : 5 * f 2 < 3 * f 0 + 2 * f 5)
    (c0_2_8 : 8 * f 2 < 6 * f 0 + 2 * f 8)
    (c0_2_14 : 14 * f 2 < 12 * f 0 + 2 * f 14)
    (c0_2_23 : 23 * f 2 < 21 * f 0 + 2 * f 23)
    (c0_4_5 : 5 * f 4 < 1 * f 0 + 4 * f 5)
    (c0_4_8 : 8 * f 4 < 4 * f 0 + 4 * f 8)
    (c0_4_10 : 10 * f 4 < 6 * f 0 + 4 * f 10)
    (c0_4_14 : 14 * f 4 < 10 * f 0 + 4 * f 14)
    (c0_4_16 : 16 * f 4 < 12 * f 0 + 4 * f 16)
    (c0_4_23 : 23 * f 4 < 19 * f 0 + 4 * f 23)
    (c0_5_8 : 8 * f 5 < 3 * f 0 + 5 * f 8)
    (c0_5_10 : 10 * f 5 < 5 * f 0 + 5 * f 10)
    (c0_5_14 : 14 * f 5 < 9 * f 0 + 5 * f 14)
    (c0_5_16 : 16 * f 5 < 11 * f 0 + 5 * f 16)
    (c0_5_20 : 20 * f 5 < 15 * f 0 + 5 * f 20)
    (c0_5_23 : 23 * f 5 < 18 * f 0 + 5 * f 23)
    (c0_8_10 : 10 * f 8 < 2 * f 0 + 8 * f 10)
    (c0_8_11 : 11 * f 8 < 3 * f 0 + 8 * f 11)
    (c0_8_14 : 14 * f 8 < 6 * f 0 + 8 * f 14)
    (c0_8_16 : 16 * f 8 < 8 * f 0 + 8 * f 16)
    (c0_8_20 : 20 * f 8 < 12 * f 0 + 8 * f 20)
    (c0_8_23 : 23 * f 8 < 15 * f 0 + 8 * f 23)
    (c0_10_11 : 11 * f 10 < 1 * f 0 + 10 * f 11)
    (c0_10_14 : 14 * f 10 < 4 * f 0 + 10 * f 14)
    (c0_10_16 : 16 * f 10 < 6 * f 0 + 10 * f 16)
    (c0_10_20 : 20 * f 10 < 10 * f 0 + 10 * f 20)
    (c0_10_23 : 23 * f 10 < 13 * f 0 + 10 * f 23)
    (c0_11_14 : 14 * f 11 < 3 * f 0 + 11 * f 14)
    (c0_11_16 : 16 * f 11 < 5 * f 0 + 11 * f 16)
    (c0_11_17 : 17 * f 11 < 6 * f 0 + 11 * f 17)
    (c0_11_20 : 20 * f 11 < 9 * f 0 + 11 * f 20)
    (c0_11_22 : 22 * f 11 < 11 * f 0 + 11 * f 22)
    (c0_11_23 : 23 * f 11 < 12 * f 0 + 11 * f 23)
    (c0_14_16 : 16 * f 14 < 2 * f 0 + 14 * f 16)
    (c0_14_17 : 17 * f 14 < 3 * f 0 + 14 * f 17)
    (c0_14_20 : 20 * f 14 < 6 * f 0 + 14 * f 20)
    (c0_14_22 : 22 * f 14 < 8 * f 0 + 14 * f 22)
    (c0_14_23 : 23 * f 14 < 9 * f 0 + 14 * f 23)
    (c0_16_17 : 17 * f 16 < 1 * f 0 + 16 * f 17)
    (c0_16_20 : 20 * f 16 < 4 * f 0 + 16 * f 20)
    (c0_16_22 : 22 * f 16 < 6 * f 0 + 16 * f 22)
    (c0_16_23 : 23 * f 16 < 7 * f 0 + 16 * f 23)
    (c0_17_20 : 20 * f 17 < 3 * f 0 + 17 * f 20)
    (c0_17_22 : 22 * f 17 < 5 * f 0 + 17 * f 22)
    (c0_17_23 : 23 * f 17 < 6 * f 0 + 17 * f 23)
    (c0_20_22 : 22 * f 20 < 2 * f 0 + 20 * f 22)
    (c0_20_23 : 23 * f 20 < 3 * f 0 + 20 * f 23)
    (c0_22_23 : 23 * f 22 < 1 * f 0 + 22 * f 23)
    (c2_4_5 : 3 * f 4 < 1 * f 2 + 2 * f 5)
    (c2_5_8 : 6 * f 5 < 3 * f 2 + 3 * f 8)
    (c2_8_10 : 8 * f 8 < 2 * f 2 + 6 * f 10)
    (c2_10_11 : 9 * f 10 < 1 * f 2 + 8 * f 11)
    (c2_11_14 : 12 * f 11 < 3 * f 2 + 9 * f 14)
    (c2_14_16 : 14 * f 14 < 2 * f 2 + 12 * f 16)
    (c2_16_17 : 15 * f 16 < 1 * f 2 + 14 * f 17)
    (c2_17_20 : 18 * f 17 < 3 * f 2 + 15 * f 20)
    (c2_20_22 : 20 * f 20 < 2 * f 2 + 18 * f 22)
    (c4_5_8 : 4 * f 5 < 3 * f 4 + 1 * f 8)
    (c4_8_10 : 6 * f 8 < 2 * f 4 + 4 * f 10)
    (c4_10_11 : 7 * f 10 < 1 * f 4 + 6 * f 11)
    (c4_11_14 : 10 * f 11 < 3 * f 4 + 7 * f 14)
    (c4_14_16 : 12 * f 14 < 2 * f 4 + 10 * f 16)
    (c4_16_17 : 13 * f 16 < 1 * f 4 + 12 * f 17)
    (c4_17_20 : 16 * f 17 < 3 * f 4 + 13 * f 20)
    (c5_8_10 : 5 * f 8 < 2 * f 5 + 3 * f 10)
    (c5_10_11 : 6 * f 10 < 1 * f 5 + 5 * f 11)
    (c5_11_14 : 9 * f 11 < 3 * f 5 + 6 * f 14)
    (c5_14_16 : 11 * f 14 < 2 * f 5 + 9 * f 16)
    (c5_16_17 : 12 * f 16 < 1 * f 5 + 11 * f 17)
    (c8_10_11 : 3 * f 10 < 1 * f 8 + 2 * f 11)
    (c8_11_14 : 6 * f 11 < 3 * f 8 + 3 * f 14)
    (c8_14_16 : 8 * f 14 < 2 * f 8 + 6 * f 16)
    (c10_11_14 : 4 * f 11 < 3 * f 10 + 1 * f 14)
    (c11_17_20 : 9 * f 17 < 3 * f 11 + 6 * f 20)
    (c14_16_17 : 3 * f 16 < 1 * f 14 + 2 * f 17)
    (c14_20_22 : 8 * f 20 < 2 * f 14 + 6 * f 22)
    (c16_17_20 : 4 * f 17 < 3 * f 16 + 1 * f 20)
    (c20_22_23 : 3 * f 22 < 1 * f 20 + 2 * f 23)
    (c11_20_22 : 11 * f 20 < 2 * f 11 + 9 * f 22)
    (c14_16_20 : 6 * f 16 < 4 * f 14 + 2 * f 20)
    (c14_17_20 : 6 * f 17 < 3 * f 14 + 3 * f 20)
    (c17_20_22 : 5 * f 20 < 2 * f 17 + 3 * f 22)
    (c8_16_17 : 9 * f 16 < 1 * f 8 + 8 * f 17)
    (c10_14_16 : 6 * f 14 < 2 * f 10 + 4 * f 16)
    (c10_11_16 : 6 * f 11 < 5 * f 10 + 1 * f 16)
    (c10_11_17 : 7 * f 11 < 6 * f 10 + 1 * f 17)
    (c10_11_20 : 10 * f 11 < 9 * f 10 + 1 * f 20)
    (c10_11_22 : 12 * f 11 < 11 * f 10 + 1 * f 22)
    (c10_14_17 : 7 * f 14 < 3 * f 10 + 4 * f 17)
    (c10_14_20 : 10 * f 14 < 6 * f 10 + 4 * f 20)
    (c10_14_22 : 12 * f 14 < 8 * f 10 + 4 * f 22)
    (c10_16_17 : 7 * f 16 < 1 * f 10 + 6 * f 17)
    (c10_16_20 : 10 * f 16 < 4 * f 10 + 6 * f 20)
    (c10_16_22 : 12 * f 16 < 6 * f 10 + 6 * f 22)
    (c10_17_20 : 10 * f 17 < 3 * f 10 + 7 * f 20)
    (c10_17_22 : 12 * f 17 < 5 * f 10 + 7 * f 22)
    (c10_20_22 : 12 * f 20 < 2 * f 10 + 10 * f 22)
    (c16_17_22 : 6 * f 17 < 5 * f 16 + 1 * f 22)
    (c16_20_22 : 6 * f 20 < 2 * f 16 + 4 * f 22)
    (c2_4_10 : 8 * f 4 < 6 * f 2 + 2 * f 10)
    (c4_5_10 : 6 * f 5 < 5 * f 4 + 1 * f 10)
    (c2_4_8 : 6 * f 4 < 4 * f 2 + 2 * f 8)
    : f 0 = 11 ∧ f 2 = 7 ∧ f 4 = 4 ∧ f 5 = 3 ∧ f 8 = 1 ∧ f 10 = 0 ∧ f 11 = 0 ∧ f 14 = 1 ∧ f 16 = 2 ∧ f 17 = 3 ∧ f 20 = 7 ∧ f 22 = 10 ∧ f 23 = 12 := by
  have baseu0 : f 0 ≤ 11 := le_of_eq left
  have baseu4 : f 4 ≤ 23 := (bounds 4).2
  have b0 : f 2 ≤ 16 := by
    clear * - c0_2_4 baseu0 baseu4
    omega
  have baseu5 : f 5 ≤ 23 := (bounds 5).2
  have b1 : f 2 ≤ 15 := by
    clear * - c0_2_5 baseu0 baseu5
    omega
  have baseu8 : f 8 ≤ 23 := (bounds 8).2
  have b2 : f 2 ≤ 13 := by
    clear * - c0_2_8 baseu0 baseu8
    omega
  have baseu14 : f 14 ≤ 23 := (bounds 14).2
  have b3 : f 2 ≤ 12 := by
    clear * - c0_2_14 baseu0 baseu14
    omega
  have baseu23 : f 23 ≤ 12 := le_of_eq right
  have b4 : f 2 ≤ 11 := by
    clear * - c0_2_23 baseu0 baseu23
    omega
  have b5 : f 4 ≤ 20 := by
    clear * - c0_4_5 baseu0 baseu5
    omega
  have b6 : f 4 ≤ 16 := by
    clear * - c0_4_8 baseu0 baseu8
    omega
  have baseu10 : f 10 ≤ 23 := (bounds 10).2
  have b7 : f 4 ≤ 15 := by
    clear * - c0_4_10 baseu0 baseu10
    omega
  have b8 : f 4 ≤ 14 := by
    clear * - c0_4_14 baseu0 baseu14
    omega
  have baseu16 : f 16 ≤ 23 := (bounds 16).2
  have b9 : f 4 ≤ 13 := by
    clear * - c0_4_16 baseu0 baseu16
    omega
  have b10 : f 4 ≤ 11 := by
    clear * - c0_4_23 baseu0 baseu23
    omega
  have b11 : f 5 ≤ 18 := by
    clear * - c0_5_8 baseu0 baseu8
    omega
  have b12 : f 5 ≤ 16 := by
    clear * - c0_5_10 baseu0 baseu10
    omega
  have b13 : f 5 ≤ 15 := by
    clear * - c0_5_14 baseu0 baseu14
    omega
  have b14 : f 5 ≤ 14 := by
    clear * - c0_5_16 baseu0 baseu16
    omega
  have baseu20 : f 20 ≤ 23 := (bounds 20).2
  have b15 : f 5 ≤ 13 := by
    clear * - c0_5_20 baseu0 baseu20
    omega
  have b16 : f 5 ≤ 11 := by
    clear * - c0_5_23 baseu0 baseu23
    omega
  have b17 : f 8 ≤ 20 := by
    clear * - c0_8_10 baseu0 baseu10
    omega
  have baseu11 : f 11 ≤ 23 := (bounds 11).2
  have b18 : f 8 ≤ 19 := by
    clear * - c0_8_11 baseu0 baseu11
    omega
  have b19 : f 8 ≤ 17 := by
    clear * - c0_8_14 baseu0 baseu14
    omega
  have b20 : f 8 ≤ 16 := by
    clear * - c0_8_16 baseu0 baseu16
    omega
  have b21 : f 8 ≤ 15 := by
    clear * - c0_8_20 baseu0 baseu20
    omega
  have b22 : f 8 ≤ 11 := by
    clear * - c0_8_23 baseu0 baseu23
    omega
  have b23 : f 10 ≤ 21 := by
    clear * - c0_10_11 baseu0 baseu11
    omega
  have b24 : f 10 ≤ 19 := by
    clear * - c0_10_14 baseu0 baseu14
    omega
  have b25 : f 10 ≤ 18 := by
    clear * - c0_10_16 baseu0 baseu16
    omega
  have b26 : f 10 ≤ 16 := by
    clear * - c0_10_20 baseu0 baseu20
    omega
  have b27 : f 10 ≤ 11 := by
    clear * - c0_10_23 baseu0 baseu23
    omega
  have b28 : f 11 ≤ 20 := by
    clear * - c0_11_14 baseu0 baseu14
    omega
  have b29 : f 11 ≤ 19 := by
    clear * - c0_11_16 baseu0 baseu16
    omega
  have baseu17 : f 17 ≤ 23 := (bounds 17).2
  have b30 : f 11 ≤ 18 := by
    clear * - c0_11_17 baseu0 baseu17
    omega
  have b31 : f 11 ≤ 17 := by
    clear * - c0_11_20 baseu0 baseu20
    omega
  have baseu22 : f 22 ≤ 23 := (bounds 22).2
  have b32 : f 11 ≤ 16 := by
    clear * - c0_11_22 baseu0 baseu22
    omega
  have b33 : f 11 ≤ 11 := by
    clear * - c0_11_23 baseu0 baseu23
    omega
  have b34 : f 14 ≤ 21 := by
    clear * - c0_14_16 baseu0 baseu16
    omega
  have b35 : f 14 ≤ 20 := by
    clear * - c0_14_17 baseu0 baseu17
    omega
  have b36 : f 14 ≤ 19 := by
    clear * - c0_14_20 baseu0 baseu20
    omega
  have b37 : f 14 ≤ 18 := by
    clear * - c0_14_22 baseu0 baseu22
    omega
  have b38 : f 14 ≤ 11 := by
    clear * - c0_14_23 baseu0 baseu23
    omega
  have b39 : f 16 ≤ 22 := by
    clear * - c0_16_17 baseu0 baseu17
    omega
  have b40 : f 16 ≤ 20 := by
    clear * - c0_16_20 baseu0 baseu20
    omega
  have b41 : f 16 ≤ 19 := by
    clear * - c0_16_22 baseu0 baseu22
    omega
  have b42 : f 16 ≤ 11 := by
    clear * - c0_16_23 baseu0 baseu23
    omega
  have b43 : f 17 ≤ 21 := by
    clear * - c0_17_20 baseu0 baseu20
    omega
  have b44 : f 17 ≤ 20 := by
    clear * - c0_17_22 baseu0 baseu22
    omega
  have b45 : f 17 ≤ 11 := by
    clear * - c0_17_23 baseu0 baseu23
    omega
  have b46 : f 20 ≤ 21 := by
    clear * - c0_20_22 baseu0 baseu22
    omega
  have b47 : f 20 ≤ 11 := by
    clear * - c0_20_23 baseu0 baseu23
    omega
  have b48 : f 22 ≤ 11 := by
    clear * - c0_22_23 baseu0 baseu23
    omega
  have b49 : f 4 ≤ 10 := by
    clear * - c2_4_5 b4 b16
    omega
  have b50 : f 5 ≤ 10 := by
    clear * - c2_5_8 b4 b22
    omega
  have b51 : f 8 ≤ 10 := by
    clear * - c2_8_10 b4 b27
    omega
  have b52 : f 10 ≤ 10 := by
    clear * - c2_10_11 b4 b33
    omega
  have b53 : f 11 ≤ 10 := by
    clear * - c2_11_14 b4 b38
    omega
  have b54 : f 14 ≤ 10 := by
    clear * - c2_14_16 b4 b42
    omega
  have b55 : f 16 ≤ 10 := by
    clear * - c2_16_17 b4 b45
    omega
  have b56 : f 17 ≤ 10 := by
    clear * - c2_17_20 b4 b47
    omega
  have b57 : f 20 ≤ 10 := by
    clear * - c2_20_22 b4 b48
    omega
  have b58 : f 5 ≤ 9 := by
    clear * - c4_5_8 b49 b51
    omega
  have b59 : f 8 ≤ 9 := by
    clear * - c4_8_10 b49 b52
    omega
  have b60 : f 10 ≤ 9 := by
    clear * - c4_10_11 b49 b53
    omega
  have b61 : f 11 ≤ 9 := by
    clear * - c4_11_14 b49 b54
    omega
  have b62 : f 14 ≤ 9 := by
    clear * - c4_14_16 b49 b55
    omega
  have b63 : f 16 ≤ 9 := by
    clear * - c4_16_17 b49 b56
    omega
  have b64 : f 17 ≤ 9 := by
    clear * - c4_17_20 b49 b57
    omega
  have b65 : f 8 ≤ 8 := by
    clear * - c5_8_10 b58 b60
    omega
  have b66 : f 10 ≤ 8 := by
    clear * - c5_10_11 b58 b61
    omega
  have b67 : f 11 ≤ 8 := by
    clear * - c5_11_14 b58 b62
    omega
  have b68 : f 14 ≤ 8 := by
    clear * - c5_14_16 b58 b63
    omega
  have b69 : f 16 ≤ 8 := by
    clear * - c5_16_17 b58 b64
    omega
  have b70 : f 10 ≤ 7 := by
    clear * - c8_10_11 b65 b67
    omega
  have b71 : f 11 ≤ 7 := by
    clear * - c8_11_14 b65 b68
    omega
  have b72 : f 14 ≤ 7 := by
    clear * - c8_14_16 b65 b69
    omega
  have b73 : f 11 ≤ 6 := by
    clear * - c10_11_14 b70 b72
    omega
  have b74 : f 17 ≤ 8 := by
    clear * - c11_17_20 b73 b57
    omega
  have b75 : f 16 ≤ 7 := by
    clear * - c14_16_17 b72 b74
    omega
  have b76 : f 20 ≤ 9 := by
    clear * - c14_20_22 b72 b48
    omega
  have b77 : f 17 ≤ 7 := by
    clear * - c16_17_20 b75 b76
    omega
  have b78 : f 22 ≤ 10 := by
    clear * - c20_22_23 b76 baseu23
    omega
  have b79 : f 2 ≤ 10 := by
    clear * - c0_2_4 baseu0 b49
    omega
  have b80 : f 4 ≤ 9 := by
    clear * - c0_4_5 baseu0 b58
    omega
  have b81 : f 5 ≤ 8 := by
    clear * - c0_5_10 baseu0 b70
    omega
  have b82 : f 8 ≤ 7 := by
    clear * - c0_8_10 baseu0 b70
    omega
  have b83 : f 10 ≤ 6 := by
    clear * - c0_10_11 baseu0 b73
    omega
  have b84 : f 4 ≤ 8 := by
    clear * - c2_4_5 b79 b81
    omega
  have b85 : f 8 ≤ 6 := by
    clear * - c2_8_10 b79 b83
    omega
  have b86 : f 5 ≤ 7 := by
    clear * - c4_5_8 b84 b85
    omega
  have b87 : f 14 ≤ 6 := by
    clear * - c5_14_16 b86 b75
    omega
  have b88 : f 16 ≤ 6 := by
    clear * - c5_16_17 b86 b77
    omega
  have b89 : f 10 ≤ 5 := by
    clear * - c8_10_11 b85 b73
    omega
  have b90 : f 11 ≤ 5 := by
    clear * - c8_11_14 b85 b87
    omega
  have b91 : f 14 ≤ 5 := by
    clear * - c8_14_16 b85 b88
    omega
  have b92 : f 11 ≤ 4 := by
    clear * - c10_11_14 b89 b91
    omega
  have b93 : f 20 ≤ 8 := by
    clear * - c11_20_22 b92 b78
    omega
  have b94 : f 16 ≤ 5 := by
    clear * - c14_16_20 b91 b93
    omega
  have b95 : f 17 ≤ 6 := by
    clear * - c14_17_20 b91 b93
    omega
  have b96 : f 17 ≤ 5 := by
    clear * - c16_17_20 b94 b93
    omega
  have b97 : f 20 ≤ 7 := by
    clear * - c17_20_22 b96 b78
    omega
  have b98 : f 2 ≤ 9 := by
    clear * - c0_2_4 baseu0 b84
    omega
  have b99 : f 4 ≤ 7 := by
    clear * - c0_4_5 baseu0 b86
    omega
  have b100 : f 8 ≤ 5 := by
    clear * - c0_8_11 baseu0 b92
    omega
  have b101 : f 10 ≤ 4 := by
    clear * - c0_10_11 baseu0 b92
    omega
  have b102 : f 5 ≤ 6 := by
    clear * - c2_5_8 b98 b100
    omega
  have b103 : f 8 ≤ 4 := by
    clear * - c4_8_10 b99 b101
    omega
  have b104 : f 10 ≤ 3 := by
    clear * - c8_10_11 b103 b92
    omega
  have b105 : f 14 ≤ 4 := by
    clear * - c8_14_16 b103 b94
    omega
  have b106 : f 16 ≤ 4 := by
    clear * - c8_16_17 b103 b96
    omega
  have b107 : f 11 ≤ 3 := by
    clear * - c10_11_14 b104 b105
    omega
  have b108 : f 14 ≤ 3 := by
    clear * - c10_14_16 b104 b106
    omega
  have b109 : f 17 ≤ 4 := by
    clear * - c14_17_20 b108 b97
    omega
  have b110 : f 2 ≤ 8 := by
    clear * - c0_2_4 baseu0 b99
    omega
  have b111 : f 4 ≤ 6 := by
    clear * - c0_4_5 baseu0 b102
    omega
  have b112 : f 5 ≤ 5 := by
    clear * - c2_5_8 b110 b103
    omega
  have b113 : f 8 ≤ 3 := by
    clear * - c4_8_10 b111 b104
    omega
  have b114 : f 10 ≤ 2 := by
    clear * - c8_10_11 b113 b107
    omega
  have b115 : f 11 ≤ 2 := by
    clear * - c8_11_14 b113 b108
    omega
  have b116 : f 16 ≤ 3 := by
    clear * - c8_16_17 b113 b109
    omega
  have b117 : f 14 ≤ 2 := by
    clear * - c10_14_16 b114 b116
    omega
  have b118 : f 17 ≤ 3 := by
    clear * - c16_17_20 b116 b97
    omega
  have b119 : f 4 ≤ 5 := by
    clear * - c2_4_5 b110 b112
    omega
  have b120 : f 5 ≤ 4 := by
    clear * - c4_5_8 b119 b113
    omega
  have b121 : f 8 ≤ 2 := by
    clear * - c4_8_10 b119 b114
    omega
  have b122 : f 10 ≤ 1 := by
    clear * - c8_10_11 b121 b115
    omega
  have b123 : f 11 ≤ 1 := by
    clear * - c8_11_14 b121 b117
    omega
  have b124 : f 16 ≤ 2 := by
    clear * - c8_16_17 b121 b118
    omega
  have b125 : f 14 ≤ 1 := by
    clear * - c10_14_16 b122 b124
    omega
  have b126 : f 2 ≤ 7 := by
    clear * - c0_2_4 baseu0 b119
    omega
  have b127 : f 4 ≤ 4 := by
    clear * - c2_4_5 b126 b120
    omega
  have b128 : f 5 ≤ 3 := by
    clear * - c4_5_8 b127 b121
    omega
  have b129 : f 8 ≤ 1 := by
    clear * - c4_8_10 b127 b122
    omega
  have b130 : f 10 ≤ 0 := by
    clear * - c8_10_11 b129 b123
    omega
  have b131 : f 11 ≤ 0 := by
    clear * - c8_11_14 b129 b125
    omega
  have basel11 : 0 ≤ f 11 := (bounds 11).1
  have b132 : 1 ≤ f 14 := by
    clear * - c10_11_14 basel11 b130
    omega
  have b133 : 1 ≤ f 16 := by
    clear * - c10_11_16 basel11 b130
    omega
  have b134 : 1 ≤ f 17 := by
    clear * - c10_11_17 basel11 b130
    omega
  have b135 : 1 ≤ f 20 := by
    clear * - c10_11_20 basel11 b130
    omega
  have b136 : 1 ≤ f 22 := by
    clear * - c10_11_22 basel11 b130
    omega
  have b137 : 2 ≤ f 16 := by
    clear * - c10_14_16 b132 b130
    omega
  have b138 : 2 ≤ f 17 := by
    clear * - c10_14_17 b132 b130
    omega
  have b139 : 3 ≤ f 20 := by
    clear * - c10_14_20 b132 b130
    omega
  have b140 : 4 ≤ f 22 := by
    clear * - c10_14_22 b132 b130
    omega
  have b141 : 3 ≤ f 17 := by
    clear * - c10_16_17 b137 b130
    omega
  have b142 : 4 ≤ f 20 := by
    clear * - c10_16_20 b137 b130
    omega
  have b143 : 5 ≤ f 22 := by
    clear * - c10_16_22 b137 b130
    omega
  have b144 : 5 ≤ f 20 := by
    clear * - c10_17_20 b141 b130
    omega
  have b145 : 6 ≤ f 22 := by
    clear * - c10_17_22 b141 b130
    omega
  have b146 : 7 ≤ f 22 := by
    clear * - c10_20_22 b144 b130
    omega
  have b147 : 6 ≤ f 20 := by
    clear * - c14_17_20 b141 b125
    omega
  have b148 : 8 ≤ f 22 := by
    clear * - c14_20_22 b147 b125
    omega
  have b149 : 7 ≤ f 20 := by
    clear * - c16_17_20 b141 b124
    omega
  have b150 : 9 ≤ f 22 := by
    clear * - c16_17_22 b141 b124
    omega
  have b151 : 10 ≤ f 22 := by
    clear * - c16_20_22 b149 b124
    omega
  have basel4 : 0 ≤ f 4 := (bounds 4).1
  have b152 : 1 ≤ f 2 := by
    clear * - c2_4_10 basel4 b130
    omega
  have basel5 : 0 ≤ f 5 := (bounds 5).1
  have b153 : 1 ≤ f 4 := by
    clear * - c4_5_10 basel5 b130
    omega
  have basel8 : 0 ≤ f 8 := (bounds 8).1
  have b154 : 1 ≤ f 5 := by
    clear * - c5_8_10 basel8 b130
    omega
  have basel10 : 0 ≤ f 10 := (bounds 10).1
  have b155 : 1 ≤ f 8 := by
    clear * - c8_10_11 basel10 b131
    omega
  have b156 : 2 ≤ f 2 := by
    clear * - c2_4_8 b153 b129
    omega
  have b157 : 5 ≤ f 2 := by
    clear * - c2_8_10 b155 b130
    omega
  have b158 : 2 ≤ f 4 := by
    clear * - c4_5_8 b154 b129
    omega
  have b159 : 4 ≤ f 4 := by
    clear * - c4_8_10 b155 b130
    omega
  have b160 : 3 ≤ f 5 := by
    clear * - c5_8_10 b155 b130
    omega
  have b161 : 7 ≤ f 2 := by
    clear * - c2_4_5 b159 b128
    omega
  have basel0 : 11 ≤ f 0 := le_of_eq left.symm
  have basel23 : 12 ≤ f 23 := le_of_eq right.symm
  exact ⟨le_antisymm baseu0 basel0, le_antisymm b126 b161, le_antisymm b127 b159, le_antisymm b128 b160, le_antisymm b129 b155, le_antisymm b130 basel10, le_antisymm b131 basel11, le_antisymm b125 b132, le_antisymm b124 b137, le_antisymm b118 b141, le_antisymm b97 b149, le_antisymm b78 b151, le_antisymm baseu23 basel23⟩
theorem fixed1 (f : ℕ → ℤ) (bounds : ∀ i, 0 ≤ f i ∧ f i ≤ 23) (left : f 0 = 12) (right : f 23 = 11)
    (c0_1_3 : 3 * f 1 < 2 * f 0 + 1 * f 3)
    (c0_1_6 : 6 * f 1 < 5 * f 0 + 1 * f 6)
    (c0_1_12 : 12 * f 1 < 11 * f 0 + 1 * f 12)
    (c0_1_23 : 23 * f 1 < 22 * f 0 + 1 * f 23)
    (c0_3_6 : 6 * f 3 < 3 * f 0 + 3 * f 6)
    (c0_3_7 : 7 * f 3 < 4 * f 0 + 3 * f 7)
    (c0_3_9 : 9 * f 3 < 6 * f 0 + 3 * f 9)
    (c0_3_12 : 12 * f 3 < 9 * f 0 + 3 * f 12)
    (c0_3_18 : 18 * f 3 < 15 * f 0 + 3 * f 18)
    (c0_3_23 : 23 * f 3 < 20 * f 0 + 3 * f 23)
    (c0_6_7 : 7 * f 6 < 1 * f 0 + 6 * f 7)
    (c0_6_9 : 9 * f 6 < 3 * f 0 + 6 * f 9)
    (c0_6_12 : 12 * f 6 < 6 * f 0 + 6 * f 12)
    (c0_6_15 : 15 * f 6 < 9 * f 0 + 6 * f 15)
    (c0_6_18 : 18 * f 6 < 12 * f 0 + 6 * f 18)
    (c0_6_23 : 23 * f 6 < 17 * f 0 + 6 * f 23)
    (c0_7_9 : 9 * f 7 < 2 * f 0 + 7 * f 9)
    (c0_7_12 : 12 * f 7 < 5 * f 0 + 7 * f 12)
    (c0_7_13 : 13 * f 7 < 6 * f 0 + 7 * f 13)
    (c0_7_18 : 18 * f 7 < 11 * f 0 + 7 * f 18)
    (c0_7_21 : 21 * f 7 < 14 * f 0 + 7 * f 21)
    (c0_7_23 : 23 * f 7 < 16 * f 0 + 7 * f 23)
    (c0_9_12 : 12 * f 9 < 3 * f 0 + 9 * f 12)
    (c0_9_13 : 13 * f 9 < 4 * f 0 + 9 * f 13)
    (c0_9_15 : 15 * f 9 < 6 * f 0 + 9 * f 15)
    (c0_9_18 : 18 * f 9 < 9 * f 0 + 9 * f 18)
    (c0_9_21 : 21 * f 9 < 12 * f 0 + 9 * f 21)
    (c0_9_23 : 23 * f 9 < 14 * f 0 + 9 * f 23)
    (c0_12_13 : 13 * f 12 < 1 * f 0 + 12 * f 13)
    (c0_12_15 : 15 * f 12 < 3 * f 0 + 12 * f 15)
    (c0_12_18 : 18 * f 12 < 6 * f 0 + 12 * f 18)
    (c0_12_19 : 19 * f 12 < 7 * f 0 + 12 * f 19)
    (c0_12_23 : 23 * f 12 < 11 * f 0 + 12 * f 23)
    (c0_13_15 : 15 * f 13 < 2 * f 0 + 13 * f 15)
    (c0_13_18 : 18 * f 13 < 5 * f 0 + 13 * f 18)
    (c0_13_21 : 21 * f 13 < 8 * f 0 + 13 * f 21)
    (c0_13_23 : 23 * f 13 < 10 * f 0 + 13 * f 23)
    (c0_15_18 : 18 * f 15 < 3 * f 0 + 15 * f 18)
    (c0_15_19 : 19 * f 15 < 4 * f 0 + 15 * f 19)
    (c0_15_21 : 21 * f 15 < 6 * f 0 + 15 * f 21)
    (c0_15_23 : 23 * f 15 < 8 * f 0 + 15 * f 23)
    (c0_18_19 : 19 * f 18 < 1 * f 0 + 18 * f 19)
    (c0_18_21 : 21 * f 18 < 3 * f 0 + 18 * f 21)
    (c0_18_23 : 23 * f 18 < 5 * f 0 + 18 * f 23)
    (c0_19_21 : 21 * f 19 < 2 * f 0 + 19 * f 21)
    (c0_19_23 : 23 * f 19 < 4 * f 0 + 19 * f 23)
    (c0_21_23 : 23 * f 21 < 2 * f 0 + 21 * f 23)
    (c1_3_6 : 5 * f 3 < 3 * f 1 + 2 * f 6)
    (c1_6_7 : 6 * f 6 < 1 * f 1 + 5 * f 7)
    (c1_7_9 : 8 * f 7 < 2 * f 1 + 6 * f 9)
    (c1_9_12 : 11 * f 9 < 3 * f 1 + 8 * f 12)
    (c1_12_13 : 12 * f 12 < 1 * f 1 + 11 * f 13)
    (c1_13_15 : 14 * f 13 < 2 * f 1 + 12 * f 15)
    (c1_15_18 : 17 * f 15 < 3 * f 1 + 14 * f 18)
    (c1_18_19 : 18 * f 18 < 1 * f 1 + 17 * f 19)
    (c1_19_21 : 20 * f 19 < 2 * f 1 + 18 * f 21)
    (c1_21_23 : 22 * f 21 < 2 * f 1 + 20 * f 23)
    (c3_6_7 : 4 * f 6 < 1 * f 3 + 3 * f 7)
    (c3_7_9 : 6 * f 7 < 2 * f 3 + 4 * f 9)
    (c3_9_12 : 9 * f 9 < 3 * f 3 + 6 * f 12)
    (c3_12_13 : 10 * f 12 < 1 * f 3 + 9 * f 13)
    (c3_13_15 : 12 * f 13 < 2 * f 3 + 10 * f 15)
    (c3_15_18 : 15 * f 15 < 3 * f 3 + 12 * f 18)
    (c3_18_19 : 16 * f 18 < 1 * f 3 + 15 * f 19)
    (c3_19_21 : 18 * f 19 < 2 * f 3 + 16 * f 21)
    (c6_7_9 : 3 * f 7 < 2 * f 6 + 1 * f 9)
    (c6_9_12 : 6 * f 9 < 3 * f 6 + 3 * f 12)
    (c6_12_13 : 7 * f 12 < 1 * f 6 + 6 * f 13)
    (c6_13_15 : 9 * f 13 < 2 * f 6 + 7 * f 15)
    (c6_15_18 : 12 * f 15 < 3 * f 6 + 9 * f 18)
    (c6_18_19 : 13 * f 18 < 1 * f 6 + 12 * f 19)
    (c7_9_12 : 5 * f 9 < 3 * f 7 + 2 * f 12)
    (c7_12_13 : 6 * f 12 < 1 * f 7 + 5 * f 13)
    (c7_13_15 : 8 * f 13 < 2 * f 7 + 6 * f 15)
    (c7_15_18 : 11 * f 15 < 3 * f 7 + 8 * f 18)
    (c9_12_13 : 4 * f 12 < 1 * f 9 + 3 * f 13)
    (c9_13_15 : 6 * f 13 < 2 * f 9 + 4 * f 15)
    (c12_15_18 : 6 * f 15 < 3 * f 12 + 3 * f 18)
    (c13_19_21 : 8 * f 19 < 2 * f 13 + 6 * f 21)
    (c13_21_23 : 10 * f 21 < 2 * f 13 + 8 * f 23)
    (c15_18_19 : 4 * f 18 < 1 * f 15 + 3 * f 19)
    (c15_19_21 : 6 * f 19 < 2 * f 15 + 4 * f 21)
    (c19_21_23 : 4 * f 21 < 2 * f 19 + 2 * f 23)
    (c18_19_21 : 3 * f 19 < 2 * f 18 + 1 * f 21)
    (c7_18_19 : 12 * f 18 < 1 * f 7 + 11 * f 19)
    (c9_15_18 : 9 * f 15 < 3 * f 9 + 6 * f 18)
    (c12_13_15 : 3 * f 13 < 2 * f 12 + 1 * f 15)
    (c13_15_18 : 5 * f 15 < 3 * f 13 + 2 * f 18)
    (c13_15_19 : 6 * f 15 < 4 * f 13 + 2 * f 19)
    (c13_15_21 : 8 * f 15 < 6 * f 13 + 2 * f 21)
    (c13_18_19 : 6 * f 18 < 1 * f 13 + 5 * f 19)
    (c13_18_21 : 8 * f 18 < 3 * f 13 + 5 * f 21)
    (c1_3_12 : 11 * f 3 < 9 * f 1 + 2 * f 12)
    (c3_6_12 : 9 * f 6 < 6 * f 3 + 3 * f 12)
    (c6_7_12 : 6 * f 7 < 5 * f 6 + 1 * f 12)
    (c12_15_19 : 7 * f 15 < 4 * f 12 + 3 * f 19)
    (c12_15_21 : 9 * f 15 < 6 * f 12 + 3 * f 21)
    (c12_18_19 : 7 * f 18 < 1 * f 12 + 6 * f 19)
    (c12_18_21 : 9 * f 18 < 3 * f 12 + 6 * f 21)
    (c12_19_21 : 9 * f 19 < 2 * f 12 + 7 * f 21)
    (c1_3_9 : 8 * f 3 < 6 * f 1 + 2 * f 9)
    (c1_7_12 : 11 * f 7 < 5 * f 1 + 6 * f 12)
    (c3_6_9 : 6 * f 6 < 3 * f 3 + 3 * f 9)
    (c1_3_7 : 6 * f 3 < 4 * f 1 + 2 * f 7)
    : f 0 = 12 ∧ f 1 = 10 ∧ f 3 = 7 ∧ f 6 = 3 ∧ f 7 = 2 ∧ f 9 = 1 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 15 = 1 ∧ f 18 = 3 ∧ f 19 = 4 ∧ f 21 = 7 ∧ f 23 = 11 := by
  have baseu0 : f 0 ≤ 12 := le_of_eq left
  have baseu3 : f 3 ≤ 23 := (bounds 3).2
  have b0 : f 1 ≤ 15 := by
    clear * - c0_1_3 baseu0 baseu3
    omega
  have baseu6 : f 6 ≤ 23 := (bounds 6).2
  have b1 : f 1 ≤ 13 := by
    clear * - c0_1_6 baseu0 baseu6
    omega
  have baseu12 : f 12 ≤ 23 := (bounds 12).2
  have b2 : f 1 ≤ 12 := by
    clear * - c0_1_12 baseu0 baseu12
    omega
  have baseu23 : f 23 ≤ 11 := le_of_eq right
  have b3 : f 1 ≤ 11 := by
    clear * - c0_1_23 baseu0 baseu23
    omega
  have b4 : f 3 ≤ 17 := by
    clear * - c0_3_6 baseu0 baseu6
    omega
  have baseu7 : f 7 ≤ 23 := (bounds 7).2
  have b5 : f 3 ≤ 16 := by
    clear * - c0_3_7 baseu0 baseu7
    omega
  have baseu9 : f 9 ≤ 23 := (bounds 9).2
  have b6 : f 3 ≤ 15 := by
    clear * - c0_3_9 baseu0 baseu9
    omega
  have b7 : f 3 ≤ 14 := by
    clear * - c0_3_12 baseu0 baseu12
    omega
  have baseu18 : f 18 ≤ 23 := (bounds 18).2
  have b8 : f 3 ≤ 13 := by
    clear * - c0_3_18 baseu0 baseu18
    omega
  have b9 : f 3 ≤ 11 := by
    clear * - c0_3_23 baseu0 baseu23
    omega
  have b10 : f 6 ≤ 21 := by
    clear * - c0_6_7 baseu0 baseu7
    omega
  have b11 : f 6 ≤ 19 := by
    clear * - c0_6_9 baseu0 baseu9
    omega
  have b12 : f 6 ≤ 17 := by
    clear * - c0_6_12 baseu0 baseu12
    omega
  have baseu15 : f 15 ≤ 23 := (bounds 15).2
  have b13 : f 6 ≤ 16 := by
    clear * - c0_6_15 baseu0 baseu15
    omega
  have b14 : f 6 ≤ 15 := by
    clear * - c0_6_18 baseu0 baseu18
    omega
  have b15 : f 6 ≤ 11 := by
    clear * - c0_6_23 baseu0 baseu23
    omega
  have b16 : f 7 ≤ 20 := by
    clear * - c0_7_9 baseu0 baseu9
    omega
  have b17 : f 7 ≤ 18 := by
    clear * - c0_7_12 baseu0 baseu12
    omega
  have baseu13 : f 13 ≤ 23 := (bounds 13).2
  have b18 : f 7 ≤ 17 := by
    clear * - c0_7_13 baseu0 baseu13
    omega
  have b19 : f 7 ≤ 16 := by
    clear * - c0_7_18 baseu0 baseu18
    omega
  have baseu21 : f 21 ≤ 23 := (bounds 21).2
  have b20 : f 7 ≤ 15 := by
    clear * - c0_7_21 baseu0 baseu21
    omega
  have b21 : f 7 ≤ 11 := by
    clear * - c0_7_23 baseu0 baseu23
    omega
  have b22 : f 9 ≤ 20 := by
    clear * - c0_9_12 baseu0 baseu12
    omega
  have b23 : f 9 ≤ 19 := by
    clear * - c0_9_13 baseu0 baseu13
    omega
  have b24 : f 9 ≤ 18 := by
    clear * - c0_9_15 baseu0 baseu15
    omega
  have b25 : f 9 ≤ 17 := by
    clear * - c0_9_18 baseu0 baseu18
    omega
  have b26 : f 9 ≤ 16 := by
    clear * - c0_9_21 baseu0 baseu21
    omega
  have b27 : f 9 ≤ 11 := by
    clear * - c0_9_23 baseu0 baseu23
    omega
  have b28 : f 12 ≤ 22 := by
    clear * - c0_12_13 baseu0 baseu13
    omega
  have b29 : f 12 ≤ 20 := by
    clear * - c0_12_15 baseu0 baseu15
    omega
  have b30 : f 12 ≤ 19 := by
    clear * - c0_12_18 baseu0 baseu18
    omega
  have baseu19 : f 19 ≤ 23 := (bounds 19).2
  have b31 : f 12 ≤ 18 := by
    clear * - c0_12_19 baseu0 baseu19
    omega
  have b32 : f 12 ≤ 11 := by
    clear * - c0_12_23 baseu0 baseu23
    omega
  have b33 : f 13 ≤ 21 := by
    clear * - c0_13_15 baseu0 baseu15
    omega
  have b34 : f 13 ≤ 19 := by
    clear * - c0_13_18 baseu0 baseu18
    omega
  have b35 : f 13 ≤ 18 := by
    clear * - c0_13_21 baseu0 baseu21
    omega
  have b36 : f 13 ≤ 11 := by
    clear * - c0_13_23 baseu0 baseu23
    omega
  have b37 : f 15 ≤ 21 := by
    clear * - c0_15_18 baseu0 baseu18
    omega
  have b38 : f 15 ≤ 20 := by
    clear * - c0_15_19 baseu0 baseu19
    omega
  have b39 : f 15 ≤ 19 := by
    clear * - c0_15_21 baseu0 baseu21
    omega
  have b40 : f 15 ≤ 11 := by
    clear * - c0_15_23 baseu0 baseu23
    omega
  have b41 : f 18 ≤ 22 := by
    clear * - c0_18_19 baseu0 baseu19
    omega
  have b42 : f 18 ≤ 21 := by
    clear * - c0_18_21 baseu0 baseu21
    omega
  have b43 : f 18 ≤ 11 := by
    clear * - c0_18_23 baseu0 baseu23
    omega
  have b44 : f 19 ≤ 21 := by
    clear * - c0_19_21 baseu0 baseu21
    omega
  have b45 : f 19 ≤ 11 := by
    clear * - c0_19_23 baseu0 baseu23
    omega
  have b46 : f 21 ≤ 11 := by
    clear * - c0_21_23 baseu0 baseu23
    omega
  have b47 : f 3 ≤ 10 := by
    clear * - c1_3_6 b3 b15
    omega
  have b48 : f 6 ≤ 10 := by
    clear * - c1_6_7 b3 b21
    omega
  have b49 : f 7 ≤ 10 := by
    clear * - c1_7_9 b3 b27
    omega
  have b50 : f 9 ≤ 10 := by
    clear * - c1_9_12 b3 b32
    omega
  have b51 : f 12 ≤ 10 := by
    clear * - c1_12_13 b3 b36
    omega
  have b52 : f 13 ≤ 10 := by
    clear * - c1_13_15 b3 b40
    omega
  have b53 : f 15 ≤ 10 := by
    clear * - c1_15_18 b3 b43
    omega
  have b54 : f 18 ≤ 10 := by
    clear * - c1_18_19 b3 b45
    omega
  have b55 : f 19 ≤ 10 := by
    clear * - c1_19_21 b3 b46
    omega
  have b56 : f 21 ≤ 10 := by
    clear * - c1_21_23 b3 baseu23
    omega
  have b57 : f 6 ≤ 9 := by
    clear * - c3_6_7 b47 b49
    omega
  have b58 : f 7 ≤ 9 := by
    clear * - c3_7_9 b47 b50
    omega
  have b59 : f 9 ≤ 9 := by
    clear * - c3_9_12 b47 b51
    omega
  have b60 : f 12 ≤ 9 := by
    clear * - c3_12_13 b47 b52
    omega
  have b61 : f 13 ≤ 9 := by
    clear * - c3_13_15 b47 b53
    omega
  have b62 : f 15 ≤ 9 := by
    clear * - c3_15_18 b47 b54
    omega
  have b63 : f 18 ≤ 9 := by
    clear * - c3_18_19 b47 b55
    omega
  have b64 : f 19 ≤ 9 := by
    clear * - c3_19_21 b47 b56
    omega
  have b65 : f 7 ≤ 8 := by
    clear * - c6_7_9 b57 b59
    omega
  have b66 : f 9 ≤ 8 := by
    clear * - c6_9_12 b57 b60
    omega
  have b67 : f 12 ≤ 8 := by
    clear * - c6_12_13 b57 b61
    omega
  have b68 : f 13 ≤ 8 := by
    clear * - c6_13_15 b57 b62
    omega
  have b69 : f 15 ≤ 8 := by
    clear * - c6_15_18 b57 b63
    omega
  have b70 : f 18 ≤ 8 := by
    clear * - c6_18_19 b57 b64
    omega
  have b71 : f 9 ≤ 7 := by
    clear * - c7_9_12 b65 b67
    omega
  have b72 : f 12 ≤ 7 := by
    clear * - c7_12_13 b65 b68
    omega
  have b73 : f 13 ≤ 7 := by
    clear * - c7_13_15 b65 b69
    omega
  have b74 : f 15 ≤ 7 := by
    clear * - c7_15_18 b65 b70
    omega
  have b75 : f 12 ≤ 6 := by
    clear * - c9_12_13 b71 b73
    omega
  have b76 : f 13 ≤ 6 := by
    clear * - c9_13_15 b71 b74
    omega
  have b77 : f 15 ≤ 6 := by
    clear * - c12_15_18 b75 b70
    omega
  have b78 : f 19 ≤ 8 := by
    clear * - c13_19_21 b76 b56
    omega
  have b79 : f 21 ≤ 9 := by
    clear * - c13_21_23 b76 baseu23
    omega
  have b80 : f 18 ≤ 7 := by
    clear * - c15_18_19 b77 b78
    omega
  have b81 : f 19 ≤ 7 := by
    clear * - c15_19_21 b77 b79
    omega
  have b82 : f 21 ≤ 8 := by
    clear * - c19_21_23 b81 baseu23
    omega
  have b83 : f 6 ≤ 8 := by
    clear * - c0_6_7 baseu0 b65
    omega
  have b84 : f 3 ≤ 9 := by
    clear * - c1_3_6 b3 b83
    omega
  have b85 : f 7 ≤ 7 := by
    clear * - c1_7_9 b3 b71
    omega
  have b86 : f 6 ≤ 7 := by
    clear * - c3_6_7 b84 b85
    omega
  have b87 : f 9 ≤ 6 := by
    clear * - c3_9_12 b84 b75
    omega
  have b88 : f 7 ≤ 6 := by
    clear * - c6_7_9 b86 b87
    omega
  have b89 : f 18 ≤ 6 := by
    clear * - c6_18_19 b86 b81
    omega
  have b90 : f 9 ≤ 5 := by
    clear * - c7_9_12 b88 b75
    omega
  have b91 : f 12 ≤ 5 := by
    clear * - c7_12_13 b88 b76
    omega
  have b92 : f 13 ≤ 5 := by
    clear * - c7_13_15 b88 b77
    omega
  have b93 : f 15 ≤ 5 := by
    clear * - c7_15_18 b88 b89
    omega
  have b94 : f 12 ≤ 4 := by
    clear * - c9_12_13 b90 b92
    omega
  have b95 : f 13 ≤ 4 := by
    clear * - c9_13_15 b90 b93
    omega
  have b96 : f 15 ≤ 4 := by
    clear * - c12_15_18 b94 b89
    omega
  have b97 : f 19 ≤ 6 := by
    clear * - c13_19_21 b95 b82
    omega
  have b98 : f 18 ≤ 5 := by
    clear * - c15_18_19 b96 b97
    omega
  have b99 : f 19 ≤ 5 := by
    clear * - c18_19_21 b98 b82
    omega
  have b100 : f 21 ≤ 7 := by
    clear * - c19_21_23 b99 baseu23
    omega
  have b101 : f 1 ≤ 10 := by
    clear * - c0_1_3 baseu0 b84
    omega
  have b102 : f 6 ≤ 6 := by
    clear * - c0_6_7 baseu0 b88
    omega
  have b103 : f 3 ≤ 8 := by
    clear * - c1_3_6 b101 b102
    omega
  have b104 : f 7 ≤ 5 := by
    clear * - c3_7_9 b103 b90
    omega
  have b105 : f 9 ≤ 4 := by
    clear * - c6_9_12 b102 b94
    omega
  have b106 : f 18 ≤ 4 := by
    clear * - c7_18_19 b104 b99
    omega
  have b107 : f 12 ≤ 3 := by
    clear * - c9_12_13 b105 b95
    omega
  have b108 : f 13 ≤ 3 := by
    clear * - c9_13_15 b105 b96
    omega
  have b109 : f 15 ≤ 3 := by
    clear * - c9_15_18 b105 b106
    omega
  have b110 : f 13 ≤ 2 := by
    clear * - c12_13_15 b107 b109
    omega
  have b111 : f 15 ≤ 2 := by
    clear * - c13_15_18 b110 b106
    omega
  have b112 : f 19 ≤ 4 := by
    clear * - c18_19_21 b106 b100
    omega
  have b113 : f 6 ≤ 5 := by
    clear * - c0_6_7 baseu0 b104
    omega
  have b114 : f 12 ≤ 2 := by
    clear * - c0_12_13 baseu0 b110
    omega
  have b115 : f 3 ≤ 7 := by
    clear * - c1_3_6 b101 b113
    omega
  have b116 : f 7 ≤ 4 := by
    clear * - c3_7_9 b115 b105
    omega
  have b117 : f 9 ≤ 3 := by
    clear * - c3_9_12 b115 b114
    omega
  have b118 : f 18 ≤ 3 := by
    clear * - c7_18_19 b116 b112
    omega
  have b119 : f 13 ≤ 1 := by
    clear * - c12_13_15 b114 b111
    omega
  have b120 : f 15 ≤ 1 := by
    clear * - c13_15_18 b119 b118
    omega
  have b121 : f 12 ≤ 1 := by
    clear * - c0_12_13 baseu0 b119
    omega
  have b122 : f 6 ≤ 4 := by
    clear * - c1_6_7 b101 b116
    omega
  have b123 : f 9 ≤ 2 := by
    clear * - c3_9_12 b115 b121
    omega
  have b124 : f 7 ≤ 3 := by
    clear * - c6_7_9 b122 b123
    omega
  have b125 : f 13 ≤ 0 := by
    clear * - c12_13_15 b121 b120
    omega
  have basel15 : 0 ≤ f 15 := (bounds 15).1
  have b126 : 1 ≤ f 18 := by
    clear * - c13_15_18 basel15 b125
    omega
  have b127 : 1 ≤ f 19 := by
    clear * - c13_15_19 basel15 b125
    omega
  have b128 : 1 ≤ f 21 := by
    clear * - c13_15_21 basel15 b125
    omega
  have b129 : 2 ≤ f 19 := by
    clear * - c13_18_19 b126 b125
    omega
  have b130 : 2 ≤ f 21 := by
    clear * - c13_18_21 b126 b125
    omega
  have b131 : 3 ≤ f 21 := by
    clear * - c13_19_21 b129 b125
    omega
  have b132 : f 12 ≤ 0 := by
    clear * - c0_12_13 baseu0 b125
    omega
  have basel3 : 0 ≤ f 3 := (bounds 3).1
  have b133 : 1 ≤ f 1 := by
    clear * - c1_3_12 basel3 b132
    omega
  have b134 : f 6 ≤ 3 := by
    clear * - c3_6_7 b115 b124
    omega
  have basel6 : 0 ≤ f 6 := (bounds 6).1
  have b135 : 1 ≤ f 3 := by
    clear * - c3_6_12 basel6 b132
    omega
  have b136 : f 7 ≤ 2 := by
    clear * - c6_7_9 b134 b123
    omega
  have basel7 : 0 ≤ f 7 := (bounds 7).1
  have b137 : 1 ≤ f 6 := by
    clear * - c6_7_12 basel7 b132
    omega
  have b138 : f 9 ≤ 1 := by
    clear * - c6_9_12 b134 b132
    omega
  have basel9 : 0 ≤ f 9 := (bounds 9).1
  have b139 : 1 ≤ f 7 := by
    clear * - c7_9_12 basel9 b132
    omega
  have basel12 : 0 ≤ f 12 := (bounds 12).1
  have b140 : 1 ≤ f 9 := by
    clear * - c9_12_13 basel12 b125
    omega
  have basel13 : 0 ≤ f 13 := (bounds 13).1
  have b141 : 1 ≤ f 15 := by
    clear * - c12_13_15 basel13 b132
    omega
  have b142 : 3 ≤ f 18 := by
    clear * - c12_15_18 b141 b132
    omega
  have b143 : 3 ≤ f 19 := by
    clear * - c12_15_19 b141 b132
    omega
  have b144 : 4 ≤ f 21 := by
    clear * - c12_15_21 b141 b132
    omega
  have b145 : 4 ≤ f 19 := by
    clear * - c12_18_19 b142 b132
    omega
  have b146 : 5 ≤ f 21 := by
    clear * - c12_18_21 b142 b132
    omega
  have b147 : 6 ≤ f 21 := by
    clear * - c12_19_21 b145 b132
    omega
  have b148 : 7 ≤ f 21 := by
    clear * - c18_19_21 b145 b118
    omega
  have b149 : 2 ≤ f 1 := by
    clear * - c1_3_9 b135 b138
    omega
  have b150 : 3 ≤ f 1 := by
    clear * - c1_7_12 b139 b132
    omega
  have b151 : 4 ≤ f 1 := by
    clear * - c1_9_12 b140 b132
    omega
  have b152 : 2 ≤ f 3 := by
    clear * - c3_6_9 b137 b138
    omega
  have b153 : 4 ≤ f 3 := by
    clear * - c3_9_12 b140 b132
    omega
  have b154 : 2 ≤ f 6 := by
    clear * - c6_7_9 b139 b138
    omega
  have b155 : 3 ≤ f 6 := by
    clear * - c6_9_12 b140 b132
    omega
  have b156 : 2 ≤ f 7 := by
    clear * - c7_9_12 b140 b132
    omega
  have b157 : 5 ≤ f 1 := by
    clear * - c1_3_6 b153 b134
    omega
  have b158 : 6 ≤ f 1 := by
    clear * - c1_3_7 b153 b136
    omega
  have b159 : 9 ≤ f 1 := by
    clear * - c1_6_7 b155 b136
    omega
  have b160 : 7 ≤ f 3 := by
    clear * - c3_6_7 b155 b136
    omega
  have b161 : 10 ≤ f 1 := by
    clear * - c1_3_6 b160 b134
    omega
  have basel0 : 12 ≤ f 0 := le_of_eq left.symm
  have basel23 : 11 ≤ f 23 := le_of_eq right.symm
  exact ⟨le_antisymm baseu0 basel0, le_antisymm b101 b161, le_antisymm b115 b160, le_antisymm b134 b155, le_antisymm b136 b156, le_antisymm b138 b140, le_antisymm b132 basel12, le_antisymm b125 basel13, le_antisymm b120 b141, le_antisymm b118 b142, le_antisymm b112 b145, le_antisymm b100 b148, le_antisymm baseu23 basel23⟩
end Convex24
end

namespace Convex24
open Finset
def row : List ℤ := [11, 13, 7, 16, 4, 3, 20, 21, 1, 22, 0, 0, 23, 23, 1, 22, 2, 3, 20, 19, 7, 16, 10, 12]
def TestsMask (m : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ i j k : ℕ, i < j → j < k → k < 24 →
    let lhs := ((k:ℤ)-i)*f j
    let rhs := ((k:ℤ)-j)*f i+((j:ℤ)-i)*f k
    if m / 2^(j-1) % 2 = 0 then lhs < rhs else rhs < lhs


private theorem flipped (a b c u v : ℤ) (h : v*a+u*c < (u+v)*b) :
    (u+v)*(23-b) < v*(23-a)+u*(23-c) := by linarith only [h]

private theorem flipped_val {a k : ℤ} (h : 23-a=k) : a=23-k := by omega

theorem shape0 (f : ℕ → ℤ) (hb : ∀ i, 0 ≤ f i ∧ f i ≤ 23) (h : TestsMask 1464677 f) (ha : f 0 = 11) (hz : f 23 = 12) :
    ∀ i : Fin 24, f i = row[i.val]! := by
  obtain ⟨v0_0, v0_2, v0_4, v0_5, v0_8, v0_10, v0_11, v0_14, v0_16, v0_17, v0_20, v0_22, v0_23⟩ := fixed0 f hb ha hz
    (h 0 2 4 (by decide) (by decide) (by decide))
    (h 0 2 5 (by decide) (by decide) (by decide))
    (h 0 2 8 (by decide) (by decide) (by decide))
    (h 0 2 14 (by decide) (by decide) (by decide))
    (h 0 2 23 (by decide) (by decide) (by decide))
    (h 0 4 5 (by decide) (by decide) (by decide))
    (h 0 4 8 (by decide) (by decide) (by decide))
    (h 0 4 10 (by decide) (by decide) (by decide))
    (h 0 4 14 (by decide) (by decide) (by decide))
    (h 0 4 16 (by decide) (by decide) (by decide))
    (h 0 4 23 (by decide) (by decide) (by decide))
    (h 0 5 8 (by decide) (by decide) (by decide))
    (h 0 5 10 (by decide) (by decide) (by decide))
    (h 0 5 14 (by decide) (by decide) (by decide))
    (h 0 5 16 (by decide) (by decide) (by decide))
    (h 0 5 20 (by decide) (by decide) (by decide))
    (h 0 5 23 (by decide) (by decide) (by decide))
    (h 0 8 10 (by decide) (by decide) (by decide))
    (h 0 8 11 (by decide) (by decide) (by decide))
    (h 0 8 14 (by decide) (by decide) (by decide))
    (h 0 8 16 (by decide) (by decide) (by decide))
    (h 0 8 20 (by decide) (by decide) (by decide))
    (h 0 8 23 (by decide) (by decide) (by decide))
    (h 0 10 11 (by decide) (by decide) (by decide))
    (h 0 10 14 (by decide) (by decide) (by decide))
    (h 0 10 16 (by decide) (by decide) (by decide))
    (h 0 10 20 (by decide) (by decide) (by decide))
    (h 0 10 23 (by decide) (by decide) (by decide))
    (h 0 11 14 (by decide) (by decide) (by decide))
    (h 0 11 16 (by decide) (by decide) (by decide))
    (h 0 11 17 (by decide) (by decide) (by decide))
    (h 0 11 20 (by decide) (by decide) (by decide))
    (h 0 11 22 (by decide) (by decide) (by decide))
    (h 0 11 23 (by decide) (by decide) (by decide))
    (h 0 14 16 (by decide) (by decide) (by decide))
    (h 0 14 17 (by decide) (by decide) (by decide))
    (h 0 14 20 (by decide) (by decide) (by decide))
    (h 0 14 22 (by decide) (by decide) (by decide))
    (h 0 14 23 (by decide) (by decide) (by decide))
    (h 0 16 17 (by decide) (by decide) (by decide))
    (h 0 16 20 (by decide) (by decide) (by decide))
    (h 0 16 22 (by decide) (by decide) (by decide))
    (h 0 16 23 (by decide) (by decide) (by decide))
    (h 0 17 20 (by decide) (by decide) (by decide))
    (h 0 17 22 (by decide) (by decide) (by decide))
    (h 0 17 23 (by decide) (by decide) (by decide))
    (h 0 20 22 (by decide) (by decide) (by decide))
    (h 0 20 23 (by decide) (by decide) (by decide))
    (h 0 22 23 (by decide) (by decide) (by decide))
    (h 2 4 5 (by decide) (by decide) (by decide))
    (h 2 5 8 (by decide) (by decide) (by decide))
    (h 2 8 10 (by decide) (by decide) (by decide))
    (h 2 10 11 (by decide) (by decide) (by decide))
    (h 2 11 14 (by decide) (by decide) (by decide))
    (h 2 14 16 (by decide) (by decide) (by decide))
    (h 2 16 17 (by decide) (by decide) (by decide))
    (h 2 17 20 (by decide) (by decide) (by decide))
    (h 2 20 22 (by decide) (by decide) (by decide))
    (h 4 5 8 (by decide) (by decide) (by decide))
    (h 4 8 10 (by decide) (by decide) (by decide))
    (h 4 10 11 (by decide) (by decide) (by decide))
    (h 4 11 14 (by decide) (by decide) (by decide))
    (h 4 14 16 (by decide) (by decide) (by decide))
    (h 4 16 17 (by decide) (by decide) (by decide))
    (h 4 17 20 (by decide) (by decide) (by decide))
    (h 5 8 10 (by decide) (by decide) (by decide))
    (h 5 10 11 (by decide) (by decide) (by decide))
    (h 5 11 14 (by decide) (by decide) (by decide))
    (h 5 14 16 (by decide) (by decide) (by decide))
    (h 5 16 17 (by decide) (by decide) (by decide))
    (h 8 10 11 (by decide) (by decide) (by decide))
    (h 8 11 14 (by decide) (by decide) (by decide))
    (h 8 14 16 (by decide) (by decide) (by decide))
    (h 10 11 14 (by decide) (by decide) (by decide))
    (h 11 17 20 (by decide) (by decide) (by decide))
    (h 14 16 17 (by decide) (by decide) (by decide))
    (h 14 20 22 (by decide) (by decide) (by decide))
    (h 16 17 20 (by decide) (by decide) (by decide))
    (h 20 22 23 (by decide) (by decide) (by decide))
    (h 11 20 22 (by decide) (by decide) (by decide))
    (h 14 16 20 (by decide) (by decide) (by decide))
    (h 14 17 20 (by decide) (by decide) (by decide))
    (h 17 20 22 (by decide) (by decide) (by decide))
    (h 8 16 17 (by decide) (by decide) (by decide))
    (h 10 14 16 (by decide) (by decide) (by decide))
    (h 10 11 16 (by decide) (by decide) (by decide))
    (h 10 11 17 (by decide) (by decide) (by decide))
    (h 10 11 20 (by decide) (by decide) (by decide))
    (h 10 11 22 (by decide) (by decide) (by decide))
    (h 10 14 17 (by decide) (by decide) (by decide))
    (h 10 14 20 (by decide) (by decide) (by decide))
    (h 10 14 22 (by decide) (by decide) (by decide))
    (h 10 16 17 (by decide) (by decide) (by decide))
    (h 10 16 20 (by decide) (by decide) (by decide))
    (h 10 16 22 (by decide) (by decide) (by decide))
    (h 10 17 20 (by decide) (by decide) (by decide))
    (h 10 17 22 (by decide) (by decide) (by decide))
    (h 10 20 22 (by decide) (by decide) (by decide))
    (h 16 17 22 (by decide) (by decide) (by decide))
    (h 16 20 22 (by decide) (by decide) (by decide))
    (h 2 4 10 (by decide) (by decide) (by decide))
    (h 4 5 10 (by decide) (by decide) (by decide))
    (h 2 4 8 (by decide) (by decide) (by decide))
  obtain ⟨v1_0, v1_1, v1_3, v1_6, v1_7, v1_9, v1_12, v1_13, v1_15, v1_18, v1_19, v1_21, v1_23⟩ := fixed1 (fun i => 23-f i) (fun i => by have := hb i; constructor <;> omega) (by omega) (by omega)
    (flipped (f 0) (f 1) (f 3) 1 2 (h 0 1 3 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 1) (f 6) 1 5 (h 0 1 6 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 1) (f 12) 1 11 (h 0 1 12 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 1) (f 23) 1 22 (h 0 1 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 3) (f 6) 3 3 (h 0 3 6 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 3) (f 7) 3 4 (h 0 3 7 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 3) (f 9) 3 6 (h 0 3 9 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 3) (f 12) 3 9 (h 0 3 12 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 3) (f 18) 3 15 (h 0 3 18 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 3) (f 23) 3 20 (h 0 3 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 6) (f 7) 6 1 (h 0 6 7 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 6) (f 9) 6 3 (h 0 6 9 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 6) (f 12) 6 6 (h 0 6 12 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 6) (f 15) 6 9 (h 0 6 15 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 6) (f 18) 6 12 (h 0 6 18 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 6) (f 23) 6 17 (h 0 6 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 7) (f 9) 7 2 (h 0 7 9 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 7) (f 12) 7 5 (h 0 7 12 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 7) (f 13) 7 6 (h 0 7 13 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 7) (f 18) 7 11 (h 0 7 18 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 7) (f 21) 7 14 (h 0 7 21 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 7) (f 23) 7 16 (h 0 7 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 9) (f 12) 9 3 (h 0 9 12 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 9) (f 13) 9 4 (h 0 9 13 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 9) (f 15) 9 6 (h 0 9 15 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 9) (f 18) 9 9 (h 0 9 18 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 9) (f 21) 9 12 (h 0 9 21 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 9) (f 23) 9 14 (h 0 9 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 12) (f 13) 12 1 (h 0 12 13 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 12) (f 15) 12 3 (h 0 12 15 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 12) (f 18) 12 6 (h 0 12 18 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 12) (f 19) 12 7 (h 0 12 19 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 12) (f 23) 12 11 (h 0 12 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 13) (f 15) 13 2 (h 0 13 15 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 13) (f 18) 13 5 (h 0 13 18 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 13) (f 21) 13 8 (h 0 13 21 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 13) (f 23) 13 10 (h 0 13 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 15) (f 18) 15 3 (h 0 15 18 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 15) (f 19) 15 4 (h 0 15 19 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 15) (f 21) 15 6 (h 0 15 21 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 15) (f 23) 15 8 (h 0 15 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 18) (f 19) 18 1 (h 0 18 19 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 18) (f 21) 18 3 (h 0 18 21 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 18) (f 23) 18 5 (h 0 18 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 19) (f 21) 19 2 (h 0 19 21 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 19) (f 23) 19 4 (h 0 19 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 21) (f 23) 21 2 (h 0 21 23 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 3) (f 6) 2 3 (h 1 3 6 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 6) (f 7) 5 1 (h 1 6 7 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 7) (f 9) 6 2 (h 1 7 9 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 9) (f 12) 8 3 (h 1 9 12 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 12) (f 13) 11 1 (h 1 12 13 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 13) (f 15) 12 2 (h 1 13 15 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 15) (f 18) 14 3 (h 1 15 18 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 18) (f 19) 17 1 (h 1 18 19 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 19) (f 21) 18 2 (h 1 19 21 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 21) (f 23) 20 2 (h 1 21 23 (by decide) (by decide) (by decide)))
    (flipped (f 3) (f 6) (f 7) 3 1 (h 3 6 7 (by decide) (by decide) (by decide)))
    (flipped (f 3) (f 7) (f 9) 4 2 (h 3 7 9 (by decide) (by decide) (by decide)))
    (flipped (f 3) (f 9) (f 12) 6 3 (h 3 9 12 (by decide) (by decide) (by decide)))
    (flipped (f 3) (f 12) (f 13) 9 1 (h 3 12 13 (by decide) (by decide) (by decide)))
    (flipped (f 3) (f 13) (f 15) 10 2 (h 3 13 15 (by decide) (by decide) (by decide)))
    (flipped (f 3) (f 15) (f 18) 12 3 (h 3 15 18 (by decide) (by decide) (by decide)))
    (flipped (f 3) (f 18) (f 19) 15 1 (h 3 18 19 (by decide) (by decide) (by decide)))
    (flipped (f 3) (f 19) (f 21) 16 2 (h 3 19 21 (by decide) (by decide) (by decide)))
    (flipped (f 6) (f 7) (f 9) 1 2 (h 6 7 9 (by decide) (by decide) (by decide)))
    (flipped (f 6) (f 9) (f 12) 3 3 (h 6 9 12 (by decide) (by decide) (by decide)))
    (flipped (f 6) (f 12) (f 13) 6 1 (h 6 12 13 (by decide) (by decide) (by decide)))
    (flipped (f 6) (f 13) (f 15) 7 2 (h 6 13 15 (by decide) (by decide) (by decide)))
    (flipped (f 6) (f 15) (f 18) 9 3 (h 6 15 18 (by decide) (by decide) (by decide)))
    (flipped (f 6) (f 18) (f 19) 12 1 (h 6 18 19 (by decide) (by decide) (by decide)))
    (flipped (f 7) (f 9) (f 12) 2 3 (h 7 9 12 (by decide) (by decide) (by decide)))
    (flipped (f 7) (f 12) (f 13) 5 1 (h 7 12 13 (by decide) (by decide) (by decide)))
    (flipped (f 7) (f 13) (f 15) 6 2 (h 7 13 15 (by decide) (by decide) (by decide)))
    (flipped (f 7) (f 15) (f 18) 8 3 (h 7 15 18 (by decide) (by decide) (by decide)))
    (flipped (f 9) (f 12) (f 13) 3 1 (h 9 12 13 (by decide) (by decide) (by decide)))
    (flipped (f 9) (f 13) (f 15) 4 2 (h 9 13 15 (by decide) (by decide) (by decide)))
    (flipped (f 12) (f 15) (f 18) 3 3 (h 12 15 18 (by decide) (by decide) (by decide)))
    (flipped (f 13) (f 19) (f 21) 6 2 (h 13 19 21 (by decide) (by decide) (by decide)))
    (flipped (f 13) (f 21) (f 23) 8 2 (h 13 21 23 (by decide) (by decide) (by decide)))
    (flipped (f 15) (f 18) (f 19) 3 1 (h 15 18 19 (by decide) (by decide) (by decide)))
    (flipped (f 15) (f 19) (f 21) 4 2 (h 15 19 21 (by decide) (by decide) (by decide)))
    (flipped (f 19) (f 21) (f 23) 2 2 (h 19 21 23 (by decide) (by decide) (by decide)))
    (flipped (f 18) (f 19) (f 21) 1 2 (h 18 19 21 (by decide) (by decide) (by decide)))
    (flipped (f 7) (f 18) (f 19) 11 1 (h 7 18 19 (by decide) (by decide) (by decide)))
    (flipped (f 9) (f 15) (f 18) 6 3 (h 9 15 18 (by decide) (by decide) (by decide)))
    (flipped (f 12) (f 13) (f 15) 1 2 (h 12 13 15 (by decide) (by decide) (by decide)))
    (flipped (f 13) (f 15) (f 18) 2 3 (h 13 15 18 (by decide) (by decide) (by decide)))
    (flipped (f 13) (f 15) (f 19) 2 4 (h 13 15 19 (by decide) (by decide) (by decide)))
    (flipped (f 13) (f 15) (f 21) 2 6 (h 13 15 21 (by decide) (by decide) (by decide)))
    (flipped (f 13) (f 18) (f 19) 5 1 (h 13 18 19 (by decide) (by decide) (by decide)))
    (flipped (f 13) (f 18) (f 21) 5 3 (h 13 18 21 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 3) (f 12) 2 9 (h 1 3 12 (by decide) (by decide) (by decide)))
    (flipped (f 3) (f 6) (f 12) 3 6 (h 3 6 12 (by decide) (by decide) (by decide)))
    (flipped (f 6) (f 7) (f 12) 1 5 (h 6 7 12 (by decide) (by decide) (by decide)))
    (flipped (f 12) (f 15) (f 19) 3 4 (h 12 15 19 (by decide) (by decide) (by decide)))
    (flipped (f 12) (f 15) (f 21) 3 6 (h 12 15 21 (by decide) (by decide) (by decide)))
    (flipped (f 12) (f 18) (f 19) 6 1 (h 12 18 19 (by decide) (by decide) (by decide)))
    (flipped (f 12) (f 18) (f 21) 6 3 (h 12 18 21 (by decide) (by decide) (by decide)))
    (flipped (f 12) (f 19) (f 21) 7 2 (h 12 19 21 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 3) (f 9) 2 6 (h 1 3 9 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 7) (f 12) 6 5 (h 1 7 12 (by decide) (by decide) (by decide)))
    (flipped (f 3) (f 6) (f 9) 3 3 (h 3 6 9 (by decide) (by decide) (by decide)))
    (flipped (f 1) (f 3) (f 7) 2 4 (h 1 3 7 (by decide) (by decide) (by decide)))
  intro i
  fin_cases i
  · exact flipped_val v1_0
  · exact flipped_val v1_1
  · exact v0_2
  · exact flipped_val v1_3
  · exact v0_4
  · exact v0_5
  · exact flipped_val v1_6
  · exact flipped_val v1_7
  · exact v0_8
  · exact flipped_val v1_9
  · exact v0_10
  · exact v0_11
  · exact flipped_val v1_12
  · exact flipped_val v1_13
  · exact v0_14
  · exact flipped_val v1_15
  · exact v0_16
  · exact v0_17
  · exact flipped_val v1_18
  · exact flipped_val v1_19
  · exact v0_20
  · exact flipped_val v1_21
  · exact v0_22
  · exact flipped_val v1_23
theorem shape1 (f : ℕ → ℤ) (hb : ∀ i, 0 ≤ f i ∧ f i ≤ 23) (h : TestsMask 2729626 f) (ha : f 0 = 12) (hz : f 23 = 11) :
    ∀ i : Fin 24, f i = 23 - row[i.val]! := by
  obtain ⟨v0_0, v0_2, v0_4, v0_5, v0_8, v0_10, v0_11, v0_14, v0_16, v0_17, v0_20, v0_22, v0_23⟩ := fixed0 (fun i => 23-f i) (fun i => by have := hb i; constructor <;> omega) (by omega) (by omega)
    (flipped (f 0) (f 2) (f 4) 2 2 (h 0 2 4 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 2) (f 5) 2 3 (h 0 2 5 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 2) (f 8) 2 6 (h 0 2 8 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 2) (f 14) 2 12 (h 0 2 14 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 2) (f 23) 2 21 (h 0 2 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 4) (f 5) 4 1 (h 0 4 5 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 4) (f 8) 4 4 (h 0 4 8 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 4) (f 10) 4 6 (h 0 4 10 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 4) (f 14) 4 10 (h 0 4 14 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 4) (f 16) 4 12 (h 0 4 16 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 4) (f 23) 4 19 (h 0 4 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 5) (f 8) 5 3 (h 0 5 8 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 5) (f 10) 5 5 (h 0 5 10 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 5) (f 14) 5 9 (h 0 5 14 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 5) (f 16) 5 11 (h 0 5 16 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 5) (f 20) 5 15 (h 0 5 20 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 5) (f 23) 5 18 (h 0 5 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 8) (f 10) 8 2 (h 0 8 10 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 8) (f 11) 8 3 (h 0 8 11 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 8) (f 14) 8 6 (h 0 8 14 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 8) (f 16) 8 8 (h 0 8 16 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 8) (f 20) 8 12 (h 0 8 20 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 8) (f 23) 8 15 (h 0 8 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 10) (f 11) 10 1 (h 0 10 11 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 10) (f 14) 10 4 (h 0 10 14 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 10) (f 16) 10 6 (h 0 10 16 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 10) (f 20) 10 10 (h 0 10 20 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 10) (f 23) 10 13 (h 0 10 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 11) (f 14) 11 3 (h 0 11 14 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 11) (f 16) 11 5 (h 0 11 16 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 11) (f 17) 11 6 (h 0 11 17 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 11) (f 20) 11 9 (h 0 11 20 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 11) (f 22) 11 11 (h 0 11 22 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 11) (f 23) 11 12 (h 0 11 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 14) (f 16) 14 2 (h 0 14 16 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 14) (f 17) 14 3 (h 0 14 17 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 14) (f 20) 14 6 (h 0 14 20 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 14) (f 22) 14 8 (h 0 14 22 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 14) (f 23) 14 9 (h 0 14 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 16) (f 17) 16 1 (h 0 16 17 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 16) (f 20) 16 4 (h 0 16 20 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 16) (f 22) 16 6 (h 0 16 22 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 16) (f 23) 16 7 (h 0 16 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 17) (f 20) 17 3 (h 0 17 20 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 17) (f 22) 17 5 (h 0 17 22 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 17) (f 23) 17 6 (h 0 17 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 20) (f 22) 20 2 (h 0 20 22 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 20) (f 23) 20 3 (h 0 20 23 (by decide) (by decide) (by decide)))
    (flipped (f 0) (f 22) (f 23) 22 1 (h 0 22 23 (by decide) (by decide) (by decide)))
    (flipped (f 2) (f 4) (f 5) 2 1 (h 2 4 5 (by decide) (by decide) (by decide)))
    (flipped (f 2) (f 5) (f 8) 3 3 (h 2 5 8 (by decide) (by decide) (by decide)))
    (flipped (f 2) (f 8) (f 10) 6 2 (h 2 8 10 (by decide) (by decide) (by decide)))
    (flipped (f 2) (f 10) (f 11) 8 1 (h 2 10 11 (by decide) (by decide) (by decide)))
    (flipped (f 2) (f 11) (f 14) 9 3 (h 2 11 14 (by decide) (by decide) (by decide)))
    (flipped (f 2) (f 14) (f 16) 12 2 (h 2 14 16 (by decide) (by decide) (by decide)))
    (flipped (f 2) (f 16) (f 17) 14 1 (h 2 16 17 (by decide) (by decide) (by decide)))
    (flipped (f 2) (f 17) (f 20) 15 3 (h 2 17 20 (by decide) (by decide) (by decide)))
    (flipped (f 2) (f 20) (f 22) 18 2 (h 2 20 22 (by decide) (by decide) (by decide)))
    (flipped (f 4) (f 5) (f 8) 1 3 (h 4 5 8 (by decide) (by decide) (by decide)))
    (flipped (f 4) (f 8) (f 10) 4 2 (h 4 8 10 (by decide) (by decide) (by decide)))
    (flipped (f 4) (f 10) (f 11) 6 1 (h 4 10 11 (by decide) (by decide) (by decide)))
    (flipped (f 4) (f 11) (f 14) 7 3 (h 4 11 14 (by decide) (by decide) (by decide)))
    (flipped (f 4) (f 14) (f 16) 10 2 (h 4 14 16 (by decide) (by decide) (by decide)))
    (flipped (f 4) (f 16) (f 17) 12 1 (h 4 16 17 (by decide) (by decide) (by decide)))
    (flipped (f 4) (f 17) (f 20) 13 3 (h 4 17 20 (by decide) (by decide) (by decide)))
    (flipped (f 5) (f 8) (f 10) 3 2 (h 5 8 10 (by decide) (by decide) (by decide)))
    (flipped (f 5) (f 10) (f 11) 5 1 (h 5 10 11 (by decide) (by decide) (by decide)))
    (flipped (f 5) (f 11) (f 14) 6 3 (h 5 11 14 (by decide) (by decide) (by decide)))
    (flipped (f 5) (f 14) (f 16) 9 2 (h 5 14 16 (by decide) (by decide) (by decide)))
    (flipped (f 5) (f 16) (f 17) 11 1 (h 5 16 17 (by decide) (by decide) (by decide)))
    (flipped (f 8) (f 10) (f 11) 2 1 (h 8 10 11 (by decide) (by decide) (by decide)))
    (flipped (f 8) (f 11) (f 14) 3 3 (h 8 11 14 (by decide) (by decide) (by decide)))
    (flipped (f 8) (f 14) (f 16) 6 2 (h 8 14 16 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 11) (f 14) 1 3 (h 10 11 14 (by decide) (by decide) (by decide)))
    (flipped (f 11) (f 17) (f 20) 6 3 (h 11 17 20 (by decide) (by decide) (by decide)))
    (flipped (f 14) (f 16) (f 17) 2 1 (h 14 16 17 (by decide) (by decide) (by decide)))
    (flipped (f 14) (f 20) (f 22) 6 2 (h 14 20 22 (by decide) (by decide) (by decide)))
    (flipped (f 16) (f 17) (f 20) 1 3 (h 16 17 20 (by decide) (by decide) (by decide)))
    (flipped (f 20) (f 22) (f 23) 2 1 (h 20 22 23 (by decide) (by decide) (by decide)))
    (flipped (f 11) (f 20) (f 22) 9 2 (h 11 20 22 (by decide) (by decide) (by decide)))
    (flipped (f 14) (f 16) (f 20) 2 4 (h 14 16 20 (by decide) (by decide) (by decide)))
    (flipped (f 14) (f 17) (f 20) 3 3 (h 14 17 20 (by decide) (by decide) (by decide)))
    (flipped (f 17) (f 20) (f 22) 3 2 (h 17 20 22 (by decide) (by decide) (by decide)))
    (flipped (f 8) (f 16) (f 17) 8 1 (h 8 16 17 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 14) (f 16) 4 2 (h 10 14 16 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 11) (f 16) 1 5 (h 10 11 16 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 11) (f 17) 1 6 (h 10 11 17 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 11) (f 20) 1 9 (h 10 11 20 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 11) (f 22) 1 11 (h 10 11 22 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 14) (f 17) 4 3 (h 10 14 17 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 14) (f 20) 4 6 (h 10 14 20 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 14) (f 22) 4 8 (h 10 14 22 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 16) (f 17) 6 1 (h 10 16 17 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 16) (f 20) 6 4 (h 10 16 20 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 16) (f 22) 6 6 (h 10 16 22 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 17) (f 20) 7 3 (h 10 17 20 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 17) (f 22) 7 5 (h 10 17 22 (by decide) (by decide) (by decide)))
    (flipped (f 10) (f 20) (f 22) 10 2 (h 10 20 22 (by decide) (by decide) (by decide)))
    (flipped (f 16) (f 17) (f 22) 1 5 (h 16 17 22 (by decide) (by decide) (by decide)))
    (flipped (f 16) (f 20) (f 22) 4 2 (h 16 20 22 (by decide) (by decide) (by decide)))
    (flipped (f 2) (f 4) (f 10) 2 6 (h 2 4 10 (by decide) (by decide) (by decide)))
    (flipped (f 4) (f 5) (f 10) 1 5 (h 4 5 10 (by decide) (by decide) (by decide)))
    (flipped (f 2) (f 4) (f 8) 2 4 (h 2 4 8 (by decide) (by decide) (by decide)))
  obtain ⟨v1_0, v1_1, v1_3, v1_6, v1_7, v1_9, v1_12, v1_13, v1_15, v1_18, v1_19, v1_21, v1_23⟩ := fixed1 f hb ha hz
    (h 0 1 3 (by decide) (by decide) (by decide))
    (h 0 1 6 (by decide) (by decide) (by decide))
    (h 0 1 12 (by decide) (by decide) (by decide))
    (h 0 1 23 (by decide) (by decide) (by decide))
    (h 0 3 6 (by decide) (by decide) (by decide))
    (h 0 3 7 (by decide) (by decide) (by decide))
    (h 0 3 9 (by decide) (by decide) (by decide))
    (h 0 3 12 (by decide) (by decide) (by decide))
    (h 0 3 18 (by decide) (by decide) (by decide))
    (h 0 3 23 (by decide) (by decide) (by decide))
    (h 0 6 7 (by decide) (by decide) (by decide))
    (h 0 6 9 (by decide) (by decide) (by decide))
    (h 0 6 12 (by decide) (by decide) (by decide))
    (h 0 6 15 (by decide) (by decide) (by decide))
    (h 0 6 18 (by decide) (by decide) (by decide))
    (h 0 6 23 (by decide) (by decide) (by decide))
    (h 0 7 9 (by decide) (by decide) (by decide))
    (h 0 7 12 (by decide) (by decide) (by decide))
    (h 0 7 13 (by decide) (by decide) (by decide))
    (h 0 7 18 (by decide) (by decide) (by decide))
    (h 0 7 21 (by decide) (by decide) (by decide))
    (h 0 7 23 (by decide) (by decide) (by decide))
    (h 0 9 12 (by decide) (by decide) (by decide))
    (h 0 9 13 (by decide) (by decide) (by decide))
    (h 0 9 15 (by decide) (by decide) (by decide))
    (h 0 9 18 (by decide) (by decide) (by decide))
    (h 0 9 21 (by decide) (by decide) (by decide))
    (h 0 9 23 (by decide) (by decide) (by decide))
    (h 0 12 13 (by decide) (by decide) (by decide))
    (h 0 12 15 (by decide) (by decide) (by decide))
    (h 0 12 18 (by decide) (by decide) (by decide))
    (h 0 12 19 (by decide) (by decide) (by decide))
    (h 0 12 23 (by decide) (by decide) (by decide))
    (h 0 13 15 (by decide) (by decide) (by decide))
    (h 0 13 18 (by decide) (by decide) (by decide))
    (h 0 13 21 (by decide) (by decide) (by decide))
    (h 0 13 23 (by decide) (by decide) (by decide))
    (h 0 15 18 (by decide) (by decide) (by decide))
    (h 0 15 19 (by decide) (by decide) (by decide))
    (h 0 15 21 (by decide) (by decide) (by decide))
    (h 0 15 23 (by decide) (by decide) (by decide))
    (h 0 18 19 (by decide) (by decide) (by decide))
    (h 0 18 21 (by decide) (by decide) (by decide))
    (h 0 18 23 (by decide) (by decide) (by decide))
    (h 0 19 21 (by decide) (by decide) (by decide))
    (h 0 19 23 (by decide) (by decide) (by decide))
    (h 0 21 23 (by decide) (by decide) (by decide))
    (h 1 3 6 (by decide) (by decide) (by decide))
    (h 1 6 7 (by decide) (by decide) (by decide))
    (h 1 7 9 (by decide) (by decide) (by decide))
    (h 1 9 12 (by decide) (by decide) (by decide))
    (h 1 12 13 (by decide) (by decide) (by decide))
    (h 1 13 15 (by decide) (by decide) (by decide))
    (h 1 15 18 (by decide) (by decide) (by decide))
    (h 1 18 19 (by decide) (by decide) (by decide))
    (h 1 19 21 (by decide) (by decide) (by decide))
    (h 1 21 23 (by decide) (by decide) (by decide))
    (h 3 6 7 (by decide) (by decide) (by decide))
    (h 3 7 9 (by decide) (by decide) (by decide))
    (h 3 9 12 (by decide) (by decide) (by decide))
    (h 3 12 13 (by decide) (by decide) (by decide))
    (h 3 13 15 (by decide) (by decide) (by decide))
    (h 3 15 18 (by decide) (by decide) (by decide))
    (h 3 18 19 (by decide) (by decide) (by decide))
    (h 3 19 21 (by decide) (by decide) (by decide))
    (h 6 7 9 (by decide) (by decide) (by decide))
    (h 6 9 12 (by decide) (by decide) (by decide))
    (h 6 12 13 (by decide) (by decide) (by decide))
    (h 6 13 15 (by decide) (by decide) (by decide))
    (h 6 15 18 (by decide) (by decide) (by decide))
    (h 6 18 19 (by decide) (by decide) (by decide))
    (h 7 9 12 (by decide) (by decide) (by decide))
    (h 7 12 13 (by decide) (by decide) (by decide))
    (h 7 13 15 (by decide) (by decide) (by decide))
    (h 7 15 18 (by decide) (by decide) (by decide))
    (h 9 12 13 (by decide) (by decide) (by decide))
    (h 9 13 15 (by decide) (by decide) (by decide))
    (h 12 15 18 (by decide) (by decide) (by decide))
    (h 13 19 21 (by decide) (by decide) (by decide))
    (h 13 21 23 (by decide) (by decide) (by decide))
    (h 15 18 19 (by decide) (by decide) (by decide))
    (h 15 19 21 (by decide) (by decide) (by decide))
    (h 19 21 23 (by decide) (by decide) (by decide))
    (h 18 19 21 (by decide) (by decide) (by decide))
    (h 7 18 19 (by decide) (by decide) (by decide))
    (h 9 15 18 (by decide) (by decide) (by decide))
    (h 12 13 15 (by decide) (by decide) (by decide))
    (h 13 15 18 (by decide) (by decide) (by decide))
    (h 13 15 19 (by decide) (by decide) (by decide))
    (h 13 15 21 (by decide) (by decide) (by decide))
    (h 13 18 19 (by decide) (by decide) (by decide))
    (h 13 18 21 (by decide) (by decide) (by decide))
    (h 1 3 12 (by decide) (by decide) (by decide))
    (h 3 6 12 (by decide) (by decide) (by decide))
    (h 6 7 12 (by decide) (by decide) (by decide))
    (h 12 15 19 (by decide) (by decide) (by decide))
    (h 12 15 21 (by decide) (by decide) (by decide))
    (h 12 18 19 (by decide) (by decide) (by decide))
    (h 12 18 21 (by decide) (by decide) (by decide))
    (h 12 19 21 (by decide) (by decide) (by decide))
    (h 1 3 9 (by decide) (by decide) (by decide))
    (h 1 7 12 (by decide) (by decide) (by decide))
    (h 3 6 9 (by decide) (by decide) (by decide))
    (h 1 3 7 (by decide) (by decide) (by decide))
  intro i
  fin_cases i
  · exact v1_0
  · exact v1_1
  · exact flipped_val v0_2
  · exact v1_3
  · exact flipped_val v0_4
  · exact flipped_val v0_5
  · exact v1_6
  · exact v1_7
  · exact flipped_val v0_8
  · exact v1_9
  · exact flipped_val v0_10
  · exact flipped_val v0_11
  · exact v1_12
  · exact v1_13
  · exact flipped_val v0_14
  · exact v1_15
  · exact flipped_val v0_16
  · exact flipped_val v0_17
  · exact v1_18
  · exact v1_19
  · exact flipped_val v0_20
  · exact v1_21
  · exact flipped_val v0_22
  · exact v1_23
end Convex24

/-! Exact H3 finish conditional on the geometric enumeration certificate.
`finish` takes this certificate as an explicit argument; no axiom is declared. -/
namespace Convex24Finish
open Convex24Bridge OMA.S_oeis_a285521

def Before (n : ℕ) (g f : ℕ → ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 1 n, (∀ i ∈ Finset.Ico 1 k, g i = f i) ∧ g k < f k

def Row (i : ℕ) := row24.getD (i-1) 0

theorem row_eq (i : ℕ) : Row i = row24.getD (i-1) 0 := rfl

def normalized (v : Fin 24 → Fin 25) (i : ℕ) : ℤ :=
  (Small v (i % 24 + 1) : ℤ) - 1

theorem normalized_bounds (v : Fin 24 → Fin 25) (hc : Corners 24 (Small v)) :
    ∀ i, 0 ≤ normalized v i ∧ normalized v i ≤ 23 := by
  intro i
  have hi : i % 24 < 24 := Nat.mod_lt _ (by decide)
  have hp := hc.1 (i % 24 + 1) (Finset.mem_Icc.mpr (by omega))
  have hu : Small v (i % 24 + 1) < 25 := by
    change (if h : (i % 24 + 1)-1 < 24 then (v ⟨(i % 24 + 1)-1,h⟩).val else 0) < 25
    simp only [Nat.add_sub_cancel, dif_pos hi]
    exact (v ⟨i % 24, hi⟩).isLt
  dsimp [normalized]
  constructor <;> omega

section
variable (enumeration : ∀ v : Fin 24 → Fin 25, Corners 24 (Small v) →
  height 24 (Small v) ≤ 23 →
  ∃ m, Convex24.TestsMask m (normalized v) ∧
    ((m = 1464677 ∧ normalized v 0 = 11 ∧ normalized v 23 = 12) ∨
     (m = 2729626 ∧ normalized v 0 = 12 ∧ normalized v 23 = 11)))

include enumeration

theorem finish : OMA.R_oeis_a285521_R1.H3 := by
  intro v hc hh
  change height 24 (Small v) ≤ 23 at hh
  change height 24 (Small v) = 23 ∧ ¬ Before 24 (Small v) Row
  obtain ⟨m, hm, hm0 | hm1⟩ := enumeration v hc hh
  · obtain ⟨rfl, ha, hz⟩ := hm0
    have hs := Convex24.shape0 (normalized v) (normalized_bounds v hc) hm ha hz
    have he (i : ℕ) (hi : i ∈ Finset.Icc 1 24) : Small v i = Row i := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
      have h := hs ⟨i-1, by omega⟩
      have hm : (i-1) % 24 + 1 = i := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [normalized, hm] at h
      interval_cases i <;> norm_num [Convex24.row, row_eq, row24] at h ⊢ <;> omega
    constructor
    · have h := Finset.le_sup (f := fun p : ℕ × ℕ => Small v p.1 - Small v p.2)
        (Finset.mem_product.mpr ⟨by decide, by decide⟩ : (13,11) ∈ (Finset.Icc 1 24) ×ˢ (Finset.Icc 1 24))
      rw [he 13 (by decide), he 11 (by decide)] at h
      change 23 ≤ height 24 (Small v) at h
      exact le_antisymm hh h
    · rintro ⟨k, hk, _, hlt⟩
      change Small v k < Row k at hlt
      exact (lt_irrefl _) ((he k hk) ▸ hlt)
  · obtain ⟨rfl, ha, hz⟩ := hm1
    have hs := Convex24.shape1 (normalized v) (normalized_bounds v hc) hm ha hz
    have he (i : ℕ) (hi : i ∈ Finset.Icc 1 24) : Small v i + Row i = 25 := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
      have h := hs ⟨i-1, by omega⟩
      have hm : (i-1) % 24 + 1 = i := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [normalized, hm] at h
      interval_cases i <;> norm_num [Convex24.row, row_eq, row24] at h ⊢ <;> omega
    constructor
    · have h := Finset.le_sup (f := fun p : ℕ × ℕ => Small v p.1 - Small v p.2)
        (Finset.mem_product.mpr ⟨by decide, by decide⟩ : (11,13) ∈ (Finset.Icc 1 24) ×ˢ (Finset.Icc 1 24))
      have h11 := he 11 (by decide)
      have h13 := he 13 (by decide)
      norm_num [row_eq, row24] at h11 h13
      change Small v 11 - Small v 13 ≤ height 24 (Small v) at h
      omega
    · rintro ⟨k, hk, heq, hlt⟩
      change Small v k < Row k at hlt
      change ∀ i ∈ Finset.Ico 1 k, Small v i = Row i at heq
      have h1 := he 1 (by decide)
      norm_num [row_eq, row24] at h1
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hk
      by_cases hk1 : k = 1
      · subst k
        norm_num [row_eq, row24] at hlt
        omega
      · have h := heq 1 (Finset.mem_Ico.mpr (by omega))
        norm_num [row_eq, row24] at h
        omega
end
end Convex24Finish

namespace Convex24AdaptiveFinish
open Convex24Masks Convex24Encode Convex24Bridge Convex24Connect Convex24Finish

private theorem mask_bits : ∀ j : Fin 22,
    (1464677 : Nat).testBit j = !(2729626 : Nat).testBit j := by decide +kernel

private theorem encode_of_bits (label : Nat → Bool) (m : Nat) (hm : m < 2^22)
    (h : ∀ j<22, label (j+2) = !(m.testBit j)) : encode label 22 = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<22
  · rw [Nat.testBit_eq_decide_div_mod_eq, digit label hj, h j hj]
    cases m.testBit j <;> simp
  · have hp : 2^22 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    have he := encode_lt label 22
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.div_eq_of_lt (by omega : encode label 22 < 2^j),
      Nat.div_eq_of_lt (by omega : m < 2^j)]

 theorem assemble
    (cert : ∀ (label : ℕ → Bool) (y : ℕ → ℕ),
      (∀ i, y i ≤ 23) → Convex24SparseGeo.Chords y label → label 13 = true →
      (∀ j<22, (1464677:Nat).testBit j=true → label (j+2)=true) ∧
      (∀ j<22, (2729626:Nat).testBit j=true → label (j+2)=false)) :
    OMA.R_oeis_a285521_R1.H3 := by
  apply Convex24Finish.finish
  intro v hc _
  obtain ⟨label, ht, _⟩ := corners_to_chains (by decide : 1≤24) hc
  have chords : Convex24SparseGeo.Chords (Y v) label := by
    intro i j k hij hjk hk
    exact chord hc ht hij hjk hk
  have masks : encode label 22 = 1464677 ∨ encode label 22 = 2729626 := by
    cases hl : label 13
    · obtain ⟨ha,hb⟩ := cert (fun i => !(label i)) (fun i => 23-Y v i)
        (by intro i; omega) (Convex24SparseGeo.chords_reflect (Y v) label (Y_le v) chords)
        (by simp [hl])
      left
      apply encode_of_bits label _ (by decide)
      intro j hj
      have bits := mask_bits ⟨j,hj⟩
      cases hbit : (1464677:Nat).testBit j
      · have hb' := hb j hj (by simpa [hbit] using congrArg Bool.not bits)
        simpa [hbit] using hb'
      · have ha' := ha j hj hbit
        simpa [hbit] using ha'
    · obtain ⟨ha,hb⟩ := cert label (Y v) (Y_le v) chords hl
      right
      apply encode_of_bits label _ (by decide)
      intro j hj
      have bits := mask_bits ⟨j,hj⟩
      cases hbit : (2729626:Nat).testBit j
      · exact ha j hj (by simpa [hbit] using bits)
      · exact hb j hj hbit
  have hp := prefixPairs Convex24Masks.bound_sound hc ht (by decide : 22≤22)
  have p0 : pairs 22 1464677 = [(11,12)] := by decide +kernel
  have p1 : pairs 22 2729626 = [(12,11)] := by decide +kernel
  have hy (i : ℕ) : normalized v i = (Y v i : ℤ) := by
    have t := Y_cast hc (Nat.mod_lt i (by decide : 0<24))
    simpa only [normalized,Y,Nat.mod_mod] using t.symm
  refine ⟨encode label 22, ?_, ?_⟩
  · intro i j k hi hj hk
    dsimp only
    rw [hy i, hy j, hy k, digit label (by omega : j-1<22)]
    rw [show j-1+2=j+1 by omega]
    have g := chord hc ht hi hj hk
    cases hl : label (j+1) <;> simpa [hl,sign] using g
  · rw [hy,hy]
    rcases masks with hm | hm
    · rw [hm,p0] at hp
      simp only [List.mem_singleton,Prod.mk.injEq] at hp
      exact Or.inl ⟨hm, by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
    · rw [hm,p1] at hp
      simp only [List.mem_singleton,Prod.mk.injEq] at hp
      exact Or.inr ⟨hm, by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
end Convex24AdaptiveFinish

namespace Convex24Tree
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
section
private def t0 : Tree := .fork 5 Tree.leaf Tree.leaf
private def t1 : Tree := .fork 6 Tree.leaf t0
private def t2 : Tree := .fork 7 Tree.leaf t1
private def t3 : Tree := .fork 16 Tree.leaf Tree.leaf
private def t4 : Tree := .fork 15 Tree.leaf t3
private def t5 : Tree := .fork 14 Tree.leaf t4
private def t6 : Tree := .fork 14 Tree.leaf Tree.leaf
private def t7 : Tree := .fork 4 Tree.leaf t6
private def t8 : Tree := .fork 5 Tree.leaf t7
private def t9 : Tree := .fork 5 t7 t6
private def t10 : Tree := .fork 6 t8 t9
private def t11 : Tree := .fork 16 t0 Tree.leaf
private def t12 : Tree := .fork 15 t0 t11
private def t13 : Tree := .fork 15 Tree.leaf Tree.leaf
private def t14 : Tree := .fork 6 t13 t13
private def t15 : Tree := .fork 14 t12 t14
private def t16 : Tree := .fork 7 t10 t15
private def t17 : Tree := .fork 13 t5 t16
private def t18 : Tree := .fork 8 t2 t17
private def t19 : Tree := .fork 3 Tree.leaf Tree.leaf
private def t20 : Tree := .fork 4 t19 Tree.leaf
private def t21 : Tree := .fork 5 Tree.leaf t20
private def t22 : Tree := .fork 6 Tree.leaf t21
private def t23 : Tree := .fork 14 t4 t13
private def t24 : Tree := .fork 17 Tree.leaf Tree.leaf
private def t25 : Tree := .fork 15 t3 t24
private def t26 : Tree := .fork 14 t25 t13
private def t27 : Tree := .fork 13 t23 t26
private def t28 : Tree := .fork 5 t6 t6
private def t29 : Tree := .fork 13 t28 t0
private def t30 : Tree := .fork 6 t27 t29
private def t31 : Tree := .fork 7 t22 t30
private def t32 : Tree := .fork 18 Tree.leaf Tree.leaf
private def t33 : Tree := .fork 17 t32 Tree.leaf
private def t34 : Tree := .fork 7 t33 t0
private def t35 : Tree := .fork 16 Tree.leaf t34
private def t36 : Tree := .fork 4 Tree.leaf Tree.leaf
private def t37 : Tree := .fork 5 Tree.leaf t36
private def t38 : Tree := .fork 5 t36 Tree.leaf
private def t39 : Tree := .fork 6 t37 t38
private def t40 : Tree := .fork 17 Tree.leaf t0
private def t41 : Tree := .fork 17 t0 t0
private def t42 : Tree := .fork 18 t40 t41
private def t43 : Tree := .fork 7 t39 t42
private def t44 : Tree := .fork 7 t33 t33
private def t45 : Tree := .fork 16 t43 t44
private def t46 : Tree := .fork 15 t35 t45
private def t47 : Tree := .fork 7 Tree.leaf Tree.leaf
private def t48 : Tree := .fork 18 t47 Tree.leaf
private def t49 : Tree := .fork 17 Tree.leaf t48
private def t50 : Tree := .fork 6 t24 t38
private def t51 : Tree := .fork 7 t50 t41
private def t52 : Tree := .fork 16 t49 t51
private def t53 : Tree := .fork 20 Tree.leaf Tree.leaf
private def t54 : Tree := .fork 7 t53 t0
private def t55 : Tree := .fork 19 t54 t47
private def t56 : Tree := .fork 18 t47 t55
private def t57 : Tree := .fork 19 Tree.leaf Tree.leaf
private def t58 : Tree := .fork 7 t57 t0
private def t59 : Tree := .fork 18 t58 t58
private def t60 : Tree := .fork 17 t56 t59
private def t61 : Tree := .fork 7 t24 t0
private def t62 : Tree := .fork 16 t60 t61
private def t63 : Tree := .fork 15 t52 t62
private def t64 : Tree := .fork 14 t46 t63
private def t65 : Tree := .fork 16 t1 t1
private def t66 : Tree := .fork 16 t0 t0
private def t67 : Tree := .fork 7 t65 t66
private def t68 : Tree := .fork 5 t3 Tree.leaf
private def t69 : Tree := .fork 6 t3 t68
private def t70 : Tree := .fork 6 t0 t0
private def t71 : Tree := .fork 17 t69 t70
private def t72 : Tree := .fork 6 t3 t3
private def t73 : Tree := .fork 17 t72 t0
private def t74 : Tree := .fork 7 t71 t73
private def t75 : Tree := .fork 15 t67 t74
private def t76 : Tree := .fork 15 t70 t1
private def t77 : Tree := .fork 15 t0 t0
private def t78 : Tree := .fork 7 t76 t77
private def t79 : Tree := .fork 14 t75 t78
private def t80 : Tree := .fork 13 t64 t79
private def t81 : Tree := .fork 8 t31 t80
private def t82 : Tree := .fork 12 t18 t81
private def t83 : Tree := .fork 16 Tree.leaf t33
private def t84 : Tree := .fork 15 Tree.leaf t83
private def t85 : Tree := .fork 6 Tree.leaf Tree.leaf
private def t86 : Tree := .fork 5 Tree.leaf t85
private def t87 : Tree := .fork 7 t86 t85
private def t88 : Tree := .fork 6 t0 t36
private def t89 : Tree := .fork 7 t88 t0
private def t90 : Tree := .fork 8 t87 t89
private def t91 : Tree := .fork 16 t47 t47
private def t92 : Tree := .fork 8 t91 t3
private def t93 : Tree := .fork 15 t90 t92
private def t94 : Tree := .fork 14 t84 t93
private def t95 : Tree := .fork 14 t20 t13
private def t96 : Tree := .fork 5 Tree.leaf t95
private def t97 : Tree := .fork 16 Tree.leaf t24
private def t98 : Tree := .fork 16 t24 Tree.leaf
private def t99 : Tree := .fork 15 t97 t98
private def t100 : Tree := .fork 4 Tree.leaf t13
private def t101 : Tree := .fork 4 t13 t13
private def t102 : Tree := .fork 3 t100 t101
private def t103 : Tree := .fork 14 t99 t102
private def t104 : Tree := .fork 14 t20 t20
private def t105 : Tree := .fork 5 t103 t104
private def t106 : Tree := .fork 6 t96 t105
private def t107 : Tree := .fork 3 t6 Tree.leaf
private def t108 : Tree := .fork 4 Tree.leaf t107
private def t109 : Tree := .fork 16 t36 Tree.leaf
private def t110 : Tree := .fork 15 t36 t109
private def t111 : Tree := .fork 14 t110 t101
private def t112 : Tree := .fork 5 t108 t111
private def t113 : Tree := .fork 1 Tree.leaf Tree.leaf
private def t114 : Tree := .fork 14 t113 t13
private def t115 : Tree := .fork 2 t114 t6
private def t116 : Tree := .fork 3 t6 t115
private def t117 : Tree := .fork 2 Tree.leaf Tree.leaf
private def t118 : Tree := .fork 14 t117 t13
private def t119 : Tree := .fork 3 t118 t118
private def t120 : Tree := .fork 4 t116 t119
private def t121 : Tree := .fork 14 t36 t13
private def t122 : Tree := .fork 5 t120 t121
private def t123 : Tree := .fork 6 t112 t122
private def t124 : Tree := .fork 7 t106 t123
private def t125 : Tree := .fork 5 t4 t4
private def t126 : Tree := .fork 5 t13 t13
private def t127 : Tree := .fork 14 t125 t126
private def t128 : Tree := .fork 15 t0 t3
private def t129 : Tree := .fork 4 t12 t128
private def t130 : Tree := .fork 4 t77 t13
private def t131 : Tree := .fork 14 t129 t130
private def t132 : Tree := .fork 6 t127 t131
private def t133 : Tree := .fork 6 t128 t4
private def t134 : Tree := .fork 14 t133 t14
private def t135 : Tree := .fork 7 t132 t134
private def t136 : Tree := .fork 8 t124 t135
private def t137 : Tree := .fork 13 t94 t136
private def t138 : Tree := .fork 14 Tree.leaf t13
private def t139 : Tree := .fork 4 t24 Tree.leaf
private def t140 : Tree := .fork 17 t36 Tree.leaf
private def t141 : Tree := .fork 16 t139 t140
private def t142 : Tree := .fork 15 t36 t141
private def t143 : Tree := .fork 18 Tree.leaf t57
private def t144 : Tree := .fork 18 t36 Tree.leaf
private def t145 : Tree := .fork 17 t143 t144
private def t146 : Tree := .fork 16 t145 t36
private def t147 : Tree := .fork 15 t97 t146
private def t148 : Tree := .fork 14 t142 t147
private def t149 : Tree := .fork 5 t138 t148
private def t150 : Tree := .fork 5 t140 t139
private def t151 : Tree := .fork 16 Tree.leaf t150
private def t152 : Tree := .fork 4 Tree.leaf t117
private def t153 : Tree := .fork 2 t24 Tree.leaf
private def t154 : Tree := .fork 4 t24 t153
private def t155 : Tree := .fork 3 t152 t154
private def t156 : Tree := .fork 16 t155 t33
private def t157 : Tree := .fork 5 t156 t20
private def t158 : Tree := .fork 15 t151 t157
private def t159 : Tree := .fork 17 Tree.leaf t32
private def t160 : Tree := .fork 17 t36 t36
private def t161 : Tree := .fork 5 t160 t139
private def t162 : Tree := .fork 16 t159 t161
private def t163 : Tree := .fork 19 t53 Tree.leaf
private def t164 : Tree := .fork 18 Tree.leaf t163
private def t165 : Tree := .fork 18 t57 t57
private def t166 : Tree := .fork 17 t164 t165
private def t167 : Tree := .fork 16 t166 t24
private def t168 : Tree := .fork 15 t162 t167
private def t169 : Tree := .fork 14 t158 t168
private def t170 : Tree := .fork 6 t149 t169
private def t171 : Tree := .fork 14 t13 t13
private def t172 : Tree := .fork 14 Tree.leaf t19
private def t173 : Tree := .fork 14 t19 t19
private def t174 : Tree := .fork 15 t172 t173
private def t175 : Tree := .fork 4 t171 t174
private def t176 : Tree := .fork 4 t24 t24
private def t177 : Tree := .fork 16 t36 t176
private def t178 : Tree := .fork 14 t36 t177
private def t179 : Tree := .fork 16 t176 t140
private def t180 : Tree := .fork 19 t36 Tree.leaf
private def t181 : Tree := .fork 18 Tree.leaf t180
private def t182 : Tree := .fork 18 t36 t36
private def t183 : Tree := .fork 17 t181 t182
private def t184 : Tree := .fork 16 t183 t36
private def t185 : Tree := .fork 14 t179 t184
private def t186 : Tree := .fork 15 t178 t185
private def t187 : Tree := .fork 5 t175 t186
private def t188 : Tree := .fork 3 Tree.leaf t117
private def t189 : Tree := .fork 3 t24 Tree.leaf
private def t190 : Tree := .fork 4 t188 t189
private def t191 : Tree := .fork 16 Tree.leaf t190
private def t192 : Tree := .fork 2 t113 Tree.leaf
private def t193 : Tree := .fork 3 Tree.leaf t192
private def t194 : Tree := .fork 3 t117 t117
private def t195 : Tree := .fork 4 t193 t194
private def t196 : Tree := .fork 15 t191 t195
private def t197 : Tree := .fork 3 Tree.leaf t153
private def t198 : Tree := .fork 3 t24 t24
private def t199 : Tree := .fork 4 t197 t198
private def t200 : Tree := .fork 16 t159 t199
private def t201 : Tree := .fork 16 t195 t24
private def t202 : Tree := .fork 15 t200 t201
private def t203 : Tree := .fork 14 t196 t202
private def t204 : Tree := .fork 15 t36 t36
private def t205 : Tree := .fork 14 t204 t204
private def t206 : Tree := .fork 5 t203 t205
private def t207 : Tree := .fork 6 t187 t206
private def t208 : Tree := .fork 7 t170 t207
private def t209 : Tree := .fork 19 Tree.leaf t47
private def t210 : Tree := .fork 18 t209 t47
private def t211 : Tree := .fork 17 t47 t210
private def t212 : Tree := .fork 7 Tree.leaf t37
private def t213 : Tree := .fork 5 t36 t36
private def t214 : Tree := .fork 4 t188 t19
private def t215 : Tree := .fork 5 t214 Tree.leaf
private def t216 : Tree := .fork 7 t213 t215
private def t217 : Tree := .fork 6 t212 t216
private def t218 : Tree := .fork 16 t211 t217
private def t219 : Tree := .fork 17 t3 t3
private def t220 : Tree := .fork 17 t3 Tree.leaf
private def t221 : Tree := .fork 4 t3 t3
private def t222 : Tree := .fork 17 t221 t36
private def t223 : Tree := .fork 5 t220 t222
private def t224 : Tree := .fork 7 t219 t223
private def t225 : Tree := .fork 4 t3 Tree.leaf
private def t226 : Tree := .fork 5 t221 t225
private def t227 : Tree := .fork 3 t3 t3
private def t228 : Tree := .fork 5 t227 t225
private def t229 : Tree := .fork 17 t226 t228
private def t230 : Tree := .fork 2 t3 Tree.leaf
private def t231 : Tree := .fork 3 Tree.leaf t230
private def t232 : Tree := .fork 4 t231 t227
private def t233 : Tree := .fork 3 t3 Tree.leaf
private def t234 : Tree := .fork 4 t188 t233
private def t235 : Tree := .fork 17 t232 t234
private def t236 : Tree := .fork 5 t235 t219
private def t237 : Tree := .fork 7 t229 t236
private def t238 : Tree := .fork 6 t224 t237
private def t239 : Tree := .fork 15 t218 t238
private def t240 : Tree := .fork 20 Tree.leaf t47
private def t241 : Tree := .fork 19 Tree.leaf t240
private def t242 : Tree := .fork 18 t241 t57
private def t243 : Tree := .fork 20 t47 Tree.leaf
private def t244 : Tree := .fork 19 t47 t243
private def t245 : Tree := .fork 18 t244 t47
private def t246 : Tree := .fork 17 t242 t245
private def t247 : Tree := .fork 16 t49 t246
private def t248 : Tree := .fork 17 Tree.leaf t47
private def t249 : Tree := .fork 16 t248 Tree.leaf
private def t250 : Tree := .fork 15 t247 t249
private def t251 : Tree := .fork 14 t239 t250
private def t252 : Tree := .fork 13 t208 t251
private def t253 : Tree := .fork 2 Tree.leaf t6
private def t254 : Tree := .fork 3 t253 t6
private def t255 : Tree := .fork 4 t6 t254
private def t256 : Tree := .fork 14 Tree.leaf t97
private def t257 : Tree := .fork 16 t24 t24
private def t258 : Tree := .fork 17 t143 t32
private def t259 : Tree := .fork 16 t258 Tree.leaf
private def t260 : Tree := .fork 14 t257 t259
private def t261 : Tree := .fork 15 t256 t260
private def t262 : Tree := .fork 5 t255 t261
private def t263 : Tree := .fork 4 t0 t0
private def t264 : Tree := .fork 4 t0 Tree.leaf
private def t265 : Tree := .fork 4 t41 t24
private def t266 : Tree := .fork 16 t264 t265
private def t267 : Tree := .fork 14 t263 t266
private def t268 : Tree := .fork 17 t0 Tree.leaf
private def t269 : Tree := .fork 16 t41 t268
private def t270 : Tree := .fork 18 t0 t0
private def t271 : Tree := .fork 16 t270 t268
private def t272 : Tree := .fork 4 t269 t271
private def t273 : Tree := .fork 19 t0 Tree.leaf
private def t274 : Tree := .fork 18 Tree.leaf t273
private def t275 : Tree := .fork 17 t274 t270
private def t276 : Tree := .fork 18 t0 Tree.leaf
private def t277 : Tree := .fork 17 t143 t276
private def t278 : Tree := .fork 4 t275 t277
private def t279 : Tree := .fork 16 t278 t263
private def t280 : Tree := .fork 14 t272 t279
private def t281 : Tree := .fork 15 t267 t280
private def t282 : Tree := .fork 6 t262 t281
private def t283 : Tree := .fork 5 t3 t3
private def t284 : Tree := .fork 17 t283 t0
private def t285 : Tree := .fork 15 t283 t284
private def t286 : Tree := .fork 4 t66 t3
private def t287 : Tree := .fork 17 t3 t0
private def t288 : Tree := .fork 4 t284 t287
private def t289 : Tree := .fork 15 t286 t288
private def t290 : Tree := .fork 6 t285 t289
private def t291 : Tree := .fork 15 t0 Tree.leaf
private def t292 : Tree := .fork 4 t77 t291
private def t293 : Tree := .fork 6 t126 t292
private def t294 : Tree := .fork 14 t290 t293
private def t295 : Tree := .fork 13 t282 t294
private def t296 : Tree := .fork 1 Tree.leaf t6
private def t297 : Tree := .fork 2 Tree.leaf t296
private def t298 : Tree := .fork 3 t297 t117
private def t299 : Tree := .fork 1 t6 Tree.leaf
private def t300 : Tree := .fork 2 t6 t299
private def t301 : Tree := .fork 3 t300 t6
private def t302 : Tree := .fork 4 t298 t301
private def t303 : Tree := .fork 5 t108 t302
private def t304 : Tree := .fork 15 t3 t287
private def t305 : Tree := .fork 14 t304 t291
private def t306 : Tree := .fork 13 t303 t305
private def t307 : Tree := .fork 5 t7 Tree.leaf
private def t308 : Tree := .fork 13 t307 t38
private def t309 : Tree := .fork 6 t306 t308
private def t310 : Tree := .fork 7 t295 t309
private def t311 : Tree := .fork 8 t252 t310
private def t312 : Tree := .fork 12 t137 t311
private def t313 : Tree := .fork 9 t82 t312
private def t314 : Tree := .fork 8 Tree.leaf t47
private def t315 : Tree := .fork 7 Tree.leaf t24
private def t316 : Tree := .fork 8 Tree.leaf t315
private def t317 : Tree := .fork 8 Tree.leaf Tree.leaf
private def t318 : Tree := .fork 18 Tree.leaf t317
private def t319 : Tree := .fork 17 t318 Tree.leaf
private def t320 : Tree := .fork 16 t316 t319
private def t321 : Tree := .fork 15 t314 t320
private def t322 : Tree := .fork 5 Tree.leaf t3
private def t323 : Tree := .fork 6 Tree.leaf t322
private def t324 : Tree := .fork 15 t323 t11
private def t325 : Tree := .fork 4 Tree.leaf t19
private def t326 : Tree := .fork 5 t325 t221
private def t327 : Tree := .fork 4 t3 t11
private def t328 : Tree := .fork 15 t326 t327
private def t329 : Tree := .fork 15 t283 t283
private def t330 : Tree := .fork 6 t328 t329
private def t331 : Tree := .fork 7 t324 t330
private def t332 : Tree := .fork 5 t13 t4
private def t333 : Tree := .fork 5 t36 t20
private def t334 : Tree := .fork 15 t333 t11
private def t335 : Tree := .fork 6 t332 t334
private def t336 : Tree := .fork 4 Tree.leaf t3
private def t337 : Tree := .fork 15 t325 t336
private def t338 : Tree := .fork 5 t337 t110
private def t339 : Tree := .fork 6 t338 t4
private def t340 : Tree := .fork 7 t335 t339
private def t341 : Tree := .fork 8 t331 t340
private def t342 : Tree := .fork 14 t321 t341
private def t343 : Tree := .fork 4 t13 Tree.leaf
private def t344 : Tree := .fork 5 Tree.leaf t343
private def t345 : Tree := .fork 16 Tree.leaf t36
private def t346 : Tree := .fork 15 t345 t109
private def t347 : Tree := .fork 3 Tree.leaf t13
private def t348 : Tree := .fork 4 t347 Tree.leaf
private def t349 : Tree := .fork 5 t346 t348
private def t350 : Tree := .fork 6 t344 t349
private def t351 : Tree := .fork 15 t3 t3
private def t352 : Tree := .fork 3 t351 t351
private def t353 : Tree := .fork 4 t351 t352
private def t354 : Tree := .fork 4 t352 t99
private def t355 : Tree := .fork 5 t353 t354
private def t356 : Tree := .fork 2 t13 Tree.leaf
private def t357 : Tree := .fork 3 t13 t356
private def t358 : Tree := .fork 4 t357 t13
private def t359 : Tree := .fork 5 t99 t358
private def t360 : Tree := .fork 6 t355 t359
private def t361 : Tree := .fork 7 t350 t360
private def t362 : Tree := .fork 4 t13 t3
private def t363 : Tree := .fork 15 Tree.leaf t24
private def t364 : Tree := .fork 15 t24 Tree.leaf
private def t365 : Tree := .fork 16 t363 t364
private def t366 : Tree := .fork 5 t362 t365
private def t367 : Tree := .fork 2 t351 t13
private def t368 : Tree := .fork 3 t13 t367
private def t369 : Tree := .fork 2 t13 t13
private def t370 : Tree := .fork 3 t369 t367
private def t371 : Tree := .fork 4 t368 t370
private def t372 : Tree := .fork 4 t227 t3
private def t373 : Tree := .fork 5 t371 t372
private def t374 : Tree := .fork 6 t366 t373
private def t375 : Tree := .fork 0 Tree.leaf Tree.leaf
private def t376 : Tree := .fork 1 Tree.leaf t375
private def t377 : Tree := .fork 2 t376 t113
private def t378 : Tree := .fork 3 t117 t377
private def t379 : Tree := .fork 17 t19 t19
private def t380 : Tree := .fork 15 t19 t379
private def t381 : Tree := .fork 15 t379 t19
private def t382 : Tree := .fork 16 t380 t381
private def t383 : Tree := .fork 4 t378 t382
private def t384 : Tree := .fork 15 t36 t160
private def t385 : Tree := .fork 15 t160 t36
private def t386 : Tree := .fork 16 t384 t385
private def t387 : Tree := .fork 5 t383 t386
private def t388 : Tree := .fork 3 t117 Tree.leaf
private def t389 : Tree := .fork 4 t188 t388
private def t390 : Tree := .fork 5 t389 t36
private def t391 : Tree := .fork 6 t387 t390
private def t392 : Tree := .fork 7 t374 t391
private def t393 : Tree := .fork 8 t361 t392
private def t394 : Tree := .fork 19 Tree.leaf t53
private def t395 : Tree := .fork 8 Tree.leaf t85
private def t396 : Tree := .fork 6 t38 Tree.leaf
private def t397 : Tree := .fork 8 t0 t396
private def t398 : Tree := .fork 7 t395 t397
private def t399 : Tree := .fork 21 Tree.leaf t398
private def t400 : Tree := .fork 20 t399 Tree.leaf
private def t401 : Tree := .fork 19 t398 t400
private def t402 : Tree := .fork 18 t394 t401
private def t403 : Tree := .fork 18 t398 t398
private def t404 : Tree := .fork 17 t402 t403
private def t405 : Tree := .fork 17 t86 t0
private def t406 : Tree := .fork 6 Tree.leaf t36
private def t407 : Tree := .fork 5 Tree.leaf t406
private def t408 : Tree := .fork 18 t405 t407
private def t409 : Tree := .fork 18 t24 t24
private def t410 : Tree := .fork 5 t36 t409
private def t411 : Tree := .fork 19 Tree.leaf t0
private def t412 : Tree := .fork 17 t411 t0
private def t413 : Tree := .fork 17 t57 Tree.leaf
private def t414 : Tree := .fork 18 t412 t413
private def t415 : Tree := .fork 6 t410 t414
private def t416 : Tree := .fork 8 t408 t415
private def t417 : Tree := .fork 17 t394 t57
private def t418 : Tree := .fork 6 t417 t41
private def t419 : Tree := .fork 6 t413 t0
private def t420 : Tree := .fork 18 t418 t419
private def t421 : Tree := .fork 17 t19 Tree.leaf
private def t422 : Tree := .fork 4 t24 t421
private def t423 : Tree := .fork 18 t422 t325
private def t424 : Tree := .fork 18 t160 t140
private def t425 : Tree := .fork 5 t423 t424
private def t426 : Tree := .fork 6 t425 t409
private def t427 : Tree := .fork 8 t420 t426
private def t428 : Tree := .fork 7 t416 t427
private def t429 : Tree := .fork 16 t404 t428
private def t430 : Tree := .fork 21 Tree.leaf Tree.leaf
private def t431 : Tree := .fork 20 t430 t399
private def t432 : Tree := .fork 20 t430 Tree.leaf
private def t433 : Tree := .fork 19 t431 t432
private def t434 : Tree := .fork 18 t394 t433
private def t435 : Tree := .fork 17 t434 t398
private def t436 : Tree := .fork 18 t57 t163
private def t437 : Tree := .fork 17 t436 t32
private def t438 : Tree := .fork 16 t435 t437
private def t439 : Tree := .fork 15 t429 t438
private def t440 : Tree := .fork 14 t393 t439
private def t441 : Tree := .fork 13 t342 t440
private def t442 : Tree := .fork 14 t13 t36
private def t443 : Tree := .fork 5 Tree.leaf t442
private def t444 : Tree := .fork 15 t3 Tree.leaf
private def t445 : Tree := .fork 14 t444 Tree.leaf
private def t446 : Tree := .fork 13 t443 t445
private def t447 : Tree := .fork 5 t13 t20
private def t448 : Tree := .fork 5 t3 t225
private def t449 : Tree := .fork 15 t448 t66
private def t450 : Tree := .fork 14 t447 t449
private def t451 : Tree := .fork 4 t25 t13
private def t452 : Tree := .fork 5 t444 t451
private def t453 : Tree := .fork 14 t452 t344
private def t454 : Tree := .fork 13 t450 t453
private def t455 : Tree := .fork 6 t446 t454
private def t456 : Tree := .fork 6 t24 t0
private def t457 : Tree := .fork 16 Tree.leaf t456
private def t458 : Tree := .fork 5 Tree.leaf t24
private def t459 : Tree := .fork 5 t24 t24
private def t460 : Tree := .fork 4 t458 t459
private def t461 : Tree := .fork 6 t460 t459
private def t462 : Tree := .fork 6 t32 t0
private def t463 : Tree := .fork 17 t462 t0
private def t464 : Tree := .fork 16 t461 t463
private def t465 : Tree := .fork 15 t457 t464
private def t466 : Tree := .fork 4 Tree.leaf t0
private def t467 : Tree := .fork 5 t19 Tree.leaf
private def t468 : Tree := .fork 4 t0 t467
private def t469 : Tree := .fork 17 t466 t468
private def t470 : Tree := .fork 6 t469 t41
private def t471 : Tree := .fork 6 t466 t0
private def t472 : Tree := .fork 17 t471 t471
private def t473 : Tree := .fork 16 t470 t472
private def t474 : Tree := .fork 17 t466 Tree.leaf
private def t475 : Tree := .fork 16 t263 t474
private def t476 : Tree := .fork 6 t475 t66
private def t477 : Tree := .fork 15 t473 t476
private def t478 : Tree := .fork 14 t465 t477
private def t479 : Tree := .fork 3 t25 t444
private def t480 : Tree := .fork 4 t444 t479
private def t481 : Tree := .fork 3 t444 t25
private def t482 : Tree := .fork 16 t19 t19
private def t483 : Tree := .fork 15 t482 t117
private def t484 : Tree := .fork 4 t481 t483
private def t485 : Tree := .fork 5 t480 t484
private def t486 : Tree := .fork 2 t25 t444
private def t487 : Tree := .fork 3 t444 t486
private def t488 : Tree := .fork 0 t3 t3
private def t489 : Tree := .fork 1 t3 t488
private def t490 : Tree := .fork 0 t24 t24
private def t491 : Tree := .fork 1 Tree.leaf t490
private def t492 : Tree := .fork 15 t489 t491
private def t493 : Tree := .fork 3 t492 t25
private def t494 : Tree := .fork 1 t3 Tree.leaf
private def t495 : Tree := .fork 3 t494 Tree.leaf
private def t496 : Tree := .fork 3 t113 Tree.leaf
private def t497 : Tree := .fork 15 t495 t496
private def t498 : Tree := .fork 2 t493 t497
private def t499 : Tree := .fork 4 t487 t498
private def t500 : Tree := .fork 3 t13 t444
private def t501 : Tree := .fork 4 t500 t13
private def t502 : Tree := .fork 5 t499 t501
private def t503 : Tree := .fork 6 t485 t502
private def t504 : Tree := .fork 6 t36 t0
private def t505 : Tree := .fork 17 t0 t504
private def t506 : Tree := .fork 16 t505 t1
private def t507 : Tree := .fork 15 t506 t1
private def t508 : Tree := .fork 14 t503 t507
private def t509 : Tree := .fork 13 t478 t508
private def t510 : Tree := .fork 7 t455 t509
private def t511 : Tree := .fork 16 Tree.leaf t268
private def t512 : Tree := .fork 6 t511 t38
private def t513 : Tree := .fork 4 Tree.leaf t24
private def t514 : Tree := .fork 17 Tree.leaf t57
private def t515 : Tree := .fork 18 t514 t514
private def t516 : Tree := .fork 5 t513 t515
private def t517 : Tree := .fork 16 t516 t33
private def t518 : Tree := .fork 16 t24 t33
private def t519 : Tree := .fork 5 t389 t518
private def t520 : Tree := .fork 6 t517 t519
private def t521 : Tree := .fork 15 t512 t520
private def t522 : Tree := .fork 16 t0 t41
private def t523 : Tree := .fork 16 t389 t24
private def t524 : Tree := .fork 5 t36 t523
private def t525 : Tree := .fork 15 t522 t524
private def t526 : Tree := .fork 16 t19 t24
private def t527 : Tree := .fork 4 t526 t3
private def t528 : Tree := .fork 5 t221 t527
private def t529 : Tree := .fork 5 t221 t3
private def t530 : Tree := .fork 15 t528 t529
private def t531 : Tree := .fork 6 t525 t530
private def t532 : Tree := .fork 14 t521 t531
private def t533 : Tree := .fork 2 Tree.leaf t113
private def t534 : Tree := .fork 2 Tree.leaf t13
private def t535 : Tree := .fork 4 t533 t534
private def t536 : Tree := .fork 4 t117 Tree.leaf
private def t537 : Tree := .fork 3 t535 t536
private def t538 : Tree := .fork 5 t325 t537
private def t539 : Tree := .fork 5 t100 Tree.leaf
private def t540 : Tree := .fork 6 t538 t539
private def t541 : Tree := .fork 5 t325 t36
private def t542 : Tree := .fork 18 t57 Tree.leaf
private def t543 : Tree := .fork 17 t143 t542
private def t544 : Tree := .fork 16 t541 t543
private def t545 : Tree := .fork 3 t536 t536
private def t546 : Tree := .fork 16 t545 t140
private def t547 : Tree := .fork 5 t325 t546
private def t548 : Tree := .fork 15 t544 t547
private def t549 : Tree := .fork 5 t336 Tree.leaf
private def t550 : Tree := .fork 15 t97 t549
private def t551 : Tree := .fork 6 t548 t550
private def t552 : Tree := .fork 14 t540 t551
private def t553 : Tree := .fork 7 t532 t552
private def t554 : Tree := .fork 4 Tree.leaf t220
private def t555 : Tree := .fork 5 t554 t219
private def t556 : Tree := .fork 15 t283 t555
private def t557 : Tree := .fork 15 t3 t220
private def t558 : Tree := .fork 4 t557 t557
private def t559 : Tree := .fork 16 Tree.leaf t19
private def t560 : Tree := .fork 17 t559 t3
private def t561 : Tree := .fork 4 t560 t220
private def t562 : Tree := .fork 15 t221 t561
private def t563 : Tree := .fork 5 t558 t562
private def t564 : Tree := .fork 6 t556 t563
private def t565 : Tree := .fork 15 t283 t0
private def t566 : Tree := .fork 16 t40 t0
private def t567 : Tree := .fork 15 t566 t0
private def t568 : Tree := .fork 6 t565 t567
private def t569 : Tree := .fork 14 t564 t568
private def t570 : Tree := .fork 15 t3 t19
private def t571 : Tree := .fork 4 t13 t570
private def t572 : Tree := .fork 16 t36 t36
private def t573 : Tree := .fork 17 t572 t109
private def t574 : Tree := .fork 15 t572 t573
private def t575 : Tree := .fork 5 t571 t574
private def t576 : Tree := .fork 15 t3 t36
private def t577 : Tree := .fork 5 t576 Tree.leaf
private def t578 : Tree := .fork 6 t575 t577
private def t579 : Tree := .fork 16 t159 t0
private def t580 : Tree := .fork 15 t579 t0
private def t581 : Tree := .fork 14 t578 t580
private def t582 : Tree := .fork 7 t569 t581
private def t583 : Tree := .fork 13 t553 t582
private def t584 : Tree := .fork 8 t510 t583
private def t585 : Tree := .fork 12 t441 t584
private def t586 : Tree := .fork 16 Tree.leaf t0
private def t587 : Tree := .fork 15 Tree.leaf t586
private def t588 : Tree := .fork 7 t4 t587
private def t589 : Tree := .fork 16 t159 t40
private def t590 : Tree := .fork 15 t589 t11
private def t591 : Tree := .fork 17 Tree.leaf t276
private def t592 : Tree := .fork 16 t591 t41
private def t593 : Tree := .fork 15 t592 t66
private def t594 : Tree := .fork 7 t590 t593
private def t595 : Tree := .fork 14 t588 t594
private def t596 : Tree := .fork 5 t13 t101
private def t597 : Tree := .fork 14 t596 t37
private def t598 : Tree := .fork 4 t13 t369
private def t599 : Tree := .fork 2 t3 t13
private def t600 : Tree := .fork 4 t3 t599
private def t601 : Tree := .fork 3 t598 t600
private def t602 : Tree := .fork 3 t13 t13
private def t603 : Tree := .fork 4 t602 t13
private def t604 : Tree := .fork 5 t601 t603
private def t605 : Tree := .fork 4 t13 t356
private def t606 : Tree := .fork 3 t152 t605
private def t607 : Tree := .fork 5 t606 t20
private def t608 : Tree := .fork 14 t604 t607
private def t609 : Tree := .fork 6 t597 t608
private def t610 : Tree := .fork 3 Tree.leaf t3
private def t611 : Tree := .fork 1 t13 t3
private def t612 : Tree := .fork 1 t3 t13
private def t613 : Tree := .fork 2 t611 t612
private def t614 : Tree := .fork 0 t13 t3
private def t615 : Tree := .fork 17 t57 t542
private def t616 : Tree := .fork 15 t159 t615
private def t617 : Tree := .fork 0 t616 Tree.leaf
private def t618 : Tree := .fork 20 t430 t430
private def t619 : Tree := .fork 19 t53 t618
private def t620 : Tree := .fork 19 t53 t53
private def t621 : Tree := .fork 18 t619 t620
private def t622 : Tree := .fork 17 t621 t32
private def t623 : Tree := .fork 15 t543 t622
private def t624 : Tree := .fork 0 t623 Tree.leaf
private def t625 : Tree := .fork 16 t617 t624
private def t626 : Tree := .fork 1 t614 t625
private def t627 : Tree := .fork 2 t626 t494
private def t628 : Tree := .fork 3 t613 t627
private def t629 : Tree := .fork 4 t610 t628
private def t630 : Tree := .fork 2 t3 t3
private def t631 : Tree := .fork 3 t3 t630
private def t632 : Tree := .fork 3 t630 t3
private def t633 : Tree := .fork 4 t631 t632
private def t634 : Tree := .fork 6 t629 t633
private def t635 : Tree := .fork 3 t13 t369
private def t636 : Tree := .fork 4 t635 t630
private def t637 : Tree := .fork 3 t13 t3
private def t638 : Tree := .fork 4 t637 t13
private def t639 : Tree := .fork 6 t636 t638
private def t640 : Tree := .fork 5 t634 t639
private def t641 : Tree := .fork 17 t0 t270
private def t642 : Tree := .fork 19 t0 t0
private def t643 : Tree := .fork 17 t642 t0
private def t644 : Tree := .fork 18 t643 t643
private def t645 : Tree := .fork 16 t641 t644
private def t646 : Tree := .fork 16 t41 t0
private def t647 : Tree := .fork 15 t645 t646
private def t648 : Tree := .fork 14 t640 t647
private def t649 : Tree := .fork 7 t609 t648
private def t650 : Tree := .fork 13 t595 t649
private def t651 : Tree := .fork 3 t533 t117
private def t652 : Tree := .fork 4 t19 t651
private def t653 : Tree := .fork 15 Tree.leaf t97
private def t654 : Tree := .fork 13 t653 t13
private def t655 : Tree := .fork 13 t13 Tree.leaf
private def t656 : Tree := .fork 14 t654 t655
private def t657 : Tree := .fork 0 t656 Tree.leaf
private def t658 : Tree := .fork 1 t657 t375
private def t659 : Tree := .fork 2 t376 t658
private def t660 : Tree := .fork 3 t659 t192
private def t661 : Tree := .fork 4 t656 t660
private def t662 : Tree := .fork 5 t652 t661
private def t663 : Tree := .fork 3 t36 t36
private def t664 : Tree := .fork 3 t513 t176
private def t665 : Tree := .fork 17 t152 t36
private def t666 : Tree := .fork 3 t33 t665
private def t667 : Tree := .fork 16 t664 t666
private def t668 : Tree := .fork 15 t663 t667
private def t669 : Tree := .fork 15 t3 t152
private def t670 : Tree := .fork 4 t117 t192
private def t671 : Tree := .fork 15 t221 t670
private def t672 : Tree := .fork 3 t669 t671
private def t673 : Tree := .fork 13 t668 t672
private def t674 : Tree := .fork 4 t3 t230
private def t675 : Tree := .fork 3 t152 t674
private def t676 : Tree := .fork 16 t663 t24
private def t677 : Tree := .fork 15 t675 t676
private def t678 : Tree := .fork 15 t109 Tree.leaf
private def t679 : Tree := .fork 4 t13 t444
private def t680 : Tree := .fork 3 t678 t679
private def t681 : Tree := .fork 13 t677 t680
private def t682 : Tree := .fork 14 t673 t681
private def t683 : Tree := .fork 3 t656 t656
private def t684 : Tree := .fork 1 Tree.leaf t657
private def t685 : Tree := .fork 2 t684 t656
private def t686 : Tree := .fork 3 t685 t192
private def t687 : Tree := .fork 4 t683 t686
private def t688 : Tree := .fork 5 t682 t687
private def t689 : Tree := .fork 6 t662 t688
private def t690 : Tree := .fork 16 t24 t543
private def t691 : Tree := .fork 6 t24 t176
private def t692 : Tree := .fork 6 t176 t24
private def t693 : Tree := .fork 5 t691 t692
private def t694 : Tree := .fork 4 t32 t32
private def t695 : Tree := .fork 6 t32 t694
private def t696 : Tree := .fork 4 t32 t117
private def t697 : Tree := .fork 6 t696 t32
private def t698 : Tree := .fork 5 t695 t697
private def t699 : Tree := .fork 19 t53 t432
private def t700 : Tree := .fork 18 t699 t57
private def t701 : Tree := .fork 17 t698 t700
private def t702 : Tree := .fork 16 t693 t701
private def t703 : Tree := .fork 15 t690 t702
private def t704 : Tree := .fork 19 t0 t70
private def t705 : Tree := .fork 18 t704 t642
private def t706 : Tree := .fork 18 t704 t0
private def t707 : Tree := .fork 17 t705 t706
private def t708 : Tree := .fork 16 t641 t707
private def t709 : Tree := .fork 6 t36 Tree.leaf
private def t710 : Tree := .fork 5 t406 t709
private def t711 : Tree := .fork 16 t710 t41
private def t712 : Tree := .fork 15 t708 t711
private def t713 : Tree := .fork 14 t703 t712
private def t714 : Tree := .fork 18 t411 t0
private def t715 : Tree := .fork 17 t0 t714
private def t716 : Tree := .fork 16 t715 t39
private def t717 : Tree := .fork 16 t160 t33
private def t718 : Tree := .fork 6 t518 t717
private def t719 : Tree := .fork 4 t188 Tree.leaf
private def t720 : Tree := .fork 6 t389 t719
private def t721 : Tree := .fork 5 t718 t720
private def t722 : Tree := .fork 15 t716 t721
private def t723 : Tree := .fork 16 t591 t39
private def t724 : Tree := .fork 16 t40 Tree.leaf
private def t725 : Tree := .fork 15 t723 t724
private def t726 : Tree := .fork 14 t722 t725
private def t727 : Tree := .fork 13 t713 t726
private def t728 : Tree := .fork 7 t689 t727
private def t729 : Tree := .fork 12 t650 t728
private def t730 : Tree := .fork 5 Tree.leaf t6
private def t731 : Tree := .fork 4 t6 Tree.leaf
private def t732 : Tree := .fork 5 t731 t20
private def t733 : Tree := .fork 6 t730 t732
private def t734 : Tree := .fork 5 t13 t3
private def t735 : Tree := .fork 4 t3 t13
private def t736 : Tree := .fork 5 t735 t348
private def t737 : Tree := .fork 6 t734 t736
private def t738 : Tree := .fork 5 Tree.leaf t13
private def t739 : Tree := .fork 5 t343 t20
private def t740 : Tree := .fork 6 t738 t739
private def t741 : Tree := .fork 14 t737 t740
private def t742 : Tree := .fork 13 t733 t741
private def t743 : Tree := .fork 5 t85 Tree.leaf
private def t744 : Tree := .fork 6 t37 t24
private def t745 : Tree := .fork 6 t268 t33
private def t746 : Tree := .fork 16 t744 t745
private def t747 : Tree := .fork 15 t743 t746
private def t748 : Tree := .fork 16 t159 t24
private def t749 : Tree := .fork 6 t322 t748
private def t750 : Tree := .fork 16 t743 t0
private def t751 : Tree := .fork 15 t749 t750
private def t752 : Tree := .fork 14 t747 t751
private def t753 : Tree := .fork 6 t66 t66
private def t754 : Tree := .fork 17 t322 t0
private def t755 : Tree := .fork 16 t41 t33
private def t756 : Tree := .fork 6 t754 t755
private def t757 : Tree := .fork 15 t753 t756
private def t758 : Tree := .fork 15 t11 Tree.leaf
private def t759 : Tree := .fork 6 t738 t758
private def t760 : Tree := .fork 14 t757 t759
private def t761 : Tree := .fork 13 t752 t760
private def t762 : Tree := .fork 12 t742 t761
private def t763 : Tree := .fork 13 Tree.leaf Tree.leaf
private def t764 : Tree := .fork 3 t763 Tree.leaf
private def t765 : Tree := .fork 4 Tree.leaf t764
private def t766 : Tree := .fork 12 t325 t765
private def t767 : Tree := .fork 13 Tree.leaf t6
private def t768 : Tree := .fork 14 t36 Tree.leaf
private def t769 : Tree := .fork 13 t768 Tree.leaf
private def t770 : Tree := .fork 12 t767 t769
private def t771 : Tree := .fork 5 t766 t770
private def t772 : Tree := .fork 13 t6 Tree.leaf
private def t773 : Tree := .fork 12 t36 t772
private def t774 : Tree := .fork 5 t773 Tree.leaf
private def t775 : Tree := .fork 6 t771 t774
private def t776 : Tree := .fork 7 t762 t775
private def t777 : Tree := .fork 8 t729 t776
private def t778 : Tree := .fork 9 t585 t777
private def t779 : Tree := .fork 10 t313 t778
private def c0 : List Entry := [((8064,0),[23]),((8000,128),[23]),((7968,192),[23]),((7936,224),[21,23]),((32256,256),[23]),((48640,16640),[23]),((81408,49408),[23]),((15872,114944),[11,23]),((7904,8448),[23]),((7888,8480),[23]),((24256,8496),[20,23]),((7872,24880),[20,23])]
private theorem h0 : c0.all ok = true := by decide +kernel
private def c1 : List Entry := [((7856,8512),[23]),((24224,8528),[20,23]),((7840,24912),[20,23]),((24192,8544),[16,23]),((7808,24928),[16,23]),((56864,8576),[13,23]),((56832,8608),[11,23]),((89632,41344),[13,23]),((89600,41376),[11,23]),((24064,106880),[11,23]),((40512,24960),[14,23]),((7744,57728),[14,23])]
private theorem h1 : c1.all ok = true := by decide +kernel
private def c2 : List Entry := [((40448,25024),[11,23]),((7680,57792),[11,23]),((4032,4096),[23]),((4000,4160),[23]),((3992,4192),[23]),((3984,4200),[21,23]),((3968,4208),[19,23]),((61248,4224),[23]),((94016,36992),[23]),((28480,102528),[23]),((44864,20608),[14,23]),((12096,53376),[14,23])]
private theorem h2 : c2.all ok = true := by decide +kernel
private def c3 : List Entry := [((118592,12416),[23]),((53056,77952),[14,23]),((151360,45184),[14,23]),((20288,176256),[14,23]),((36672,28800),[14,23]),((3904,61568),[14,23]),((28448,4288),[13,23]),((12064,20672),[13,23]),((28416,4320),[10,21,23]),((12032,20704),[10,21,23]),((3872,12480),[13,23]),((3840,12512),[10,21,23])]
private theorem h3 : c3.all ok = true := by decide +kernel
private def c4 : List Entry := [((126464,4352),[23]),((454272,69888),[23]),((192128,332032),[16,23]),((61056,200960),[16,23]),((60960,70016),[13,23]),((60928,70048),[11,23]),((93920,37120),[23]),((93904,37152),[23]),((93888,37168),[20,23]),((93872,37184),[23]),((93856,37200),[20,23]),((93824,37216),[16,23])]
private theorem h4 : c4.all ok = true := by decide +kernel
private def c5 : List Entry := [((486912,37248),[11,23]),((355872,168320),[13,23]),((355840,168352),[11,23]),((224800,299392),[13,23]),((224768,299424),[11,23]),((93728,430464),[13,23]),((93696,430496),[11,23]),((421504,102656),[16,23]),((159360,364800),[16,23]),((28288,233728),[16,23]),((421376,102784),[11,23]),((159232,364928),[11,23])]
private theorem h5 : c5.all ok = true := by decide +kernel
private def c6 : List Entry := [((28160,233856),[11,23]),((241152,20736),[23]),((372352,151808),[16,23]),((372224,151936),[11,23]),((110080,413952),[11,23]),((175808,86272),[20,23]),((44736,217344),[20,23]),((44720,86336),[15,23]),((44704,86352),[20,23]),((44672,86368),[16,23]),((175648,86400),[13,23]),((175616,86432),[11,23])]
private theorem h6 : c6.all ok = true := by decide +kernel
private def c7 : List Entry := [((44576,217472),[13,23]),((44544,217504),[11,23]),((470656,53504),[16,23]),((470528,53632),[11,23]),((1781376,315648),[16,23]),((732800,1364224),[16,23]),((732704,315776),[13,23]),((732672,315808),[11,23]),((208512,839936),[16,23]),((208384,840064),[11,23]),((863872,184576),[16,23]),((339584,708864),[16,23])]
private theorem h7 : c7.all ok = true := by decide +kernel
private def c8 : List Entry := [((339488,184704),[13,23]),((339456,184736),[11,23]),((601728,446720),[16,23]),((77440,971008),[16,23]),((77344,446848),[13,23]),((77312,446880),[11,23]),((142976,119040),[16,23]),((11904,250112),[16,23]),((11808,119168),[13,23]),((11776,119200),[11,23]),((118464,12544),[20,23]),((118432,12608),[20,23])]
private theorem h8 : c8.all ok = true := by decide +kernel
private def c9 : List Entry := [((118400,12640),[16,23]),((52928,78080),[9,20,23]),((52896,78144),[9,20,23]),((52864,78176),[16,23]),((118304,12672),[13,23]),((118272,12704),[11,23]),((52768,78208),[13,23]),((52736,78240),[11,23]),((216768,45312),[9,20,23]),((151232,110848),[9,20,23]),((216736,45376),[9,20,23]),((151200,110912),[9,20,23])]
private theorem h9 : c9.all ok = true := by decide +kernel
private def c10 : List Entry := [((151168,45408),[16,23]),((20192,176384),[16,23]),((20160,176416),[9,20,23]),((20128,176448),[9,20,23]),((20096,176480),[16,23]),((216640,45440),[14,23]),((151104,110976),[14,23]),((216576,45504),[11,23]),((151040,111040),[11,23]),((20000,176512),[13,23]),((19968,176544),[11,23]),((36576,28928),[16,23])]
private theorem h10 : c10.all ok = true := by decide +kernel
private def c11 : List Entry := [((36544,28960),[9,20,23]),((36512,28992),[9,20,23]),((36480,29024),[16,23]),((3776,61696),[9,20,23]),((3744,61760),[9,20,23]),((3712,61792),[16,23]),((36384,29056),[13,23]),((36352,29088),[11,23]),((3616,61824),[13,23]),((3584,61856),[11,23]),((64512,512),[23]),((97280,33280),[23])]
private theorem h11 : c11.all ok = true := by decide +kernel
private def c12 : List Entry := [((424960,98816),[23]),((162816,360960),[12,23]),((31744,229888),[12,23]),((48544,16896),[23]),((48576,16928),[23]),((48512,16992),[22,23]),((48448,17024),[22,23]),((48384,17088),[17,23]),((48352,17152),[23]),((48320,17184),[21,23]),((48272,17216),[18,23]),((48256,17232),[15,23])]
private theorem h12 : c12.all ok = true := by decide +kernel
private def c13 : List Entry := [((48160,17280),[14,23]),((48128,17312),[12,23]),((81280,49664),[22,23]),((81152,49792),[17,23]),((15744,115200),[10,22,23]),((15616,115328),[5,17,23]),((80896,49920),[12,23]),((15360,115456),[12,23]),((7648,8704),[23]),((24024,8736),[23]),((24016,8744),[21,23]),((24000,8752),[18,23])]
private theorem h13 : c13.all ok = true := by decide +kernel
private def c14 : List Entry := [((40384,25120),[18,23]),((7616,57888),[18,23]),((122272,8768),[23]),((187808,74304),[23]),((56736,205376),[14,23]),((220576,41536),[23]),((89504,172608),[14,23]),((23968,107072),[14,23]),((7608,25152),[22,23]),((40360,25168),[17,23]),((7592,57936),[17,23]),((40368,25160),[17,23])]
private theorem h14 : c14.all ok = true := by decide +kernel
private def c15 : List Entry := [((7600,57928),[17,23]),((40352,25176),[14,23]),((7584,57944),[14,23]),((23960,8800),[16,23]),((23952,8808),[12,23]),((23936,8816),[10,22,23]),((7576,25184),[16,23]),((7568,25192),[12,23]),((7552,25200),[10,22,23]),((7536,8832),[23]),((23912,8848),[20,23]),((7528,25232),[20,23])]
private theorem h15 : c15.all ok = true := by decide +kernel
private def c16 : List Entry := [((7520,8856),[17,23]),((56656,8864),[13,23]),((56640,8880),[10,22,23]),((89424,41632),[13,23]),((89408,41648),[10,22,23]),((23872,107168),[10,22,23]),((40272,25248),[13,23]),((7504,58016),[13,23]),((40256,25264),[10,22,23]),((7488,58032),[10,22,23]),((23864,8896),[14,23]),((7480,25280),[14,23])]
private theorem h16 : c16.all ok = true := by decide +kernel
private def c17 : List Entry := [((23862,8904),[13,23]),((23860,8906),[11,23]),((40244,25288),[11,23]),((7476,58056),[11,23]),((23856,8908),[9,21,23]),((7472,25292),[9,21,23]),((23852,8912),[13,23]),((23848,8916),[9,21,23]),((40232,25296),[9,21,23]),((7464,58064),[9,21,23]),((23844,8920),[9,21,23]),((23840,8924),[7,19,23])]
private theorem h17 : c17.all ok = true := by decide +kernel
private def c18 : List Entry := [((40224,25304),[7,19,23]),((7456,58072),[7,19,23]),((23824,8928),[7,19,23]),((23808,8944),[5,17,23]),((40192,25312),[5,17,23]),((7424,58080),[5,17,23]),((56544,8960),[16,23]),((89312,41728),[16,23]),((23776,107264),[16,23]),((56512,8992),[9,21,23]),((89280,41760),[9,21,23]),((23744,107296),[9,21,23])]
private theorem h18 : c18.all ok = true := by decide +kernel
private def c19 : List Entry := [((40160,25344),[16,23]),((7392,58112),[16,23]),((40128,25376),[9,21,23]),((7360,58144),[9,21,23]),((56496,9024),[8,20,23]),((56464,9056),[6,18,23]),((89264,41792),[8,20,23]),((89232,41824),[6,18,23]),((23696,107328),[6,18,23]),((56480,9040),[5,17,23]),((56448,9072),[15,23]),((89216,41808),[3,15,23])]
private theorem h19 : c19.all ok = true := by decide +kernel
private def c20 : List Entry := [((23680,107344),[3,15,23]),((40112,25408),[8,20,23]),((40080,25440),[6,18,23]),((7344,58176),[8,20,23]),((7312,58208),[6,18,23]),((40064,25424),[3,15,23]),((7296,58192),[3,15,23]),((56416,9088),[8,20,23]),((56384,9120),[14,23]),((89152,41856),[2,14,23]),((23616,107392),[14,23]),((56320,9152),[12,23])]
private theorem h20 : c20.all ok = true := by decide +kernel
private def c21 : List Entry := [((89088,41920),[12,23]),((23552,107456),[12,23]),((40000,25472),[2,14,23]),((7232,58240),[2,14,23]),((39936,25536),[12,23]),((7168,58304),[12,23]),((28128,4608),[23]),((44512,20992),[23]),((11744,53760),[15,23]),((60880,4640),[21,23]),((60864,4656),[18,23]),((224720,37408),[21,23])]
private theorem h21 : c21.all ok = true := by decide +kernel
private def c22 : List Entry := [((93648,168480),[21,23]),((93632,37424),[18,23]),((159184,102944),[21,23]),((159168,102960),[18,23]),((28096,234016),[18,23]),((110016,21024),[18,23]),((175552,86560),[18,23]),((44480,217632),[18,23]),((470464,53792),[18,23]),((732608,315936),[18,23]),((208320,840224),[18,23]),((339408,184864),[21,23])]
private theorem h22 : c22.all ok = true := by decide +kernel
private def c23 : List Entry := [((339392,184880),[18,23]),((77248,447008),[18,23]),((11728,119328),[21,23]),((11712,119344),[18,23]),((126336,4672),[23]),((191920,70208),[17,23]),((191904,70224),[14,23]),((60832,201280),[14,23]),((191888,70240),[12,23]),((60816,201312),[12,23]),((60800,70256),[10,23]),((93624,37440),[22,23])]
private theorem h23 : c23.all ok = true := by decide +kernel
private def c24 : List Entry := [((93612,37456),[21,23]),((93608,37460),[17,23]),((224688,37448),[17,23]),((93616,168520),[17,23]),((224676,37464),[15,23]),((93604,168536),[15,23]),((93600,37468),[14,23]),((421280,102976),[14,23]),((159136,365120),[14,23]),((28064,234048),[14,23]),((28056,37472),[15,23]),((28048,37480),[12,23])]
private theorem h24 : c24.all ok = true := by decide +kernel
private def c25 : List Entry := [((28032,37488),[10,23]),((241024,21056),[22,23]),((372096,152128),[10,22,23]),((109952,414272),[10,22,23]),((175536,86592),[17,23]),((175520,86608),[14,23]),((44464,217664),[17,23]),((44448,217680),[14,23]),((175504,86624),[12,23]),((44432,217696),[12,23]),((44416,86640),[10,22,23]),((470400,53824),[10,22,23])]
private theorem h25 : c25.all ok = true := by decide +kernel
private def c26 : List Entry := [((1781120,315968),[10,22,23]),((732544,1364544),[10,22,23]),((208256,840256),[10,22,23]),((863616,184896),[10,22,23]),((339328,709184),[10,22,23]),((601472,447040),[10,22,23]),((77184,971328),[10,22,23]),((142720,119360),[10,22,23]),((11648,250432),[10,22,23]),((60784,4736),[23]),((28016,37504),[14,23]),((44400,21120),[14,23])]
private theorem h26 : c26.all ok = true := by decide +kernel
private def c27 : List Entry := [((11632,53888),[13,23]),((60768,4752),[17,23]),((44392,21136),[11,20,23]),((44384,21144),[8,17,23]),((28008,37520),[11,20,23]),((28000,37528),[8,17,23]),((11624,53904),[10,20,23]),((11616,53912),[7,17,23]),((60752,4768),[13,23]),((60736,4784),[10,22,23]),((109904,21152),[13,23]),((109888,21168),[10,22,23])]
private theorem h27 : c27.all ok = true := by decide +kernel
private def c28 : List Entry := [((175440,86688),[13,23]),((44368,217760),[13,23]),((175424,86704),[10,22,23]),((44352,217776),[10,22,23]),((224592,37536),[13,23]),((93520,168608),[13,23]),((224576,37552),[10,23]),((93504,168624),[10,23]),((159056,103072),[13,23]),((159040,103088),[10,22,23]),((27968,234144),[10,23]),((470336,53920),[10,22,23])]
private theorem h28 : c28.all ok = true := by decide +kernel
private def c29 : List Entry := [((732496,316064),[13,23]),((732480,316080),[10,22,23]),((208192,840352),[10,22,23]),((339280,184992),[13,23]),((339264,185008),[10,22,23]),((77136,447136),[13,23]),((77120,447152),[10,22,23]),((11600,119456),[13,23]),((11584,119472),[10,22,23]),((126240,4800),[20,23]),((60728,70336),[14,23]),((60724,70344),[11,23])]
private theorem h29 : c29.all ok = true := by decide +kernel
private def c30 : List Entry := [((60720,70348),[9,22,23]),((191784,70352),[9,22,23]),((60712,201424),[9,22,23]),((60704,70360),[7,20,23]),((27960,37568),[12,14,23]),((27958,37576),[13,23]),((27956,37578),[11,23]),((27952,37580),[9,22,23]),((27948,37584),[13,23]),((27944,37588),[9,22,23]),((27940,37592),[9,22,23]),((27936,37596),[7,20,23])]
private theorem h30 : c30.all ok = true := by decide +kernel
private def c31 : List Entry := [((240928,21184),[19,23]),((372000,152256),[7,19,23]),((109856,414400),[7,19,23]),((44344,86720),[14,23]),((175412,86728),[11,23]),((44340,217800),[11,23]),((44336,86732),[9,21,23]),((175400,86736),[9,21,23]),((44328,217808),[9,21,23]),((175392,86744),[7,19,23]),((44320,217816),[7,19,23]),((77112,53952),[5,14,23])]
private theorem h31 : c31.all ok = true := by decide +kernel
private def c32 : List Entry := [((77110,53960),[13,23]),((77108,53962),[11,23]),((77104,53964),[9,22,23]),((77100,53968),[13,23]),((77096,53972),[9,22,23]),((77092,53976),[9,22,23]),((77088,53980),[7,20,23]),((142624,119488),[7,19,23]),((11552,250560),[7,19,23]),((60688,4832),[7,20,23]),((60672,4848),[5,18,23]),((27920,37600),[7,20,23])]
private theorem h32 : c32.all ok = true := by decide +kernel
private def c33 : List Entry := [((27904,37616),[5,18,23]),((44304,21216),[7,19,23]),((44288,21232),[5,17,23]),((11536,53984),[7,19,23]),((11520,54000),[5,17,23]),((249216,12800),[10,22,23]),((249088,12928),[5,17,23]),((904448,143872),[5,18,23]),((380288,668160),[10,22,23]),((380160,668288),[5,17,23]),((118144,406016),[10,22,23]),((118016,406144),[5,17,23])]
private theorem h33 : c33.all ok = true := by decide +kernel
private def c34 : List Entry := [((52672,78336),[8,18,23]),((52576,78464),[7,17,23]),((52560,78496),[13,23]),((52544,78512),[10,23]),((52656,78400),[7,17,23]),((52640,78416),[14,23]),((52624,78432),[12,23]),((52608,78448),[10,23]),((52536,78528),[14,23]),((52532,78536),[11,23]),((52528,78540),[9,22,23]),((52520,78544),[9,21,23])]
private theorem h34 : c34.all ok = true := by decide +kernel
private def c35 : List Entry := [((52512,78552),[7,20,23]),((52480,78560),[5,17,23]),((216512,45568),[8,18,23]),((150976,111104),[8,18,23]),((85440,176640),[8,18,23]),((19904,242176),[17,18,23]),((216416,45696),[7,17,23]),((150880,111232),[7,17,23]),((19808,176768),[7,17,23]),((216400,45728),[13,23]),((150864,111264),[13,23]),((216384,45744),[10,23])]
private theorem h35 : c35.all ok = true := by decide +kernel
private def c36 : List Entry := [((150848,111280),[10,22,23]),((19792,176800),[13,23]),((19776,176816),[10,22,23]),((216496,45632),[7,17,23]),((150960,111168),[7,17,23]),((216480,45648),[14,23]),((150944,111184),[14,23]),((216464,45664),[12,23]),((150928,111200),[12,23]),((150912,45680),[10,22,23]),((85416,176704),[7,17,23]),((19880,242240),[16,23])]
private theorem h36 : c36.all ok = true := by decide +kernel
private def c37 : List Entry := [((85408,176712),[14,23]),((19872,242248),[14,23]),((85392,176736),[12,23]),((19856,242272),[12,23]),((19840,176752),[10,22,23]),((150840,45760),[14,23]),((216372,45768),[11,23]),((150836,111304),[11,23]),((150832,45772),[9,21,23]),((216360,45776),[9,21,23]),((150824,111312),[9,21,23]),((216352,45784),[7,20,23])]
private theorem h37 : c37.all ok = true := by decide +kernel
private def c38 : List Entry := [((150816,111320),[7,19,23]),((19768,176832),[14,23]),((19764,176840),[11,23]),((19760,176844),[9,21,23]),((85288,176848),[9,22,23]),((19752,242384),[9,23]),((19744,176856),[7,19,23]),((216320,45792),[5,17,23]),((150784,111328),[5,17,23]),((85248,176864),[5,18,23]),((19712,242400),[5,23]),((232704,29184),[5,18,23])]
private theorem h38 : c38.all ok = true := by decide +kernel
private def c39 : List Entry := [((363904,160256),[10,22,23]),((363776,160384),[5,17,23]),((101632,422400),[5,18,23]),((953600,94720),[5,21,23]),((1477888,619008),[5,18,23]),((429440,1667584),[10,22,23]),((429312,1667712),[5,17,23]),((691456,356864),[5,18,23]),((167168,881152),[5,18,23]),((822656,225792),[10,22,23]),((822528,225920),[5,17,23]),((1346944,750080),[10,22,23])]
private theorem h39 : c39.all ok = true := by decide +kernel
private def c40 : List Entry := [((1346816,750208),[5,17,23]),((298240,1798656),[5,18,23]),((36224,487936),[10,22,23]),((36096,488064),[5,17,23]),((199936,61952),[5,18,23]),((68992,193024),[10,22,23]),((68864,193152),[5,17,23]),((3328,127488),[5,23]),((27888,4864),[21,22,23]),((11504,21248),[13,22,23]),((11500,4880),[12,20,23]),((27880,4884),[18,19,23])]
private theorem h40 : c40.all ok = true := by decide +kernel
private def c41 : List Entry := [((11496,21268),[10,19,23]),((27872,4888),[15,16,23]),((11488,21272),[7,16,23]),((60608,4896),[9,21,23]),((109760,21280),[9,21,23]),((175296,86816),[9,21,23]),((44224,217888),[9,21,23]),((224448,37664),[9,22,23]),((93376,168736),[9,22,23]),((158912,103200),[9,21,23]),((27840,234272),[9,22,23]),((470208,54048),[9,22,23])]
private theorem h41 : c41.all ok = true := by decide +kernel
private def c42 : List Entry := [((732352,316192),[9,21,23]),((208064,840480),[9,22,23]),((339136,185120),[9,21,23]),((76992,447264),[9,21,23]),((11456,119584),[9,21,23]),((60592,4928),[8,20,23]),((60560,4960),[6,18,23]),((60576,4944),[5,17,23]),((60544,4976),[15,23]),((109744,21312),[8,20,23]),((109712,21344),[6,18,23]),((109696,21328),[3,15,23])]
private theorem h42 : c42.all ok = true := by decide +kernel
private def c43 : List Entry := [((175280,86848),[8,20,23]),((175248,86880),[6,18,23]),((44208,217920),[8,20,23]),((44176,217952),[6,18,23]),((175232,86864),[3,15,23]),((44160,217936),[3,15,23]),((224432,37696),[8,21,23]),((224400,37728),[6,19,23]),((93360,168768),[8,21,23]),((93328,168800),[6,19,23]),((158896,103232),[8,20,23]),((158864,103264),[6,18,23])]
private theorem h43 : c43.all ok = true := by decide +kernel
private def c44 : List Entry := [((27792,234304),[6,19,23]),((355488,37712),[5,18,23]),((355456,37744),[16,23]),((93344,299856),[5,18,23]),((93312,299888),[16,23]),((158880,103248),[5,17,23]),((158848,103280),[15,23]),((27776,234320),[3,16,23]),((470160,54080),[6,18,23]),((732336,316224),[8,20,23]),((732304,316256),[6,18,23]),((208016,840512),[6,18,23])]
private theorem h44 : c44.all ok = true := by decide +kernel
private def c45 : List Entry := [((339120,185152),[8,20,23]),((339088,185184),[6,18,23]),((76976,447296),[8,20,23]),((76944,447328),[6,18,23]),((470144,54096),[3,15,23]),((732288,316240),[3,15,23]),((208000,840528),[3,15,23]),((339104,185168),[5,17,23]),((339072,185200),[15,23]),((76928,447312),[3,15,23]),((11440,119616),[8,20,23]),((11408,119648),[6,18,23])]
private theorem h45 : c45.all ok = true := by decide +kernel
private def c46 : List Entry := [((11424,119632),[5,17,23]),((11392,119664),[15,23]),((117984,13056),[16,23]),((52448,78592),[16,23]),((117952,13088),[9,22,23]),((52416,78624),[9,22,23]),((216288,45824),[16,23]),((150752,111360),[16,23]),((216256,45856),[9,22,23]),((150720,111392),[9,21,23]),((19680,176896),[16,23]),((19648,176928),[9,21,23])]
private theorem h46 : c46.all ok = true := by decide +kernel
private def c47 : List Entry := [((117936,13120),[8,21,23]),((117904,13152),[6,19,23]),((52400,78656),[8,21,23]),((52368,78688),[6,19,23]),((117888,13136),[3,16,23]),((52352,78672),[3,15,23]),((216240,45888),[8,21,23]),((150704,111424),[8,20,23]),((216208,45920),[6,19,23]),((150672,111456),[6,18,23]),((19632,176960),[8,20,23]),((19600,176992),[6,18,23])]
private theorem h47 : c47.all ok = true := by decide +kernel
private def c48 : List Entry := [((216192,45904),[3,15,23]),((150656,111440),[3,15,23]),((19616,176976),[5,17,23]),((19584,177008),[15,23]),((36064,29440),[16,23]),((3296,62208),[16,23]),((36032,29472),[9,21,23]),((3264,62240),[9,23]),((36016,29504),[8,20,23]),((35984,29536),[6,18,23]),((3248,62272),[8,23]),((3216,62304),[6,23])]
private theorem h48 : c48.all ok = true := by decide +kernel
private def c49 : List Entry := [((36000,29520),[5,17,23]),((35968,29552),[15,23]),((3200,62288),[3,23]),((11376,4992),[6,13,23]),((27752,5008),[10,11,23]),((11368,21392),[3,11,23]),((11360,5016),[7,20,23]),((11356,5024),[10,23]),((11354,5028),[8,21,23]),((27736,5030),[7,20,23]),((11352,21414),[7,19,23]),((11348,5032),[6,19,23])]
private theorem h49 : c49.all ok = true := by decide +kernel
private def c50 : List Entry := [((11344,5036),[3,16,23]),((27724,5040),[6,19,23]),((11340,21424),[6,18,23]),((27722,5044),[4,17,23]),((11338,21428),[4,16,23]),((11336,5046),[2,15,23]),((27712,5048),[2,15,23]),((11328,21432),[2,14,23]),((117824,13184),[2,15,23]),((52288,78720),[2,14,23]),((216128,45952),[2,14,23]),((150592,111488),[2,14,23])]
private theorem h50 : c50.all ok = true := by decide +kernel
private def c51 : List Entry := [((19552,177024),[8,20,23]),((19520,177056),[14,23]),((35936,29568),[8,20,23]),((35904,29600),[14,23]),((3136,62336),[2,23]),((11312,5056),[6,19,23]),((27680,5072),[2,15,23]),((11296,21456),[2,14,23]),((11264,5088),[12,23]),((3120,13248),[7,23]),((3104,13264),[2,23]),((3072,13280),[23])]
private theorem h51 : c51.all ok = true := by decide +kernel
private def c52 : List Entry := [((64256,1024),[23]),((64128,1280),[23]),((64000,1408),[19,23]),((97024,33792),[23]),((96896,34048),[23]),((227840,34176),[19,23]),((96768,165248),[19,23]),((424448,99328),[19,23]),((162560,361472),[11,23]),((162304,361728),[19,23]),((31232,230400),[6,19,23]),((48064,17408),[23])]
private theorem h52 : c52.all ok = true := by decide +kernel
private def c53 : List Entry := [((48032,17472),[23]),((113536,17504),[20,23]),((48000,83040),[20,23]),((80800,50176),[23]),((80768,50208),[20,23]),((15232,115712),[19,23]),((47984,17536),[23]),((47976,17552),[22,23]),((47968,17560),[19,23]),((113488,17568),[19,23]),((47952,83104),[19,23]),((113472,17584),[15,23])]
private theorem h53 : c53.all ok = true := by decide +kernel
private def c54 : List Entry := [((47936,83120),[15,23]),((80720,50304),[19,23]),((15184,115840),[18,23]),((80736,50320),[19,23]),((80704,50352),[15,23]),((15168,115856),[15,23]),((113440,17600),[14,23]),((47904,83136),[14,23]),((113408,17632),[11,23]),((47872,83168),[11,23]),((80672,50368),[14,23]),((15136,115904),[14,23])]
private theorem h54 : c54.all ok = true := by decide +kernel
private def c55 : List Entry := [((80640,50400),[11,23]),((15104,115936),[11,23]),((47840,17664),[23]),((15072,50432),[15,16,23]),((47808,17696),[19,23]),((80576,50464),[19,23]),((15040,116000),[19,23]),((47792,17728),[18,23]),((47776,17744),[15,23]),((47768,17760),[17,23]),((47760,17768),[13,23]),((47744,17776),[11,23])]
private theorem h55 : c55.all ok = true := by decide +kernel
private def c56 : List Entry := [((80544,50496),[15,23]),((80512,50528),[11,23]),((14976,116032),[11,23]),((47728,17792),[16,23]),((47720,17808),[13,23]),((47712,17816),[10,23]),((14960,50560),[14,23]),((80480,50576),[10,23]),((14944,116112),[10,23]),((47696,17824),[10,23]),((47680,17840),[7,20,23]),((80464,50592),[10,23])]
private theorem h56 : c56.all ok = true := by decide +kernel
private def c57 : List Entry := [((80448,50608),[7,20,23]),((14912,116128),[7,20,23]),((47616,17856),[6,19,23]),((80384,50624),[6,19,23]),((14848,116160),[6,19,23]),((23520,9216),[23]),((56272,9248),[20,23]),((23504,42016),[20,23]),((23488,9264),[17,23]),((121760,9280),[23]),((56240,74816),[16,23]),((56224,74832),[13,23])]
private theorem h57 : c57.all ok = true := by decide +kernel
private def c58 : List Entry := [((89008,42048),[16,23]),((88992,42064),[13,23]),((23456,107584),[13,23]),((23448,9312),[15,23]),((56208,9320),[11,22,23]),((23440,42088),[11,21,23]),((23424,9328),[9,19,23]),((121712,9344),[23]),((56176,74880),[14,23]),((88944,42112),[14,23]),((23408,107648),[14,23]),((121704,9360),[22,23])]
private theorem h58 : c58.all ok = true := by decide +kernel
private def c59 : List Entry := [((56168,74896),[11,22,23]),((88936,42128),[11,22,23]),((23400,107664),[11,22,23]),((121696,9368),[19,23]),((56160,74904),[8,19,23]),((88928,42136),[8,19,23]),((23392,107672),[8,19,23]),((121688,9376),[23]),((56152,74912),[13,23]),((88920,42144),[13,23]),((23384,107680),[13,23]),((121680,9384),[19,23])]
private theorem h59 : c59.all ok = true := by decide +kernel
private def c60 : List Entry := [((56144,74920),[8,19,23]),((88912,42152),[8,19,23]),((23376,107688),[8,19,23]),((121664,9392),[15,23]),((187200,74928),[15,23]),((56128,206000),[4,15,23]),((219968,42160),[15,23]),((88896,173232),[4,15,23]),((23360,107696),[4,15,23]),((121632,9408),[14,23]),((187168,74944),[14,23]),((56096,206016),[3,14,23])]
private theorem h60 : c60.all ok = true := by decide +kernel
private def c61 : List Entry := [((219936,42176),[14,23]),((88864,173248),[3,14,23]),((23328,107712),[3,14,23]),((56088,9440),[6,17,23]),((23320,42208),[6,16,23]),((56084,9448),[3,14,23]),((23316,42216),[3,13,23]),((23312,9452),[2,13,23]),((56064,9456),[0,11,23]),((23296,42224),[0,10,23]),((56048,9472),[21,23]),((23280,42240),[21,22,23])]
private theorem h61 : c61.all ok = true := by decide +kernel
private def c62 : List Entry := [((88800,9488),[15,23]),((23264,75024),[15,23]),((121536,9504),[19,23]),((219840,42272),[19,23]),((88768,173344),[8,19,23]),((187072,75040),[19,23]),((56000,206112),[8,19,23]),((23232,107808),[8,19,23]),((55992,9536),[12,23]),((23224,42304),[12,20,23]),((121524,9544),[20,23]),((55988,75080),[9,20,23])]
private theorem h62 : c62.all ok = true := by decide +kernel
private def c63 : List Entry := [((88756,42312),[9,20,23]),((23220,107848),[9,20,23]),((55984,9548),[7,18,23]),((23216,42316),[7,15,18,23]),((55980,9552),[11,22,23]),((23212,42320),[11,14,22,23]),((55976,9556),[7,18,23]),((23208,42324),[7,12,18,23]),((121508,9560),[16,23]),((55972,75096),[5,16,23]),((88740,42328),[5,16,23]),((23204,107864),[16,23])]
private theorem h63 : c63.all ok = true := by decide +kernel
private def c64 : List Entry := [((55968,9564),[4,15,23]),((23200,42332),[4,9,15,23]),((88728,9568),[6,17,23]),((23192,75104),[6,17,23]),((88720,9576),[2,13,23]),((23184,75112),[2,13,23]),((88704,9584),[11,23]),((23168,75120),[11,23]),((23164,9600),[15,23]),((23160,9604),[11,18,21,23]),((23158,9608),[10,17,20,23]),((23157,9610),[10,20,23])]
private theorem h64 : c64.all ok = true := by decide +kernel
private def c65 : List Entry := [((23156,9611),[8,15,18,23]),((23154,9612),[7,14,17,23]),((23152,9614),[6,16,23]),((121448,9616),[13,23]),((121440,9624),[10,23]),((219752,42384),[13,23]),((219744,42392),[10,23]),((88680,173456),[13,23]),((88672,173464),[10,23]),((186984,75152),[13,23]),((186976,75160),[10,23]),((55912,206224),[13,23])]
private theorem h65 : c65.all ok = true := by decide +kernel
private def c66 : List Entry := [((55904,206232),[10,23]),((23144,107920),[13,23]),((23136,107928),[10,23]),((121424,9632),[10,23]),((121408,9648),[7,21,23]),((219728,42400),[10,23]),((219712,42416),[7,20,23]),((88656,173472),[10,23]),((88640,173488),[7,20,23]),((186960,75168),[10,23]),((186944,75184),[7,21,23]),((55888,206240),[10,23])]
private theorem h66 : c66.all ok = true := by decide +kernel
private def c67 : List Entry := [((55872,206256),[7,21,23]),((23120,107936),[10,23]),((23104,107952),[7,20,23]),((23096,9664),[5,15,23]),((23092,9672),[2,8,12,23]),((23088,9676),[6,10,23]),((23084,9680),[4,14,23]),((23080,9684),[10,23]),((23072,9688),[8,23]),((23056,9696),[7,23]),((23040,9712),[6,23]),((1022464,25600),[19,23])]
private theorem h67 : c67.all ok = true := by decide +kernel
private def c68 : List Entry := [((1546752,549888),[6,19,23]),((498176,1598464),[6,20,23]),((760704,287744),[20,23]),((760512,288000),[19,23]),((760448,288064),[11,23]),((760608,287872),[14,23]),((760576,287904),[11,23]),((760432,288128),[16,23]),((760416,288144),[10,23]),((760384,288160),[7,21,23]),((760320,288192),[6,23]),((3381760,812032),[6,19,23])]
private theorem h68 : c68.all ok = true := by decide +kernel
private def c69 : List Entry := [((1284992,2909184),[20,23]),((1284800,2909440),[19,23]),((1284736,2909504),[11,23]),((1284896,2909312),[14,23]),((1284864,2909344),[11,23]),((1284720,2909568),[16,23]),((1284704,2909584),[10,23]),((1284672,2909600),[7,23]),((1284608,2909632),[6,23]),((236032,1860608),[6,19,23]),((367488,156672),[19,23]),((367296,156928),[9,19,23])]
private theorem h69 : c69.all ok = true := by decide +kernel
private def c70 : List Entry := [((367232,156992),[11,23]),((367392,156800),[14,23]),((367360,156832),[11,23]),((367216,157056),[16,23]),((367200,157072),[10,23]),((367168,157088),[7,20,23]),((367104,157120),[6,20,23]),((105344,418816),[9,20,23]),((105152,419072),[8,19,23]),((105088,419136),[11,23]),((105248,418944),[14,23]),((105216,418976),[11,23])]
private theorem h70 : c70.all ok = true := by decide +kernel
private def c71 : List Entry := [((105072,419200),[16,23]),((105056,419216),[10,23]),((105024,419232),[7,21,23]),((104960,419264),[6,20,23]),((433056,91136),[13,23]),((433088,91168),[17,23]),((433024,91232),[20,23]),((301984,222208),[13,23]),((301952,222240),[9,20,23]),((39840,353280),[13,23]),((39872,353312),[17,23]),((39824,353376),[21,22,23])]
private theorem h71 : c71.all ok = true := by decide +kernel
private def c72 : List Entry := [((39808,353392),[19,23]),((39664,91392),[21,23]),((39648,91408),[15,23]),((432832,91424),[19,23]),((301760,222496),[19,23]),((170688,353568),[19,23]),((39616,484640),[19,23]),((957056,91456),[11,23]),((432800,615744),[15,23]),((432768,615776),[11,23]),((301728,222528),[15,23]),((301696,222560),[11,23])]
private theorem h72 : c72.all ok = true := by decide +kernel
private def c73 : List Entry := [((694912,353600),[11,23]),((170624,877888),[11,23]),((39552,484672),[11,23]),((957248,91264),[15,23]),((1481536,615552),[15,23]),((432960,1664128),[15,23]),((826176,222336),[15,23]),((301888,746624),[15,23]),((432928,91328),[14,23]),((432896,91360),[11,23]),((301856,222400),[14,23]),((301824,222432),[11,23])]
private theorem h73 : c73.all ok = true := by decide +kernel
private def c74 : List Entry := [((695104,353408),[15,23]),((170816,877696),[15,23]),((39744,484480),[15,23]),((39712,353472),[13,14,23]),((39680,353504),[10,23]),((432752,91520),[16,23]),((301680,222592),[16,23]),((432744,91536),[13,23]),((432736,91544),[10,23]),((301664,222608),[10,23]),((39536,353664),[14,23]),((39528,353680),[11,23])]
private theorem h74 : c74.all ok = true := by decide +kernel
private def c75 : List Entry := [((39520,353688),[8,23]),((432720,91552),[10,23]),((432704,91568),[7,21,23]),((301648,222624),[10,23]),((301632,222640),[7,20,23]),((170576,353696),[10,23]),((170560,353712),[7,21,23]),((39488,484768),[7,20,23]),((432640,91584),[6,20,23]),((301568,222656),[6,19,23]),((170496,353728),[6,20,23]),((39424,484800),[6,23])]
private theorem h75 : c75.all ok = true := by decide +kernel
private def c76 : List Entry := [((989696,58368),[6,20,23]),((1513984,582656),[6,20,23]),((465408,1631232),[6,20,23]),((3873280,320512),[6,20,23]),((1776128,2417664),[6,19,23]),((2824704,1369088),[6,19,23]),((727936,3466240),[20,23]),((727744,3466496),[19,23]),((727680,3466560),[11,23]),((727840,3466368),[14,23]),((727808,3466400),[11,23]),((727664,3466624),[16,23])]
private theorem h76 : c76.all ok = true := by decide +kernel
private def c77 : List Entry := [((727648,3466640),[10,23]),((727616,3466656),[7,23]),((727552,3466688),[6,23]),((3348992,844800),[6,20,23]),((1251840,2941952),[6,19,23]),((203264,1893376),[6,20,23]),((72576,189440),[9,20,23]),((72384,189696),[8,19,23]),((72320,189760),[11,23]),((72480,189568),[14,23]),((72448,189600),[11,23]),((72304,189824),[16,23])]
private theorem h77 : c77.all ok = true := by decide +kernel
private def c78 : List Entry := [((72288,189840),[10,23]),((72256,189856),[7,20,23]),((72192,189888),[6,23]),((924160,123904),[6,20,23]),((399872,648192),[6,20,23]),((1710592,386048),[6,20,23]),((662016,1434624),[6,20,23]),((137728,910336),[6,19,23]),((268800,254976),[6,19,23]),((6656,517120),[6,23]),((11232,5120),[23]),((60352,5152),[23])]
private theorem h78 : c78.all ok = true := by decide +kernel
private def c79 : List Entry := [((27584,37920),[17,23]),((11216,21536),[20,23]),((11200,21552),[17,23]),((117696,13312),[17,23]),((52160,78848),[17,23]),((19392,46080),[8,17,23]),((3008,29696),[8,17,23]),((60320,5184),[23]),((27552,37952),[13,23]),((27544,5216),[15,23]),((27536,5224),[11,21,23]),((27520,5232),[9,19,23])]
private theorem h79 : c79.all ok = true := by decide +kernel
private def c80 : List Entry := [((109472,21568),[13,23]),((43936,87104),[13,23]),((109456,21600),[11,22,23]),((43920,87136),[11,21,22,23]),((43904,21616),[9,20,23]),((76704,54336),[13,23]),((76672,54368),[9,19,23]),((11168,119872),[13,23]),((11136,119904),[9,19,23]),((117664,13376),[13,23]),((52128,78912),[13,23]),((19360,46144),[13,23])]
private theorem h80 : c80.all ok = true := by decide +kernel
private def c81 : List Entry := [((117648,13408),[11,23]),((52112,78944),[11,22,23]),((150416,46176),[11,21,22,23]),((19344,177248),[11,21,22,23]),((52096,13424),[9,19,23]),((19328,46192),[9,19,23]),((2976,29760),[13,23]),((35728,29792),[11,21,22,23]),((2960,62560),[21,23]),((2944,29808),[9,19,23]),((125696,5248),[23]),((191296,70784),[14,23])]
private theorem h81 : c81.all ok = true := by decide +kernel
private def c82 : List Entry := [((60224,201856),[14,23]),((60192,70848),[13,23]),((60160,70880),[10,23]),((93040,38016),[23]),((224080,38048),[18,23]),((93008,169120),[18,23]),((224096,38032),[18,23]),((93024,169104),[18,23]),((224064,38064),[14,23]),((92992,169136),[14,23]),((224032,38080),[13,23]),((92960,169152),[13,23])]
private theorem h82 : c82.all ok = true := by decide +kernel
private def c83 : List Entry := [((224000,38112),[10,23]),((92928,169184),[10,23]),((420672,103552),[14,23]),((158528,365696),[14,23]),((158496,103616),[13,14,23]),((158464,103648),[10,23]),((27424,234624),[13,23]),((27392,234656),[10,23]),((240464,21632),[19,23]),((240480,21648),[19,23]),((240448,21680),[15,23]),((109424,152704),[14,23])]
private theorem h83 : c83.all ok = true := by decide +kernel
private def c84 : List Entry := [((109392,152736),[8,18,23]),((109416,152720),[11,22,23]),((109408,152728),[8,19,23]),((109376,152752),[4,14,15,23]),((240416,21696),[14,23]),((240384,21728),[11,23]),((109344,152768),[13,14,23]),((109312,152800),[10,23]),((174928,87168),[8,18,19,23]),((174944,87184),[8,18,23]),((174912,87216),[4,14,23]),((174880,87232),[13,23])]
private theorem h84 : c84.all ok = true := by decide +kernel
private def c85 : List Entry := [((174848,87264),[10,23]),((43856,218240),[18,19,23]),((43872,218256),[18,23]),((43840,218288),[14,23]),((43808,218304),[13,23]),((43776,218336),[10,23]),((76656,54400),[14,23]),((76624,54432),[8,18,23]),((76640,54416),[8,18,23]),((76608,54448),[4,14,23]),((142160,119936),[8,19,23]),((142176,119952),[8,19,23])]
private theorem h85 : c85.all ok = true := by decide +kernel
private def c86 : List Entry := [((142144,119984),[4,15,23]),((11072,251008),[14,23]),((76576,54464),[13,23]),((76544,54496),[10,23]),((11040,120000),[13,23]),((11008,120032),[10,23]),((117616,13440),[14,23]),((52080,78976),[14,23]),((19312,46208),[14,23]),((117608,13456),[11,23]),((52072,78992),[11,22,23]),((150376,46224),[11,21,22,23])]
private theorem h86 : c86.all ok = true := by decide +kernel
private def c87 : List Entry := [((19304,177296),[11,21,22,23]),((117600,13464),[8,20,23]),((52064,79000),[8,19,23]),((19296,46232),[8,18,23]),((117592,13472),[13,23]),((52056,79008),[13,23]),((19288,46240),[13,23]),((117584,13480),[8,20,23]),((52048,79016),[8,19,23]),((150352,46248),[8,18,19,23]),((19280,177320),[8,18,19,23]),((117576,13488),[5,17,23])]
private theorem h87 : c87.all ok = true := by decide +kernel
private def c88 : List Entry := [((117568,13496),[4,16,23]),((52040,79024),[5,16,23]),((52032,79032),[4,15,23]),((19268,46256),[6,16,23]),((19264,46260),[4,14,23]),((117560,13504),[12,23]),((52024,79040),[12,23]),((19256,46272),[12,22,23]),((117556,13512),[9,21,23]),((52020,79048),[9,20,23]),((150324,46280),[9,19,20,23]),((19252,177352),[9,19,20,23])]
private theorem h88 : c88.all ok = true := by decide +kernel
private def c89 : List Entry := [((117552,13516),[7,19,23]),((52016,79052),[7,18,23]),((19248,46284),[7,17,23]),((117550,13520),[9,21,23]),((52014,79056),[9,20,23]),((117549,13522),[7,19,23]),((52013,79058),[7,18,23]),((117548,13523),[6,18,23]),((52012,79059),[6,17,23]),((19246,46288),[9,19,23]),((150317,46290),[7,17,18,23]),((19245,177362),[7,17,18,23])]
private theorem h89 : c89.all ok = true := by decide +kernel
private def c90 : List Entry := [((150316,46291),[6,16,17,23]),((19244,177363),[6,16,17,23]),((117540,13528),[5,17,23]),((52004,79064),[5,16,23]),((150308,46296),[5,15,16,23]),((19236,177368),[5,15,16,23]),((117546,13524),[6,18,23]),((52010,79060),[6,17,23]),((52008,13526),[4,14,23]),((52000,13532),[3,13,23]),((19242,46292),[6,16,23]),((19240,46294),[4,14,23])]
private theorem h90 : c90.all ok = true := by decide +kernel
private def c91 : List Entry := [((19232,46300),[3,13,23]),((51992,13536),[6,16,23]),((19224,46304),[6,16,23]),((117520,13544),[2,14,23]),((51984,79080),[2,13,23]),((19216,46312),[2,12,23]),((51968,13552),[0,10,23]),((19200,46320),[10,23]),((232224,29824),[3,15,23]),((232192,29856),[12,23]),((101200,160896),[8,18,20,23]),((101184,160912),[14,16,23])]
private theorem h91 : c91.all ok = true := by decide +kernel
private def c92 : List Entry := [((101152,160960),[13,23]),((101120,160992),[10,23]),((35648,95360),[4,14,23]),((35616,95424),[13,23]),((35584,95456),[10,23]),((2880,62592),[4,14,23]),((2848,62656),[13,23]),((2816,62688),[10,23]),((125632,5376),[22,23]),((191200,70912),[16,23]),((191168,70944),[9,22,23]),((60096,201984),[9,22,23])]
private theorem h92 : c92.all ok = true := by decide +kernel
private def c93 : List Entry := [((60080,5440),[15,23]),((60064,5456),[9,22,23]),((60032,5472),[5,18,23]),((92912,38144),[22,23]),((223968,38160),[16,23]),((92896,169232),[16,23]),((486080,38176),[9,22,23]),((879296,169248),[9,22,23]),((355008,693536),[9,22,23]),((223936,300320),[9,19,23]),((617152,431392),[9,19,23]),((92864,955680),[22,23])]
private theorem h93 : c93.all ok = true := by decide +kernel
private def c94 : List Entry := [((420544,103680),[9,22,23]),((158400,365824),[9,19,22,23]),((27328,234752),[9,22,23]),((27320,38208),[12,20,23]),((27316,38216),[9,17,23]),((27312,38220),[7,15,23]),((27308,38224),[11,14,23]),((27304,38228),[7,12,23]),((27296,38232),[9,22,23]),((223872,38240),[5,18,23]),((92800,169312),[5,18,23]),((420480,103776),[5,18,23])]
private theorem h94 : c94.all ok = true := by decide +kernel
private def c95 : List Entry := [((158336,365920),[5,18,23]),((27264,234848),[5,18,23]),((109280,21760),[15,23]),((109248,21792),[8,19,23]),((174816,87296),[15,23]),((174784,87328),[8,19,23]),((43744,218368),[16,23]),((43712,218400),[9,19,23]),((10992,54528),[13,21,23]),((10976,54544),[7,15,23]),((76504,54560),[6,15,23]),((76500,54568),[15,23])]
private theorem h95 : c95.all ok = true := by decide +kernel
private def c96 : List Entry := [((76496,54572),[12,23]),((76492,54576),[14,23]),((76488,54580),[11,23]),((76480,54584),[9,22,23]),((142016,120096),[8,19,23]),((10944,251168),[9,22,23]),((109232,21824),[7,18,23]),((43696,87360),[7,15,18,23]),((109216,21840),[4,15,23]),((43680,87376),[4,9,15,23]),((109208,21856),[6,17,23]),((109200,21864),[13,23])]
private theorem h96 : c96.all ok = true := by decide +kernel
private def c97 : List Entry := [((174736,87392),[6,19,23]),((43664,218464),[6,19,23]),((109184,21872),[11,23]),((43648,87408),[11,23]),((76464,54592),[15,23]),((10928,120128),[15,23]),((76448,54608),[9,22,23]),((10912,120144),[9,23]),((76416,54624),[5,18,23]),((10880,120160),[5,23]),((27248,5504),[6,13,23]),((27240,5520),[10,11,23])]
private theorem h97 : c97.all ok = true := by decide +kernel
private def c98 : List Entry := [((27232,5528),[7,21,23]),((27228,5536),[10,23]),((27226,5540),[8,22,23]),((27224,5542),[6,7,20,23]),((27212,5552),[5,7,20,23]),((59976,5556),[5,18,23]),((27208,38324),[5,18,23]),((27220,5544),[6,20,23]),((27216,5548),[3,17,23]),((27200,5560),[0,3,16,23]),((27184,5568),[6,20,23]),((59936,5584),[2,15,23])]
private theorem h98 : c98.all ok = true := by decide +kernel
private def c99 : List Entry := [((27168,38352),[2,15,23]),((27136,5600),[13,23]),((109168,21888),[6,16,23]),((109160,21904),[13,23]),((109152,21912),[10,23]),((109136,21920),[10,23]),((109120,21936),[7,22,23]),((436800,87424),[3,16,23]),((698944,349568),[7,16,23]),((174656,873856),[7,16,23]),((830016,218496),[7,16,23]),((305728,742784),[3,16,23])]
private theorem h99 : c99.all ok = true := by decide +kernel
private def c100 : List Entry := [((43584,480640),[7,16,23]),((10864,54656),[6,13,23]),((10856,54672),[10,13,23]),((10848,54680),[7,21,23]),((76380,54688),[11,23]),((76376,54692),[7,20,23]),((76360,54704),[5,18,23]),((76372,54696),[7,21,23]),((76368,54700),[4,18,23]),((76352,54712),[3,17,23]),((141904,120224),[10,23]),((141888,120240),[7,23])]
private theorem h100 : c100.all ok = true := by decide +kernel
private def c101 : List Entry := [((10816,251296),[16,23]),((109056,21952),[6,21,23]),((174592,87488),[6,23]),((43520,218560),[6,23]),((10800,54720),[6,20,23]),((76320,54736),[2,16,23]),((10784,120272),[2,23]),((10752,54752),[13,23]),((117472,13568),[15,23]),((51936,79104),[15,23]),((117440,13600),[8,20,23]),((51904,79136),[8,19,23])]
private theorem h101 : c101.all ok = true := by decide +kernel
private def c102 : List Entry := [((19184,46336),[13,22,23]),((215776,46352),[15,23]),((150240,111888),[15,23]),((19168,177424),[15,23]),((215744,46368),[8,19,23]),((150208,111904),[8,19,23]),((84672,177440),[8,20,23]),((19136,242976),[9,23]),((117424,13632),[7,19,23]),((51888,79168),[7,18,23]),((215728,46400),[7,18,23]),((150192,111936),[7,18,23])]
private theorem h102 : c102.all ok = true := by decide +kernel
private def c103 : List Entry := [((19120,177472),[7,15,18,23]),((117408,13648),[4,16,23]),((51872,79184),[4,15,23]),((215712,46416),[4,15,23]),((150176,111952),[4,15,23]),((19104,177488),[4,9,15,23]),((117392,13664),[2,14,23]),((51856,79200),[2,13,14,23]),((117376,13680),[12,23]),((51840,79216),[12,23]),((215696,46432),[2,13,14,23]),((150168,111968),[6,17,23])]
private theorem h103 : c103.all ok = true := by decide +kernel
private def c104 : List Entry := [((150160,111976),[13,23]),((84624,177504),[2,14,23]),((19088,243040),[6,23]),((215680,46448),[12,23]),((150144,111984),[11,23]),((19072,177520),[11,23]),((101088,29952),[15,23]),((35552,95488),[16,23]),((101056,29984),[8,20,23]),((35520,95520),[9,23]),((2784,62720),[16,23]),((2752,62752),[9,23])]
private theorem h104 : c104.all ok = true := by decide +kernel
private def c105 : List Entry := [((232064,30016),[12,23]),((101024,161088),[9,16,23]),((100992,161120),[5,23]),((35488,95552),[9,23]),((35456,95584),[5,23]),((2720,62784),[9,23]),((2688,62816),[5,23]),((51824,13696),[6,13,23]),((19056,46464),[6,14,23]),((117344,13712),[11,23]),((51808,79248),[10,11,23]),((19048,46480),[11,23])]
private theorem h105 : c105.all ok = true := by decide +kernel
private def c106 : List Entry := [((19040,46488),[8,23]),((117328,13728),[11,23]),((117312,13744),[8,23]),((51792,79264),[10,23]),((51776,79280),[7,23]),((215632,46496),[10,23]),((215616,46512),[7,23]),((150096,112032),[10,23]),((150080,112048),[7,23]),((84560,177568),[11,23]),((84544,177584),[8,23]),((19008,243104),[23])]
private theorem h106 : c106.all ok = true := by decide +kernel
private def c107 : List Entry := [((117280,13760),[9,23]),((51744,79296),[8,23]),((18992,46528),[7,23]),((18976,46544),[2,23]),((18944,13792),[23]),((231936,30080),[7,23]),((363008,161152),[6,23]),((100864,423296),[7,23]),((35360,95616),[2,23]),((35328,95648),[23]),((2592,62848),[2,23]),((2560,62880),[23])]
private theorem h107 : c107.all ok = true := by decide +kernel
private def c108 : List Entry := [((63872,1536),[23]),((96640,34304),[23]),((31104,99840),[10,23]),((63744,1664),[17,23]),((96512,34432),[17,23]),((31008,99968),[7,20,23]),((30976,100000),[4,17,23]),((244096,17920),[23]),((375168,148992),[10,23]),((113024,411136),[10,23]),((178560,83456),[10,23]),((47520,214528),[14,23])]
private theorem h108 : c108.all ok = true := by decide +kernel
private def c109 : List Entry := [((47488,214560),[10,23]),((80288,50688),[14,23]),((80256,50720),[10,23]),((14720,116224),[10,23]),((243968,18048),[17,23]),((375072,149120),[7,20,23]),((375040,149152),[4,17,23]),((112896,411264),[4,17,23]),((178464,83584),[7,20,23]),((178432,83616),[4,17,23]),((47392,214656),[7,20,23]),((47360,214688),[4,17,23])]
private theorem h109 : c109.all ok = true := by decide +kernel
private def c110 : List Entry := [((80160,50816),[7,20,23]),((80128,50848),[4,17,23]),((14624,116352),[7,20,23]),((14592,116384),[4,17,23]),((55776,9728),[15,23]),((23008,42496),[15,23]),((55760,9760),[11,21,23]),((22992,42528),[11,20,23]),((55744,9776),[8,18,23]),((22976,42544),[8,17,23]),((6624,26112),[15,23]),((6608,26144),[11,20,23])]
private theorem h110 : c110.all ok = true := by decide +kernel
private def c111 : List Entry := [((6592,26160),[8,17,23]),((55736,9792),[12,22,23]),((22968,42560),[12,21,23]),((55724,9808),[11,21,23]),((22956,42576),[11,20,23]),((55720,9812),[7,17,23]),((22952,42580),[7,16,23]),((88496,9800),[7,17,23]),((22960,75336),[7,17,23]),((88484,9816),[5,15,23]),((22948,75352),[5,15,23]),((55712,9820),[4,14,23])]
private theorem h111 : c111.all ok = true := by decide +kernel
private def c112 : List Entry := [((22944,42588),[4,13,23]),((55704,9824),[6,16,23]),((22936,42592),[6,15,23]),((55696,9832),[2,12,23]),((22928,42600),[2,11,23]),((55680,9840),[10,23]),((22912,42608),[9,23]),((6584,26176),[12,21,23]),((6572,26192),[11,20,23]),((6568,26196),[7,16,23]),((39344,26184),[7,17,23]),((6576,58952),[7,17,23])]
private theorem h112 : c112.all ok = true := by decide +kernel
private def c113 : List Entry := [((39332,26200),[5,15,23]),((6564,58968),[5,15,23]),((6560,26204),[4,13,23]),((6552,26208),[6,15,23]),((6544,26216),[2,11,23]),((6528,26224),[9,23]),((22904,9856),[11,18,23]),((88432,9864),[13,15,23]),((22896,75400),[6,15,23]),((55662,9872),[15,17,23]),((22894,42640),[8,16,23]),((88428,9874),[12,14,23])]
private theorem h113 : c113.all ok = true := by decide +kernel
private def c114 : List Entry := [((22892,75410),[5,14,23]),((88426,9876),[12,14,23]),((22890,75412),[5,14,23]),((55656,9878),[10,12,23]),((22888,42646),[10,11,23]),((55655,9880),[13,15,23]),((22887,42648),[6,14,23]),((88422,9881),[11,13,23]),((22886,75417),[4,13,23]),((252261,9882),[11,23]),((383333,140954),[11,23]),((121189,403098),[11,23])]
private theorem h114 : c114.all ok = true := by decide +kernel
private def c115 : List Entry := [((743781,42650),[11,23]),((219493,566938),[11,23]),((874853,173722),[11,23]),((350565,698010),[11,23]),((88421,435866),[11,23]),((88420,9883),[9,11,23]),((448869,75418),[11,23]),((711013,337562),[11,23]),((186725,861850),[11,23]),((842085,206490),[11,23]),((317797,730778),[11,23]),((55653,468634),[11,23])]
private theorem h115 : c115.all ok = true := by decide +kernel
private def c116 : List Entry := [((1988965,108186),[23]),((940389,1156762),[11,23]),((3561829,632474),[11,23]),((1464677,2729626),[11]),((2513253,1681050),[11,23]),((416101,3778202),[11,23]),((1726821,370330),[11,23]),((678245,1418906),[11,23]),((1202533,894618),[11,23]),((153957,1943194),[11,23]),((285029,239258),[11,23]),((22885,501402),[23])]
private theorem h116 : c116.all ok = true := by decide +kernel
private def c117 : List Entry := [((22884,75419),[9,11,23]),((88418,9884),[10,23]),((22882,75420),[10,23]),((22880,9886),[7,22,23]),((88376,9920),[11,14,23]),((22840,75456),[5,14,23]),((88372,9928),[8,11,23]),((22836,75464),[8,11,23]),((88368,9932),[9,23]),((22832,75468),[9,22,23]),((88364,9936),[13,23]),((22828,75472),[13,23])]
private theorem h117 : c117.all ok = true := by decide +kernel
private def c118 : List Entry := [((88360,9940),[9,23]),((22824,75476),[9,22,23]),((88352,9944),[7,20,23]),((22816,75480),[7,20,23]),((55640,9888),[6,14,23]),((22872,42656),[5,13,23]),((55636,9896),[11,23]),((22868,42664),[10,23]),((55632,9900),[9,23]),((22864,42668),[8,22,23]),((88388,9904),[7,20,23]),((22852,75440),[7,20,23])]
private theorem h118 : c118.all ok = true := by decide +kernel
private def c119 : List Entry := [((88384,9908),[5,18,23]),((22848,75444),[5,18,23]),((55576,9952),[8,22,23]),((22808,42720),[6,21,23]),((88336,9960),[5,19,23]),((22800,75496),[5,18,23]),((55552,9968),[4,18,23]),((22784,42736),[0,17,23]),((235808,26240),[7,21,23]),((235776,26272),[4,18,23]),((366880,157312),[7,21,23]),((366848,157344),[4,18,23])]
private theorem h119 : c119.all ok = true := by decide +kernel
private def c120 : List Entry := [((104736,419456),[7,21,23]),((104704,419488),[4,18,23]),((956704,91776),[7,23]),((956672,91808),[4,20,23]),((432416,616064),[7,20,23]),((432384,616096),[4,17,23]),((301344,222848),[7,20,23]),((301312,222880),[4,17,23]),((694560,353920),[7,21,23]),((694528,353952),[4,18,23]),((170272,878208),[7,21,23]),((170240,878240),[4,18,23])]
private theorem h120 : c120.all ok = true := by decide +kernel
private def c121 : List Entry := [((39200,484992),[7,21,23]),((39168,485024),[4,18,23]),((203040,59008),[7,21,23]),((203008,59040),[4,18,23]),((71968,190080),[7,20,23]),((71936,190112),[4,17,23]),((6432,124544),[7,23]),((6400,124576),[4,23]),((2552,5632),[18,23]),((2544,5640),[13,21,23]),((2540,5648),[12,20,23]),((2538,5652),[12,20,23])]
private theorem h121 : c121.all ok = true := by decide +kernel
private def c122 : List Entry := [((2536,5654),[10,18,23]),((2532,5656),[9,17,23]),((2528,5660),[7,15,23]),((59856,5664),[11,23]),((92624,38432),[11,20,23]),((158160,103968),[11,21,23]),((27088,235040),[11,23]),((51664,13856),[11,20,23]),((18896,46624),[11,20,23]),((43472,22048),[11,20,23]),((10704,54816),[11,21,23]),((2512,30240),[11,20,23])]
private theorem h122 : c122.all ok = true := by decide +kernel
private def c123 : List Entry := [((2510,5680),[8,16,23]),((2509,5682),[6,14,23]),((2508,5683),[5,13,22,23]),((59851,5684),[12,23]),((92619,38452),[12,21,23]),((158155,103988),[12,22,23]),((27083,235060),[12,23]),((51659,13876),[12,21,23]),((18891,46644),[12,21,23]),((43467,22068),[12,21,23]),((10699,54836),[12,22,23]),((2507,30260),[12,21,23])]
private theorem h123 : c123.all ok = true := by decide +kernel
private def c124 : List Entry := [((2506,5685),[3,11,20,23]),((2505,5686),[3,11,20,23]),((2504,5687),[10,19,23]),((2502,5688),[12,21,23]),((2500,5690),[9,18,23]),((2496,5692),[8,17,23]),((59832,5696),[12,23]),((59816,5712),[7,19,23]),((59824,5704),[7,19,23]),((59808,5720),[4,16,23]),((92600,38464),[12,21,23]),((223656,38480),[7,19,23])]
private theorem h124 : c124.all ok = true := by decide +kernel
private def c125 : List Entry := [((92584,169552),[7,19,23]),((223664,38472),[7,19,23]),((92592,169544),[7,19,23]),((223648,38488),[4,16,23]),((92576,169560),[4,16,23]),((420264,104000),[7,19,23]),((158120,366144),[7,19,23]),((27048,235072),[7,19,23]),((158128,104008),[7,17,23]),((158116,104024),[5,15,23]),((158112,104028),[4,14,23]),((27056,235080),[7,19,23])]
private theorem h125 : c125.all ok = true := by decide +kernel
private def c126 : List Entry := [((27040,235096),[4,16,23]),((117160,13888),[7,19,23]),((51624,79424),[7,17,19,23]),((18872,46656),[12,21,23]),((18860,46672),[11,20,23]),((18856,46676),[7,16,23]),((117168,13896),[7,19,23]),((51632,79432),[7,19,23]),((117152,13912),[4,16,23]),((51616,79448),[4,16,23]),((18868,46664),[9,18,23]),((18864,46668),[7,16,23])]
private theorem h126 : c126.all ok = true := by decide +kernel
private def c127 : List Entry := [((18854,46680),[6,15,23]),((18852,46682),[5,14,23]),((18848,46684),[13,23]),((43448,22080),[12,21,23]),((43436,22096),[11,20,23]),((43432,22100),[7,16,23]),((108976,22088),[7,17,23]),((43440,87624),[7,17,23]),((108964,22104),[5,15,23]),((43428,87640),[5,15,23]),((43424,22108),[4,13,23]),((76216,54848),[12,23])]
private theorem h127 : c127.all ok = true := by decide +kernel
private def c128 : List Entry := [((76200,54864),[7,19,23]),((76208,54856),[7,19,23]),((76192,54872),[4,16,23]),((141728,120384),[14,23]),((10656,251456),[14,23]),((100792,30272),[12,23]),((100776,30288),[7,18,23]),((35240,95808),[7,23]),((2472,63040),[7,23]),((35248,30280),[7,17,23]),((2480,63048),[7,23]),((100768,30296),[4,15,23])]
private theorem h128 : c128.all ok = true := by decide +kernel
private def c129 : List Entry := [((35232,95832),[4,23]),((2464,63064),[4,23]),((59800,5728),[6,18,23]),((92568,38496),[6,15,23]),((158104,104032),[6,16,23]),((27032,235104),[6,18,23]),((51608,13920),[6,15,23]),((18840,46688),[6,15,23]),((43416,22112),[6,15,23]),((10648,54880),[6,16,23]),((2456,30304),[6,15,23]),((59792,5736),[2,14,23])]
private theorem h129 : c129.all ok = true := by decide +kernel
private def c130 : List Entry := [((92560,38504),[2,11,23]),((158096,104040),[2,12,23]),((27024,235112),[14,23]),((51600,13928),[2,11,23]),((18832,46696),[11,23]),((43408,22120),[2,11,23]),((10640,54888),[2,12,23]),((2448,30312),[11,23]),((2446,5744),[8,17,23]),((59789,5746),[18,23]),((92557,38514),[15,23]),((158093,104050),[16,23])]
private theorem h130 : c130.all ok = true := by decide +kernel
private def c131 : List Entry := [((27021,235122),[18,23]),((51597,13938),[15,23]),((18829,46706),[15,23]),((43405,22130),[15,23]),((10637,54898),[16,23]),((2445,30322),[15,23]),((2444,5747),[5,14,23]),((59784,5748),[14,23]),((92552,38516),[11,23]),((158088,104052),[12,23]),((27016,235124),[14,23]),((51592,13940),[11,23])]
private theorem h131 : c131.all ok = true := by decide +kernel
private def c132 : List Entry := [((18824,46708),[11,23]),((43400,22132),[11,23]),((10632,54900),[12,23]),((2440,30324),[11,23]),((2438,5752),[4,13,23]),((2436,5754),[1,10,23]),((2432,5756),[9,23]),((256256,5760),[9,23]),((125184,136832),[9,23]),((452864,71296),[9,23]),((715008,333440),[9,23]),((190720,857728),[9,23])]
private theorem h132 : c132.all ok = true := by decide +kernel
private def c133 : List Entry := [((846080,202368),[9,23]),((321792,726656),[4,9,23]),((59648,464512),[9,23]),((223584,38528),[7,19,23]),((92512,169600),[7,19,23]),((223536,38592),[6,18,23]),((92464,169664),[6,18,23]),((223520,38608),[12,23]),((92448,169680),[12,23]),((223568,38560),[3,15,23]),((92496,169632),[3,15,23]),((223552,38576),[12,23])]
private theorem h133 : c133.all ok = true := by decide +kernel
private def c134 : List Entry := [((92480,169648),[12,23]),((223488,38624),[9,23]),((92416,169696),[9,23]),((420192,104064),[7,19,23]),((158048,366208),[7,19,23]),((420144,104128),[6,18,23]),((158000,366272),[6,18,23]),((420128,104144),[12,23]),((157984,366288),[12,23]),((420176,104096),[3,15,23]),((158032,366240),[3,15,23]),((158020,104112),[7,23])]
private theorem h134 : c134.all ok = true := by decide +kernel
private def c135 : List Entry := [((158016,104116),[5,23]),((420096,104160),[9,23]),((157952,366304),[9,23]),((1861888,235136),[9,23]),((813312,1283712),[4,9,23]),((3434752,759424),[4,9,23]),((1337600,2856576),[9,23]),((289024,1808000),[4,9,23]),((551168,497280),[4,9,23]),((26880,1021568),[9,23]),((239904,22144),[7,22,23]),((239872,22176),[4,19,23])]
private theorem h135 : c135.all ok = true := by decide +kernel
private def c136 : List Entry := [((370976,153216),[7,22,23]),((370944,153248),[4,19,23]),((108832,415360),[7,22,23]),((108800,415392),[4,19,23]),((960800,87680),[7,23]),((960768,87712),[4,23]),((436576,611968),[8,23]),((436544,612000),[4,20,23]),((436512,612032),[3,22,23]),((436480,612064),[19,23]),((698656,349824),[7,22,23]),((698624,349856),[4,19,23])]
private theorem h136 : c136.all ok = true := by decide +kernel
private def c137 : List Entry := [((174368,874112),[7,23]),((174336,874144),[4,23]),((829728,218752),[7,23]),((829696,218784),[4,20,23]),((305504,743040),[8,23]),((305472,743072),[4,20,23]),((305440,743104),[3,22,23]),((305408,743136),[19,23]),((43296,480896),[7,23]),((43264,480928),[4,23]),((76128,54912),[7,19,23]),((76080,54976),[6,18,23])]
private theorem h137 : c137.all ok = true := by decide +kernel
private def c138 : List Entry := [((76064,54992),[12,23]),((76112,54944),[3,15,23]),((76096,54960),[12,23]),((76032,55008),[9,23]),((141600,120448),[7,23]),((141568,120480),[4,23]),((10528,251520),[7,23]),((10496,251552),[4,23]),((248096,13952),[7,23]),((248064,13984),[4,23]),((903424,145024),[9,23]),((379168,669312),[7,23])]
private theorem h138 : c138.all ok = true := by decide +kernel
private def c139 : List Entry := [((379136,669344),[4,23]),((117024,407168),[7,23]),((116992,407200),[4,23]),((51552,79488),[7,19,23]),((51536,79520),[3,15,23]),((51520,79536),[12,23]),((51504,79552),[6,18,23]),((51488,79568),[12,23]),((51456,79584),[9,23]),((215392,46720),[7,19,23]),((84320,177792),[7,19,23]),((412000,112256),[8,23])]
private theorem h139 : c139.all ok = true := by decide +kernel
private def c140 : List Entry := [((149856,374400),[8,23]),((18784,243328),[8,23]),((215344,46784),[6,18,23]),((215328,46800),[12,23]),((84272,177856),[6,18,23]),((84256,177872),[12,23]),((411936,112320),[3,18,23]),((149792,374464),[3,18,23]),((18720,243392),[3,23]),((18776,46752),[5,13,23]),((18772,46760),[10,23]),((18768,46764),[8,23])]
private theorem h140 : c140.all ok = true := by decide +kernel
private def c141 : List Entry := [((18764,46768),[7,23]),((18760,46772),[5,23]),((18752,46776),[4,23]),((18712,46816),[6,23]),((18708,46824),[3,23]),((18704,46828),[2,23]),((18688,46832),[0,23]),((231680,30336),[5,22,23]),((362784,161408),[7,23]),((362752,161440),[4,23]),((100608,423552),[5,23]),((35168,95872),[7,23])]
private theorem h141 : c141.all ok = true := by decide +kernel
private def c142 : List Entry := [((35152,95904),[3,23]),((35136,95920),[23]),((35120,95936),[6,23]),((35104,95952),[23]),((35072,95968),[23]),((198912,63104),[5,23]),((67872,194176),[7,23]),((67840,194208),[4,23]),((2304,128640),[23]),((14560,1792),[7,15,23]),((30912,1824),[9,23]),((14528,18208),[9,22,23])]
private theorem h142 : c142.all ok = true := by decide +kernel
private def c143 : List Entry := [((30896,1856),[8,23]),((14512,18240),[8,21,23]),((14496,1872),[4,18,23]),((14488,1888),[6,20,23]),((14480,1896),[2,16,23]),((14464,1904),[16,23]),((55520,9984),[7,16,23]),((22752,42752),[7,15,23]),((88256,10016),[9,22,23]),((22720,75552),[9,22,23]),((88240,10048),[8,21,23]),((22704,75584),[8,21,23])]
private theorem h143 : c143.all ok = true := by decide +kernel
private def c144 : List Entry := [((55456,10064),[5,19,23]),((22688,42832),[4,18,23]),((22680,10080),[5,20,23]),((55440,10088),[3,17,23]),((22672,42856),[2,16,23]),((22656,10096),[16,23]),((6368,26368),[7,15,23]),((39104,26400),[9,23]),((6336,59168),[9,23]),((39088,26432),[8,23]),((6320,59200),[8,23]),((6304,26448),[4,23])]
private theorem h144 : c144.all ok = true := by decide +kernel
private def c145 : List Entry := [((6296,26464),[6,23]),((6288,26472),[2,23]),((6272,26480),[23]),((59616,5888),[7,19,23]),((59552,5952),[12,23]),((59520,5920),[10,23]),((92384,38656),[7,15,23]),((92368,38688),[11,23]),((92352,38704),[8,23]),((223360,38720),[10,23]),((92288,169792),[10,23]),((157920,104192),[7,16,23])]
private theorem h145 : c145.all ok = true := by decide +kernel
private def c146 : List Entry := [((157888,104224),[9,23]),((26816,235264),[12,23]),((419968,104256),[10,23]),((157824,366400),[10,23]),((26752,235328),[10,23]),((43232,22272),[7,15,23]),((108736,22304),[9,23]),((43200,87840),[9,23]),((239744,22336),[18,23]),((370816,153408),[18,23]),((108672,415552),[18,23]),((174208,87872),[10,23])]
private theorem h146 : c146.all ok = true := by decide +kernel
private def c147 : List Entry := [((43136,218944),[10,23]),((76000,55040),[7,19,23]),((75936,55104),[12,23]),((75904,55072),[10,23]),((10400,120576),[0,4,23]),((10368,120608),[23]),((116960,14080),[7,18,23]),((116928,14112),[11,23]),((51424,79616),[7,18,23]),((51392,79648),[11,23]),((116896,14144),[11,23]),((116864,14176),[7,23])]
private theorem h147 : c147.all ok = true := by decide +kernel
private def c148 : List Entry := [((51360,79680),[11,23]),((51328,79712),[7,23]),((149728,46848),[7,15,23]),((215232,46880),[11,23]),((149696,112416),[9,23]),((18656,177920),[7,16,23]),((18624,177952),[9,23]),((215200,46912),[11,23]),((215168,46944),[7,23]),((84128,177984),[11,23]),((84096,178016),[7,23]),((411776,112448),[12,23])]
private theorem h148 : c148.all ok = true := by decide +kernel
private def c149 : List Entry := [((149632,374592),[12,23]),((18560,243520),[23]),((2272,30464),[7,15,23]),((35008,30496),[9,23]),((2240,63264),[23]),((100512,30528),[11,23]),((100480,30560),[7,23]),((34944,96064),[23]),((2176,63296),[23]),((6256,1920),[6,14,23]),((6248,1936),[3,11,23]),((6240,1944),[8,23])]
private theorem h149 : c149.all ok = true := by decide +kernel
private def c150 : List Entry := [((2160,6016),[6,13,23]),((10344,6032),[3,11,23]),((2152,14224),[3,23]),((2144,6040),[7,23]),((14400,1952),[15,23]),((22592,10144),[15,23]),((6208,26528),[23]),((26704,6048),[11,23]),((26688,6064),[8,23]),((10304,22432),[23]),((2112,14240),[23]),((6192,1984),[7,23])]
private theorem h150 : c150.all ok = true := by decide +kernel
private def c151 : List Entry := [((6176,2000),[2,23]),((26656,6080),[9,23]),((10272,22464),[23]),((2080,14272),[23]),((2048,2016),[23])]
private theorem h151 : c151.all ok = true := by decide +kernel
private theorem join_ok {x y : List Entry} (hx : x.all ok = true) (hy : y.all ok = true) : (x ++ y).all ok = true := by rw [List.all_append,hx,hy]; rfl
private def r1090 : List Entry := c0 ++ c1
private theorem r1090_ok : r1090.all ok = true := @join_ok c0 c1 h0 h1
private def r1092 : List Entry := c2 ++ c3
private theorem r1092_ok : r1092.all ok = true := @join_ok c2 c3 h2 h3
private def r1094 : List Entry := c4 ++ c5
private theorem r1094_ok : r1094.all ok = true := @join_ok c4 c5 h4 h5
private def r1096 : List Entry := c6 ++ c7
private theorem r1096_ok : r1096.all ok = true := @join_ok c6 c7 h6 h7
private def r1098 : List Entry := c8 ++ c9
private theorem r1098_ok : r1098.all ok = true := @join_ok c8 c9 h8 h9
private def r1100 : List Entry := c10 ++ c11
private theorem r1100_ok : r1100.all ok = true := @join_ok c10 c11 h10 h11
private def r1102 : List Entry := c12 ++ c13
private theorem r1102_ok : r1102.all ok = true := @join_ok c12 c13 h12 h13
private def r1104 : List Entry := c14 ++ c15
private theorem r1104_ok : r1104.all ok = true := @join_ok c14 c15 h14 h15
private def r1106 : List Entry := c16 ++ c17
private theorem r1106_ok : r1106.all ok = true := @join_ok c16 c17 h16 h17
private def r1108 : List Entry := c18 ++ c19
private theorem r1108_ok : r1108.all ok = true := @join_ok c18 c19 h18 h19
private def r1110 : List Entry := c20 ++ c21
private theorem r1110_ok : r1110.all ok = true := @join_ok c20 c21 h20 h21
private def r1112 : List Entry := c22 ++ c23
private theorem r1112_ok : r1112.all ok = true := @join_ok c22 c23 h22 h23
private def r1114 : List Entry := c24 ++ c25
private theorem r1114_ok : r1114.all ok = true := @join_ok c24 c25 h24 h25
private def r1116 : List Entry := c26 ++ c27
private theorem r1116_ok : r1116.all ok = true := @join_ok c26 c27 h26 h27
private def r1118 : List Entry := c28 ++ c29
private theorem r1118_ok : r1118.all ok = true := @join_ok c28 c29 h28 h29
private def r1120 : List Entry := c30 ++ c31
private theorem r1120_ok : r1120.all ok = true := @join_ok c30 c31 h30 h31
private def r1122 : List Entry := c32 ++ c33
private theorem r1122_ok : r1122.all ok = true := @join_ok c32 c33 h32 h33
private def r1124 : List Entry := c34 ++ c35
private theorem r1124_ok : r1124.all ok = true := @join_ok c34 c35 h34 h35
private def r1126 : List Entry := c36 ++ c37
private theorem r1126_ok : r1126.all ok = true := @join_ok c36 c37 h36 h37
private def r1128 : List Entry := c38 ++ c39
private theorem r1128_ok : r1128.all ok = true := @join_ok c38 c39 h38 h39
private def r1130 : List Entry := c40 ++ c41
private theorem r1130_ok : r1130.all ok = true := @join_ok c40 c41 h40 h41
private def r1132 : List Entry := c42 ++ c43
private theorem r1132_ok : r1132.all ok = true := @join_ok c42 c43 h42 h43
private def r1134 : List Entry := c44 ++ c45
private theorem r1134_ok : r1134.all ok = true := @join_ok c44 c45 h44 h45
private def r1136 : List Entry := c46 ++ c47
private theorem r1136_ok : r1136.all ok = true := @join_ok c46 c47 h46 h47
private def r1138 : List Entry := c48 ++ c49
private theorem r1138_ok : r1138.all ok = true := @join_ok c48 c49 h48 h49
private def r1140 : List Entry := c50 ++ c51
private theorem r1140_ok : r1140.all ok = true := @join_ok c50 c51 h50 h51
private def r1142 : List Entry := c52 ++ c53
private theorem r1142_ok : r1142.all ok = true := @join_ok c52 c53 h52 h53
private def r1144 : List Entry := c54 ++ c55
private theorem r1144_ok : r1144.all ok = true := @join_ok c54 c55 h54 h55
private def r1146 : List Entry := c56 ++ c57
private theorem r1146_ok : r1146.all ok = true := @join_ok c56 c57 h56 h57
private def r1148 : List Entry := c58 ++ c59
private theorem r1148_ok : r1148.all ok = true := @join_ok c58 c59 h58 h59
private def r1150 : List Entry := c60 ++ c61
private theorem r1150_ok : r1150.all ok = true := @join_ok c60 c61 h60 h61
private def r1152 : List Entry := c62 ++ c63
private theorem r1152_ok : r1152.all ok = true := @join_ok c62 c63 h62 h63
private def r1154 : List Entry := c64 ++ c65
private theorem r1154_ok : r1154.all ok = true := @join_ok c64 c65 h64 h65
private def r1156 : List Entry := c66 ++ c67
private theorem r1156_ok : r1156.all ok = true := @join_ok c66 c67 h66 h67
private def r1158 : List Entry := c68 ++ c69
private theorem r1158_ok : r1158.all ok = true := @join_ok c68 c69 h68 h69
private def r1160 : List Entry := c70 ++ c71
private theorem r1160_ok : r1160.all ok = true := @join_ok c70 c71 h70 h71
private def r1162 : List Entry := c72 ++ c73
private theorem r1162_ok : r1162.all ok = true := @join_ok c72 c73 h72 h73
private def r1164 : List Entry := c74 ++ c75
private theorem r1164_ok : r1164.all ok = true := @join_ok c74 c75 h74 h75
private def r1166 : List Entry := c76 ++ c77
private theorem r1166_ok : r1166.all ok = true := @join_ok c76 c77 h76 h77
private def r1168 : List Entry := c78 ++ c79
private theorem r1168_ok : r1168.all ok = true := @join_ok c78 c79 h78 h79
private def r1170 : List Entry := c80 ++ c81
private theorem r1170_ok : r1170.all ok = true := @join_ok c80 c81 h80 h81
private def r1172 : List Entry := c82 ++ c83
private theorem r1172_ok : r1172.all ok = true := @join_ok c82 c83 h82 h83
private def r1174 : List Entry := c84 ++ c85
private theorem r1174_ok : r1174.all ok = true := @join_ok c84 c85 h84 h85
private def r1176 : List Entry := c86 ++ c87
private theorem r1176_ok : r1176.all ok = true := @join_ok c86 c87 h86 h87
private def r1178 : List Entry := c88 ++ c89
private theorem r1178_ok : r1178.all ok = true := @join_ok c88 c89 h88 h89
private def r1180 : List Entry := c90 ++ c91
private theorem r1180_ok : r1180.all ok = true := @join_ok c90 c91 h90 h91
private def r1182 : List Entry := c92 ++ c93
private theorem r1182_ok : r1182.all ok = true := @join_ok c92 c93 h92 h93
private def r1184 : List Entry := c94 ++ c95
private theorem r1184_ok : r1184.all ok = true := @join_ok c94 c95 h94 h95
private def r1186 : List Entry := c96 ++ c97
private theorem r1186_ok : r1186.all ok = true := @join_ok c96 c97 h96 h97
private def r1188 : List Entry := c98 ++ c99
private theorem r1188_ok : r1188.all ok = true := @join_ok c98 c99 h98 h99
private def r1190 : List Entry := c100 ++ c101
private theorem r1190_ok : r1190.all ok = true := @join_ok c100 c101 h100 h101
private def r1192 : List Entry := c102 ++ c103
private theorem r1192_ok : r1192.all ok = true := @join_ok c102 c103 h102 h103
private def r1194 : List Entry := c104 ++ c105
private theorem r1194_ok : r1194.all ok = true := @join_ok c104 c105 h104 h105
private def r1196 : List Entry := c106 ++ c107
private theorem r1196_ok : r1196.all ok = true := @join_ok c106 c107 h106 h107
private def r1198 : List Entry := c108 ++ c109
private theorem r1198_ok : r1198.all ok = true := @join_ok c108 c109 h108 h109
private def r1200 : List Entry := c110 ++ c111
private theorem r1200_ok : r1200.all ok = true := @join_ok c110 c111 h110 h111
private def r1202 : List Entry := c112 ++ c113
private theorem r1202_ok : r1202.all ok = true := @join_ok c112 c113 h112 h113
private def r1204 : List Entry := c114 ++ c115
private theorem r1204_ok : r1204.all ok = true := @join_ok c114 c115 h114 h115
private def r1206 : List Entry := c116 ++ c117
private theorem r1206_ok : r1206.all ok = true := @join_ok c116 c117 h116 h117
private def r1208 : List Entry := c118 ++ c119
private theorem r1208_ok : r1208.all ok = true := @join_ok c118 c119 h118 h119
private def r1210 : List Entry := c120 ++ c121
private theorem r1210_ok : r1210.all ok = true := @join_ok c120 c121 h120 h121
private def r1212 : List Entry := c122 ++ c123
private theorem r1212_ok : r1212.all ok = true := @join_ok c122 c123 h122 h123
private def r1214 : List Entry := c124 ++ c125
private theorem r1214_ok : r1214.all ok = true := @join_ok c124 c125 h124 h125
private def r1216 : List Entry := c126 ++ c127
private theorem r1216_ok : r1216.all ok = true := @join_ok c126 c127 h126 h127
private def r1218 : List Entry := c128 ++ c129
private theorem r1218_ok : r1218.all ok = true := @join_ok c128 c129 h128 h129
private def r1220 : List Entry := c130 ++ c131
private theorem r1220_ok : r1220.all ok = true := @join_ok c130 c131 h130 h131
private def r1222 : List Entry := c132 ++ c133
private theorem r1222_ok : r1222.all ok = true := @join_ok c132 c133 h132 h133
private def r1224 : List Entry := c134 ++ c135
private theorem r1224_ok : r1224.all ok = true := @join_ok c134 c135 h134 h135
private def r1226 : List Entry := c136 ++ c137
private theorem r1226_ok : r1226.all ok = true := @join_ok c136 c137 h136 h137
private def r1228 : List Entry := c138 ++ c139
private theorem r1228_ok : r1228.all ok = true := @join_ok c138 c139 h138 h139
private def r1230 : List Entry := c140 ++ c141
private theorem r1230_ok : r1230.all ok = true := @join_ok c140 c141 h140 h141
private def r1232 : List Entry := c142 ++ c143
private theorem r1232_ok : r1232.all ok = true := @join_ok c142 c143 h142 h143
private def r1234 : List Entry := c144 ++ c145
private theorem r1234_ok : r1234.all ok = true := @join_ok c144 c145 h144 h145
private def r1236 : List Entry := c146 ++ c147
private theorem r1236_ok : r1236.all ok = true := @join_ok c146 c147 h146 h147
private def r1238 : List Entry := c148 ++ c149
private theorem r1238_ok : r1238.all ok = true := @join_ok c148 c149 h148 h149
private def r1240 : List Entry := c150 ++ c151
private theorem r1240_ok : r1240.all ok = true := @join_ok c150 c151 h150 h151
private def r1242 : List Entry := r1090 ++ r1092
private theorem r1242_ok : r1242.all ok = true := @join_ok r1090 r1092 r1090_ok r1092_ok
private def r1244 : List Entry := r1094 ++ r1096
private theorem r1244_ok : r1244.all ok = true := @join_ok r1094 r1096 r1094_ok r1096_ok
private def r1246 : List Entry := r1098 ++ r1100
private theorem r1246_ok : r1246.all ok = true := @join_ok r1098 r1100 r1098_ok r1100_ok
private def r1248 : List Entry := r1102 ++ r1104
private theorem r1248_ok : r1248.all ok = true := @join_ok r1102 r1104 r1102_ok r1104_ok
private def r1250 : List Entry := r1106 ++ r1108
private theorem r1250_ok : r1250.all ok = true := @join_ok r1106 r1108 r1106_ok r1108_ok
private def r1252 : List Entry := r1110 ++ r1112
private theorem r1252_ok : r1252.all ok = true := @join_ok r1110 r1112 r1110_ok r1112_ok
private def r1254 : List Entry := r1114 ++ r1116
private theorem r1254_ok : r1254.all ok = true := @join_ok r1114 r1116 r1114_ok r1116_ok
private def r1256 : List Entry := r1118 ++ r1120
private theorem r1256_ok : r1256.all ok = true := @join_ok r1118 r1120 r1118_ok r1120_ok
private def r1258 : List Entry := r1122 ++ r1124
private theorem r1258_ok : r1258.all ok = true := @join_ok r1122 r1124 r1122_ok r1124_ok
private def r1260 : List Entry := r1126 ++ r1128
private theorem r1260_ok : r1260.all ok = true := @join_ok r1126 r1128 r1126_ok r1128_ok
private def r1262 : List Entry := r1130 ++ r1132
private theorem r1262_ok : r1262.all ok = true := @join_ok r1130 r1132 r1130_ok r1132_ok
private def r1264 : List Entry := r1134 ++ r1136
private theorem r1264_ok : r1264.all ok = true := @join_ok r1134 r1136 r1134_ok r1136_ok
private def r1266 : List Entry := r1138 ++ r1140
private theorem r1266_ok : r1266.all ok = true := @join_ok r1138 r1140 r1138_ok r1140_ok
private def r1268 : List Entry := r1142 ++ r1144
private theorem r1268_ok : r1268.all ok = true := @join_ok r1142 r1144 r1142_ok r1144_ok
private def r1270 : List Entry := r1146 ++ r1148
private theorem r1270_ok : r1270.all ok = true := @join_ok r1146 r1148 r1146_ok r1148_ok
private def r1272 : List Entry := r1150 ++ r1152
private theorem r1272_ok : r1272.all ok = true := @join_ok r1150 r1152 r1150_ok r1152_ok
private def r1274 : List Entry := r1154 ++ r1156
private theorem r1274_ok : r1274.all ok = true := @join_ok r1154 r1156 r1154_ok r1156_ok
private def r1276 : List Entry := r1158 ++ r1160
private theorem r1276_ok : r1276.all ok = true := @join_ok r1158 r1160 r1158_ok r1160_ok
private def r1278 : List Entry := r1162 ++ r1164
private theorem r1278_ok : r1278.all ok = true := @join_ok r1162 r1164 r1162_ok r1164_ok
private def r1280 : List Entry := r1166 ++ r1168
private theorem r1280_ok : r1280.all ok = true := @join_ok r1166 r1168 r1166_ok r1168_ok
private def r1282 : List Entry := r1170 ++ r1172
private theorem r1282_ok : r1282.all ok = true := @join_ok r1170 r1172 r1170_ok r1172_ok
private def r1284 : List Entry := r1174 ++ r1176
private theorem r1284_ok : r1284.all ok = true := @join_ok r1174 r1176 r1174_ok r1176_ok
private def r1286 : List Entry := r1178 ++ r1180
private theorem r1286_ok : r1286.all ok = true := @join_ok r1178 r1180 r1178_ok r1180_ok
private def r1288 : List Entry := r1182 ++ r1184
private theorem r1288_ok : r1288.all ok = true := @join_ok r1182 r1184 r1182_ok r1184_ok
private def r1290 : List Entry := r1186 ++ r1188
private theorem r1290_ok : r1290.all ok = true := @join_ok r1186 r1188 r1186_ok r1188_ok
private def r1292 : List Entry := r1190 ++ r1192
private theorem r1292_ok : r1292.all ok = true := @join_ok r1190 r1192 r1190_ok r1192_ok
private def r1294 : List Entry := r1194 ++ r1196
private theorem r1294_ok : r1294.all ok = true := @join_ok r1194 r1196 r1194_ok r1196_ok
private def r1296 : List Entry := r1198 ++ r1200
private theorem r1296_ok : r1296.all ok = true := @join_ok r1198 r1200 r1198_ok r1200_ok
private def r1298 : List Entry := r1202 ++ r1204
private theorem r1298_ok : r1298.all ok = true := @join_ok r1202 r1204 r1202_ok r1204_ok
private def r1300 : List Entry := r1206 ++ r1208
private theorem r1300_ok : r1300.all ok = true := @join_ok r1206 r1208 r1206_ok r1208_ok
private def r1302 : List Entry := r1210 ++ r1212
private theorem r1302_ok : r1302.all ok = true := @join_ok r1210 r1212 r1210_ok r1212_ok
private def r1304 : List Entry := r1214 ++ r1216
private theorem r1304_ok : r1304.all ok = true := @join_ok r1214 r1216 r1214_ok r1216_ok
private def r1306 : List Entry := r1218 ++ r1220
private theorem r1306_ok : r1306.all ok = true := @join_ok r1218 r1220 r1218_ok r1220_ok
private def r1308 : List Entry := r1222 ++ r1224
private theorem r1308_ok : r1308.all ok = true := @join_ok r1222 r1224 r1222_ok r1224_ok
private def r1310 : List Entry := r1226 ++ r1228
private theorem r1310_ok : r1310.all ok = true := @join_ok r1226 r1228 r1226_ok r1228_ok
private def r1312 : List Entry := r1230 ++ r1232
private theorem r1312_ok : r1312.all ok = true := @join_ok r1230 r1232 r1230_ok r1232_ok
private def r1314 : List Entry := r1234 ++ r1236
private theorem r1314_ok : r1314.all ok = true := @join_ok r1234 r1236 r1234_ok r1236_ok
private def r1316 : List Entry := r1238 ++ r1240
private theorem r1316_ok : r1316.all ok = true := @join_ok r1238 r1240 r1238_ok r1240_ok
private def r1318 : List Entry := r1242 ++ r1244
private theorem r1318_ok : r1318.all ok = true := @join_ok r1242 r1244 r1242_ok r1244_ok
private def r1320 : List Entry := r1246 ++ r1248
private theorem r1320_ok : r1320.all ok = true := @join_ok r1246 r1248 r1246_ok r1248_ok
private def r1322 : List Entry := r1250 ++ r1252
private theorem r1322_ok : r1322.all ok = true := @join_ok r1250 r1252 r1250_ok r1252_ok
private def r1324 : List Entry := r1254 ++ r1256
private theorem r1324_ok : r1324.all ok = true := @join_ok r1254 r1256 r1254_ok r1256_ok
private def r1326 : List Entry := r1258 ++ r1260
private theorem r1326_ok : r1326.all ok = true := @join_ok r1258 r1260 r1258_ok r1260_ok
private def r1328 : List Entry := r1262 ++ r1264
private theorem r1328_ok : r1328.all ok = true := @join_ok r1262 r1264 r1262_ok r1264_ok
private def r1330 : List Entry := r1266 ++ r1268
private theorem r1330_ok : r1330.all ok = true := @join_ok r1266 r1268 r1266_ok r1268_ok
private def r1332 : List Entry := r1270 ++ r1272
private theorem r1332_ok : r1332.all ok = true := @join_ok r1270 r1272 r1270_ok r1272_ok
private def r1334 : List Entry := r1274 ++ r1276
private theorem r1334_ok : r1334.all ok = true := @join_ok r1274 r1276 r1274_ok r1276_ok
private def r1336 : List Entry := r1278 ++ r1280
private theorem r1336_ok : r1336.all ok = true := @join_ok r1278 r1280 r1278_ok r1280_ok
private def r1338 : List Entry := r1282 ++ r1284
private theorem r1338_ok : r1338.all ok = true := @join_ok r1282 r1284 r1282_ok r1284_ok
private def r1340 : List Entry := r1286 ++ r1288
private theorem r1340_ok : r1340.all ok = true := @join_ok r1286 r1288 r1286_ok r1288_ok
private def r1342 : List Entry := r1290 ++ r1292
private theorem r1342_ok : r1342.all ok = true := @join_ok r1290 r1292 r1290_ok r1292_ok
private def r1344 : List Entry := r1294 ++ r1296
private theorem r1344_ok : r1344.all ok = true := @join_ok r1294 r1296 r1294_ok r1296_ok
private def r1346 : List Entry := r1298 ++ r1300
private theorem r1346_ok : r1346.all ok = true := @join_ok r1298 r1300 r1298_ok r1300_ok
private def r1348 : List Entry := r1302 ++ r1304
private theorem r1348_ok : r1348.all ok = true := @join_ok r1302 r1304 r1302_ok r1304_ok
private def r1350 : List Entry := r1306 ++ r1308
private theorem r1350_ok : r1350.all ok = true := @join_ok r1306 r1308 r1306_ok r1308_ok
private def r1352 : List Entry := r1310 ++ r1312
private theorem r1352_ok : r1352.all ok = true := @join_ok r1310 r1312 r1310_ok r1312_ok
private def r1354 : List Entry := r1314 ++ r1316
private theorem r1354_ok : r1354.all ok = true := @join_ok r1314 r1316 r1314_ok r1316_ok
private def r1356 : List Entry := r1318 ++ r1320
private theorem r1356_ok : r1356.all ok = true := @join_ok r1318 r1320 r1318_ok r1320_ok
private def r1358 : List Entry := r1322 ++ r1324
private theorem r1358_ok : r1358.all ok = true := @join_ok r1322 r1324 r1322_ok r1324_ok
private def r1360 : List Entry := r1326 ++ r1328
private theorem r1360_ok : r1360.all ok = true := @join_ok r1326 r1328 r1326_ok r1328_ok
private def r1362 : List Entry := r1330 ++ r1332
private theorem r1362_ok : r1362.all ok = true := @join_ok r1330 r1332 r1330_ok r1332_ok
private def r1364 : List Entry := r1334 ++ r1336
private theorem r1364_ok : r1364.all ok = true := @join_ok r1334 r1336 r1334_ok r1336_ok
private def r1366 : List Entry := r1338 ++ r1340
private theorem r1366_ok : r1366.all ok = true := @join_ok r1338 r1340 r1338_ok r1340_ok
private def r1368 : List Entry := r1342 ++ r1344
private theorem r1368_ok : r1368.all ok = true := @join_ok r1342 r1344 r1342_ok r1344_ok
private def r1370 : List Entry := r1346 ++ r1348
private theorem r1370_ok : r1370.all ok = true := @join_ok r1346 r1348 r1346_ok r1348_ok
private def r1372 : List Entry := r1350 ++ r1352
private theorem r1372_ok : r1372.all ok = true := @join_ok r1350 r1352 r1350_ok r1352_ok
private def r1374 : List Entry := r1356 ++ r1358
private theorem r1374_ok : r1374.all ok = true := @join_ok r1356 r1358 r1356_ok r1358_ok
private def r1376 : List Entry := r1360 ++ r1362
private theorem r1376_ok : r1376.all ok = true := @join_ok r1360 r1362 r1360_ok r1362_ok
private def r1378 : List Entry := r1364 ++ r1366
private theorem r1378_ok : r1378.all ok = true := @join_ok r1364 r1366 r1364_ok r1366_ok
private def r1380 : List Entry := r1368 ++ r1370
private theorem r1380_ok : r1380.all ok = true := @join_ok r1368 r1370 r1368_ok r1370_ok
private def r1382 : List Entry := r1372 ++ r1354
private theorem r1382_ok : r1382.all ok = true := @join_ok r1372 r1354 r1372_ok r1354_ok
private def r1384 : List Entry := r1374 ++ r1376
private theorem r1384_ok : r1384.all ok = true := @join_ok r1374 r1376 r1374_ok r1376_ok
private def r1386 : List Entry := r1378 ++ r1380
private theorem r1386_ok : r1386.all ok = true := @join_ok r1378 r1380 r1378_ok r1380_ok
private def r1388 : List Entry := r1384 ++ r1386
private theorem r1388_ok : r1388.all ok = true := @join_ok r1384 r1386 r1384_ok r1386_ok
private def r1390 : List Entry := r1388 ++ r1382
private theorem r1390_ok : r1390.all ok = true := @join_ok r1388 r1382 r1388_ok r1382_ok
private abbrev rows := r1390
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem projection : leaves t779 2048 0 = rows.map Prod.fst := by decide +kernel
private theorem validated : rows.all ok = true := r1390_ok
theorem complete (label : Nat → Bool) (y : Nat → Nat) (h : ∀ i, y i ≤ 23) (hs : Convex24SparseGeo.Chords y label) (h13 : label 13 = true) : Least label 1464677 2729626 := cert_of_tree t779 rows projection validated label y h hs h13
end
end Convex24Tree

theorem OMA.solution : OMA.R_oeis_a285521_R1.H3 :=
  Convex24AdaptiveFinish.assemble Convex24Tree.complete
