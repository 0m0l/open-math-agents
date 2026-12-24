import OMAStatements.S_mo_306756
import Mathlib.Tactic.Linarith

open OMA.S_mo_306756

namespace Curve

def D (m : Nat) (h : Nat → Nat) (n : Nat) :=
  (List.range n).foldl (fun acc d => acc + (m - h d)) 0

lemma step (m h n) : D m h (n+1) = D m h n + (m - h n) := by
  simp [D, List.range_succ]

lemma extend (m : Nat) (f g : Nat → Nat) (i n : Nat) (hi : i ≤ n)
    (h : ∀ j, m - f j ≤ m - g j) :
    D m f n + D m g i ≤ D m g n + D m f i := by
  induction n, hi using Nat.le_induction with
  | base => omega
  | succ n _ ih => rw [step, step m g]; specialize h n; omega

lemma dim (n : Nat) : 2 * spaceDim n = (n+1)*(n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spaceDim at *
    rw [show (n+1+1)*(n+1+2) = (n+1)*(n+2) + 2*(n+2) by ring]
    omega

lemma large (n : Nat) : n+1 ≤ spaceDim n := by
  nlinarith [dim n]

lemma mono (i j : Nat) (h : i ≤ j) : spaceDim i ≤ spaceDim j := by
  unfold spaceDim
  exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

lemma plane (m n : Nat) (h : n ≤ m) :
    2 * D m (planeHilbert m) n + n*(n+1) = 2*n*m := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [step]
    have e : m - planeHilbert m n + (n+1) = m := by
      change m - min m (n+1) + (n+1) = m
      omega
    nlinarith [ih (by omega)]

lemma space (m k : Nat) (h : k*(k+1)/2 ≤ m) :
    6 * D m (spaceGenHilbert m) k + k*(k+1)*(k+2) = 6*k*m := by
  induction k with
  | zero => simp [D]
  | succ k ih =>
    rw [step]
    change spaceDim k ≤ m at h
    have e : m - spaceGenHilbert m k + spaceDim k = m := by
      change m - min m (spaceDim k) + spaceDim k = m
      omega
    have l : k*(k+1)/2 ≤ m := by
      unfold spaceDim at h
      exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))) h
    nlinarith [ih l, dim k]

lemma tail (m k n : Nat) (h : m ≤ spaceDim k) (l : k ≤ n) :
    D m (spaceGenHilbert m) n = D m (spaceGenHilbert m) k := by
  induction n, l using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [step, ih]
    have := mono k n hn
    change _ + (m - min m (spaceDim n)) = _
    omega

lemma gaps (k : Nat) : gapCount3 k = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold gapCount3 at *
    have a : (3*k)%3 = 0 := by omega
    have b : (3*k+1)%3 = 1 := by omega
    have c : (3*k+2)%3 = 2 := by omega
    rw [Nat.mul_succ, List.range_succ, List.range_succ, List.range_succ]
    simp [List.filter_append, a, b, c, ih, Nat.mul_succ]

lemma genus (d : Nat) (hd : 2 ≤ d) :
    4 * castelnuovoP3 d = if d % 2 = 0 then (d - 2)^2 else (d - 1)*(d - 3) := by
  unfold castelnuovoP3
  let t := d/2 - 1
  split
  · rw [show (d+1)/2 - 1 = t by omega, show d-2 = 2*t by omega]
    change 4*(t*t) = _
    ring
  · rw [show (d+1)/2 - 1 = t+1 by omega, show d-1 = 2*(t+1) by omega,
        show d-3 = 2*t by omega]
    change 4*(t*(t+1)) = _
    ring

end Curve

open Curve

theorem OMA.solution : type_of% @OMA.S_mo_306756.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, gaps⟩, genus, ?_, ?_⟩
  · intro m h hm hh
    change m-1 ≤ D m h m
    suffices ∀ n, 1 ≤ n → m-1 ≤ D m h n from this m hm
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [step, hh]; omega
    | succ n _ ih => rw [step]; omega
  · intro m
    change 2 * D m (planeHilbert m) m = _
    cases m with
    | zero => rfl
    | succ m =>
      rw [Nat.succ_sub_one]
      nlinarith [plane (m+1) (m+1) le_rfl]
  · intro m h hh
    have e := extend m (spaceGenHilbert m) h 0 m (by omega) (by
      intro j
      change m - min m (spaceDim j) ≤ _
      specialize hh j
      omega)
    simpa [D, deltaFromHilbert] using e
  · intro k r hr m
    have l : k ≤ m := by
      unfold m
      cases k with
      | zero => omega
      | succ k => have := large k; exact le_trans this (Nat.le_add_right _ _)
    have u : m ≤ spaceDim k := by
      unfold m
      have := dim k
      rw [show (k+1)*(k+2) = k*(k+1)+2*(k+1) by ring] at this
      omega
    change 6 * D m (spaceGenHilbert m) m = _
    rw [tail m k m u l]
    have := space m k (by unfold m; omega)
    omega
  · intro m hm
    have e := extend m (spaceGenHilbert m) (planeHilbert m) 2 m (by omega) (by
      intro j
      change m - min m (spaceDim j) ≤ m - min m (j+1)
      have := large j
      omega)
    have s : D m (spaceGenHilbert m) 2 < D m (planeHilbert m) 2 := by
      simp only [step]
      change 0 + (m - min m 1) + (m - min m 3) < 0 + (m - min m 1) + (m - min m 2)
      omega
    change D m (spaceGenHilbert m) m < D m (planeHilbert m) m
    omega
  · intro u
    refine ⟨u, ?_⟩
    funext i
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
    · change u 0 * 1 + u 1 * 0 + u 2 * 0 = u 0
      ring
    · change u 0 * 0 + u 1 * 1 + u 2 * 0 = u 1
      ring
    · change u 0 * 0 + u 1 * 0 + u 2 * 1 = u 2
      ring
  · rintro ⟨L, h⟩
    have a := congrFun h 0
    have b := congrFun h 1
    have c := congrFun h 2
    change L 0 * 1 + L 1 * 0 + L 2 * 0 = 0 at a
    change L 0 * 0 + L 1 * 1 + L 2 * 0 = 0 at b
    change L 0 * 1 + L 1 * 1 + L 2 * 0 = 1 at c
    simp at a b c
    omega
  · intro u
    refine ⟨u 0, u 2 - u 0 - u 1, u 1, ?_⟩
    funext i
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
    · change u 0 * 1 * 1 + (u 2-u 0-u 1)*1*0 + u 1*0*0 = u 0
      ring
    · change u 0 * 0 * 0 + (u 2-u 0-u 1)*0*1 + u 1*1*1 = u 1
      ring
    · change u 0 * 1 * 1 + (u 2-u 0-u 1)*1*1 + u 1*1*1 = u 2
      ring
  · intro k n
    constructor
    · rintro ⟨a,b,c,rfl⟩
      by_cases hb : b = 0
      · subst b
        by_cases hc : c = 0
        · subst c; simp
        · right; nlinarith [Nat.mul_le_mul_left (3*k+2) (show 1 ≤ c by omega)]
      · right; nlinarith [Nat.mul_le_mul_left (3*k+1) (show 1 ≤ b by omega)]
    · rintro (h|h)
      · exact ⟨n/3,0,0,by simp; omega⟩
      rcases show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega with h0|h1|h2
      · exact ⟨n/3,0,0,by simp; omega⟩
      · exact ⟨n/3-k,1,0,by simp; omega⟩
      · exact ⟨n/3-k,0,1,by simp; omega⟩
  · intro d a b hab ha hb
    unfold castelnuovoP3
    let x := d/2-1
    let y := (d+1)/2-1
    change _ ≤ x*y
    have e : (a-1)+(b-1) = x+y := by omega
    rcases show a-1 ≤ x ∨ y ≤ a-1 by omega with h|h
    · let t := x - (a-1)
      have p := Nat.mul_le_mul_right t (show a-1 ≤ y by omega)
      rw [show b-1 = y+t by omega, show x = a-1+t by omega]
      nlinarith
    · let t := x - (b-1)
      have p := Nat.mul_le_mul_right t (show b-1 ≤ y by omega)
      rw [show a-1 = y+t by omega, show x = b-1+t by omega]
      nlinarith
  · intro d hd
    unfold planeMaxGenus
    have e := genus d (by omega)
    have h : 2*castelnuovoP3 d + 2 ≤ (d-1)*(d-2) := by
      let t := d-3
      rw [show d-1 = t+2 by omega, show d-2 = t+1 by omega]
      rw [show d-1 = t+2 by omega, show d-2 = t+1 by omega] at e
      change 4 * castelnuovoP3 d = if d % 2 = 0 then (t+1)^2 else (t+2)*t at e
      split at e <;> nlinarith [show 1 ≤ t by omega, show d-3 = t from rfl]
    omega
