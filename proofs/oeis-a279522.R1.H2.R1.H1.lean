import OMAReductions.R_oeis_a279522_R1_H2_R1
import Mathlib

/-!
The quaternion `v = 1 + 2i + 3j + 5k` has norm 39. Sign changes and
permutations preserve the ternary norm. Modulo 39 one of the oriented
products `v*u` and `u*v` vanishes when the real part of `u` is 13
and its norm vanishes. Division of the four coefficients by 39 then
gives the required integral quaternion.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

namespace A279522Quaternion

private def signed {R : Type*} [Neg R] (flip : Bool) (x : R) : R :=
  if flip then -x else x

private def permute {R : Type*} (p : Fin 6) (a b c : R) : R × R × R :=
  match p with
  | 0 => (a, b, c)
  | 1 => (a, c, b)
  | 2 => (b, a, c)
  | 3 => (b, c, a)
  | 4 => (c, a, b)
  | 5 => (c, b, a)

private def turn {R : Type*} [Neg R] (p : Fin 6) (i j k : Bool) (a b c : R) :=
  permute p (signed i a) (signed j b) (signed k c)

/-- The four coordinates of the left (or right) Hamilton product with v. -/
private def product {R : Type*} [CommRing R] (left : Bool) (t : R) (u : R × R × R) :
    R × R × R × R :=
  let (a,b,c) := u
  let e : R := if left then 1 else -1
  (t-2*a-3*b-5*c, 2*t+a+e*(3*c-5*b), 3*t+b+e*(5*a-2*c), 5*t+c+e*(2*b-3*a))

private theorem norm_turn (p : Fin 6) (i j k : Bool) (a b c : ℤ) :
    let u := turn p i j k a b c
    u.1^2 + u.2.1^2 + u.2.2^2 = a^2+b^2+c^2 := by
  have sq (f : Bool) (x : ℤ) : (signed f x)^2 = x^2 := by cases f <;> simp [signed]
  fin_cases p <;> simp [turn, permute, sq] <;> ring

/-- Choose a sign before doing the finite check; this reduces the box
from 39³ residues to 20³ without changing the square. -/
private theorem centered (a : ℤ) :
    ∃ x : ℤ, ∃ i : Fin 20, x^2 = a^2 ∧ (i.val : ZMod 39) = (x : ZMod 39) := by
  let x := if a % 39 < 20 then a else -a
  have hx : x % 39 < 20 := by dsimp only [x]; split <;> omega
  have hn : 0 ≤ x % 39 := Int.emod_nonneg _ (by decide)
  refine ⟨x, ⟨(x % 39).toNat, by omega⟩, ?_, ?_⟩
  · dsimp only [x]
    split <;> ring
  · change (((x % 39).toNat : ℕ) : ZMod 39) = (x : ZMod 39)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    exact ZMod.intCast_mod x 39

private theorem local_table : ∀ a b c : Fin 20,
    (13 : ZMod 39)^2 + (a.val : ZMod 39)^2+(b.val : ZMod 39)^2+(c.val : ZMod 39)^2 = 0 →
    ∃ (p : Fin 6) (i j k left : Bool),
      product left (13 : ZMod 39) (turn p i j k a.val b.val c.val) = (0,0,0,0) := by
  set_option maxRecDepth 10000 in
    set_option maxHeartbeats 800000 in
      decide +kernel

private def reduce3 (u : ℤ × ℤ × ℤ) : ZMod 39 × ZMod 39 × ZMod 39 :=
  (u.1,u.2.1,u.2.2)

private theorem reduce_turn (p : Fin 6) (i j k : Bool) (a b c : ℤ) :
    reduce3 (turn p i j k a b c) = turn p i j k (a : ZMod 39) b c := by
  have cast (f : Bool) (x : ℤ) : ((signed f x : ℤ) : ZMod 39) = signed f (x : ZMod 39) := by
    cases f <;> simp [signed]
  fin_cases p <;> simp [reduce3, turn, permute, cast]

private def reduce4 (u : ℤ × ℤ × ℤ × ℤ) : ZMod 39 × ZMod 39 × ZMod 39 × ZMod 39 :=
  (u.1,u.2.1,u.2.2.1,u.2.2.2)

private theorem reduce_product (l : Bool) (t : ℤ) (u : ℤ × ℤ × ℤ) :
    reduce4 (product l t u) = product l (t : ZMod 39) (reduce3 u) := by
  obtain ⟨a,b,c⟩ := u
  cases l <;> simp [reduce4, reduce3, product]

private theorem identities (l : Bool) (t a b c : ℤ) :
    let v := product l t (a,b,c)
    (v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = 39*(t^2+a^2+b^2+c^2)) ∧
      v.1 + 2*v.2.1 + 3*v.2.2.1 + 5*v.2.2.2 = 39*t := by
  cases l <;> constructor <;> dsimp [product] <;> ring

theorem factor : OMA.R_oeis_a279522_R1_H2_R1.H1 := by
  intro n t a₀ b₀ c₀ ht hN
  obtain ⟨a,ia,sa,ra⟩ := centered a₀
  obtain ⟨b,ib,sb,rb⟩ := centered b₀
  obtain ⟨c,ic,sc,rc⟩ := centered c₀
  rw [← sa, ← sb, ← sc] at hN
  have ht39 : (t : ZMod 39) = 13 := by
    change (t : ZMod 39) = ((13 : ℤ) : ZMod 39)
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (by omega)
  have he := congrArg (fun x : ℤ => (x : ZMod 39)) hN
  push_cast at he
  rw [ht39] at he
  have hzero : (39 : ZMod 39) = 0 := by decide
  rw [hzero, zero_mul] at he
  have tab := local_table ia ib ic
  rw [ra, rb, rc] at tab
  obtain ⟨p,i,j,k,l,ok⟩ := tab he
  let u := turn p i j k a b c
  let v := product l t u
  have hv : reduce4 v = (0,0,0,0) := by
    dsimp only [v,u]
    rw [reduce_product, reduce_turn, ht39]
    exact ok
  obtain ⟨hw,hx,hy,hz⟩ :
      (v.1 : ZMod 39) = 0 ∧ (v.2.1 : ZMod 39) = 0 ∧
      (v.2.2.1 : ZMod 39) = 0 ∧ (v.2.2.2 : ZMod 39) = 0 := by
    simpa only [reduce4, Prod.mk.injEq] using hv
  obtain ⟨w,ew⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp hw
  obtain ⟨x,ex⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp hx
  obtain ⟨y,ey⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp hy
  obtain ⟨z,ez⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 39).mp hz
  have hu := norm_turn p i j k a b c
  change u.1^2 + u.2.1^2 + u.2.2^2 = _ at hu
  obtain ⟨hnorm,hlin⟩ := identities l t u.1 u.2.1 u.2.2
  change v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = _ at hnorm
  change v.1 + 2*v.2.1 + 3*v.2.2.1 + 5*v.2.2.2 = _ at hlin
  change v.1 = 39*w at ew
  change v.2.1 = 39*x at ex
  change v.2.2.1 = 39*y at ey
  change v.2.2.2 = 39*z at ez
  rw [ew,ex,ey,ez] at hnorm hlin
  let q : Quaternion ℤ := ⟨w,x,y,z⟩
  refine ⟨q, (Quaternion.normSq_def' q).trans ?_, ?_⟩
  · change w^2 + x^2 + y^2 + z^2 = n
    linarith only [hnorm, hu, hN]
  · change w + 2*x + 3*y + 5*z = t
    linarith only [hlin]

end A279522Quaternion

theorem OMA.solution : OMA.R_oeis_a279522_R1_H2_R1.H1 := A279522Quaternion.factor
