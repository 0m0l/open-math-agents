import OMAReductions.R_oeis_a358151_R2_H2_R1
import Mathlib

-- Proof of oeis-a358151.R2.H2.R1.H1
-- Credit: @a458312
-- Source: https://oeis.org/A358151
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/357230
-- The one-ring extension part is reused from our proof in PR 357230.
-- The common spiral enumeration is credited inline to @qadmium.

/-!
At the start of a new ring, all changes at the earlier square are zero.
The very first change repeats every third cell. For the converse use
two half-plane waves, one changing the first value by one, one fixing
it. This gives a complete finite list of the inadmissible increments.
The final counting and spacing argument is Eight.Lead.finite_gap.
-/

/-!
Square extension for the eight-neighbor sum equation on the integer lattice.
First extend a consistent patch without enforcing any inequalities.
-/
namespace Eight
abbrev Site := ℤ × ℤ
abbrev FieldZ := Site → ℤ

def Cell (F : FieldZ) (x y : ℤ) : Prop :=
  F (x,y) = F (x-1,y-1) + F (x-1,y) + F (x-1,y+1) +
    F (x,y-1) + F (x,y+1) + F (x+1,y-1) + F (x+1,y) + F (x+1,y+1)

def Eqn (F : FieldZ) : Prop := ∀ x y, Cell F x y
def Box (r : ℤ) (p : Site) : Prop := |p.1| ≤ r ∧ |p.2| ≤ r
def Distinct (r : ℤ) (F : FieldZ) : Prop :=
  ∀ p q, Box r p → Box r q → F p = F q → p = q

def prev (x : ℤ) := if x ≤ 0 then x+1 else x-1
def twice (x : ℤ) := if x ≤ 0 then x+1+1 else x-1-1
def outer (x : ℤ) := if x ≤ 0 then x-1 else x+1

lemma corner (F : FieldZ) (x y : ℤ) : Cell F (prev x) (prev y) ↔
    F (x,y) = F (prev x,prev y) -
      (F (twice x,twice y) + F (twice x,prev y) + F (twice x,y) +
       F (prev x,twice y) + F (prev x,y) + F (x,twice y) + F (x,prev y)) := by
  by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0 <;>
    simp [Cell, prev, twice, hx, hy] <;> constructor <;> intro h <;> linarith

/-- Two full rows and columns determine a solution. Use the far corner of
each 3 by 3 square as the unknown. The rank measures distance to the cross. -/
def fill (F : FieldZ) (x y : ℤ) : ℤ :=
  if x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 then F (x,y)
  else fill F (prev x) (prev y) -
    (fill F (twice x) (twice y) + fill F (twice x) (prev y) + fill F (twice x) y +
     fill F (prev x) (twice y) + fill F (prev x) y + fill F x (twice y) + fill F x (prev y))
termination_by (2*x-1).natAbs + (2*y-1).natAbs
decreasing_by all_goals simp only [prev, twice]; split_ifs <;> omega

def built (F : FieldZ) : FieldZ := fun p => fill F p.1 p.2

lemma built_eqn (F : FieldZ) : Eqn (built F) := by
  have inv (x : ℤ) : prev (outer x) = x := by unfold outer prev; split_ifs <;> omega
  have out (x : ℤ) : outer x ≠ 0 ∧ outer x ≠ 1 := by unfold outer; split_ifs <;> omega
  intro x y
  have h : Cell (built F) (prev (outer x)) (prev (outer y)) := by
    rw [corner]
    dsimp only [built]
    rw [fill, if_neg (by have := out x; have := out y; omega)]
  simpa only [inv] using h

lemma built_eq {r : ℤ} (hr : 0 ≤ r) (F : FieldZ)
    (h : ∀ x y : ℤ, |x| ≤ r → |y| ≤ r → Cell F x y)
    (x y : ℤ) (bx : |x| ≤ r+1) (byy : |y| ≤ r+1) :
    fill F x y = F (x,y) := by
  rw [fill]
  split
  · rfl
  · have step (z : ℤ) (hz : z ≠ 0 ∧ z ≠ 1) (b : |z| ≤ r+1) :
        |prev z| ≤ r ∧ |prev z| ≤ r+1 ∧ |twice z| ≤ r+1 := by
      simp only [prev, twice, abs_eq_max_neg] at *
      split_ifs <;> omega
    obtain ⟨px, ax, tx⟩ := step x (by omega) bx
    obtain ⟨py, ay, ty⟩ := step y (by omega) byy
    rw [built_eq hr F h _ _ ax ay, built_eq hr F h _ _ tx ty, built_eq hr F h _ _ tx ay,
      built_eq hr F h _ _ tx byy, built_eq hr F h _ _ ax ty, built_eq hr F h _ _ ax byy,
      built_eq hr F h _ _ bx ty, built_eq hr F h _ _ bx ay]
    exact ((corner F x y).mp (h _ _ px py)).symm
termination_by (2*x-1).natAbs + (2*y-1).natAbs
decreasing_by all_goals simp only [prev, twice]; split_ifs <;> omega

end Eight

namespace Eight

def tri (f : ℤ → ℤ) (y : ℤ) : ℤ := f (y-1) + f y + f (y+1)
def col (F : FieldZ) (x y : ℤ) := F (x,y)

lemma triples {F : FieldZ} (h : Eqn F) (x y : ℤ) :
    tri (col F (x-1)) y + tri (col F x) y + tri (col F (x+1)) y = 2*F (x,y) := by
  have he := h x y
  unfold Cell at he
  simp only [tri, col]
  linarith

lemma tri_unique {f g : ℤ → ℤ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (ht : ∀ i, tri f i = tri g i) (x : ℤ) : f x = g x := by
  by_cases hx : x = 0 ∨ x = 1
  · rcases hx with rfl | rfl
    · exact h0
    · exact h1
  have a := tri_unique h0 h1 ht (prev x)
  have b := tri_unique h0 h1 ht (twice x)
  have c := ht (prev x)
  by_cases h : x ≤ 0 <;> simp [prev, twice, tri, h] at a b c <;> linarith
termination_by (2*x-1).natAbs
decreasing_by all_goals simp only [prev, twice]; split_ifs <;> omega

/-- A wave on x ≥ 1 with any two compatible boundary columns.
The initial cross is enough to impose infinitely many boundary values. -/
theorem wave_of_pair (u v : ℤ → ℤ) (hu : ∀ y, tri u y = 0)
    (hv : ∀ y, tri v y = 2 * u y) :
    ∃ G : FieldZ, Eqn G ∧ (∀ x y : ℤ, x ≤ 0 → G (x,y) = 0) ∧
      (∀ y, G (1,y) = u y) ∧ (∀ y, G (2,y) = v y) := by
  let F : FieldZ := fun p => if p.1 = 1 then u p.2 else if p.1 = 2 then v p.2 else 0
  let G := built F
  have hG : Eqn G := built_eqn F
  have cross (x y : ℤ) (h : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) : G (x,y) = F (x,y) := by
    change fill F x y = _
    rw [fill, if_pos h]
  have zero (y : ℤ) : G (0,y) = 0 := by rw [cross 0 y (by simp)]; simp [F]
  have one (y : ℤ) : G (1,y) = u y := by rw [cross 1 y (by simp)]; simp [F]
  have t1 (y : ℤ) : tri (col G 1) y = 0 := by
    simpa [tri, col, one] using hu y
  have neg (n : ℕ) :
      (∀ y, G (-(n:ℤ),y) = 0) ∧ (∀ y, tri (col G (-(n:ℤ)+1)) y = 0) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, neg_zero, zero_add] using And.intro zero t1
    | succ n ih =>
      have tn (y : ℤ) : tri (col G (-(n:ℤ))) y = 0 := by simp [tri, col, ih.1]
      have prev0 (y : ℤ) : tri (col G (-(n:ℤ)-1)) y = 0 := by
        simpa [tn, ih.2, ih.1] using triples hG (-(n:ℤ)) y
      rw [show -(↑(n+1 : ℕ) : ℤ) = -(n:ℤ)-1 by omega, sub_add_cancel]
      refine ⟨?_, tn⟩
      change ∀ y, col G (-(n:ℤ)-1) y = (fun _ : ℤ => (0:ℤ)) y
      refine tri_unique ?_ ?_ ?_
      · unfold col
        rw [cross _ 0 (by simp)]
        simp [F, show -(n:ℤ)-1 ≠ 1 by omega, show -(n:ℤ)-1 ≠ 2 by omega]
      · unfold col
        rw [cross _ 1 (by simp)]
        simp [F, show -(n:ℤ)-1 ≠ 1 by omega, show -(n:ℤ)-1 ≠ 2 by omega]
      · intro y
        rw [prev0]
        simp [tri]
  refine ⟨G, hG, ?_, one, ?_⟩
  · intro x y hx
    simpa only [Int.toNat_of_nonneg (show 0 ≤ -x by omega), neg_neg] using (neg (-x).toNat).1 y
  · change ∀ y, col G 2 y = v y
    refine tri_unique ?_ ?_ ?_
    · unfold col
      rw [cross _ 0 (by simp)]
      simp [F]
    · unfold col
      rw [cross _ 1 (by simp)]
      simp [F]
    · intro y
      have t0 : tri (col G 0) y = 0 := by simp [tri, col, zero]
      have h := triples hG 1 y
      rw [show (1:ℤ)-1 = 0 by rfl, show (1:ℤ)+1 = 2 by rfl, t0, t1, one] at h
      simpa [hv] using h

/-- The first column is everywhere nonzero. The three progressions in
the second are separately injective and take distinct residues modulo 3. -/
def u (y : ℤ) : ℤ := if y%3 = 0 then 3 else if y%3 = 1 then 6 else -9
def v (y : ℤ) : ℤ :=
  if y%3 = 0 then -30*(y/3) else if y%3 = 1 then 1+24*(y/3) else 11+6*(y/3)

lemma u_live (y : ℤ) : u y ≠ 0 := by unfold u; split_ifs <;> omega
lemma u_null (y : ℤ) : tri u y = 0 := by unfold tri u; split_ifs <;> omega
lemma v_solves (y : ℤ) : tri v y = 2 * u y := by unfold tri u v; split_ifs <;> omega
lemma v_inj : Function.Injective v := by
  intro x y he
  unfold v at he
  split_ifs at he <;> omega

theorem wave (d : ℤ) :
    ∃ G : FieldZ, Eqn G ∧ (∀ x y : ℤ, x < d → G (x,y) = 0) ∧
      (∀ y, G (d,y) = u y) ∧ (∀ y, G (d+1,y) = v y) := by
  obtain ⟨F, hF, lo, a, b⟩ := wave_of_pair u v u_null v_solves
  refine ⟨fun p => F (p.1 - d + 1, p.2), ?_, fun x y h => lo _ _ (by dsimp; omega), ?_, ?_⟩
  · intro x y
    have h := hF (x - d + 1) y
    simp only [Cell] at h ⊢
    rw [show x-1-d+1 = x-d+1-1 by omega, show x+1-d+1 = x-d+1+1 by omega]
    exact h
  · intro y
    simpa using a y
  · intro y
    change F (d+1-d+1,y) = _
    rw [show d+1-d+1 = 2 by omega]
    exact b y

end Eight

namespace Eight
open Finset

def Free (Q : Site → Prop) (F : FieldZ) : Prop :=
  Eqn F ∧ ∀ p, Q p → F p = 0

def Locked (Q : Site → Prop) (p q : Site) : Prop :=
  ∀ F, Free Q F → F p = F q

def rx (p : Site) : Site := (-p.1, p.2)
def sw (p : Site) : Site := (p.2, p.1)

variable {F G : FieldZ} {Q : Site → Prop} {p q : Site} {r : ℤ}

lemma Eqn.plus (f : Eqn F) (g : Eqn G) (a : ℤ) : Eqn (fun u => F u + a*G u) := by
  intro x y
  have hf := f x y
  have hg := g x y
  simp only [Cell] at hf hg ⊢
  rw [hf, hg]
  ring

lemma Eqn.flip (f : Eqn F) : Eqn (F ∘ rx) := by
  intro x y
  have h := f (-x) y
  simp only [Cell, Function.comp_apply, rx] at h ⊢
  rw [show -(x-1) = -x+1 by omega, show -(x+1) = -x-1 by omega]
  linarith

lemma Eqn.swap (f : Eqn F) : Eqn (F ∘ sw) := by
  intro x y
  have h := f y x
  simp only [Cell, Function.comp_apply, sw] at h ⊢
  linarith

lemma Locked.flip (t : Locked Q p q) : Locked (Q ∘ rx) (rx p) (rx q) := by
  intro g h
  exact t (g ∘ rx) ⟨h.1.flip, fun a ha => h.2 (rx a) (by simpa [rx] using ha)⟩

lemma Locked.swap (t : Locked Q p q) : Locked (Q ∘ sw) (sw p) (sw q) := by
  intro g h
  exact t (g ∘ sw) ⟨h.1.swap, fun a ha => h.2 (sw a) ha⟩

lemma Locked.symm (t : Locked Q p q) : Locked Q q p := fun f hf => (t f hf).symm

/-- Two sites inseparable by every perturbation cannot reach past the first
exterior line. Even on that line their other coordinates must agree modulo 3. -/
lemma Locked.right (t : Locked Q p q) (ne : p ≠ q)
    (bound : ∀ a, Q a → a.1 ≤ r) (out : r < p.1) :
    p.1 = q.1 ∧ p.1 = r+1 ∧ p.2 % 3 = q.2 % 3 := by
  obtain ⟨x,y⟩ := p
  obtain ⟨z,w⟩ := q
  change r < x at out
  have test (d : ℤ) (hd : r < d) :
      ∃ H : FieldZ, H (x,y) = H (z,w) ∧ (∀ a b, a < d → H (a,b) = 0) ∧
        (∀ b, H (d,b) = u b) ∧ (∀ b, H (d+1,b) = v b) := by
    obtain ⟨H, e, zero, f, g⟩ := wave d
    exact ⟨H, t H ⟨e, fun a ha => zero _ _ ((bound a ha).trans_lt hd)⟩, zero, f, g⟩
  have eq : x = z := by
    rcases lt_trichotomy x z with lt|eq|gt
    · obtain ⟨H, h, zero, f, _⟩ := test z (by omega)
      exact False.elim (u_live w (by rw [← f, ← h, zero _ _ lt]))
    · exact eq
    · obtain ⟨H, h, zero, f, _⟩ := test x out
      exact False.elim (u_live y (by rw [← f, h, zero _ _ gt]))
  subst z
  have hy : y ≠ w := fun h => ne (by rw [h])
  refine ⟨rfl, ?_, ?_⟩
  · by_contra hn
    obtain ⟨H, h, _, _, g⟩ := test (x-1) (by dsimp at hn; omega)
    rw [sub_add_cancel] at g
    exact hy (v_inj (by rw [← g, ← g, h]))
  · obtain ⟨H, h, _, f, _⟩ := test x out
    rw [f, f] at h
    unfold u at h
    dsimp
    split_ifs at h <;> omega

lemma Locked.near (t : Locked (Box r) p q) (ne : p ≠ q) : Box (r+1) p := by
  have xbound {a b : Site} (e : Locked (Box r) a b) (h : a ≠ b) : |a.1| ≤ r+1 := by
    have hi : a.1 ≤ r+1 := by
      by_cases h1 : r < a.1
      · exact le_of_eq (e.right h (fun u hu => (le_abs_self _).trans hu.1) h1).2.1
      omega
    have lo : -a.1 ≤ r+1 := by
      by_cases h1 : r < -a.1
      · have hn : rx a ≠ rx b := by simpa [rx, Prod.ext_iff] using h
        have h2 : ∀ u, (Box r ∘ rx) u → u.1 ≤ r := by
          intro u hu
          have h3 : |-u.1| ≤ r := hu.1
          rw [abs_neg] at h3
          exact (le_abs_self _).trans h3
        exact le_of_eq (e.flip.right hn h2 h1).2.1
      omega
    rw [abs_eq_max_neg]
    exact max_le hi lo
  have turn : Locked (Box r) (sw p) (sw q) := by
    intro g hg
    exact t.swap g ⟨hg.1, fun a ha => hg.2 a ⟨ha.2,ha.1⟩⟩
  exact ⟨xbound t ne, xbound turn (by simpa [sw, Prod.ext_iff, and_comm] using ne)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/356448
-- Credit: @a458312 (finite avoidance, generalized to arbitrary protected sets)

lemma high_slope {a b t : ℤ} (size : |a| < t) (live : a ≠ 0 ∨ b ≠ 0) :
    a + t*b ≠ 0 := by
  intro h
  by_cases z : b = 0
  · rw [z,mul_zero,add_zero] at h
    exact (live.resolve_right (not_not.mpr z)) h
  have b1 : 1 ≤ |b| := by simp only [abs_eq_max_neg];omega
  have t0 : 0 ≤ t := (abs_nonneg _).trans size.le
  have le := mul_le_mul_of_nonneg_left b1 t0
  rw [mul_one, ← abs_of_nonneg t0, ← abs_mul, show t*b = -a by linarith,
    abs_neg,abs_of_nonneg t0] at le
  exact (not_le_of_gt size) le

/-- Add one wave at a time. A large coefficient preserves all the
previously checked inequalities, irrespective of the signs. -/
lemma perturb (r : Site → Prop) (A : FieldZ) (S : Finset (Site × Site))
    (ok : ∀ e ∈ S, Locked r e.1 e.2 → A e.1 ≠ A e.2) :
    ∃ G : FieldZ, Free r G ∧ ∀ e ∈ S, A e.1 + G e.1 ≠ A e.2 + G e.2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,⟨?_,fun _ _ => rfl⟩,by simp⟩
    intro x y
    simp [Cell]
  | @insert e S _ ih =>
    obtain ⟨G,free,prev⟩ := ih (fun f hf => ok f (mem_insert_of_mem hf))
    by_cases ne : A e.1 + G e.1 ≠ A e.2 + G e.2
    · refine ⟨G,free,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|u
      · exact ne
      exact prev i u
    have unlocked : ¬ Locked r e.1 e.2 := by
      intro locked
      apply ne
      rw [locked G free]
      exact fun he => ok e (mem_insert_self ..) locked (add_right_cancel he)
    unfold Locked at unlocked
    push Not at unlocked
    obtain ⟨H,h,sep⟩ := unlocked
    let T := insert e S
    let val (a : Site) := A a + G a
    let gap (f : Site × Site) := |val f.1 - val f.2|
    let t := (∑ f ∈ T, gap f) + 1
    refine ⟨fun p => G p + t*H p,⟨free.1.plus h.1 t,?_⟩,?_⟩
    · intro p hp
      simp only [free.2 p hp,h.2 p hp,mul_zero,add_zero]
    intro f hf
    have b : |val f.1 - val f.2| < t := by
      have le : gap f ≤ ∑ j ∈ T, gap j :=
        single_le_sum (f:=gap) (fun _ _ => abs_nonneg _) hf
      exact lt_of_le_of_lt le (lt_add_one _)
    have z : val f.1 - val f.2 ≠ 0 ∨ H f.1 - H f.2 ≠ 0 := by
      rcases mem_insert.mp hf with rfl|u
      · exact Or.inr (sub_ne_zero.mpr sep)
      exact Or.inl (sub_ne_zero.mpr (prev f u))
    intro eq
    apply high_slope b z
    dsimp only [val]
    linarith

noncomputable def siteList (d : ℤ) : Finset Site := (Finset.Icc (-d) d).product (Finset.Icc (-d) d)

lemma mem_box {d : ℤ} {p : Site} : p ∈ siteList d ↔ Box d p := by
  simp [siteList, Box, abs_le]

theorem clear (Q : Site → Prop) (d : ℤ) (F : FieldZ) (hF : Eqn F)
    (ok : ∀ p q, p ≠ q → Locked Q p q → F p ≠ F q) :
    ∃ G : FieldZ, Eqn G ∧ Distinct d G ∧ ∀ p, Q p → G p = F p := by
  let S := (siteList d ×ˢ siteList d).filter fun t => t.1 ≠ t.2
  obtain ⟨H,hH,avoid⟩ := perturb Q F S (by
    intro e he
    exact ok _ _ (mem_filter.mp he).2)
  refine ⟨fun p => F p + 1*H p,hF.plus hH.1 1,?_,?_⟩
  · intro p q hp hq he
    by_contra ne
    apply avoid (p,q) (mem_filter.mpr ⟨mem_product.mpr ⟨mem_box.mpr hp,mem_box.mpr hq⟩,ne⟩)
    simpa only [one_mul] using he
  intro p hp
  simp only [hH.2 p hp,mul_zero,add_zero]

end Eight

namespace Eight

variable {F : FieldZ} {A : ℕ → FieldZ} {p q : Site} {r : ℤ}

def Ready (r : ℤ) (F : FieldZ) := Eqn F ∧ Distinct (r+1) F

def Chain (r : ℤ) (A : ℕ → FieldZ) : Prop :=
  (∀ n : ℕ, Ready (r+n) (A n)) ∧
  ∀ n : ℕ, ∀ p, Box (r+n) p → A (n+1) p = A n p

lemma advance (h : Ready r F) : ∃ G, Ready (r+1) G ∧ ∀ p, Box r p → G p = F p := by
  obtain ⟨G, g, hg, keep⟩ := clear (Box r) (r+1+1) F h.1 (by
    intro p q ne t e
    exact ne (h.2 _ _ (t.near ne) (t.symm.near ne.symm) e))
  exact ⟨G, ⟨g, hg⟩, keep⟩

lemma grow (good : Ready r F) : ∃ A, Chain r A ∧ A 0 = F := by
  let L (n : ℕ) := {B : FieldZ // Ready (r+n) B}
  have next (n : ℕ) (u : L n) : ∃ v : L (n+1),
      ∀ p, Box (r+n) p → v.val p = u.val p := by
    obtain ⟨G, hg, stay⟩ := advance u.property
    exact ⟨⟨G, by simpa [add_assoc] using hg⟩, stay⟩
  choose T hT using next
  let B : (n : ℕ) → L n := Nat.rec (motive := L) ⟨F, by simpa using good⟩ T
  exact ⟨fun n => (B n).val, ⟨fun n => (B n).property, fun n => hT n (B n)⟩, rfl⟩

def height (p : Site) := p.1.natAbs + p.2.natAbs
def finalGrid (A : ℕ → FieldZ) (p : Site) := A (height p) p

lemma Chain.frozen (h : Chain r A) {m n : ℕ} (hm : Box (r+m) p)
    (mn : m ≤ n) : A n p = A m p := by
  induction n, mn using Nat.le_induction with
  | base => rfl
  | succ j hj hprev =>
    exact (h.2 j p (by unfold Box at hm ⊢; omega)).trans hprev

lemma Chain.stable (h : Chain r A) (hr : 0 ≤ r) {n : ℕ} (hp : Box (r+n) p) :
    finalGrid A p = A n p := by
  rcases le_total n (height p) with le|le
  · exact h.frozen hp le
  exact (h.frozen (by simp only [Box, abs_eq_max_neg, height]; omega :
    Box (r+height p) p) le).symm

lemma Chain.equalities (h : Chain r A) (hr : 0 ≤ r) : Eqn (finalGrid A) := by
  intro x y
  let n := x.natAbs + y.natAbs + 2
  have he : Cell (A n) x y := (h.1 n).1 _ _
  unfold Cell at *
  rw [h.stable hr (n:=n) (p:=(x,y)), h.stable hr (n:=n) (p:=(x-1,y-1)),
      h.stable hr (n:=n) (p:=(x-1,y)), h.stable hr (n:=n) (p:=(x-1,y+1)),
      h.stable hr (n:=n) (p:=(x,y-1)), h.stable hr (n:=n) (p:=(x,y+1)),
      h.stable hr (n:=n) (p:=(x+1,y-1)), h.stable hr (n:=n) (p:=(x+1,y)),
      h.stable hr (n:=n) (p:=(x+1,y+1))]
  · exact he
  all_goals simp only [Box, abs_eq_max_neg, n]; omega

lemma Chain.injective (h : Chain r A) (hr : 0 ≤ r) : Function.Injective (finalGrid A) := by
  intro p q eq
  let n := height p + height q
  rw [h.stable hr (n:=n) (p:=p), h.stable hr (n:=n) (p:=q)] at eq
  · exact (h.1 n).2 p q (by simp only [Box, abs_eq_max_neg, n, height]; omega)
      (by simp only [Box, abs_eq_max_neg, n, height]; omega) eq
  all_goals simp only [Box, abs_eq_max_neg, n, height]; omega

theorem finish (hr : 0 ≤ r) (h : Ready r F) :
    ∃ G : FieldZ, Eqn G ∧ Function.Injective G ∧ ∀ p, Box r p → G p = F p := by
  obtain ⟨A, chain, init⟩ := grow h
  refine ⟨finalGrid A, chain.equalities hr, chain.injective hr, ?_⟩
  intro p hp
  exact (chain.stable hr (n:=0) (by simpa using hp : Box (r+(↑(0:ℕ):ℤ)) p)).trans
    (congrFun init p)

/-- Equations on Q_r and distinct labels on Q_{r+1} suffice.
Only the values on Q_r have to be preserved. -/
theorem one_ring (hr : 0 ≤ r) (F : FieldZ)
    (h : ∀ x y, |x| ≤ r → |y| ≤ r → Cell F x y) (d : Distinct (r+1) F) :
    ∃ G : FieldZ, Eqn G ∧ Function.Injective G ∧ ∀ p, Box r p → G p = F p := by
  have keep (p : Site) (hp : Box (r+1) p) : built F p = F p :=
    built_eq hr F h p.1 p.2 hp.1 hp.2
  have ready : Ready r (built F) := by
    refine ⟨built_eqn F, ?_⟩
    intro p q hp hq he
    rw [keep p hp, keep q hq] at he
    exact d p q hp hq he
  obtain ⟨G, e, inj, same⟩ := finish hr ready
  exact ⟨G, e, inj, fun p hp => (same p hp).trans (keep p (by unfold Box at hp ⊢; omega))⟩

end Eight


namespace Eight
open OMA.S_oeis_a358151

-- Credit: @qadmium (the common spiral enumeration, via the LTS wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa15b797d1f5b4ca58f00239c8fefb0db5fcd759/reductions/oeis-a358337.R1.H2.R1.H2.R1.lean#L10-L186 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
theorem grid_facts :
    Function.Bijective spiralCell ∧
    ∀ n r : ℕ, n < (2*r+1)^2 ↔ |(spiralCell n).1| ≤ r ∧ |(spiralCell n).2| ≤ r := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L7-L11 (via LTS Wiki)
  let border (r k : ℤ) : ℤ × ℤ :=
    if k < 2*r then (r,1-r+k)
    else if k < 4*r then (3*r-1-k,r)
    else if k < 6*r then (-r,5*r-1-k)
    else (1-7*r+k,-r)

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L13-L13 (via LTS Wiki)
  let radius (u : ℤ × ℤ) : ℤ := max (max u.1 (-u.1)) (max u.2 (-u.2))

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L15-L19 (via LTS Wiki)
  let offset (u : ℤ × ℤ) (r : ℤ) : ℤ :=
    if u.1=r ∧ -r<u.2 then u.2+r-1
    else if u.2=r then 3*r-1-u.1
    else if u.1 = -r then 5*r-1-u.2
    else u.1+7*r-1

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L21-L24 (via LTS Wiki)
  have border_parameters {r k : ℤ} (hr : 0<r) (h0 : 0≤k) (hk : k<8*r) :
      radius (border r k)=r ∧ offset (border r k) r=k := by
    unfold border
    split_ifs <;> simp only [radius,offset] <;> constructor <;> (try split_ifs) <;> (try simp only [true_and] at *) <;> omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L26-L42 (via LTS Wiki)
  have recover_vertex (u : ℤ × ℤ) (hu : u≠(0,0)) :
      let r := radius u
      let k := offset u r
      0<r ∧ 0≤k ∧ k<8*r ∧ border r k=u := by
    obtain ⟨x,y⟩ := u
    let r := radius (x,y)
    change 0<r ∧ 0≤offset (x,y) r ∧ offset (x,y) r<8*r ∧ border r (offset (x,y) r)=(x,y)
    have hxy : x≠0 ∨ y≠0 := by
      by_contra! h
      exact hu (Prod.ext h.1 h.2)
    have hside : (-r≤x ∧ x≤r ∧ -r≤y ∧ y≤r) ∧
        (x=r ∨ x= -r ∨ y=r ∨ y= -r) := by
      simp only [r,radius]
      omega
    have hr : 0<r := by omega
    simp only [offset]
    split_ifs <;> simp only [border] <;> (try split_ifs) <;> simp only [Prod.mk.injEq] <;> omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L44-L55 (via LTS Wiki)
  have index_bounds {n : ℕ} (hn : n≠0) :
      let r := spiralRadius n
      0<r ∧ (2*r-1)^2≤n ∧ n<(2*r+1)^2 := by
    let s := n.sqrt
    let r := spiralRadius n
    have lo := Nat.sqrt_le' n
    have hi := Nat.lt_succ_sqrt' n
    have hs : 0<s := Nat.sqrt_pos.mpr (by omega)
    have hlow : 2*r-1 ≤ s := by dsimp [r,spiralRadius,s]; omega
    have hupp : s+1 ≤ 2*r+1 := by dsimp [r,spiralRadius,s]; omega
    exact ⟨by dsimp [r,spiralRadius,s] at *;omega, (Nat.pow_le_pow_left hlow 2).trans lo,
      hi.trans_le (Nat.pow_le_pow_left hupp 2)⟩

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L57-L61 (via LTS Wiki)
  have shell_size (r : ℕ) (hr : 0<r) : (2*r+1)^2=(2*r-1)^2+8*r := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    rw [show 2*s.succ-1=2*s+1 by omega]
    simp only [Nat.succ_eq_add_one]
    ring

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L63-L68 (via LTS Wiki)
  have shell_radius (r k : ℕ) (hr : 0<r) (hk : k<8*r) :
      spiralRadius ((2*r-1)^2+k)=r := by
    have lo : 2*r-1 ≤ Nat.sqrt ((2*r-1)^2+k) := Nat.le_sqrt'.2 (by omega)
    have hi : Nat.sqrt ((2*r-1)^2+k) < 2*r+1 := Nat.sqrt_lt'.2 (by rw [shell_size r hr]; omega)
    unfold spiralRadius
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L70-L76 (via LTS Wiki)
  have shell_at (r k : ℕ) (hr : 0<r) (hk : k<8*r) :
      spiralCell ((2*r-1)^2+k)=border r k := by
    have ht : 0 < (2*r-1)^2 := pow_pos (by omega) 2
    simp only [spiralCell,show (2*r-1)^2+k≠0 by omega,if_false,shell_radius r k hr hk,
      Nat.add_sub_cancel_left]
    unfold border
    split_ifs <;> first | rfl | exfalso; omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L78-L86 (via LTS Wiki)
  have parameters (n : ℕ) (hn : n≠0) :
      ∃ r k : ℕ, 0<r ∧ k<8*r ∧ n=(2*r-1)^2+k := by
    obtain ⟨hr,hl,hu⟩ := index_bounds hn
    let r := spiralRadius n
    change (2*r-1)^2≤n at hl
    refine ⟨r,n-(2*r-1)^2,hr,?_,by omega⟩
    change n<(2*r+1)^2 at hu
    rw [shell_size r hr] at hu
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L88-L128 (via LTS Wiki)
  have spiral_bijective : Function.Bijective spiralCell := by
    constructor
    · intro m n he
      by_cases hm : m=0
      · subst m
        by_contra hn
        obtain ⟨r,k,hr,hk,rfl⟩ := parameters n (by omega)
        rw [shell_at r k hr hk] at he
        have h := (border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)).1
        rw [←he] at h
        change 0=(r:ℤ) at h
        omega
      by_cases hn : n=0
      · subst n
        obtain ⟨r,k,hr,hk,rfl⟩ := parameters m hm
        rw [shell_at r k hr hk] at he
        have h := (border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)).1
        rw [he] at h
        change 0=(r:ℤ) at h
        omega
      obtain ⟨r,k,hr,hk,rfl⟩ := parameters m hm
      obtain ⟨s,l,hs,hl,rfl⟩ := parameters n hn
      rw [shell_at r k hr hk,shell_at s l hs hl] at he
      obtain ⟨hR,hK⟩ := border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)
      obtain ⟨hS,hL⟩ := border_parameters (r:=(s:ℤ)) (k:=(l:ℤ)) (by omega) (by omega) (by omega)
      rw [he, hS] at hR
      have eqrs : r=s := by omega
      subst s
      rw [he,hL] at hK
      have eqkl : k=l := by omega
      subst l
      rfl
    · intro u
      by_cases hu : u=(0,0)
      · exact ⟨0,by simp [spiralCell,hu]⟩
      obtain ⟨hr,hk,hupp,hrecover⟩ := recover_vertex u hu
      let r := (radius u).toNat
      let k := (offset u (radius u)).toNat
      have hcr : (r:ℤ)=radius u := Int.toNat_of_nonneg (by omega)
      have hck : (k:ℤ)=offset u (radius u) := Int.toNat_of_nonneg hk
      exact ⟨(2*r-1)^2+k,by rw [shell_at r k (by omega) (by omega),hcr,hck]; exact hrecover⟩

  have sq (n r : ℕ) : n < (2*r+1)^2 ↔ |(spiralCell n).1| ≤ r ∧ |(spiralCell n).2| ≤ r := by
    by_cases hz : n=0
    · subst n; simp [spiralCell]
    obtain ⟨s,k,hs,hk,rfl⟩ := parameters n hz
    rw [shell_at s k hs hk]
    have eq := (border_parameters (r := (s:ℤ)) (k := (k:ℤ)) (by omega) (by omega) (by omega)).1
    simp only [radius,abs_eq_max_neg] at eq ⊢
    constructor
    · intro hi
      have hs' : s ≤ r := by
        by_contra! h
        have := Nat.pow_le_pow_left (show 2*r+1 ≤ 2*s-1 by omega) 2
        omega
      omega
    · intro hh
      have sr : s ≤ r := by omega
      have := Nat.pow_le_pow_left (show 2*s+1 ≤ 2*r+1 by omega) 2
      rw [shell_size s hs] at this
      omega
  exact ⟨spiral_bijective,sq⟩

def neigh (x y : ℤ) : Finset (ℤ × ℤ) :=
  {(x-1,y-1), (x-1,y), (x-1,y+1), (x,y-1), (x,y+1), (x+1,y-1), (x+1,y), (x+1,y+1)}


lemma neigh_mem (x y : ℤ) (p : ℤ × ℤ) : p ∈ neigh x y ↔ Adjacent p (x,y) := by
  obtain ⟨a,b⟩ := p
  simp only [neigh, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Adjacent, ne_eq, abs_eq_max_neg]
  omega

lemma neigh_sum (F : ℤ × ℤ → ℤ) (x y : ℤ) :
    (neigh x y).sum F = F (x-1,y-1) + F (x-1,y) + F (x-1,y+1) +
    F (x,y-1) + F (x,y+1) + F (x+1,y-1) + F (x+1,y) + F (x+1,y+1) := by
  have h0 : (x-1,y-1) ∉ ({(x-1,y),(x-1,y+1),(x,y-1),(x,y+1),(x+1,y-1),(x+1,y),(x+1,y+1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h1 : (x-1,y) ∉ ({(x-1,y+1),(x,y-1),(x,y+1),(x+1,y-1),(x+1,y),(x+1,y+1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h2 : (x-1,y+1) ∉ ({(x,y-1),(x,y+1),(x+1,y-1),(x+1,y),(x+1,y+1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h3 : (x,y-1) ∉ ({(x,y+1),(x+1,y-1),(x+1,y),(x+1,y+1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h4 : (x,y+1) ∉ ({(x+1,y-1),(x+1,y),(x+1,y+1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h5 : (x+1,y-1) ∉ ({(x+1,y),(x+1,y+1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h6 : (x+1,y) ∉ ({(x+1,y+1)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
  unfold neigh
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_insert h6, Finset.sum_singleton]
  ring

def near (r i : ℕ) := (Finset.range ((2*r+3)^2)).filter (fun j =>
  spiralCell j ≠ spiralCell i ∧ |(spiralCell j).1 - (spiralCell i).1| ≤ 1 ∧
  |(spiralCell j).2 - (spiralCell i).2| ≤ 1)

lemma in_pad (r j : ℕ) : j < (2*r+3)^2 ↔
    |(spiralCell j).1| ≤ (r:ℤ)+1 ∧ |(spiralCell j).2| ≤ (r:ℤ)+1 := by
  simpa only [show 2*(r+1)+1 = 2*r+3 by omega, Nat.cast_add, Nat.cast_one] using
    grid_facts.2 j (r+1)

lemma near_mem {r i : ℕ} (hi : i < (2*r+1)^2) (j : ℕ) :
    j ∈ near r i ↔ Adjacent (spiralCell j) (spiralCell i) := by
  rw [near, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨(in_pad r j).mpr ?_, h⟩⟩
  have a := (grid_facts.2 i r).mp hi
  simp only [abs_eq_max_neg, Adjacent] at a h ⊢
  omega

lemma by_cells (F : ℤ × ℤ → ℤ) {r i : ℕ} (hi : i < (2*r+1)^2) :
    ∑ j ∈ near r i, F (spiralCell j) =
      (neigh (spiralCell i).1 (spiralCell i).2).sum F := by
  apply Finset.sum_bij (fun j _ => spiralCell j)
  · intro j hj
    exact (neigh_mem ..).mpr ((near_mem hi j).mp hj)
  · intro j _ k _ he
    exact grid_facts.1.1 he
  · intro p hp
    obtain ⟨j,rfl⟩ := grid_facts.1.2 p
    exact ⟨j,(near_mem hi j).mpr ((neigh_mem ..).mp hp), rfl⟩
  · intros; rfl

lemma lower_grid {G : FieldZ} (h : Eqn G) (d : Function.Injective G) :
    IsSumSpiral (fun i => G (spiralCell i)) := by
  refine ⟨d.comp grid_facts.1.1, ?_⟩
  intro i
  have hi : i < (2*i+1)^2 := by nlinarith
  refine ⟨near i i, near_mem hi, ?_⟩
  rw [by_cells G hi, neigh_sum]
  exact h _ _

lemma clip (r i : ℕ) (h : i < (2*r+1)^2) : i < (2*r+3)^2 :=
  h.trans_le (Nat.pow_le_pow_left (by omega) 2)

def val (r : ℕ) (t : Fin ((2*r+3)^2) → ℤ) (i : ℕ) : ℤ :=
  if h : i < (2*r+3)^2 then t ⟨i,h⟩ else 0

lemma forward (r : ℕ) (b : ℕ → ℤ) (hb : IsSumSpiral b) :
    Function.Injective (fun i : Fin ((2*r+3)^2) => b i.val) ∧
    ∀ i < (2*r+1)^2, val r (fun j => b j.val) i =
      ∑ j ∈ near r i, val r (fun k => b k.val) j := by
  refine ⟨fun _ _ h => Fin.ext (hb.1 h), ?_⟩
  intro i hi
  obtain ⟨s, hs, he⟩ := hb.2 i
  have eq : s = near r i := Finset.ext fun j => (hs j).trans (near_mem hi j).symm
  subst s
  have read (k : ℕ) (h : k < (2*r+3)^2) : val r (fun z => b z.val) k = b k := dif_pos h
  rw [read i (clip _ _ hi), he]
  exact Finset.sum_congr rfl fun j hj => (read j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).symm

lemma backward (r : ℕ) (t : Fin ((2*r+3)^2) → ℤ) (ht : Function.Injective t)
    (hs : ∀ i < (2*r+1)^2, val r t i = ∑ j ∈ near r i, val r t j) :
    ∃ b : ℕ → ℤ, IsSumSpiral b ∧ ∀ i < (2*r+1)^2, b i = val r t i := by
  let e := Equiv.ofBijective spiralCell grid_facts.1
  let F : FieldZ := fun p => val r t (e.symm p)
  have read (i : ℕ) : F (spiralCell i) = val r t i := by
    change val r t (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
  have distinct : Distinct ((r:ℤ)+1) F := by
    intro p q hp hq he
    obtain ⟨i,rfl⟩ := grid_facts.1.2 p
    obtain ⟨j,rfl⟩ := grid_facts.1.2 q
    have hi := (in_pad r i).mpr hp
    have hj := (in_pad r j).mpr hq
    rw [read, read] at he
    simp only [val, dif_pos hi, dif_pos hj] at he
    exact congrArg spiralCell (congrArg Fin.val (ht he))
  have interior (x y : ℤ) (hx : |x| ≤ (r:ℤ)) (hy : |y| ≤ (r:ℤ)) : Cell F x y := by
    obtain ⟨i, hi⟩ := grid_facts.1.2 (x,y)
    have h : i < (2*r+1)^2 := (grid_facts.2 i r).mpr (by rw [hi]; exact ⟨hx,hy⟩)
    have e1 := by_cells F h
    simp only [read] at e1
    rw [hi, neigh_sum] at e1
    exact (congrArg F hi.symm).trans ((read i).trans ((hs i h).trans e1))
  obtain ⟨G, hG, inj, agree⟩ := one_ring (Int.natCast_nonneg r) F interior distinct
  exact ⟨_, lower_grid hG inj, fun i hi => (agree _ ((grid_facts.2 i r).mp hi)).trans (read i)⟩

end Eight

namespace Eight.Checked
open OMA.S_oeis_a358151
-- The border calculation is adapted from @qadmium, as in Eight.grid_facts.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L13-L13 (via LTS Wiki)
def radius (u : ℤ × ℤ) : ℤ := max (max u.1 (-u.1)) (max u.2 (-u.2))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L15-L19 (via LTS Wiki)
def offset (u : ℤ × ℤ) (r : ℤ) : ℤ :=
  if u.1=r ∧ -r<u.2 then u.2+r-1
  else if u.2=r then 3*r-1-u.1
  else if u.1 = -r then 5*r-1-u.2
  else u.1+7*r-1


def ix (p : Site) : ℕ :=
  let r := radius p
  if r = 0 then 0 else (2*r.toNat-1)^2+(offset p r).toNat

set_option maxHeartbeats 1300000 in
theorem ix_cell (n : ℕ) : ix (spiralCell n) = n := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L7-L11 (via LTS Wiki)
  let border (r k : ℤ) : ℤ × ℤ :=
    if k < 2*r then (r,1-r+k)
    else if k < 4*r then (3*r-1-k,r)
    else if k < 6*r then (-r,5*r-1-k)
    else (1-7*r+k,-r)

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L21-L24 (via LTS Wiki)
  have border_parameters {r k : ℤ} (hr : 0<r) (h0 : 0≤k) (hk : k<8*r) :
      radius (border r k)=r ∧ offset (border r k) r=k := by
    unfold border
    split_ifs <;> simp only [radius,offset] <;> constructor <;> (try split_ifs) <;> (try simp only [true_and] at *) <;> omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L44-L55 (via LTS Wiki)
  have index_bounds {n : ℕ} (hn : n≠0) :
      let r := spiralRadius n
      0<r ∧ (2*r-1)^2≤n ∧ n<(2*r+1)^2 := by
    let s := n.sqrt
    let r := spiralRadius n
    have lo := Nat.sqrt_le' n
    have hi := Nat.lt_succ_sqrt' n
    have hs : 0<s := Nat.sqrt_pos.mpr (by omega)
    have hlow : 2*r-1 ≤ s := by dsimp [r,spiralRadius,s]; omega
    have hupp : s+1 ≤ 2*r+1 := by dsimp [r,spiralRadius,s]; omega
    exact ⟨by dsimp [r,spiralRadius,s] at *;omega, (Nat.pow_le_pow_left hlow 2).trans lo,
      hi.trans_le (Nat.pow_le_pow_left hupp 2)⟩

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L57-L61 (via LTS Wiki)
  have shell_size (r : ℕ) (hr : 0<r) : (2*r+1)^2=(2*r-1)^2+8*r := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    rw [show 2*s.succ-1=2*s+1 by omega]
    simp only [Nat.succ_eq_add_one]
    ring

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L63-L68 (via LTS Wiki)
  have shell_radius (r k : ℕ) (hr : 0<r) (hk : k<8*r) :
      spiralRadius ((2*r-1)^2+k)=r := by
    have lo : 2*r-1 ≤ Nat.sqrt ((2*r-1)^2+k) := Nat.le_sqrt'.2 (by omega)
    have hi : Nat.sqrt ((2*r-1)^2+k) < 2*r+1 := Nat.sqrt_lt'.2 (by rw [shell_size r hr]; omega)
    unfold spiralRadius
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L70-L76 (via LTS Wiki)
  have shell_at (r k : ℕ) (hr : 0<r) (hk : k<8*r) :
      spiralCell ((2*r-1)^2+k)=border r k := by
    have ht : 0 < (2*r-1)^2 := pow_pos (by omega) 2
    simp only [spiralCell,show (2*r-1)^2+k≠0 by omega,if_false,shell_radius r k hr hk,
      Nat.add_sub_cancel_left]
    unfold border
    split_ifs <;> first | rfl | exfalso; omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L78-L86 (via LTS Wiki)
  have parameters (n : ℕ) (hn : n≠0) :
      ∃ r k : ℕ, 0<r ∧ k<8*r ∧ n=(2*r-1)^2+k := by
    obtain ⟨hr,hl,hu⟩ := index_bounds hn
    let r := spiralRadius n
    change (2*r-1)^2≤n at hl
    refine ⟨r,n-(2*r-1)^2,hr,?_,by omega⟩
    change n<(2*r+1)^2 at hu
    rw [shell_size r hr] at hu
    omega


  by_cases hn : n=0
  · subst n; decide +kernel
  obtain ⟨r,k,hr,hk,rfl⟩ := parameters n hn
  rw [shell_at r k hr hk]
  obtain ⟨hR,hK⟩ := border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)
  simp only [ix, hR, hK, Int.toNat_natCast, if_neg (show (r:ℤ) ≠ 0 by omega)]

theorem cell_ix (p : Site) : spiralCell (ix p) = p := by
  obtain ⟨i,rfl⟩ := grid_facts.1.2 p
  rw [ix_cell]

theorem ix_box (p : Site) (r : ℕ) : ix p < (2*r+1)^2 ↔ Box r p := by
  rw [grid_facts.2, cell_ix]
  rfl

theorem lift_grid {a : ℕ → ℤ} (ha : IsSumSpiral a) :
    ∃ G : FieldZ, Eqn G ∧ Function.Injective G ∧ ∀ n, G (spiralCell n) = a n := by
  let G : FieldZ := fun p => a (ix p)
  have link (n : ℕ) : G (spiralCell n) = a n := congrArg a (ix_cell n)
  refine ⟨G, ?_, ?_, link⟩
  · intro x y
    obtain ⟨i, he⟩ := grid_facts.1.2 (x,y)
    have hi : i < (2*i+1)^2 := by nlinarith
    obtain ⟨s,hs,eq⟩ := ha.2 i
    have e : s = near i i := Finset.ext fun j => (hs j).trans (near_mem hi j).symm
    rw [e] at eq
    have sum := by_cells G hi
    simp only [link] at sum
    rw [he, neigh_sum] at sum
    exact (congrArg G he.symm).trans ((link i).trans (eq.trans sum))
  · intro p q he
    exact (cell_ix p).symm.trans ((congrArg spiralCell (ha.1 he)).trans (cell_ix q))

end Eight.Checked

/-!
Prescribing the first site of a new ring. For a solution F with no repeats,
write D for the increment at this one site. We give the exact list of forbidden
increments, including the interaction of two adjacent sides at the top corner.
-/

namespace Eight.Lead

def start (r : ℤ) : Site := (r,1-r)
def pin (r : ℤ) (p : Site) := Box (r-1) p ∨ p = start r

def Conflict (r : ℤ) (p q : Site) : Prop :=
  p.1 = r ∧ p.2%3 = (1-r)%3 ∧
  ((1-r ≤ p.2 ∧ p.2 < r ∧ Box (r-1) q) ∨
    (p.2 = r ∧ q.2 = r ∧ 1-r ≤ q.1 ∧ q.1 < r ∧ q.1%3 = r%3))

def Excluded (F : FieldZ) (r z : ℤ) :=
  ∃ p q, Conflict r p q ∧ F p + (z - F (start r)) = F q

def Feasible (F : FieldZ) (r z : ℤ) :=
  ∃ G : FieldZ, Eqn G ∧ Function.Injective G ∧
    (∀ p, Box (r-1) p → G p = F p) ∧ G (start r) = z

def Move (r : ℤ) (g : ℤ → ℤ) (W : FieldZ) :=
  Eqn W ∧ (∀ x y, x < r → W (x,y) = 0) ∧ (∀ y, W (r,y) = g (y+r-1))

lemma shifted (g h : ℤ → ℤ) (hg : ∀ i, tri g i = 0) (hh : ∀ i, tri h i = 2*g i)
    (r : ℤ) :
    ∃ W : FieldZ, Move r g W ∧ (∀ y, W (r+1,y) = h (y+r-1)) := by
  obtain ⟨A,eq,low,a,b⟩ := wave_of_pair g h hg hh
  refine ⟨fun p => A (p.1-r+1,p.2+r-1),⟨?_,?_,?_⟩,?_⟩
  · intro x y
    have e := eq (x-r+1) (y+r-1)
    simp only [Cell] at e ⊢
    rw [show x-1-r+1 = x-r+1-1 by omega, show x+1-r+1 = x-r+1+1 by omega,
      show y-1+r-1 = y+r-1-1 by omega, show y+1+r-1 = y+r-1+1 by omega]
    exact e
  · intro x y hx
    exact low _ _ (by dsimp; omega)
  · intro y
    simpa using a (y+r-1)
  · intro y
    change A (r+1-r+1,_) = _
    rw [show r+1-r+1=2 by omega]
    exact b _

/-- This wave changes the prescribed value by one. -/
def unitCol (k : ℤ) : ℤ := if k%3=0 then 1 else if k%3=1 then 0 else -1
def unitNext (k : ℤ) : ℤ := if k%3=1 then 4*(k/3) else -2*(k/3)

theorem unitWave (r : ℤ) : ∃ W, Move r unitCol W := by
  obtain ⟨W,h,_⟩ := shifted unitCol unitNext
    (by intro i; unfold tri unitCol; split_ifs <;> omega)
    (by intro i; unfold tri unitCol unitNext; split_ifs <;> omega) r
  exact ⟨W,h⟩

/-- This wave fixes precisely one residue of the first column and
distinguishes all sites of the following column. -/
def keepCol (k : ℤ) : ℤ := if k%3=0 then 0 else if k%3=1 then 5 else -5
def keepNext (k : ℤ) : ℤ :=
  if k%3=0 then 1-20*(k/3) else if k%3=1 then 2+10*(k/3) else 7+10*(k/3)

lemma keepNext_injective : Function.Injective keepNext := by
  intro i j he
  unfold keepNext at he
  split_ifs at he <;> omega

lemma keepWave (r : ℤ) :
    ∃ W, Free (pin r) W ∧ Move r keepCol W ∧ (∀ y, W (r+1,y) = keepNext (y+r-1)) := by
  obtain ⟨W,m,v⟩ := shifted keepCol keepNext
    (by intro i; unfold tri keepCol; split_ifs <;> omega)
    (by intro i; unfold tri keepCol keepNext; split_ifs <;> omega) r
  refine ⟨W,⟨m.1,?_⟩,m,v⟩
  intro p hp
  rcases hp with h|rfl
  · exact m.2.1 p.1 p.2 (by have := (le_abs_self _).trans h.1; omega)
  · rw [start,m.2.2,show 1-r+r-1=0 by omega]
    rfl

variable {F W : FieldZ} {p q : Site} {r z : ℤ}

lemma Move.unit (m : Move r unitCol W) : W (start r) = 1 := by
  rw [start,m.2.2,show 1-r+r-1=0 by omega]
  rfl

lemma Move.zero (m : Move r unitCol W) (p : Site) (h : Box (r-1) p) : W p = 0 :=
  m.2.1 p.1 p.2 (by have := (le_abs_self _).trans h.1; omega)

lemma Move.turn (m : Move r unitCol W) (p : Site)
    (x : p.1 = r) (y : p.2%3 = (1-r)%3) : W p = 1 := by
  change W (p.1,p.2) = 1
  rw [x,m.2.2,unitCol,if_pos (by omega)]

lemma pincap (hr : 1 ≤ r) (p : Site) (h : pin r p) :
    p.1 ≤ r ∧ 1-r ≤ p.1 ∧ p.2 < r ∧ 1-r ≤ p.2 := by
  simp only [pin, Box, start, Prod.ext_iff, abs_eq_max_neg] at h
  omega

end Eight.Lead

namespace Eight.Lead

variable {F W : FieldZ} {p q : Site} {r z : ℤ}

lemma top (hr : 1 ≤ r) (ne : p ≠ q) (e : Locked (pin r) p q) (hp : r ≤ p.2) :
    p.2 = r ∧ q.2 = r ∧ p.1%3 = q.1%3 := by
  have n : sw p ≠ sw q := by simpa [sw,Prod.ext_iff,and_comm] using ne
  have b : ∀ a, (pin r ∘ sw) a → a.1 ≤ r-1 := by
    intro a ha
    have h : a.1 < r := (pincap hr (sw a) ha).2.2.1
    omega
  have k := e.swap.right n b (by change r-1 < p.2;omega)
  simp only [sw] at k
  exact ⟨by omega,by omega,k.2.2⟩

lemma bottom (hr : 1 ≤ r) (ne : p ≠ q) (e : Locked (pin r) p q) (hp : p.2 ≤ -r) :
    p.2 = -r ∧ q.2 = -r := by
  have n : rx (sw p) ≠ rx (sw q) := by simpa [sw,rx,Prod.ext_iff,and_comm] using ne
  have b : ∀ a, ((pin r ∘ sw) ∘ rx) a → a.1 ≤ r-1 := by
    intro a ha
    have h : 1-r ≤ -a.1 := (pincap hr (sw (rx a)) ha).2.2.2
    omega
  have k := e.swap.flip.right n b (by change r-1 < -p.2;omega)
  simp only [sw,rx] at k
  omega

lemma leftwall (hr : 1 ≤ r) (ne : p ≠ q) (e : Locked (pin r) p q) (hp : p.1 ≤ -r) :
    q.1 = -r := by
  have n : rx p ≠ rx q := by simpa [rx,Prod.ext_iff] using ne
  have b : ∀ a, (pin r ∘ rx) a → a.1 ≤ r-1 := by
    intro a ha
    have h : 1-r ≤ -a.1 := (pincap hr (rx a) ha).2.1
    omega
  have k := e.flip.right n b (by change r-1 < -p.1;omega)
  simp only [rx] at k
  omega

/-- All relevant locked sites lie on or before the new right side. -/
lemma atmost (hr : 1 ≤ r) (ne : p ≠ q) (e : Locked (pin r) p q) : p.1 ≤ r := by
  by_contra! h
  obtain ⟨a,b,_⟩ := e.right ne (fun x hx => (pincap hr x hx).1) h
  obtain ⟨U,hu,_,v⟩ := keepWave r
  have k : U (p.1,p.2) = U (q.1,q.2) := e _ hu
  rw [← a,b,v,v] at k
  exact ne (Prod.ext a (by have := keepNext_injective k; omega))

lemma crossing (hr : 1 ≤ r) (ne : p ≠ q) (e : Locked (pin r) p q)
    (hp : p.1 = r) (hq : q.1 < r) : Conflict r p q := by
  obtain ⟨U,hu,u',_⟩ := keepWave r
  have k : U (p.1,p.2) = U (q.1,q.2) := e _ hu
  rw [hp, u'.2.2, u'.2.1 _ _ hq] at k
  have res : p.2%3 = (1-r)%3 := by
    unfold keepCol at k
    split_ifs at k <;> omega
  have x : 1-r ≤ q.1 := by
    by_contra! lo
    have := leftwall hr ne.symm e.symm (by omega)
    omega
  have y : 1-r ≤ p.2 := by
    by_contra! lo
    have := bottom hr ne e (by omega)
    omega
  refine ⟨hp, res, ?_⟩
  rcases lt_or_ge p.2 r with yl|yg
  · have u : q.2 < r := by
      by_contra! hi
      have := top hr ne.symm e.symm hi
      omega
    have v : 1-r ≤ q.2 := by
      by_contra! lo
      have := bottom hr ne.symm e.symm (by omega)
      omega
    exact Or.inl ⟨y,yl, by simp only [Box,abs_eq_max_neg]; omega⟩
  · obtain ⟨a,b,c⟩ := top hr ne e yg
    exact Or.inr ⟨a,b,x,hq,by omega⟩

lemma ordered (hr : 1 ≤ r) (m : Move r unitCol W)
    (ne : p ≠ q) (e : Locked (pin r) p q) (ge : q.1 ≤ p.1) :
    W p = W q ∨ (Conflict r p q ∧ W p = 1 ∧ W q = 0) := by
  rcases lt_or_eq_of_le (atmost hr ne e) with lt|hp
  · exact Or.inl ((m.2.1 p.1 p.2 lt).trans (m.2.1 q.1 q.2 (ge.trans_lt lt)).symm)
  rcases lt_or_eq_of_le (ge.trans_eq hp) with hq|hq
  · have c := crossing hr ne e hp hq
    exact Or.inr ⟨c,m.turn _ hp c.2.1,m.2.1 q.1 q.2 hq⟩
  obtain ⟨U,hu,u',_⟩ := keepWave r
  have k : U (p.1,p.2) = U (q.1,q.2) := e _ hu
  rw [hp,hq,u'.2.2,u'.2.2] at k
  left
  change W (p.1,p.2) = W (q.1,q.2)
  rw [hp,hq,m.2.2,m.2.2]
  unfold keepCol at k
  unfold unitCol
  split_ifs at * <;> omega

theorem admissible (hr : 1 ≤ r) (hf : Eqn F) (inj : Function.Injective F)
    (ok : ¬ Excluded F r z) : Feasible F r z := by
  obtain ⟨W,m⟩ := unitWave r
  let d := z - F (start r)
  let A : FieldZ := fun p => F p + d*W p
  have sorted (p q : Site) (ne : p ≠ q) (e : Locked (pin r) p q) (ge : q.1 ≤ p.1) :
      A p ≠ A q := by
    intro c
    unfold A at c
    rcases ordered hr m ne e ge with h | ⟨a,b,h⟩
    · rw [h] at c
      exact ne (inj (add_right_cancel c))
    · rw [b,h,mul_one,mul_zero,add_zero] at c
      exact ok ⟨p,q,a,c⟩
  obtain ⟨B,hB,dB,fix⟩ := clear (pin r) (r+1) A (hf.plus m.1 d) (by
    intro p q ne e
    rcases le_total q.1 p.1 with h|h
    · exact sorted _ _ ne e h
    · exact (sorted _ _ ne.symm e.symm h).symm)
  obtain ⟨G,eq,dist,agree⟩ := finish (r:=r) (by omega) (F:=B) ⟨hB,dB⟩
  refine ⟨G,eq,dist,?_,?_⟩
  · intro p h
    have hb : Box r p := ⟨by have := h.1;omega,by have := h.2;omega⟩
    rw [agree _ hb,fix _ (Or.inl h)]
    simp only [A,m.zero p h,mul_zero,add_zero]
  · have hb : Box r (start r) := by simp only [start,Box,abs_eq_max_neg];omega
    rw [agree _ hb,fix _ (Or.inr rfl)]
    simp only [A,m.unit,mul_one,d]
    ring

end Eight.Lead

namespace Eight.Lead

variable {F G : FieldZ} {p q : Site} {r z b t : ℤ}

lemma shift3 {g : ℤ → ℤ} (h : ∀ y, b < y → y < t → tri g y = 0)
    (y z : ℤ) (hy : b ≤ y) (hz : z ≤ t) (ord : y ≤ z) (m : y%3 = z%3) :
    g y = g z := by
  by_cases e : y = z
  · rw [e]
  have a := h (y+1) (by omega) (by omega)
  have c := h (y+2) (by omega) (by omega)
  unfold tri at a c
  rw [add_sub_cancel_right, show y+1+1 = y+2 by omega] at a
  rw [show y+2-1 = y+1 by omega, show y+2+1 = y+3 by omega] at c
  have step : g y = g (y+3) := by linarith
  exact step.trans (shift3 h (y+3) z (by omega) hz (by omega) (by omega))
termination_by (z-y).toNat
decreasing_by omega

lemma vanish (hg : Free (Box (r-1)) G) {x y : ℤ}
    (xl : 1-r ≤ x) (xu : x < r) (yl : 1-r ≤ y) (yu : y < r) : G (x,y) = 0 :=
  hg.2 _ (by simp only [Box,abs_eq_max_neg];omega)

lemma tri_out (hr : 2 ≤ r) (hg : Free (Box (r-1)) G) (y : ℤ)
    (lo : 1-r < y) (hi : y < r-1) : tri (col G r) y = 0 := by
  have e := triples hg.1 (r-1) y
  have u (x : ℤ) (hx : x = r-1-1 ∨ x = r-1) : tri (col G x) y = 0 := by
    unfold tri col
    rw [vanish hg (by omega) (by omega) (by omega) (by omega),
        vanish hg (by omega) (by omega) (by omega) (by omega),
        vanish hg (by omega) (by omega) (by omega) (by omega)]
    norm_num
  rw [u _ (Or.inl rfl),u _ (Or.inr rfl), sub_add_cancel,
      vanish hg (by omega) (by omega) (by omega) (by omega)] at e
  linarith

lemma along (hr : 1 ≤ r) (hg : Free (Box (r-1)) G)
    {i j : ℤ} (li : 1-r ≤ i) (ui : i < r) (lj : 1-r ≤ j) (uj : j < r)
    (m : i%3 = j%3) : G (r,i) = G (r,j) := by
  by_cases h : 2 ≤ r
  · rcases le_total i j with l|l
    · exact shift3 (tri_out h hg) i j li (by omega) l m
    · exact (shift3 (tri_out h hg) j i lj (by omega) l m.symm).symm
  rw [show i=j by omega]

lemma transpose (hg : Free (Box (r-1)) G) : Free (Box (r-1)) (G ∘ sw) :=
  ⟨hg.1.swap,fun _ h => hg.2 _ ⟨h.2,h.1⟩⟩

lemma turn_sum (hr : 2 ≤ r) (hg : Free (Box (r-1)) G) :
    G (r,r) = G (r,r-3) + G (r-3,r) := by
  have a := tri_out hr hg (r-2) (by omega) (by omega)
  have b := tri_out hr (transpose hg) (r-2) (by omega) (by omega)
  have h := hg.1 (r-1) (r-1)
  simp only [Cell,tri,col,Function.comp_apply,sw,
    show r-2-1=r-3 by omega,show r-2+1=r-1 by omega,show r-1-1=r-2 by omega,
    sub_add_cancel] at a b h
  have e (x y : ℤ) (hx : x=r-1 ∨ x=r-2) (hy : y=r-1 ∨ y=r-2) : G (x,y) = 0 :=
    vanish hg (by omega) (by omega) (by omega) (by omega)
  rw [e _ _ (Or.inl rfl) (Or.inl rfl),e _ _ (Or.inr rfl) (Or.inr rfl),
    e _ _ (Or.inr rfl) (Or.inl rfl),e _ _ (Or.inl rfl) (Or.inr rfl)] at h
  linarith

lemma change (hr : 1 ≤ r) (hg : Free (Box (r-1)) G) (c : Conflict r p q) :
    G p = G q + G (start r) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨s,t⟩ := q
  simp only [Conflict] at c
  obtain ⟨hx,m,c⟩ := c; subst x
  rcases c with ⟨a,b,hq⟩|⟨a,d,b,hq,k⟩
  · rw [hg.2 _ hq,zero_add]
    exact along hr hg a b le_rfl (by omega) m
  · subst y t
    have big : 2 ≤ r := by omega
    rw [turn_sum big hg]
    rw [along hr hg (i:=r-3) (j:=1-r) (by omega) (by omega) le_rfl (by omega) (by omega)]
    have eq : G (r-3,r) = G (s,r) := along hr (transpose hg)
      (i:=r-3) (j:=s) (by omega) (by omega) b hq (by omega)
    rw [eq,add_comm]
    rfl

theorem not_excluded (hr : 1 ≤ r) (hf : Eqn F) (h : Feasible F r z) :
    ¬ Excluded F r z := by
  obtain ⟨G,eq,inj,hg,hz⟩ := h
  rintro ⟨p,q,c,e⟩
  let D : FieldZ := fun p => G p + (-1)*F p
  have d : Free (Box (r-1)) D := by
    refine ⟨eq.plus hf (-1),fun p hp => ?_⟩
    simp [D,hg p hp]
  have u := change hr d c
  simp only [D,hz] at u
  have ne : p ≠ q := by
    rcases c with ⟨a,_,⟨_,_,h⟩|⟨_,_,_,l,_⟩⟩
    · have lt := (le_abs_self _).trans h.1
      exact fun he => by have := congrArg Prod.fst he;omega
    · exact fun he => by have := congrArg Prod.fst he;omega
  exact ne (inj (by linarith))

/-- The excluded set has exactly two types of witnesses: an old site
and a cell in the same residue of the new side, or two sites on the
following side when the final corner is in that residue. -/
theorem first_iff (hr : 1 ≤ r) (hf : Eqn F) (inj : Function.Injective F) :
    Feasible F r z ↔ ¬ Excluded F r z :=
  ⟨not_excluded hr hf,admissible hr hf inj⟩

end Eight.Lead

namespace Eight.Lead

open Finset OMA.S_oeis_a358151

def count (r : ℤ) := ((2*r+1)/3).toNat
def lastCount (r : ℤ) := if (2*r-1)%3 = 0 then count r else 0
def atStep (r : ℤ) (i : ℕ) := 1-r+3*(i:ℤ)

noncomputable def denied (F : FieldZ) (r : ℤ) : Finset ℤ :=
  (((Finset.range (count r)) ×ˢ siteList (r-1)).image fun a =>
    F a.2 - F (r,atStep r a.1) + F (start r)) ∪
  ((Finset.range (lastCount r)).image fun i =>
    F (atStep r i,r) - F (r,r) + F (start r))

variable {r z : ℤ} {F : FieldZ}

lemma step_ok {i : ℕ} (h : i < count r) :
    1-r ≤ atStep r i ∧ atStep r i < r ∧ (atStep r i)%3 = (1-r)%3 := by
  unfold count at h
  unfold atStep
  omega

lemma toStep {y : ℤ} (lo : 1-r ≤ y) (hi : y < r) (res : y%3=(1-r)%3) :
    ∃ i < count r, atStep r i = y := by
  refine ⟨((y+r-1)/3).toNat,?_,?_⟩ <;> simp only [count,atStep] <;> omega

theorem mem_denied : z ∈ denied F r ↔ Excluded F r z := by
  rw [denied,mem_union]
  constructor
  · rintro (a|a)
    · obtain ⟨⟨i,p⟩,h,rfl⟩ := mem_image.mp a
      obtain ⟨li,hp⟩ := mem_product.mp h
      obtain ⟨lo,hi,res⟩ := step_ok (mem_range.mp li)
      exact ⟨(r,atStep r i),p,⟨rfl,res,Or.inl ⟨lo,hi,mem_box.mp hp⟩⟩,by dsimp;ring⟩
    · obtain ⟨i,h,rfl⟩ := mem_image.mp a
      have u := mem_range.mp h
      unfold lastCount at u
      split_ifs at u with e
      · obtain ⟨lo,hi,res⟩ := step_ok u
        exact ⟨(r,r),(atStep r i,r),⟨rfl,by dsimp;omega,
          Or.inr ⟨rfl,rfl,lo,hi,by dsimp;omega⟩⟩,by ring⟩
      · omega
  · rintro ⟨⟨x,y⟩,⟨a,b⟩,h,e⟩
    simp only [Conflict] at h
    obtain ⟨hx,res,c⟩ := h
    subst x
    rcases c with ⟨lo,hi,hb⟩|⟨hy,hb,lo,hi,k⟩
    · obtain ⟨i,li,h⟩ := toStep lo hi res
      left
      apply mem_image.mpr
      refine ⟨(i,(a,b)),mem_product.mpr ⟨mem_range.mpr li,mem_box.mpr hb⟩,?_⟩
      simp only [h]
      linarith
    · subst y b
      obtain ⟨i,li,h⟩ := toStep lo hi (k.trans res)
      right
      refine mem_image.mpr ⟨i,mem_range.mpr ?_,?_⟩
      · rwa [lastCount,if_pos (by omega)]
      · rw [h];linarith

lemma card_bound (F : FieldZ) (r : ℤ) :
    (denied F r).card ≤ count r * (2*r-1).toNat^2 + lastCount r := by
  have shape : (siteList (r-1)).card = (2*r-1).toNat^2 := by
    change ((Icc (-(r-1)) (r-1)) ×ˢ (Icc (-(r-1)) (r-1))).card = _
    rw [card_product, Int.card_Icc, sq, show r-1+1- -(r-1) = 2*r-1 by omega]
  unfold denied
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add
  · apply le_trans card_image_le
    rw [card_product,card_range,shape]
  · apply le_trans card_image_le
    rw [card_range]

def label (i : ℕ) : ℤ := if i%2=0 then -((i/2:ℕ):ℤ) else ((i+1)/2:ℕ)

theorem index_label (i : ℕ) : priority (label i) - 1 = i := by
  unfold priority label
  split_ifs <;> omega

theorem label_index (z : ℤ) : label (priority z - 1) = z := by
  unfold priority label
  split_ifs <;> omega

lemma early_le (S : Finset ℤ) (z : ℤ) (h : ∀ x, priority x < priority z → x ∈ S) :
    priority z - 1 ≤ S.card := by
  have sub : (Finset.range (priority z - 1)).image label ⊆ S := by
    intro x hx
    obtain ⟨i,l,rfl⟩ := mem_image.mp hx
    apply h
    have := mem_range.mp l
    have := index_label i
    omega
  have hi : Function.Injective label := Function.LeftInverse.injective (g:=fun z => priority z - 1) index_label
  have w := card_le_card sub
  rwa [card_image_of_injective _ hi,card_range] at w


end Eight.Lead

namespace Eight.Lead

open Checked OMA.S_oeis_a358151

def cap (r : ℤ) : ℕ := count r * (2*r-1).toNat^2 + lastCount r

def Wide (F : FieldZ) (r : ℤ) :=
  ∀ p q, Conflict r p q → p ≠ start r → (cap r : ℤ) < |F p - F q|

lemma start_index (k : ℕ) : ix (start (k+1)) = (2*k+1)^2 := by
  have rad : radius (start (k+1)) = (k:ℤ)+1 := by simp only [radius,start];omega
  have off : offset (start (k+1)) (k+1) = 0 := by
    have u : (start (k+1)).1 = (k:ℤ)+1 ∧ -((k:ℤ)+1) < (start (k+1)).2 := by
      refine ⟨rfl,?_⟩
      simp only [start]
      linarith
    rw [offset,if_pos u]
    simp only [start];ring
  rw [ix]
  simp only [rad,off,if_neg (show (k:ℤ)+1 ≠ 0 by omega),Int.toNat_zero,add_zero]
  rw [show 2*((k:ℤ)+1).toNat-1=2*k+1 by omega]

lemma first_cell (k : ℕ) : spiralCell ((2*k+1)^2) = start (k+1) := by
  rw [← start_index,cell_ix]

lemma rank_diff {x y : ℤ} (h : priority x < priority y) :
    |x-y| ≤ ((priority y - 1 : ℕ):ℤ) := by
  simp only [priority,abs_eq_max_neg] at h ⊢
  split_ifs at * <;> omega

end Eight.Lead

namespace Eight.Lead

open Checked OMA.S_oeis_a358151

def spacing (a : ℕ → ℤ) (k : ℕ) :=
  let w := 2*k+1
  let n := w^2
  let B : ℤ := (((w+2)/3)*(n + if w%3=0 then 1 else 0) : ℕ)
  (∀ j : ℕ, 0<j → 3*j<w → ∀ i<n, B < |a (n+3*j)-a i|) ∧
  (w%3=0 → ∀ j : ℕ, 0<j → 3*j≤w → B < |a (n+w)-a (n+w+3*j)|)

lemma cap_value (k : ℕ) :
    cap (k+1) = ((2*k+1+2)/3)*((2*k+1)^2 + if (2*k+1)%3=0 then 1 else 0) := by
  simp only [cap,count,lastCount]
  rw [show (2*((k:ℤ)+1)-1).toNat = 2*k+1 by omega,
      show ((2*((k:ℤ)+1)+1)/3).toNat = (2*k+1+2)/3 by omega]
  split_ifs <;> first | exfalso; omega | ring

lemma locate_east (k : ℕ) (j : ℕ) (hi : j ≤ 2*k+1) :
    ix (((k:ℤ)+1), -(k:ℤ)+j) = (2*k+1)^2 + j := by
  have rad : radius ((k:ℤ)+1,-(k:ℤ)+j) = (k:ℤ)+1 := by
    simp only [radius];omega
  have off : offset ((k:ℤ)+1,-(k:ℤ)+j) (k+1) = j := by
    rw [offset,if_pos (by dsimp; exact ⟨rfl,by omega⟩)]
    dsimp;ring
  simp only [ix,rad,off,if_neg (show (k:ℤ)+1 ≠ 0 by omega),Int.toNat_natCast]
  rw [show 2*((k:ℤ)+1).toNat-1=2*k+1 by omega]

lemma locate_north (k : ℕ) (j : ℕ) (lo : 0<j) (hi : j ≤ 2*k+1) :
    ix (((k:ℤ)+1-j), (k:ℤ)+1) = (2*k+1)^2 + (2*k+1) + j := by
  have rad : radius (((k:ℤ)+1-j), (k:ℤ)+1) = (k:ℤ)+1 := by
    simp only [radius];omega
  have off : offset (((k:ℤ)+1-j), (k:ℤ)+1) (k+1) = 2*k+1+(j:ℤ) := by
    rw [offset,if_neg (by dsimp;omega), if_pos rfl]
    dsimp;ring
  simp only [ix,rad,off,if_neg (show (k:ℤ)+1 ≠ 0 by omega)]
  rw [show 2*((k:ℤ)+1).toNat-1=2*k+1 by omega]
  omega

lemma spaced_pairs {R k : ℕ} (hk : k < R) (F : FieldZ) (a : ℕ → ℤ)
    (link : ∀ i < (2*R+1)^2, F (spiralCell i) = a i)
    (h : spacing a k) : Wide F (k+1) := by
  have small : (2*k+1)^2+2*(2*k+1) < (2*R+1)^2 := by nlinarith
  have read (p : Site) (i : ℕ) (e : ix p = i) (hi : i < (2*R+1)^2) : F p = a i := by
    rw [← link i hi,← e,cell_ix]
  intro p q c ne
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  simp only [Conflict] at c
  obtain ⟨hx,res,c⟩ := c
  subst x
  rw [cap_value]
  rcases c with ⟨lo,hi,hb⟩|⟨corner,edge,lo,hi,m⟩
  · have nz : y ≠ 1-((k:ℤ)+1) := fun h => ne (by rw [h];rfl)
    let j := ((y+k)/3).toNat
    have lj : 0 < j := by dsimp [j];omega
    have hj : 3*j < 2*k+1 := by dsimp [j];omega
    have ip : ix ((k:ℤ)+1,y) = (2*k+1)^2+3*j := by
      rw [← locate_east k (3*j) hj.le]
      exact congrArg ix (Prod.ext rfl (by dsimp [j];omega))
    have iq : ix (u,v) < (2*k+1)^2 := (ix_box _ k).mpr (by simpa using hb)
    rw [read _ _ ip (by omega), read (u,v) _ rfl (by omega)]
    exact h.1 j lj hj _ iq
  · subst y v
    let j := ((k+1-u)/3).toNat
    have lj : 0 < j := by dsimp [j];omega
    have hj : 3*j ≤ 2*k+1 := by dsimp [j];omega
    have ip : ix ((k:ℤ)+1,(k:ℤ)+1) = (2*k+1)^2 + (2*k+1) := by
      rw [← locate_east k (2*k+1) le_rfl]
      exact congrArg ix (Prod.ext rfl (by dsimp;omega))
    have iq : ix (u,(k:ℤ)+1) = (2*k+1)^2+(2*k+1)+3*j := by
      rw [← locate_north k (3*j) (by omega) hj]
      exact congrArg ix (Prod.ext (by dsimp [j];omega) rfl)
    rw [read _ _ ip (by omega), read _ _ iq (by omega)]
    exact h.2 (by omega) j lj hj

end Eight.Lead

namespace Eight.Lead

open Checked OMA.S_oeis_a358151

def OptimalAt (R : ℕ) (a : ℕ → ℤ) := ∀ b : ℕ → ℤ, IsSumSpiral b →
  ∀ i < (2*R+1)^2, (∀ j < i, a j = b j) → priority (a i) ≤ priority (b i)

variable {F : FieldZ} {a : ℕ → ℤ} {R k : ℕ} {z : ℤ}

lemma finite_exclude (hk : k < R) (hf : Eqn F) (inj : Function.Injective F)
    (link : ∀ i < (2*R+1)^2, F (spiralCell i) = a i) (least : OptimalAt R a)
    (low : priority z < priority (a ((2*k+1)^2))) : z ∈ denied F (k+1) := by
  rw [mem_denied]
  by_contra e
  obtain ⟨G,hG,dG,keep,hz⟩ := admissible (r:=(k:ℤ)+1) (by omega) hf inj e
  have sm : (2*k+1)^2 < (2*R+1)^2 := by nlinarith
  have b := least _ (lower_grid hG dG) ((2*k+1)^2) sm (by
    intro i hi
    have u : Box ((k:ℤ)+1-1) (spiralCell i) := by
      rw [add_sub_cancel_right]
      exact (grid_facts.2 i k).mp hi
    exact (link i (hi.trans sm)).symm.trans (keep _ u).symm)
  simp only [first_cell,hz] at b
  exact low.not_ge b

lemma local_consequence (hk : k < R) (hf : Eqn F) (inj : Function.Injective F)
    (link : ∀ i < (2*R+1)^2, F (spiralCell i) = a i) (least : OptimalAt R a)
    (gap : spacing a k) (low : priority z < priority (a ((2*k+1)^2))) :
    ∃ i < (2*k+1)^2, a i = z := by
  have sm : (2*k+1)^2 < (2*R+1)^2 := by nlinarith
  have b : priority (a ((2*k+1)^2)) - 1 ≤ cap (k+1) :=
    (early_le (denied F (k+1)) _ (fun _ => finite_exclude hk hf inj link least)).trans
      (card_bound F _)
  obtain ⟨p,q,c,e⟩ := mem_denied.mp (finite_exclude hk hf inj link least low)
  by_cases hp : p = start (k+1)
  · rw [hp] at e
    have hb : Box k q := by
      rcases c.2.2 with t|t
      · simpa only [add_sub_cancel_right] using t.2.2
      · have bad := t.1
        rw [hp,start] at bad
        dsimp at bad
        omega
    have iq := (ix_box q k).mpr hb
    refine ⟨ix q, iq, ?_⟩
    rw [← link _ (iq.trans sm),cell_ix]
    linarith
  have wide := spaced_pairs hk F _ link gap p q c hp
  have atFirst := link _ sm
  rw [first_cell] at atFirst
  have diff : F p - F q = a ((2*k+1)^2) - z := by linarith
  rw [diff,abs_sub_comm] at wide
  exact False.elim (wide.not_ge ((rank_diff low).trans (Int.ofNat_le.mpr b)))

theorem finite_gap (R : ℕ) (t : Fin ((2*R+3)^2) → ℤ)
    (ht : Function.Injective t)
    (hs : ∀ i < (2*R+1)^2, val R t i = ∑ j ∈ near R i, val R t j)
    (best : ∀ u : Fin ((2*R+3)^2) → ℤ, Function.Injective u →
      (∀ i < (2*R+1)^2, val R u i = ∑ j ∈ near R i, val R u j) →
      ∀ n < (2*R+1)^2, (∀ i < n, val R t i = val R u i) →
        priority (val R t n) ≤ priority (val R u n))
    (k : ℕ) (hk : k < R) (space : spacing (val R t) k)
    (z : ℤ) (low : priority z < priority (val R t ((2*k+1)^2))) :
    ∃ i < (2*k+1)^2, val R t i = z := by
  obtain ⟨b,hb,h⟩ := backward R t ht hs
  obtain ⟨G,hG,dG,link⟩ := lift_grid hb
  refine local_consequence hk hG dG (fun i hi => (link i).trans (h i hi)) ?_ space low
  intro c hc n hn e
  let u := fun j : Fin ((2*R+3)^2) => c j.val
  have gu (i : ℕ) (hi : i < (2*R+1)^2) : val R u i = c i := dif_pos (clip R i hi)
  have f := forward R c hc
  rw [← gu n hn]
  exact best u f.1 f.2 n hn fun i hi => (e i hi).trans (gu _ (hi.trans hn)).symm

end Eight.Lead

theorem OMA.solution : OMA.R_oeis_a358151_R2_H2_R1.H1 := by
  intro r _ _ _ _ t ok best k hk space z low
  exact Eight.Lead.finite_gap r t ok.1 ok.2
    (fun u hu he => best u ⟨hu,he⟩) k hk space z low
