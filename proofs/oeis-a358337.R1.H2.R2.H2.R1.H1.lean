import OMAReductions.R_oeis_a358337_R1_H2_R2_H2_R1

-- Proof of oeis-a358337.R1.H2.R2.H2.R1.H1
-- Credit: @a458312
-- Reuses the extension mechanism from PR 356028 and wave/grid results
-- by @qadmium via LTS Wiki. Earlier density work by @evelyn-pearce3.

/-!
# Finite tests for a record in any of four diagonal directions

Call two cells tied if every solution vanishing on the window agrees
at the two cells. To check a pair of distinct tied cells, look at any
coordinate exceeding its cutoff. A wave starting at that level forces
the other cell to have the same level and parity. A wave starting one
level earlier would force equality of the sites, so the common level
is exactly one past the cutoff. This proves Tied.classify.

Apply a genuine wave for the edit. The truncated formula agrees with
it on all the tested pairs. Then clear all other collisions on a large
enough diamond and use the controlled completion there. For the size
bound each failing offset has a witness pair with one cell on one of
the two active lines. No such pair can witness two different offsets.
-/

open OMA.R_oeis_a358337_R1_H2_R2_H2_R1

namespace Axis
open OMA.S_oeis_a358337 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa15b797d1f5b4ca58f00239c8fefb0db5fcd759/reductions/oeis-a358337.R1.H2.R1.H2.R1.lean#L227-L247 (via LTS Wiki)
theorem integrate_pair (g : ℤ → ℤ) :
    ∃ f : ℤ → ℤ, ∀ x, f x + f (x+1) = g x := by
  let p : ℕ → ℤ := Nat.rec 0 (fun n a => g n - a)
  let q : ℕ → ℤ := Nat.rec 0 (fun n a => g (-((n:ℤ)+1)) - a)
  let f : ℤ → ℤ := fun z => if 0 ≤ z then p z.toNat else q (-z).toNat
  refine ⟨f, ?_⟩
  intro x
  by_cases hx : 0 ≤ x
  · have h : p (x.toNat+1) = g x.toNat - p x.toNat := rfl
    simp only [f, if_pos hx, if_pos (show 0 ≤ x+1 by omega),
      show (x+1).toNat = x.toNat+1 by omega, h, Int.toNat_of_nonneg hx]
    ring
  · have eq (z : ℤ) (hz : z ≤ 0) : f z = q (-z).toNat := by
      rcases hz.eq_or_lt with rfl | hlt
      · rfl
      exact if_neg (by omega)
    rw [eq x (by omega), eq (x+1) (by omega)]
    let i := (-(x+1)).toNat
    rw [show (-x).toNat = i + 1 by dsimp [i]; omega]
    change (g (-((i:ℤ)+1)) - q i) + q i = _
    rw [sub_add_cancel, show -((i:ℤ)+1) = x by dsimp [i]; omega]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa15b797d1f5b4ca58f00239c8fefb0db5fcd759/reductions/oeis-a358337.R1.H2.R1.H2.R1.lean#L249-L295 (via LTS Wiki)
theorem plane_wave (d : ℤ) :
    ∃ f : ℤ × ℤ → ℤ,
    (∀ x y, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) ∧
    (∀ x y, x+y < d → f (x,y) = 0) ∧
    (∀ x y, x+y = d → f (x,y) = if x%2 = 0 then 1 else -1) ∧
    (∀ x y, x+y = d+1 → f (x,y) = if x%2 = 0 then -x else x) := by
  choose I hI using integrate_pair
  let e : ℤ → ℤ := fun x => if x%2 = 0 then 1 else -1
  let v : ℤ → ℤ := fun x => if x%2 = 0 then -x else x
  let rows : ℕ → (ℤ → ℤ) × (ℤ → ℤ) :=
    Nat.rec (e,v) (fun _ a => (a.2, I (fun x => a.2 x - a.1 (x-1) - a.1 x)))
  let a (n : ℕ) := (rows n).1
  let F : ℤ → ℤ → ℤ := fun k x => if k < d then 0 else a (k-d).toNat x
  have lo {k : ℤ} (hk : k < d) (x : ℤ) : F k x = 0 := if_pos hk
  have first (x : ℤ) : F d x = e x := by simp [F]; rfl
  have next (x : ℤ) : F (d+1) x = v x := by simp [F]; rfl
  refine ⟨fun u => F (u.1+u.2) u.1, ?_, fun x y h => lo h x,
    fun x y h => by simpa only [h] using first x,
    fun x y h => by simpa only [h] using next x⟩
  intro x y
  simp only [show x-1+y=x+y-1 by ring, show x+1+y=x+y+1 by ring,
    show x+(y-1)=x+y-1 by ring, show x+(y+1)=x+y+1 by ring]
  generalize x+y=k
  by_cases h : k+1 < d
  · rw [lo (by omega), lo (by omega), lo h, lo (by omega), lo h]
    simp
  by_cases h₁ : k+1 = d
  · rw [lo (by omega), lo (by omega), lo (k := k-1) (by omega), h₁, first, first]
    unfold e
    split_ifs <;> omega
  by_cases h₂ : k = d
  · subst k
    rw [first, lo (by omega), next, lo (by omega), next]
    unfold e v
    split_ifs <;> omega
  let i := (k-d-1).toNat
  have hr : d < k := by omega
  have hh := hI (fun x => a (i+1) x - a i (x-1) - a i x) x
  have H (z : ℤ) : F (k+1) z =
      I (fun x => a (i+1) x - a i (x-1) - a i x) z := by
    simp only [F, if_neg (not_lt.mpr (by omega : d ≤ k+1)),
      show (k+1-d).toNat = i+2 by dsimp [i]; omega]
    rfl
  rw [H,H]
  simp only [F, if_neg (not_lt.mpr hr.le), if_neg (not_lt.mpr (by omega : d ≤ k-1)),
    show (k-d).toNat=i+1 by dsimp [i]; omega, show (k-1-d).toNat=i by dsimp [i]; omega]
  linarith

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

abbrev Site := ℤ × ℤ
abbrev FieldZ := Site → ℤ
def rho (p : Site) : ℤ := |p.1| + |p.2|

def Eqn (F : FieldZ) : Prop :=
  ∀ x y, F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)

def Anchor (r : ℤ) (p : Site) : Prop :=
  rho p ≤ r ∨ p = (r+2,0) ∨ p = (-(r+2),0)

def Free (r : ℤ) (F : FieldZ) : Prop :=
  Eqn F ∧ ∀ p, Anchor r p → F p = 0

def Locked (r : ℤ) (p q : Site) : Prop :=
  ∀ F, Free r F → F p = F q

def rx (p : Site) : Site := (-p.1,p.2)
def ry (p : Site) : Site := (p.1,-p.2)

variable {r : ℤ} {F G : FieldZ} {p q : Site}

lemma Eqn.plus (f : Eqn F) (g : Eqn G) (a : ℤ) : Eqn (fun u => F u + a*G u) := by
  intro x y
  dsimp only
  rw [f x y,g x y]
  ring

lemma Eqn.flipX (f : Eqn F) : Eqn (F ∘ rx) := by
  intro x y
  simp only [Function.comp_apply, rx, show -(x-1) = -x+1 by ring,
    show -(x+1) = -x-1 by ring]
  rw [f (-x) y]
  ring

lemma Eqn.flipY (f : Eqn F) : Eqn (F ∘ ry) := by
  intro x y
  simp only [Function.comp_apply, ry, show -(y-1) = -y+1 by ring,
    show -(y+1) = -y-1 by ring]
  rw [f x (-y)]
  ring

lemma Anchor.flipX (h : Anchor r p) : Anchor r (rx p) := by
  rcases h with h|rfl|rfl
  · exact Or.inl (by simpa [rho,rx] using h)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (by simp [rx]))

lemma Anchor.flipY (h : Anchor r p) : Anchor r (ry p) := by
  rcases h with h|rfl|rfl
  · exact Or.inl (by simpa [rho,ry] using h)
  · exact Or.inr (Or.inl (by simp [ry]))
  · exact Or.inr (Or.inr (by simp [ry]))

lemma Locked.symm (h : Locked r p q) : Locked r q p :=
  fun F f => (h F f).symm

lemma Locked.flipX (h : Locked r p q) : Locked r (rx p) (rx q) :=
  fun F f => h (F ∘ rx) ⟨f.1.flipX, fun _ ha => f.2 _ ha.flipX⟩

lemma Locked.flipY (h : Locked r p q) : Locked r (ry p) (ry q) :=
  fun F f => h (F ∘ ry) ⟨f.1.flipY, fun _ ha => f.2 _ ha.flipY⟩

/-- It suffices to classify the first of a locked pair in one quadrant. -/
lemma fold_quadrant {P : Site → Site → Prop}
    (fx : ∀ a b, P (rx a) (rx b) → P a b)
    (fy : ∀ a b, P (ry a) (ry b) → P a b)
    (h : ∀ a b, Locked r a b → 0 ≤ a.1 → 0 ≤ a.2 → P a b)
    (l : Locked r p q) : P p q := by
  have t (a b) (hab : Locked r a b) (ha : 0 ≤ a.1) : P a b := by
    rcases le_total 0 a.2 with he|he
    · exact h a b hab ha he
    exact fy a b (h _ _ hab.flipY ha (neg_nonneg.mpr he))
  rcases le_total 0 p.1 with he|he
  · exact t p q l he
  exact fx p q (t _ _ l.flipX (neg_nonneg.mpr he))

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

variable {R : ℤ} {p q : Site}

def signX (x : ℤ) := if x % 2 = 0 then (1:ℤ) else -1

/-- A wave one layer outside the pins. -/
lemma outer_wave (hR : 2 ≤ R) :
    ∃ F, Free (R-2) F ∧ (∀ x y, x+y < R+1 → F (x,y) = 0) ∧
      ∀ x y, x+y = R+1 → F (x,y) = signX x := by
  obtain ⟨f,eqn,lo,onf,-⟩ := plane_wave (R+1)
  refine ⟨f,⟨eqn,?_⟩,lo,onf⟩
  rintro ⟨x,y⟩ h
  apply lo
  simp only [Anchor, rho, Prod.mk.injEq, abs_eq_max_neg] at h
  omega

/-- Antisymmetry across the pin axis makes the wave zero at both pins. -/
lemma odd_wave (R : ℤ) :
    ∃ F, Free (R-2) F ∧
      (∀ x y, x+y < R → x-y < R → F (x,y) = 0) ∧
      (∀ x y, x+y = R → 0 < y → F (x,y) = signX x) ∧
      ∀ x y, x+y = R+1 → 0 < y → F (x,y) = if x%2 = 0 then -x else x := by
  obtain ⟨f,h,lo,onf,top⟩ := plane_wave R
  change Eqn f at h
  let F : FieldZ := fun p => f p + (-1)*(f ∘ ry) p
  have far (x y : ℤ) (lt : x-y < R) : F (x,y) = f (x,y) := by
    simp [F,ry,lo x (-y) (by omega)]
  refine ⟨F, ⟨h.plus h.flipY (-1),?_⟩,?_,?_,?_⟩
  · intro p hp
    rcases hp with h|rfl|rfl
    · simp only [rho,abs_eq_max_neg] at h
      rw [show p = (p.1,p.2) from rfl, far _ _ (by omega), lo _ _ (by omega)]
    · simp [F,ry]
    · simp [F,ry]
  · intro x y he hy
    rw [far _ _ hy,lo _ _ he]
  · intro x y he hy
    rw [far _ _ (by omega)]
    exact onf _ _ he
  intro x y he hy
  rw [far _ _ (by omega),top _ _ he]

/-- On the positive face the signed coefficient is the height above
the axis. This kills the east pin without losing injectivity there. -/
lemma height_wave (hR : 2 ≤ R) :
    ∃ F, Free (R-2) F ∧
      (∀ x y, x+y < R-1 → F (x,y) = 0) ∧
      (∀ x y, x+y = R-1 → F (x,y) = signX x) ∧
      ∀ x y, x+y = R → F (x,y) = if x%2 = 0 then y else -y := by
  obtain ⟨f,h,lo,onf,top⟩ := plane_wave (R-1)
  obtain ⟨g,k,low,ong,-⟩ := plane_wave R
  change Eqn f at h
  change Eqn g at k
  let F : FieldZ := fun p => f p + R*g p
  have below (x y : ℤ) (e : x+y < R-1) : F (x,y) = 0 := by
    simp only [F,lo _ _ e,low x y (by omega),mul_zero,add_zero]
  have atR (x y : ℤ) (e : x+y = R) :
      F (x,y) = if x%2 = 0 then y else -y := by
    simp only [F,top x y (by omega),ong x y e]
    split <;> simp only [mul_one,mul_neg] <;> omega
  refine ⟨F,⟨h.plus k R,?_⟩,below,?_,atR⟩
  · intro p hp
    rcases hp with d|rfl|rfl
    · simp only [rho,abs_eq_max_neg] at d
      exact below _ _ (by omega)
    · rw [atR _ _ (by omega)]
      split <;> simp
    · exact below _ _ (by omega)
  intro x y e
  simp only [F,signX,onf _ _ e,low x y (by omega),mul_zero,add_zero]

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

variable {R : ℤ} {p q : Site}

lemma sign_ne (x : ℤ) : signX x ≠ 0 := by
  unfold signX
  split <;> decide

/-- The extra outer shell must already be injective to permit another
extension. An outermost point can be separated from every other point. -/
lemma outer_quadrant (hR : 2 ≤ R) {x y u v : ℤ}
    (l : Locked (R-2) (x,y) (u,v))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (a : x+y = R+1)
    (b : |u|+|v| ≤ R+1) : (x,y) = (u,v) := by
  simp only [abs_eq_max_neg] at b
  obtain ⟨F,hF,lo,hi⟩ := outer_wave hR
  have t := l F hF
  rw [hi x y a] at t
  have c : u+v = R+1 := by
    by_contra he
    rw [lo u v (by omega)] at t
    exact sign_ne x t
  have hu : 0 ≤ u := by omega
  have hv : 0 ≤ v := by omega
  have r := l.flipY F hF
  change F (x,-y) = F (u,-v) at r
  rcases hy.eq_or_lt with h|h
  · have z : v = 0 := by
      by_contra h'
      rw [hi x (-y) (by omega),lo u (-v) (by omega)] at r
      exact sign_ne x r
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  have h' : 0 < v := by
    by_contra he
    rw [lo x (-y) (by omega),hi u (-v) (by omega)] at r
    exact sign_ne u r.symm
  obtain ⟨G,hG,-,-,endrow⟩ := odd_wave R
  have e := l G hG
  rw [endrow _ _ a h,endrow _ _ c h'] at e
  have eq : x=u := by split_ifs at e <;> omega
  exact Prod.ext eq (by dsimp;omega)

/-- A site on the pinned shell away from both pins is unconstrained. -/
lemma face_quadrant (hR : 2 ≤ R) {x y u v : ℤ}
    (l : Locked (R-2) (x,y) (u,v))
    (hy : 0 < y) (a : x+y = R)
    (b : |u|+|v| ≤ R) : (x,y) = (u,v) := by
  simp only [abs_eq_max_neg] at b
  obtain ⟨F,hF,lo,onf,-⟩ := odd_wave R
  have t := l F hF
  rw [onf _ _ a hy] at t
  obtain ⟨G,hG,low,-,atR⟩ := height_wave hR
  have s := l G hG
  rw [atR _ _ a] at s
  have lim : R-1 ≤ u+v := by
    by_contra! h
    rw [low _ _ h] at s
    split at s <;> omega
  have c : u+v = R := by
    by_contra he
    rw [lo u v (by omega) (by omega)] at t
    exact sign_ne x t
  rw [atR _ _ c] at s
  have eq : y=v := by split_ifs at s <;> omega
  exact Prod.ext (by dsimp;omega) eq

lemma inner_quadrant (hR : 2 ≤ R) {x y : ℤ}
    (l : Locked (R-2) (x,y) q) (a : x+y = R-1)
    (hq : Anchor (R-2) q) : False := by
  obtain ⟨G,hG,-,atF,-⟩ := height_wave hR
  have e := l G hG
  rw [atF x y a,hG.2 q hq] at e
  exact sign_ne x e

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

variable {R : ℤ} {p q : Site}

lemma Locked.outer (hR : 2 ≤ R) (l : Locked (R-2) p q)
    (hp : rho p = R+1) (hq : rho q ≤ R+1) : p = q := by
  refine fold_quadrant (r:=R-2)
    (P:=fun a b => rho a = R+1 → rho b ≤ R+1 → a=b) ?_ ?_ ?_ l hp hq
  · intro a b f ha hb
    have e := f (by simpa [rx,rho] using ha) (by simpa [rx,rho] using hb)
    simpa [rx] using congrArg rx e
  · intro a b f ha hb
    have e := f (by simpa [ry,rho] using ha) (by simpa [ry,rho] using hb)
    simpa [ry] using congrArg ry e
  intro a b k x y ha hb
  simp only [rho,abs_of_nonneg x,abs_of_nonneg y] at ha
  exact outer_quadrant hR k x y ha hb

lemma Locked.inside (hR : 2 ≤ R) (l : Locked (R-2) p q)
    (hp : rho p ≤ R) (hq : rho q ≤ R) (ne : p ≠ q) :
    Anchor (R-2) p ∨ (rho p < R ∧ ¬ Anchor (R-2) q) := by
  refine fold_quadrant (r:=R-2)
    (P:=fun a b => rho a ≤ R → rho b ≤ R → a ≠ b →
      Anchor (R-2) a ∨ (rho a < R ∧ ¬ Anchor (R-2) b)) ?_ ?_ ?_ l hp hq ne
  · intro a b f ha hb e
    rcases f (by simpa [rho,rx] using ha) (by simpa [rho,rx] using hb)
      (fun he => e (by simpa [rx] using congrArg rx he)) with fixed|⟨lt,no⟩
    · exact Or.inl (by simpa [rx] using fixed.flipX)
    exact Or.inr ⟨by simpa [rho,rx] using lt, fun hit => no hit.flipX⟩
  · intro a b f ha hb e
    rcases f (by simpa [rho,ry] using ha) (by simpa [rho,ry] using hb)
      (fun he => e (by simpa [ry] using congrArg ry he)) with fixed|⟨lt,no⟩
    · exact Or.inl (by simpa [ry] using fixed.flipY)
    exact Or.inr ⟨by simpa [rho,ry] using lt, fun hit => no hit.flipY⟩
  intro a b k x y ha hb e
  by_cases low : rho a ≤ R-2
  · exact Or.inl (Or.inl low)
  have f : rho a = a.1+a.2 := by simp only [rho,abs_of_nonneg x,abs_of_nonneg y]
  by_cases mid : rho a = R-1
  · exact Or.inr ⟨by omega,inner_quadrant hR k (by omega)⟩
  rcases y.eq_or_lt with z|z
  · exact Or.inl (Or.inr (Or.inl (Prod.ext (by dsimp;omega) z.symm)))
  exact (e (face_quadrant hR k z (by omega) hb)).elim

/-- Coincidences impervious to all permitted perturbations are of two
kinds. Both sites were prescribed, or both lie on an already checked part. -/
theorem Locked.classify (hR : 2 ≤ R) (l : Locked (R-2) p q)
    (hp : rho p ≤ R+1) (hq : rho q ≤ R+1) (ne : p ≠ q) :
    (Anchor (R-2) p ∧ Anchor (R-2) q) ∨ (rho p < R ∧ rho q < R) := by
  have a : rho p ≤ R := by
    by_contra! h
    exact ne (l.outer hR (by omega) hq)
  have b : rho q ≤ R := by
    by_contra! h
    exact ne (l.symm.outer hR (by omega) hp).symm
  rcases l.inside hR a b ne with u|⟨u,v⟩
  · rcases l.symm.inside hR b a ne.symm with w|⟨_,w⟩
    · exact Or.inl ⟨u,w⟩
    exact (w u).elim
  exact Or.inr ⟨u,((l.symm.inside hR b a ne.symm).resolve_left v).1⟩

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

open Finset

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
lemma perturb (r : ℤ) (A : FieldZ) (S : Finset (Site × Site))
    (ok : ∀ e ∈ S, Locked r e.1 e.2 → A e.1 ≠ A e.2) :
    ∃ G : FieldZ, Free r G ∧ ∀ e ∈ S, A e.1 + G e.1 ≠ A e.2 + G e.2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,⟨?_,fun _ _ => rfl⟩,by simp⟩
    intro x y
    simp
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

noncomputable def siteList (d : ℤ) : Finset Site :=
  ((Finset.Icc (-d) d).product (Finset.Icc (-d) d)).filter fun a => rho a ≤ d

lemma mem_ball {d : ℤ} {p : Site} : p ∈ siteList d ↔ rho p ≤ d := by
  unfold siteList
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  intro h
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_,Finset.mem_Icc.mpr ?_⟩,h⟩ <;>
    simp only [rho,abs_eq_max_neg] at h <;> omega

def Distinct (d : ℤ) (F : FieldZ) : Prop :=
  ∀ p q, rho p ≤ d → rho q ≤ d → F p = F q → p = q

theorem clear (r d : ℤ) (F : FieldZ) (hF : Eqn F)
    (ok : ∀ p q, rho p ≤ d → rho q ≤ d → p ≠ q → Locked r p q → F p ≠ F q) :
    ∃ G : FieldZ, Eqn G ∧ Distinct d G ∧ ∀ p, Anchor r p → G p = F p := by
  let S := (siteList d ×ˢ siteList d).filter fun t => t.1 ≠ t.2
  obtain ⟨H,hH,avoid⟩ := perturb r F S (by
    intro e he
    obtain ⟨m,ne⟩ := mem_filter.mp he
    obtain ⟨a,b⟩ := mem_product.mp m
    exact ok _ _ (mem_ball.mp a) (mem_ball.mp b) ne)
  refine ⟨fun p => F p + 1*H p,hF.plus hH.1 1,?_,?_⟩
  · intro p q hp hq he
    by_contra ne
    apply avoid (p,q) (mem_filter.mpr ⟨mem_product.mpr ⟨mem_ball.mpr hp,mem_ball.mpr hq⟩,ne⟩)
    simpa only [one_mul] using he
  intro p hp
  simp only [hH.2 p hp,mul_zero,add_zero]

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

variable {r R z w : ℤ} {F : FieldZ}

def Ready (r : ℤ) (A : FieldZ) := Eqn A ∧ Distinct (r+1) A
def Fresh (r : ℤ) (A : FieldZ) (x : ℤ) := ∀ p, rho p ≤ r → A p ≠ x
def Keeps (r : ℤ) (A B : FieldZ) := ∀ p, rho p ≤ r → B p = A p

/-- Two independent integer coefficients prescribe both axial values. -/
lemma prepare (hr : 0 ≤ r) (f : Eqn F) (z w : ℤ) :
    ∃ B, Eqn B ∧ Keeps (r+1) F B ∧ B (r+2,0) = z ∧ B (-(r+2),0) = w := by
  obtain ⟨H,e,low,top,-⟩ := plane_wave (r+2)
  change Eqn H at e
  let a := (z-F (r+2,0))*signX (r+2)
  let b := (w-F (-(r+2),0))*signX (r+2)
  let B : FieldZ := fun p => F p+a*H p+b*(H ∘ rx) p
  refine ⟨B,(f.plus e a).plus e.flipX b,?_,?_,?_⟩
  · rintro ⟨x,y⟩ h
    simp only [rho,abs_eq_max_neg] at h
    simp only [B, Function.comp_apply, rx,low x y (by omega),low (-x) y (by omega),
      mul_zero,add_zero]
  · simp only [B,a,signX,Function.comp_apply,rx,low (-(r+2)) 0 (by omega),
      top (r+2) 0 (by omega)]
    split <;> ring
  simp only [B,b,signX,Function.comp_apply,rx,neg_neg,low (-(r+2)) 0 (by omega),
    top (r+2) 0 (by omega)]
  split <;> ring

lemma assigned {B : FieldZ} (ne : z ≠ w)
    (fz : Fresh r F z) (fw : Fresh r F w) (good : Ready r F)
    (k : Keeps (r+1) F B) (a : B (r+2,0) = z) (b : B (-(r+2),0) = w)
    {p q : Site} (u : Anchor r p) (v : Anchor r q) (e : B p = B q) : p = q := by
  rcases u with h|rfl|rfl <;> rcases v with l|rfl|rfl
  · rw [k p (by omega),k q (by omega)] at e
    exact good.2 p q (by omega) (by omega) e
  · rw [k p (by omega),a] at e
    exact (fz p h e).elim
  · rw [k p (by omega),b] at e
    exact (fw p h e).elim
  · rw [k q (by omega),a] at e
    exact (fz q l e.symm).elim
  · rfl
  · rw [a,b] at e
    exact (ne e).elim
  · rw [k q (by omega),b] at e
    exact (fw q l e.symm).elim
  · rw [b,a] at e
    exact (ne e.symm).elim
  rfl

/-- Keep the diamond of radius r and put z and w exactly two layers out.
The extra layer in Ready is verified again for the next application. -/
theorem pin_pair (hr : 0 ≤ r) (good : Ready r F)
    (ne : z ≠ w) (fz : Fresh r F z) (fw : Fresh r F w) :
    ∃ G, Ready (r+2) G ∧ Keeps r F G ∧
      G (r+2,0) = z ∧ G (-(r+2),0) = w := by
  obtain ⟨B,bEq,k,a,b⟩ := prepare hr good.1 z w
  have locked (p q : Site) (hp : rho p ≤ r+2+1) (hq : rho q ≤ r+2+1) (d : p ≠ q)
      (l : Locked r p q) : B p ≠ B q := by
    have e : Locked (r+2-2) p q := by simpa using l
    intro same
    apply d
    rcases e.classify (R:=r+2) (by omega) hp hq d with ⟨u,v⟩|⟨u,v⟩
    · exact assigned ne fz fw good k a b (by simpa using u) (by simpa using v) same
    rw [k p (by omega),k q (by omega)] at same
    exact good.2 p q (by omega) (by omega) same
  obtain ⟨G,eqn,inj,eq⟩ := clear r (r+2+1) B bEq locked
  exact ⟨G,⟨eqn,inj⟩,fun p h => (eq p (Or.inl h)).trans (k p (by omega)),
    (eq _ (Or.inr (Or.inl rfl))).trans a, (eq _ (Or.inr (Or.inr rfl))).trans b⟩

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

variable {r z w : ℤ} {F G : FieldZ}

def Reached (r : ℤ) (F : FieldZ) (z : ℤ) := ∃ p, rho p ≤ r ∧ F p = z

lemma reserve (r : ℤ) (F : FieldZ) (z w : ℤ) (ne : z ≠ w) :
    ∃ t, Fresh r F t ∧ t ≠ w ∧ (t = z ∨ Reached r F z) := by
  by_cases h : Fresh r F z
  · exact ⟨z,h,ne,Or.inl rfl⟩
  unfold Fresh at h
  push Not at h
  obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset (insert w ((siteList r).image F))
  have a : u ≠ w := fun e => hu (Finset.mem_insert.mpr (Or.inl e))
  refine ⟨u,?_,a,Or.inr h⟩
  intro p hp e
  exact hu (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨p,mem_ball.mpr hp,e⟩)))

lemma Keeps.retain (k : Keeps r F G) (h : Reached r F z) : Reached (r+2) G z := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,by omega,(k p hp).trans e⟩

/-- Two fresh requests can be met at once. If either has been served,
use any other fresh value for its pin and keep the original occurrence. -/
theorem cover_pair (hr : 0 ≤ r) (good : Ready r F) (ne : z ≠ w) :
    ∃ G, Ready (r+2) G ∧ Keeps r F G ∧ Reached (r+2) G z ∧ Reached (r+2) G w := by
  obtain ⟨u,fu,uw,zu⟩ := reserve r F z w ne
  obtain ⟨v,fv,vu,wv⟩ := reserve r F w u uw.symm
  obtain ⟨G,hG,k,a,b⟩ := pin_pair hr good vu.symm fu fv
  refine ⟨G,hG,k,?_,?_⟩
  · rcases zu with e|e
    · exact ⟨_,by simp only [rho,abs_eq_max_neg];omega,a.trans e⟩
    exact k.retain e
  rcases wv with e|e
  · exact ⟨_,by simp only [rho,abs_eq_max_neg];omega,b.trans e⟩
  exact k.retain e

def radius (r : ℤ) (n : ℕ) := r+2*(n:ℤ)

def Chain (r : ℤ) (A : ℕ → FieldZ) : Prop :=
  (∀ n, Ready (radius r n) (A n)) ∧
  ∀ n : ℕ, Keeps (radius r n) (A n) (A (n+1)) ∧
    Reached (radius r (n+1)) (A (n+1)) n ∧
    Reached (radius r (n+1)) (A (n+1)) (-((n:ℤ)+1))

lemma radius_succ (r : ℤ) (n : ℕ) : radius r (n+1) = radius r n + 2 := by
  unfold radius
  omega

lemma extend_chain (hr : 0 ≤ r) (good : Ready r F) :
    ∃ A, Chain r A ∧ A 0 = F := by
  let L (n : ℕ) := {B : FieldZ // Ready (radius r n) B}
  have next (n : ℕ) (u : L n) : ∃ v : L (n+1),
      Keeps (radius r n) u.val v.val ∧ Reached (radius r (n+1)) v.val n ∧
      Reached (radius r (n+1)) v.val (-((n:ℤ)+1)) := by
    obtain ⟨G,hG,l,hp,hn⟩ := cover_pair (by unfold radius;omega : 0 ≤ radius r n)
      u.property (by omega : (n:ℤ) ≠ -((n:ℤ)+1))
    rw [← radius_succ] at hG hp hn
    exact ⟨⟨G,hG⟩,l,hp,hn⟩
  choose T hT using next
  let B : (n : ℕ) → L n := Nat.rec (motive:=L) ⟨F,by simpa [radius] using good⟩ T
  exact ⟨fun n => (B n).val,⟨fun n => (B n).property,fun n => hT n (B n)⟩,rfl⟩

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

variable {r : ℤ} {F : FieldZ} {A : ℕ → FieldZ} {p q : Site}

def limit (A : ℕ → FieldZ) (p : Site) := A (rho p).toNat p

lemma Chain.frozen (h : Chain r A) {m n : ℕ} (hm : rho p ≤ radius r m)
    (mn : m ≤ n) : A n p = A m p := by
  induction n, mn using Nat.le_induction with
  | base => rfl
  | succ j hj hprev =>
    exact ((h.2 j).1 p (by unfold radius at hm ⊢;omega)).trans hprev

lemma Chain.stable (h : Chain r A) (hr : 0 ≤ r) {n : ℕ}
    (hp : rho p ≤ radius r n) : limit A p = A n p := by
  rcases le_total n (rho p).toNat with le|le
  · exact h.frozen hp le
  exact (h.frozen (by unfold radius;omega : rho p ≤ radius r (rho p).toNat) le).symm

lemma Chain.equalities (h : Chain r A) (hr : 0 ≤ r) : Eqn (limit A) := by
  intro x y
  let n := (|x|+|y|+1).toNat
  have rep (p : Site) (b : rho p ≤ |x|+|y|+1) : limit A p = A n p :=
    h.stable hr (by unfold radius n;omega)
  rw [rep (x,y) (by simp only [rho,abs_eq_max_neg];omega),
    rep (x-1,y) (by simp only [rho,abs_eq_max_neg];omega),
    rep (x+1,y) (by simp only [rho,abs_eq_max_neg];omega),
    rep (x,y-1) (by simp only [rho,abs_eq_max_neg];omega),
    rep (x,y+1) (by simp only [rho,abs_eq_max_neg];omega)]
  exact (h.1 n).1 x y

lemma Chain.injective (h : Chain r A) (hr : 0 ≤ r) : Function.Injective (limit A) := by
  intro p q eq
  let n := (rho p).toNat + (rho q).toNat
  have a : rho p ≤ radius r n := by unfold radius n;omega
  have b : rho q ≤ radius r n := by unfold radius n;omega
  rw [h.stable hr a,h.stable hr b] at eq
  exact (h.1 n).2 p q (by omega) (by omega) eq

lemma Chain.all (h : Chain r A) (hr : 0 ≤ r) (y : ℤ) :
    Reached (r+2*|y|+2) (limit A) y := by
  rcases le_or_gt 0 y with lo|lo
  · obtain ⟨p,hp,e⟩ := (h.2 y.toNat).2.1
    refine ⟨p,?_,(h.stable hr hp).trans (e.trans (Int.toNat_of_nonneg lo))⟩
    rw [abs_of_nonneg lo]
    unfold radius at hp
    omega
  obtain ⟨p,hp,e⟩ := (h.2 (-y-1).toNat).2.2
  refine ⟨p,?_,(h.stable hr hp).trans (e.trans (by omega))⟩
  rw [abs_of_neg lo]
  unfold radius at hp
  omega

theorem finish (hr : 0 ≤ r) (good : Ready r F) :
    ∃ B, Eqn B ∧ Function.Injective B ∧ Keeps r F B ∧
      ∀ y, Reached (r+2*|y|+2) B y := by
  obtain ⟨A,h,h0⟩ := extend_chain hr good
  refine ⟨limit A,h.equalities hr,h.injective hr,?_,h.all hr⟩
  intro p hp
  rw [← h0]
  exact h.stable hr (by simpa [radius] using hp)

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

theorem lower_grid {F : FieldZ} (h : Eqn F) (inj : Function.Injective F) :
    IsSumSpiral (fun i => F (spiralCell i)) := by
  refine ⟨inj.comp grid_facts.1.1,?_⟩
  intro i
  let x := (spiralCell i).1
  let y := (spiralCell i).2
  let T : Finset Site := {(x-1,y),(x+1,y),(x,y-1),(x,y+1)}
  let S := T.preimage spiralCell grid_facts.1.1.injOn
  have hs (j : ℕ) : j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i) := by
    rw [Finset.mem_preimage]
    simp only [T,x,y,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff,Adjacent,abs_eq_max_neg]
    omega
  refine ⟨S,hs,?_⟩
  exact (h x y).trans (sum_neighbors F i S hs).symm

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

abbrev Dir := Bool × Bool
abbrev Levels := Dir → ℤ

def flip (d : Dir) (p : Site) : Site :=
  (if d.1 then -p.1 else p.1, if d.2 then -p.2 else p.2)

def lvl (d : Dir) (p : Site) := (flip d p).1 + (flip d p).2

def InBox (w : Levels) (p : Site) : Prop := ∀ d, lvl d p ≤ w d

def InBand (w : Levels) (p q : Site) : Prop :=
  ∀ d, (lvl d p ≤ w d ∧ lvl d q ≤ w d) ∨
    (lvl d p = w d + 1 ∧ lvl d q = w d + 1 ∧ p.1%2 = q.1%2)

def Clean (w : Levels) (F : FieldZ) : Prop :=
  ∀ p q, InBand w p q → F p = F q → p = q

def Flat (w : Levels) (F : FieldZ) : Prop :=
  Eqn F ∧ ∀ p, InBox w p → F p = 0

def Tied (w : Levels) (p q : Site) : Prop :=
  ∀ F, Flat w F → F p = F q

def mask (d : Dir) (b : ℤ) (p : Site) : ℤ :=
  if lvl d p = b then signX (flip d p).1
  else if lvl d p = b+1 then -(flip d p).1 * signX (flip d p).1
  else 0

variable {F G : FieldZ} {w : Levels} {p q : Site} {d : Dir} {r : ℤ}

lemma Eqn.flip (h : Eqn F) (e : Dir) : Eqn (F ∘ Axis.flip e) := by
  rcases e with ⟨a,b⟩
  cases a <;> cases b
  · exact h
  · exact h.flipY
  · exact h.flipX
  exact h.flipX.flipY

lemma lvl_le (d : Dir) (p : Site) : lvl d p ≤ rho p := by
  simp only [rho,lvl,flip,abs_eq_max_neg]
  split_ifs <;> omega

lemma rho_le_of_lvls (h : ∀ d, lvl d p ≤ r) : rho p ≤ r := by
  have a := h (false,false)
  have b := h (false,true)
  have c := h (true,false)
  have e := h (true,true)
  simp only [lvl,flip,Bool.false_eq_true,if_false,if_true,rho,abs_eq_max_neg] at a b c e ⊢
  omega

lemma InBox.bound (h : InBox w p) (b : ∀ e, w e ≤ r) : rho p ≤ r :=
  rho_le_of_lvls fun e => (h e).trans (b e)

lemma InBand.bounds (h : InBand w p q) (b : ∀ e, w e ≤ r) :
    rho p ≤ r+1 ∧ rho q ≤ r+1 := by
  constructor <;> apply rho_le_of_lvls <;> intro e <;> have := b e <;>
    rcases h e with u|u <;> omega

lemma oriented_wave (d : Dir) (b : ℤ) :
    ∃ W, Eqn W ∧ ∀ p, lvl d p ≤ b+1 → W p = mask d b p := by
  obtain ⟨F,h,low,top,next⟩ := plane_wave b
  change Eqn F at h
  refine ⟨F ∘ flip d,h.flip d,?_⟩
  intro p hp
  rw [Function.comp_apply,mask]
  split
  · rename_i e
    exact top _ _ e
  split
  · rename_i e
    refine (next (flip d p).1 (flip d p).2 e).trans ?_
    unfold signX
    generalize (flip d p).1 = x
    split <;> ring
  exact low _ _ (by change lvl d p < b;omega)

lemma Tied.symm (h : Tied w p q) : Tied w q p :=
  fun W free => (h W free).symm

lemma Tied.test (h : Tied w p q) (b : ℤ) (strict : w d < b)
    (hp : lvl d p ≤ b+1) (hq : lvl d q ≤ b+1) :
    mask d b p = mask d b q := by
  obtain ⟨W,f,k⟩ := oriented_wave d b
  have g : Flat w W := by
    refine ⟨f,?_⟩
    intro x hx
    have := hx d
    rw [k x (by omega),mask,if_neg (by omega),if_neg (by omega)]
  exact (k p hp).symm.trans ((h _ g).trans (k q hq))

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

variable {w : Levels} {p q : Site} {d : Dir}

lemma flip_flip (d : Dir) (p : Site) : flip d (flip d p) = p := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> simp [flip]

lemma flip_parity (d : Dir) (p : Site) : (flip d p).1%2 = p.1%2 := by
  simp only [flip]
  split <;> omega

lemma Tied.le (h : Tied w p q) (out : w d < lvl d p) :
    lvl d p ≤ lvl d q := by
  by_contra! less
  have t := h.test (d:=d) (lvl d p) out (by omega) (by omega)
  rw [mask,mask,if_pos rfl,if_neg (by omega),if_neg (by omega)] at t
  exact sign_ne _ t

lemma Tied.front (h : Tied w p q) (out : w d < lvl d p) :
    lvl d p = lvl d q ∧ signX (flip d p).1 = signX (flip d q).1 := by
  have le := h.le out
  have eq := le.antisymm (h.symm.le (lt_of_lt_of_le out le))
  have t := h.test (d:=d) (lvl d p) out (by omega) (by omega)
  rw [mask,mask,if_pos rfl,if_pos eq.symm] at t
  exact ⟨eq,t⟩

lemma Tied.near (h : Tied w p q) (ne : p ≠ q) (out : w d < lvl d p) :
    lvl d p = w d + 1 ∧ lvl d q = w d + 1 ∧ p.1%2 = q.1%2 := by
  obtain ⟨eq,sg⟩ := h.front out
  have one : lvl d p = w d + 1 := by
    by_contra far
    have t := h.test (d:=d) (lvl d p - 1) (by omega) (by omega) (by omega)
    rw [mask,mask,if_neg (by omega),if_pos (by omega),
      if_neg (by omega),if_pos (by omega),sg] at t
    have xx := neg_injective (mul_right_cancel₀ (sign_ne _) t)
    have yy : (flip d p).2 = (flip d q).2 := by unfold lvl at eq;omega
    exact ne (by simpa only [flip_flip] using congrArg (flip d) (Prod.ext xx yy :
      flip d p = flip d q))
  refine ⟨one,eq.symm.trans one,?_⟩
  unfold signX at sg
  rw [flip_parity,flip_parity] at sg
  split_ifs at sg <;> omega

theorem Tied.classify (h : Tied w p q) (ne : p ≠ q) : InBand w p q := by
  intro d
  by_cases out : w d < lvl d p
  · exact Or.inr (h.near ne out)
  by_cases out' : w d < lvl d q
  · have := h.symm.le out'
    omega
  exact Or.inl ⟨le_of_not_gt out,le_of_not_gt out'⟩

/-- On every tested pair the truncated mask is the actual wave. -/
lemma InBand.cap (h : InBand w p q) (d : Dir) :
    lvl d p ≤ w d+1 ∧ lvl d q ≤ w d+1 := by
  rcases h d with e|e <;> omega

end Axis

namespace Axis
open OMA.S_oeis_a358337 Finset

/-- Add one wave at a time. A large coefficient preserves all the
previously checked inequalities, irrespective of the signs. -/
lemma boxPerturb (r : Levels) (A : FieldZ) (S : Finset (Site × Site))
    (ok : ∀ e ∈ S, Tied r e.1 e.2 → A e.1 ≠ A e.2) :
    ∃ G : FieldZ, Flat r G ∧ ∀ e ∈ S, A e.1 + G e.1 ≠ A e.2 + G e.2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,⟨?_,fun _ _ => rfl⟩,by simp⟩
    intro x y
    simp
  | @insert e S _ ih =>
    obtain ⟨G,free,prev⟩ := ih (fun f hf => ok f (mem_insert_of_mem hf))
    by_cases ne : A e.1 + G e.1 ≠ A e.2 + G e.2
    · refine ⟨G,free,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|u
      · exact ne
      exact prev i u
    have unlocked : ¬ Tied r e.1 e.2 := by
      intro locked
      apply ne
      rw [locked G free]
      exact fun he => ok e (mem_insert_self ..) locked (add_right_cancel he)
    unfold Tied at unlocked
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

theorem boxClear (r : Levels) (d : ℤ) (F : FieldZ) (hF : Eqn F)
    (ok : ∀ p q, rho p ≤ d → rho q ≤ d → p ≠ q → Tied r p q → F p ≠ F q) :
    ∃ G : FieldZ, Eqn G ∧ Distinct d G ∧ ∀ p, InBox r p → G p = F p := by
  let S := (siteList d ×ˢ siteList d).filter fun t => t.1 ≠ t.2
  obtain ⟨H,hH,avoid⟩ := boxPerturb r F S (by
    intro e he
    obtain ⟨m,ne⟩ := mem_filter.mp he
    obtain ⟨a,b⟩ := mem_product.mp m
    exact ok _ _ (mem_ball.mp a) (mem_ball.mp b) ne)
  refine ⟨fun p => F p + 1*H p,hF.plus hH.1 1,?_,?_⟩
  · intro p q hp hq he
    by_contra ne
    apply avoid (p,q) (mem_filter.mpr ⟨mem_product.mpr ⟨mem_ball.mpr hp,mem_ball.mpr hq⟩,ne⟩)
    simpa only [one_mul] using he
  intro p hp
  simp only [hH.2 p hp,mul_zero,add_zero]

end Axis

namespace Axis
open OMA.S_oeis_a358337

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e04a9346db5987001231c23af199253da9c45e43/reductions/oeis-a358337.R1.H2.R1.H2.R1.lean#L500-L569 (via LTS Wiki)
theorem extend_diamond (D : ℕ) (f : ℤ × ℤ → ℤ)
    (h : ∀ x y : ℤ, |x|+|y| < (D:ℤ) →
      f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) :
    ∃ g : ℤ × ℤ → ℤ, (∀ x y : ℤ, g (x,y) = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1)) ∧
      ∀ z : ℤ × ℤ, |z.1|+|z.2| ≤ (D:ℤ) → g z = f z := by
  let build (a b : ℤ → ℤ) := Nat.rec (motive := fun _ => (ℤ → ℤ) × (ℤ → ℤ)) (a,b)
    (fun _ u => (u.2, fun x => u.2 x - u.2 (x-1) - u.2 (x+1) - u.1 x))
  let up := build (fun x => f (x,0)) (fun x => f (x,1))
  let down := build (fun x => f (x,1)) (fun x => f (x,0))
  let g : ℤ × ℤ → ℤ := fun z =>
    if 0 ≤ z.2 then (up z.2.toNat).1 z.1 else (down (1-z.2).toNat).1 z.1
  have a (x : ℤ) (n : ℕ) : g (x,n) = (up n).1 x := by simp [g]
  have b (x : ℤ) (n : ℕ) : g (x,1-(n:ℤ)) = (down n).1 x := by
    match n with
    | 0 => simp only [Nat.cast_zero, sub_zero]; rfl
    | 1 => simp only [Nat.cast_one, sub_self]; rfl
    | n+2 =>
      unfold g
      dsimp only
      rw [if_neg (by omega), show (1-(1-((n+2:ℕ):ℤ))).toNat = n+2 by omega]
  have hh : (∀ x y : ℤ, g (x,y) = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1)) := by
    intro x y
    by_cases hy : 1 ≤ y
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, y = ((n+1:ℕ):ℤ) := ⟨(y-1).toNat,by omega⟩
      rw [show ((n+1:ℕ):ℤ)-1 = n by omega, show ((n+1:ℕ):ℤ)+1 = ((n+2:ℕ):ℤ) by omega]
      simp only [a]
      change (up n).2 x = (up n).2 (x-1) + (up n).2 (x+1) + (up n).1 x +
        ((up n).2 x - (up n).2 (x-1) - (up n).2 (x+1) - (up n).1 x)
      ring
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, y = 1-((n+1:ℕ):ℤ) := ⟨(-y).toNat,by omega⟩
      rw [show 1-((n+1:ℕ):ℤ)-1 = 1-((n+2:ℕ):ℤ) by omega, show 1-((n+1:ℕ):ℤ)+1 = 1-(n:ℤ) by omega]
      simp only [b]
      change (down n).2 x = (down n).2 (x-1) + (down n).2 (x+1) +
        ((down n).2 x - (down n).2 (x-1) - (down n).2 (x+1) - (down n).1 x) + (down n).1 x
      ring
  refine ⟨g,hh,?_⟩
  rintro ⟨x,y⟩ hxy
  change |x| + |y| ≤ _ at hxy
  generalize hnum : y.natAbs = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases z : y = 0
    · subst y; rfl
    by_cases z' : y = 1
    · subst y; rfl
    simp only [abs_eq_max_neg] at hxy
    by_cases pos : 1 < y
    · have e := hh x (y-1)
      rw [sub_add_cancel, ih _ (by omega) (x-1) (y-1) (by simp only [abs_eq_max_neg]; omega) rfl,
        ih _ (by omega) (x+1) (y-1) (by simp only [abs_eq_max_neg]; omega) rfl,
        ih _ (by omega) x (y-1-1) (by simp only [abs_eq_max_neg]; omega) rfl,
        ih _ (by omega) x (y-1) (by simp only [abs_eq_max_neg]; omega) rfl] at e
      have e' := h x (y-1) (by simp only [abs_eq_max_neg]; omega)
      rw [sub_add_cancel] at e'
      omega
    by_cases minor : y = -1
    · subst y
      have e := hh x 0
      have e' := h x 0 (by simp only [abs_eq_max_neg]; omega)
      change f (x,0) = f (x-1,0) + f (x+1,0) + g (x,-1) + f (x,1) at e
      norm_num at e'
      omega
    have e := hh x (y+1)
    rw [add_sub_cancel_right, ih _ (by omega) (x-1) (y+1) (by simp only [abs_eq_max_neg]; omega) rfl,
      ih _ (by omega) (x+1) (y+1) (by simp only [abs_eq_max_neg]; omega) rfl,
      ih _ (by omega) x (y+1+1) (by simp only [abs_eq_max_neg]; omega) rfl,
      ih _ (by omega) x (y+1) (by simp only [abs_eq_max_neg]; omega) rfl] at e
    have e' := h x (y+1) (by simp only [abs_eq_max_neg]; omega)
    rw [add_sub_cancel_right] at e'
    omega

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

variable {w : Levels} {F : FieldZ}

def InnerEq (r : ℤ) (F : FieldZ) : Prop :=
  ∀ x y, |x|+|y| ≤ r → F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)

/-- The finite obstruction test for an arbitrary rectangle in the two
diagonal coordinates. No global injectivity assumption. -/
theorem box_lift (n : ℕ) (u : ∀ d, w d ≤ (n:ℤ)) (f : InnerEq n F)
    (clean : Clean w F) :
    ∃ B, Eqn B ∧ Function.Injective B ∧ (∀ p, InBox w p → B p = F p) ∧
      ∀ y, Reached ((n:ℤ)+2*|y|+2) B y := by
  obtain ⟨G,g,matchG⟩ := extend_diamond (n+1) F
    (fun x y h => f x y (by omega))
  have link (p : Site) (hp : rho p ≤ (n:ℤ)+1) : G p = F p :=
    matchG p (by simpa only [rho,Nat.cast_add,Nat.cast_one] using hp)
  have separate (p q : Site) (a : rho p ≤ (n:ℤ)+1) (b : rho q ≤ (n:ℤ)+1)
      (ne : p ≠ q) (tie : Tied w p q) : G p ≠ G q := by
    rw [link p a,link q b]
    exact fun eq => ne (clean p q (tie.classify ne) eq)
  obtain ⟨A,hA,hD,k⟩ := boxClear w ((n:ℤ)+1) G g separate
  obtain ⟨B,hB,iB,keep,all⟩ := finish (r:=(n:ℤ)) (F:=A) (by omega) ⟨hA,hD⟩
  refine ⟨B,hB,iB,?_,all⟩
  intro p hp
  have b := hp.bound u
  rw [keep p b,k p hp,link p (by omega)]

def testEdit (w : Levels) (d : Dir) (t : ℤ) (F : FieldZ) : FieldZ :=
  fun p => F p + t*mask d (w d) p

/-- Only the first two layers of the wave need ever be evaluated. -/
theorem box_edit (n : ℕ) (u : ∀ d, w d ≤ (n:ℤ)) (f : InnerEq n F)
    (d : Dir) (t : ℤ) (clean : Clean w (testEdit w d t F)) :
    ∃ a : ℕ → ℤ, IsSumSpiral a ∧
      (∀ i, InBox w (spiralCell i) → a i = testEdit w d t F (spiralCell i)) ∧
      ∀ y : ℤ, ∃ i, rho (spiralCell i) ≤ (n:ℤ)+2*|y|+2 ∧ a i = y := by
  obtain ⟨W,hW,rep⟩ := oriented_wave d (w d)
  let A : FieldZ := fun p => F p + t*W p
  have ha : InnerEq n A := by
    intro x y he
    dsimp only [A]
    rw [f x y he,hW x y]
    ring
  have agree (p : Site) (b : lvl d p ≤ w d+1) : A p = testEdit w d t F p := by
    simp only [A,testEdit,rep p b]
  have ok : Clean w A := by
    intro p q h eq
    obtain ⟨a,b⟩ := h.cap d
    rw [agree p a,agree q b] at eq
    exact clean p q h eq
  obtain ⟨B,hB,iB,k,all⟩ := box_lift n u ha ok
  refine ⟨fun i => B (spiralCell i),lower_grid hB iB,?_,?_⟩
  · intro i hi
    have := hi d
    exact (k _ hi).trans (agree _ (by omega))
  intro y
  obtain ⟨p,hp,e⟩ := all y
  obtain ⟨i,rfl⟩ := grid_facts.1.2 p
  exact ⟨i,hp,e⟩

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

open Finset
variable {w : Levels} {F : FieldZ} {p q : Site} {d : Dir}

def cap (h : ℕ) := 2*(2*h+3)^3

/-- Two active lines, paired with any site of the surrounding square. -/
theorem mask_support (n : ℕ) (d : Dir) (b : ℤ) :
    ∃ S : Finset (Site × Site), S.card ≤ cap n ∧
      ∀ p q, rho p ≤ (n:ℤ)+1 → rho q ≤ (n:ℤ)+1 →
        mask d b p ≠ 0 → (p,q) ∈ S := by
  let I := Finset.Icc (-((n:ℤ)+1)) ((n:ℤ)+1)
  let J : Finset ℤ := {b,b+1}
  let toLine := fun a : Site => flip d (a.1,a.2-a.1)
  let P := (I ×ˢ J).image toLine
  have ci : I.card = 2*n+3 := by
    unfold I
    rw [Int.card_Icc]
    omega
  have cj : J.card = 2 := by simp [J]
  have rangeI (a : Site) (h : rho a ≤ (n:ℤ)+1) : a.1 ∈ I ∧ a.2 ∈ I := by
    simp only [rho,abs_eq_max_neg] at h
    simp only [I,mem_Icc]
    omega
  refine ⟨P ×ˢ (I ×ˢ I),?_,?_⟩
  · rw [card_product,card_product]
    have bound : P.card ≤ I.card * J.card := (card_image_le).trans (card_product ..).le
    apply (Nat.mul_le_mul_right _ bound).trans
    rw [ci,cj,cap]
    exact le_of_eq (by ring)
  intro p q hp hq nz
  refine mem_product.mpr ⟨?_,mem_product.mpr (rangeI q hq)⟩
  have hh : lvl d p ∈ J := by
    simp only [J,mem_insert,mem_singleton]
    unfold mask at nz
    split_ifs at nz <;> tauto
  have len : rho (flip d p) ≤ (n:ℤ)+1 := by
    simp only [rho,flip] at hp ⊢
    split_ifs <;> simpa only [abs_neg] using hp
  refine mem_image.mpr ⟨((flip d p).1,lvl d p),
    mem_product.mpr ⟨(rangeI _ len).1,hh⟩,?_⟩
  simp only [toLine,lvl,add_sub_cancel_left,Prod.mk.eta,flip_flip]

lemma InBand.swap (h : InBand w p q) : InBand w q p := by
  intro e
  rcases h e with u|⟨a,b,c⟩
  · exact Or.inl u.symm
  exact Or.inr ⟨b,a,c.symm⟩

lemma capture {t : ℤ} (u : ∀ d, w d ≤ (n:ℤ)) (inj : Distinct ((n:ℤ)+1) F)
    (bad : ¬ Clean w (testEdit w d t F)) :
    ∃ a : Site × Site, InBand w a.1 a.2 ∧ mask d (w d) a.1 ≠ 0 ∧
      mask d (w d) a.1 ≠ mask d (w d) a.2 ∧
      testEdit w d t F a.1 = testEdit w d t F a.2 := by
  unfold Clean at bad
  push Not at bad
  obtain ⟨x,y,h,e,ne⟩ := bad
  have diff : mask d (w d) x ≠ mask d (w d) y := by
    intro same
    obtain ⟨a,b⟩ := h.bounds u
    unfold testEdit at e
    rw [same] at e
    exact ne (inj _ _ a b (add_right_cancel e))
  by_cases z : mask d (w d) x = 0
  · exact ⟨(y,x),h.swap,fun eq => diff (z.trans eq.symm),diff.symm,e.symm⟩
  exact ⟨(x,y),h,z,diff,e⟩

end Axis

namespace Axis
open OMA.S_oeis_a358337
variable {m n r : ℕ}

open Finset
variable {w : Levels} {F : FieldZ} {p q : Site} {d : Dir}

lemma hit_unique {s t : ℤ} (ne : mask d (w d) p ≠ mask d (w d) q)
    (a : testEdit w d s F p = testEdit w d s F q)
    (b : testEdit w d t F p = testEdit w d t F q) : s=t := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  unfold testEdit at a b
  linarith

theorem cubic (n : ℕ) (u : ∀ d, w d ≤ (n:ℤ)) (inj : Distinct ((n:ℤ)+1) F)
    (front : lvl d p = w d) :
    ∃ t, Clean w (testEdit w d t F) ∧ |testEdit w d t F p| ≤ (cap n:ℤ) := by
  let T (j : ℕ) := ((j:ℤ)-F p)*signX (flip d p).1
  have serve (j : ℕ) : testEdit w d (T j) F p = j := by
    simp only [testEdit,T,mask,front,if_true,signX]
    split <;> ring
  obtain ⟨S,hS,cover⟩ := mask_support n d (w d)
  by_contra no
  have fails (j : ℕ) (hj : j ∈ range (cap n+1)) :
      ¬ Clean w (testEdit w d (T j) F) := by
    intro ok
    apply no
    refine ⟨_,ok,?_⟩
    rw [serve,abs_of_nonneg (by omega : 0 ≤ (j:ℤ))]
    rw [mem_range] at hj
    omega
  choose f hf using fun j hj => capture u inj (fails j hj)
  have size : (range (cap n+1)).card ≤ S.card := by
    apply card_le_card_of_injOn (fun j => if h : j ∈ range (cap n+1) then f j h else ((0,0),(0,0)))
    · intro j hj
      change j ∈ range (cap n+1) at hj
      simp only [dif_pos hj]
      obtain ⟨same,nz,-⟩ := hf j hj
      obtain ⟨a,b⟩ := same.bounds u
      exact cover _ _ a b nz
    intro i hi j hj eq
    change i ∈ range (cap n+1) at hi
    change j ∈ range (cap n+1) at hj
    simp only [dif_pos hi,dif_pos hj] at eq
    obtain ⟨_,_,ne,a⟩ := hf i hi
    have b := (hf j hj).2.2.2
    rw [← eq] at b
    have t := hit_unique ne a b
    exact Int.ofNat_inj.mp ((serve i).symm.trans ((congrArg
      (fun z => testEdit w d z F p) t).trans (serve j)))
  rw [card_range] at size
  omega

end Axis

theorem OMA.solution : OMA.R_oeis_a358337_R1_H2_R2_H2_R1.H1 := by
  intro r F valid n w d face
  obtain ⟨eqn,inj⟩ := valid
  obtain ⟨u,_,front,_⟩ := face
  exact ⟨Axis.cubic (F:=F) (w:=w) (d:=d) (p:=OMA.S_oeis_a358337.spiralCell n)
      r u inj front,
    fun t clean => Axis.box_edit (F:=F) (w:=w) r u eqn d t clean⟩
