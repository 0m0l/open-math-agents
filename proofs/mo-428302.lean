import OMAStatements.S_mo_428302

namespace Presentation428302.NF
noncomputable section

def rel : Set (FreeGroup Bool) := {FreeGroup.of false ^ 2 * (FreeGroup.of true ^ 3)⁻¹}
abbrev T := PresentedGroup rel
def s : T := PresentedGroup.of false
def t : T := PresentedGroup.of true
def z := s ^ 2

theorem cube : t ^ 3 = z := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (rels := rel) (x := FreeGroup.of false ^ 2) (y := FreeGroup.of true ^ 3) rfl
  rw [map_pow, map_pow] at e
  exact e.symm

def lift {G : Type} [Group G] (a b : G) (e : a ^ 2 = b ^ 3) : T →* G :=
  PresentedGroup.toGroup (f := fun i => if i then b else a) (by
    rintro r (rfl : r = _)
    simp [e])

theorem lift_s {G : Type} [Group G] (a b : G) (e : a ^ 2 = b ^ 3) : lift a b e s = a :=
  PresentedGroup.toGroup.of _
theorem lift_t {G : Type} [Group G] (a b : G) (e : a ^ 2 = b ^ 3) : lift a b e t = b :=
  PresentedGroup.toGroup.of _

def ht := lift (Multiplicative.ofAdd (3 : ℤ)) (Multiplicative.ofAdd (2 : ℤ)) (by rfl)
def h (g : T) := (ht g).toAdd
theorem hmul (g j : T) : h (g*j) = h g + h j := by simp [h]
theorem hs : h s = 3 := congrArg Multiplicative.toAdd (lift_s _ _ _)
theorem ht' : h t = 2 := congrArg Multiplicative.toAdd (lift_t _ _ _)
theorem hz : h z = 6 := by rw [z, sq, hmul, hs]; rfl
theorem hpow (x : T) (n : ℤ) : h (x ^ n) = n * h x := by simp [h]

theorem central (g : T) : Commute z g := by
  refine Subgroup.mem_centralizer_iff.mp (PresentedGroup.generated_by rel (Subgroup.centralizer {z}) ?_ g) z rfl
  intro i
  rw [Subgroup.mem_centralizer_iff]
  rintro a (rfl : a = z)
  cases i
  · exact (Commute.refl s).pow_left 2
  · rw [← cube]
    exact (Commute.refl t).pow_left 3

inductive A where
  | S | B | C
  deriving DecidableEq
open A

def side : A → Bool
  | S => false
  | _ => true

def Alt (l : List A) := l.IsChain (fun a b => side a ≠ side b)
abbrev W := {l : List A // Alt l}

def actS : List A → List A
  | S :: l => l
  | l => S :: l

def actT : List A → List A
  | B :: l => C :: l
  | C :: l => l
  | l => B :: l

theorem step (l : List A) (e : Alt l) :
    Alt (actS l) ∧ Alt (actT l) ∧ actS (actS l) = l ∧ actT (actT (actT l)) = l := by
  match l with
  | [] => simp [Alt, actS, actT]
  | [a] => cases a <;> simp [Alt, actS, actT, side]
  | a :: b :: l =>
    cases a <;> cases b <;> simp_all [Alt, actS, actT, side, List.isChain_cons_cons]

def as (w : W) : W := ⟨actS w.val, (step _ w.property).1⟩
def at' (w : W) : W := ⟨actT w.val, (step _ w.property).2.1⟩
theorem as2 (w : W) : as (as w) = w := Subtype.ext (step _ w.property).2.2.1
theorem at3 (w : W) : at' (at' (at' w)) = w := Subtype.ext (step _ w.property).2.2.2
abbrev H := Equiv.Perm W
def ps : H := ⟨as, as, as2, as2⟩
def pt : H := ⟨at', at' ∘ at', at3, at3⟩
theorem ps2 : ps ^ 2 = 1 := by rw [sq]; exact Equiv.ext as2
theorem pt3 : pt ^ 3 = 1 := by rw [pow_succ, sq]; exact Equiv.ext at3

def pr := lift ps pt (ps2.trans pt3.symm)
theorem prs : pr s = ps := lift_s _ _ _
theorem prt : pr t = pt := lift_t _ _ _
theorem prz : pr z = 1 := by rw [z, map_pow, prs, ps2]

def val : A → T
  | S => s
  | B => t
  | C => t^2
def ev (l : List A) := (l.map val).prod
theorem cons (a : A) (l : List A) : ev (a :: l) = val a * ev l := rfl
theorem append (l r : List A) : ev (l ++ r) = ev l * ev r := by simp [ev]
def word (x : H) := (x ⟨[], by simp [Alt]⟩).val

theorem read_ev (l : List A) (e : Alt l) : word (pr (ev l)) = l := by
  induction l with
  | nil => simp [ev, word]
  | cons a l ih =>
    have il := ih (List.IsChain.tail e)
    rw [cons, map_mul]
    cases a
    · rw [val, prs]
      change actS (word (pr (ev l))) = _
      rw [il]
      match l with
      | [] => rfl
      | b :: l => cases b <;> first | rfl | simp [Alt, side] at e
    · rw [val, prt]
      change actT (word (pr (ev l))) = _
      rw [il]
      match l with
      | [] => rfl
      | b :: l => cases b <;> first | rfl | simp [Alt, side] at e
    · rw [val, map_pow, prt, sq]
      change actT (actT (word (pr (ev l)))) = _
      rw [il]
      match l with
      | [] => rfl
      | b :: l => cases b <;> first | rfl | simp [Alt, side] at e

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open A

theorem gen_ind {P : T → Prop} (a : P 1) (b : ∀ x, P x → P (s*x))
    (c : ∀ x, P x → P (t*x)) (d : ∀ x, P x → P (z⁻¹*x)) (x : T) : P x := by
  have aux (x : T) : ∀ y, P y → P (x*y) := by
    induction x using PresentedGroup.induction_on with
    | H w =>
      induction w with
      | C1 => simp
      | of i => cases i; exact b; exact c
      | inv_of i _ =>
        rw [map_inv]
        intro y hy
        cases i
        · change P (s⁻¹*y)
          have he : s⁻¹ = z⁻¹ * s := by unfold z; group
          rw [he, mul_assoc]
          exact d _ (b _ hy)
        · change P (t⁻¹*y)
          have he : t⁻¹ = z⁻¹ * (t*t) := by rw [← cube]; group
          rw [he, mul_assoc, mul_assoc]
          exact d _ (c _ (c _ hy))
      | mul u v hu hv =>
        rw [map_mul]
        intro y hy
        rw [mul_assoc]
        exact hu _ (hv _ hy)
  simpa using aux x 1 a

def carryS : List A → ℤ
  | S :: _ => 1
  | _ => 0
def carryT : List A → ℤ
  | C :: _ => 1
  | _ => 0

theorem reduceS (w : List A) : s * ev w = z ^ carryS w * ev (actS w) := by
  match w with
  | [] => simp [carryS, actS, cons, val]
  | a :: w => cases a <;> simp [actS, carryS, cons, val, z, sq, mul_assoc]

theorem reduceT (w : List A) : t * ev w = z ^ carryT w * ev (actT w) := by
  match w with
  | [] => simp [carryT, actT, cons, val]
  | a :: w =>
    cases a <;> simp [actT, carryT, cons, val, ← cube, pow_succ, mul_assoc]

theorem push (g : T) (k : ℤ) (x : T) : g * (z ^ k * x) = z ^ k * (g * x) := by
  rw [← mul_assoc, ((central g).zpow_left k).symm.eq, mul_assoc]

theorem normal (x : T) : ∃ (k : ℤ) (w : List A), Alt w ∧ x = z^k * ev w := by
  induction x using gen_ind with
  | a => exact ⟨0, [], by simp [Alt], by simp [ev]⟩
  | b x hx =>
    obtain ⟨k,w,hw,rfl⟩ := hx
    refine ⟨k + carryS w, actS w, (step _ hw).1, ?_⟩
    rw [push, reduceS, zpow_add, mul_assoc]
  | c x hx =>
    obtain ⟨k,w,hw,rfl⟩ := hx
    refine ⟨k + carryT w, actT w, (step _ hw).2.1, ?_⟩
    rw [push, reduceT, zpow_add, mul_assoc]
  | d x hx =>
    obtain ⟨k,w,hw,rfl⟩ := hx
    refine ⟨-1 + k, w, hw, ?_⟩
    rw [zpow_add, zpow_neg_one, mul_assoc]

def letters (x : T) := word (pr x)

theorem read_normal (k : ℤ) (w : List A) (hw : Alt w) : letters (z^k * ev w) = w := by
  simp only [letters, map_mul, map_zpow, prz, one_zpow, one_mul, read_ev _ hw]

theorem form (x : T) : ∃ k : ℤ, x = z^k * ev (letters x) := by
  obtain ⟨k,w,hw,rfl⟩ := normal x
  rw [read_normal _ _ hw]
  exact ⟨k,rfl⟩

theorem alt (x : T) : Alt (letters x) :=
  (pr x ⟨[], by simp [Alt]⟩).property

theorem height_normal (k : ℤ) (w : List A) : h (z^k * ev w) = k*6 + h (ev w) := by
  rw [hmul, hpow, hz]

theorem ext {x y : T} (e : pr x = pr y) (f : h x = h y) : x = y := by
  obtain ⟨k,hk⟩ := form x
  obtain ⟨l,hl⟩ := form y
  have g : letters x = letters y := congrArg word e
  rw [hk, hl, g, height_normal, height_normal] at f
  rw [hk, hl, g, show k = l by omega]

theorem kernel {x : T} (hx : pr x = 1) : ∃ k : ℤ, x = z^k := by
  obtain ⟨k,hk⟩ := form x
  have g : letters x = [] := by rw [letters, hx]; rfl
  rw [g, show ev [] = 1 from rfl, mul_one] at hk
  exact ⟨k,hk⟩

end
end Presentation428302.NF

namespace Presentation428302.NF
open MonoidAlgebra Finset A
noncomputable section

abbrev R := MonoidAlgebra ℚ T
abbrev QH := MonoidAlgebra ℚ H
def δ (g : T) : R := single g 1
def ρ : R →+* QH := mapDomainRingHom ℚ pr

theorem project (g : T) (r : ℚ) : ρ (single g r) = single (pr g) r :=
  mapDomain_single

theorem leaf (f : QH)
    (hs : f * (single ps 1 + 1) = 0)
    (ht : f * (single pt 1 + single (pt^2) 1 + 1) = 0) : f = 0 := by
  classical
  by_contra ne
  let d (g : H) := (word g⁻¹).length
  have hn : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (by rwa [Ne, coeff_eq_zero])
  obtain ⟨g,hg,hm⟩ := exists_max_image _ d hn
  have nz := Finsupp.mem_support_iff.mp hg
  have stop (a : H) (ha : (word g⁻¹).length < (word (a * g⁻¹)).length) :
      f.coeff (g*a⁻¹) = 0 := by
    by_contra h
    have he := hm _ (Finsupp.mem_support_iff.mpr h)
    simp only [d, mul_inv_rev, inv_inv] at he
    exact (not_lt.mpr he) ha
  have h1 := congrArg (fun x : QH => x.coeff g) hs
  have h2 := congrArg (fun x : QH => x.coeff g) ht
  simp only [mul_add, mul_one, coeff_add, Finsupp.add_apply, coeff_mul_single_apply,
    coeff_zero, Finsupp.zero_apply] at h1 h2
  by_cases e : (word g⁻¹).length < (actS (word g⁻¹)).length
  · rw [stop ps e, zero_add] at h1
    exact nz h1
  have ht' : (word g⁻¹).length < (actT (word g⁻¹)).length ∧
      (word g⁻¹).length < (actT (actT (word g⁻¹))).length := by
    generalize word g⁻¹ = w at e ⊢
    match w with
    | [] => simp [actS] at e
    | a :: w => cases a <;> simp [actS, actT] at e ⊢
  rw [stop pt ht'.1, stop (pt^2) (by rw [sq]; exact ht'.2), zero_add, zero_add] at h2
  exact nz h2

theorem project_zero (u v : R) (e : u * (δ s - 1) = v * (δ t - 1)) :
    ρ (u * (δ s - 1)) = 0 := by
  apply leaf
  · rw [map_mul, map_sub, map_one, δ, project, prs, mul_assoc, sub_one_mul,
      mul_add, mul_one, ← sq, single_pow, ps2, one_pow, ← one_def, add_comm, sub_self, mul_zero]
  · rw [e, map_mul, map_sub, map_one, δ, project, prt, mul_assoc]
    have a : (single pt 1 : QH) ^ 2 = single (pt^2) 1 := by rw [single_pow, one_pow]
    have b : (single pt 1 : QH) ^ 3 = 1 := by rw [single_pow, one_pow, pt3, one_def]
    rw [← a, add_comm (single pt 1), sub_one_mul, mul_add, mul_add, mul_one, ← pow_succ',
      b, ← sq, add_assoc, add_comm 1, sub_self, mul_zero]

theorem delta_step (g : T) (r : ℚ) (k : ℤ) :
    ∃ x : R, x * (δ z - 1) = single (z^k * g) r - single g r := by
  have step' (j : ℤ) : single (z^j * g) r * (δ z - 1) =
      single (z^(j+1) * g) r - single (z^j * g) r := by
    rw [mul_sub, mul_one, δ, single_mul_single, mul_one, (central _).symm.eq,
      ← mul_assoc, zpow_add, zpow_one, (Commute.self_zpow z j).eq]
  induction k using Int.induction_on with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨single (z^(i : ℤ) * g) r + x, ?_⟩
    rw [add_mul, step', hx, sub_add_sub_cancel]
  | pred i ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨x - single (z^(-(i : ℤ)-1) * g) r, ?_⟩
    rw [sub_mul, hx, step', sub_add_cancel, sub_sub_sub_cancel_left]

theorem split (x : R) :
    ∃ y : R, y * (δ z - 1) = x - mapDomain (fun g => ev (word g)) (ρ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b, by rw [add_mul, ha, hb, map_add, mapDomain_add, add_sub_add_comm]⟩
  | single g r =>
    obtain ⟨k,hk⟩ := form g
    rw [project, mapDomain_single]
    have he := delta_step (ev (letters g)) r k
    rw [← hk] at he
    exact he

theorem intersection (u v : R) (e : u * (δ s - 1) = v * (δ t - 1)) :
    ∃ x : R, x * (δ z - 1) = u * (δ s - 1) := by
  obtain ⟨x,hx⟩ := split (u * (δ s - 1))
  rw [project_zero u v e, mapDomain_zero, sub_zero] at hx
  exact ⟨x,hx⟩

end
end Presentation428302.NF

namespace Presentation428302.NF
open MonoidAlgebra Finset
open scoped Pointwise
noncomputable section

abbrev RingT := MonoidAlgebra ℚ T
def Peak (d : T → ℤ) (x : RingT) (n : ℤ) :=
  (∃ a ∈ x.coeff.support, d a = n) ∧ ∀ a ∈ x.coeff.support, d a ≤ n

theorem Peak.unique {d : T → ℤ} {x : RingT} {m n : ℤ}
    (a : Peak d x m) (b : Peak d x n) : m = n := by
  obtain ⟨g,hg,rfl⟩ := a.1
  obtain ⟨j,hj,rfl⟩ := b.1
  exact le_antisymm (b.2 _ hg) (a.2 _ hj)

theorem Peak.ne {d : T → ℤ} {x : RingT} {n : ℤ} (p : Peak d x n) : x ≠ 0 := by
  obtain ⟨a,ha,_⟩ := p.1
  intro e
  simp [e] at ha

theorem exists_peak (d : T → ℤ) (x : RingT) (hx : x ≠ 0) : ∃ n, Peak d x n := by
  have hn : x.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (by rwa [Ne, coeff_eq_zero])
  obtain ⟨g,hg,hm⟩ := exists_max_image _ d hn
  exact ⟨_, ⟨g,hg,rfl⟩, hm⟩

def high (d : T → ℤ) (x : RingT) : ℤ := by
  classical
  exact if e : x ≠ 0 then (exists_peak d x e).choose else 0

theorem peak (d : T → ℤ) {x : RingT} (hx : x ≠ 0) : Peak d x (high d x) := by
  rw [high, dif_pos hx]
  exact (exists_peak d x hx).choose_spec

theorem Peak.mul [UniqueProds T] {d : T → ℤ} (hd : ∀ a b, d (a*b) = d a + d b)
    {x y : RingT} {m n : ℤ} (hx : Peak d x m) (hy : Peak d y n) :
    Peak d (x*y) (m+n) := by
  classical
  constructor
  · have nonempty {w : RingT} {k : ℤ} (p : Peak d w k) :
        (w.coeff.support.filter fun a => d a = k).Nonempty := by
      obtain ⟨g,hg,e⟩ := p.1
      exact ⟨_, mem_filter.mpr ⟨hg,e⟩⟩
    obtain ⟨a,ha,b,hb,u⟩ := UniqueProds.uniqueMul_of_nonempty (nonempty hx) (nonempty hy)
    obtain ⟨ax,da⟩ := mem_filter.mp ha
    obtain ⟨by',db⟩ := mem_filter.mp hb
    have e : d (a*b) = m+n := by rw [hd, da, db]
    have uu : UniqueMul x.coeff.support y.coeff.support a b := by
      intro c f hc hf eq
      have h1 := hx.2 _ hc
      have h2 := hy.2 _ hf
      rw [← eq, hd] at e
      exact u (mem_filter.mpr ⟨hc,by omega⟩) (mem_filter.mpr ⟨hf,by omega⟩) eq
    refine ⟨_, Finsupp.mem_support_iff.mpr ?_, e⟩
    rw [coeff_mul_mul_of_uniqueMul uu]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ax) (Finsupp.mem_support_iff.mp by')
  · intro g hg
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset x y hg)
    rw [hd]
    exact add_le_add (hx.2 a ha) (hy.2 b hb)

def low (x : RingT) := -high (fun g => -h g) x
def spanH (x : RingT) := (high h x - low x).toNat

theorem bounds {x : RingT} {a : T} (ha : a ∈ x.coeff.support) :
    low x ≤ h a ∧ h a ≤ high h x := by
  have e : x ≠ 0 := fun e => by simp [e] at ha
  exact ⟨neg_le.mp ((peak (fun g => -h g) e).2 _ ha), (peak h e).2 _ ha⟩

theorem h_range (x : RingT) : low x ≤ high h x := by
  by_cases hx : x = 0
  · subst x; simp [low, high]
  obtain ⟨a,ha,_⟩ := (peak h hx).1
  exact (bounds ha).1.trans (bounds ha).2

theorem high_mul [UniqueProds T] {d : T → ℤ} (hd : ∀ a b, d (a*b) = d a + d b)
    {x y : RingT} (hx : x ≠ 0) (hy : y ≠ 0) :
    high d (x*y) = high d x + high d y :=
  (peak d (mul_ne_zero hx hy)).unique ((peak d hx).mul hd (peak d hy))

theorem low_mul [UniqueProds T] {x y : RingT} (hx : x ≠ 0) (hy : y ≠ 0) :
    low (x*y) = low x + low y := by
  unfold low
  rw [high_mul (d := fun g => -h g) (by intro a b; rw [hmul, neg_add]) hx hy, neg_add]

theorem span_mul [UniqueProds T] (x y : RingT) (e : x*y ≠ 0) :
    spanH (x*y) = spanH x + spanH y := by
  have hx := left_ne_zero_of_mul e
  have hy := right_ne_zero_of_mul e
  have := h_range x
  have := h_range y
  unfold spanH
  rw [high_mul hmul hx hy, low_mul hx hy]
  omega

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open MonoidAlgebra Finset

theorem δ_one : δ 1 = 1 := rfl
theorem δ_mul (a b : T) : δ (a*b) = δ a * δ b := by simp [δ]
theorem δ_pow (a : T) (n : ℕ) : δ (a^n) = δ a ^ n := by simp [δ]

theorem δ_central (x : R) : Commute (δ z) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact Commute.zero_right _
  | add u v hu hv => exact hu.add_right hv
  | single g r => simp [Commute, SemiconjBy, δ, (central g).eq]

theorem h_one : h 1 = 0 := by simp [h]
theorem h_nat (g : T) (n : ℕ) : h (g^n) = n * h g := by
  simpa using hpow g (n : ℤ)

theorem diff_peak {g : T} (hg : 0 < h g) :
    Peak h (δ g - 1) (h g) ∧ Peak (fun u => -h u) (δ g - 1) 0 := by
  classical
  have e : g ≠ 1 := by intro e; rw [e, h_one] at hg; omega
  have sm (u : T) : u ∈ (δ g - 1).coeff.support ↔ u = g ∨ u = 1 := by
    by_cases a : u = g
    · subst u; simp [δ, one_def, e]
    by_cases b : u = 1
    · subst u; simp [δ, one_def, e]
    simp [δ, one_def, a, b]
  constructor
  · refine ⟨⟨_,(sm g).mpr (.inl rfl),rfl⟩,fun u hu => ?_⟩
    rcases (sm u).mp hu with rfl|rfl
    · exact le_rfl
    · rw [h_one]; exact hg.le
  · refine ⟨⟨_,(sm 1).mpr (.inr rfl),by simp [h_one]⟩, fun u hu => ?_⟩
    rcases (sm u).mp hu with rfl|rfl
    · exact neg_nonpos.mpr hg.le
    · simp [h_one]

def D (n : ℕ) : R := ∑ k ∈ range n, δ z ^ k

theorem den_identity (n : ℕ) : D n * (δ z - 1) = δ (z^n) - 1 := by
  rw [D, geom_sum_mul, δ_pow]

theorem diff_ne : δ z - 1 ≠ 0 := (diff_peak (g := z) (by rw [hz]; decide)).1.ne

theorem den_ne {n : ℕ} (hn : n ≠ 0) : D n ≠ 0 := by
  apply left_ne_zero_of_mul (b := δ z - 1)
  rw [den_identity]
  exact (diff_peak (by rw [h_nat, hz]; omega)).1.ne

theorem den_info [UniqueProds T] (n : ℕ) : low (D (n+1)) = 0 ∧ spanH (D (n+1)) = 6*n := by
  have ha := diff_peak (g := z) (by rw [hz]; decide)
  have hb := diff_peak (g := z^(n+1)) (by rw [h_nat, hz]; omega)
  have hn := den_ne (Nat.succ_ne_zero n)
  have hu := (peak h hn).mul hmul ha.1
  have hl := (peak (fun u => -h u) hn).mul (by intro a b; rw [hmul, neg_add]) ha.2
  rw [den_identity] at hu hl
  have hu' := hu.unique hb.1
  have hl' := hl.unique hb.2
  rw [h_nat, hz] at hu'
  have hh : high (fun g => -h g) (D (n+1)) = 0 := by simpa using hl'
  have ht0 : high h (D (n+1)) = (n : ℤ)*6 := by
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_left_inj] using hu'
  unfold spanH low
  rw [hh, ht0]
  simp [Nat.mul_comm]
  omega

def CentralSupport (x : R) := ∀ g ∈ x.coeff.support, pr g = 1

theorem CentralSupport.mul {x y : R} (hx : CentralSupport x) (hy : CentralSupport y) :
    CentralSupport (x*y) := by
  classical
  intro g hg
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset x y hg)
  rw [map_mul, hx a ha, hy b hb, one_mul]

theorem den_support (n : ℕ) : CentralSupport (D n) := by
  classical
  intro g hg
  by_contra he
  have hh (k : ℕ) : z^k ≠ g := by
    intro e
    apply he
    rw [← e, map_pow, prz, one_pow]
  apply Finsupp.mem_support_iff.mp hg
  simp [D, δ, Finsupp.finsetSum_apply, hh]

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open MonoidAlgebra Finset Polynomial

def Above (m : ℤ) (x : R) := ∀ a ∈ x.coeff.support, m ≤ h a

theorem above_low (x : R) : Above (low x) x := fun _ ha => (bounds ha).1

def fiber (m : ℤ) (g : H) : R →+ ℚ[X] := by
  classical
  exact {
    toFun := fun x => x.coeff.sum fun a r =>
      if pr a = g then C r * X ^ (h a - m).toNat else 0
    map_zero' := by simp
    map_add' := by
      intro x y
      rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index]
      · intro a _; simp
      · intro a _ u v; split <;> simp [add_mul] }

open scoped Classical in
theorem fiber_sum (m : ℤ) (g : H) (x : R) :
    fiber m g x = ∑ a ∈ x.coeff.support,
      if pr a = g then C (x.coeff a) * X ^ (h a - m).toNat else 0 := rfl

open scoped Classical in
theorem fiber_single (m : ℤ) (g : H) (a : T) (r : ℚ) :
    fiber m g (single a r) = if pr a = g then C r * X ^ (h a - m).toNat else 0 := by
  rw [fiber_sum, MonoidAlgebra.coeff_single]
  by_cases er : r = 0
  · simp [er]
  simp [Finsupp.support_single _ er]

theorem fiber_degree (x : R) (g : H) : (fiber (low x) g x).natDegree ≤ spanH x := by
  rw [fiber_sum]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  split
  · exact (natDegree_mul_le.trans (by
      rw [natDegree_C, natDegree_X_pow, zero_add, spanH]
      exact Int.toNat_le_toNat (sub_le_sub_right (bounds ha).2 _)))
  · simp

theorem fiber_ne {x : R} {a : T} (ha : a ∈ x.coeff.support) : fiber (low x) (pr a) x ≠ 0 := by
  classical
  have e : (fiber (low x) (pr a) x).coeff (h a - low x).toNat = x.coeff a := by
    rw [fiber_sum, finsetSum_coeff, sum_eq_single_of_mem _ ha]
    · simp
    intro b hb hn
    split
    · rename_i he
      have hd : (h a - low x).toNat ≠ (h b - low x).toNat := by
        have h1 := (bounds ha).1
        have h2 := (bounds hb).1
        exact fun eq => hn (ext he (by omega))
      rw [coeff_C_mul_X_pow, if_neg hd]
    · simp
  intro hz'
  rw [hz', Polynomial.coeff_zero] at e
  exact Finsupp.mem_support_iff.mp ha e.symm

theorem fiber_zero (m : ℤ) (x : R) (g : H)
    (e : ∀ a ∈ x.coeff.support, pr a ≠ g) : fiber m g x = 0 := by
  rw [fiber_sum]
  exact sum_eq_zero fun a ha => if_neg (e a ha)

theorem shift (m : ℤ) (a b : T) (ha : m ≤ h a) (hb : 0 ≤ h b) :
    (h (a*b) - m).toNat = (h b).toNat + (h a - m).toNat := by rw [hmul]; omega

theorem fiber_right {m : ℤ} {x : R} (hx : Above m x) (g : H) (b : T) (hb : 0 ≤ h b) :
    fiber m g (x * δ b) = X^(h b).toNat * fiber m (g * (pr b)⁻¹) x := by
  classical
  have ex : x = ∑ a ∈ x.coeff.support, single a (x.coeff a) := (sum_coeff_single x).symm
  conv_lhs => rw [ex, sum_mul, map_sum]
  rw [fiber_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [δ, single_mul_single, mul_one, fiber_single, map_mul, ← eq_mul_inv_iff_mul_eq,
    shift m a b (hx _ ha) hb, pow_add]
  split
  · rw [mul_left_comm]
  · rw [mul_zero]

theorem fiber_left {m : ℤ} {x : R} (hx : Above m x) (g : H) (b : T) (hb : 0 ≤ h b) :
    fiber m g (δ b * x) = X^(h b).toNat * fiber m ((pr b)⁻¹ * g) x := by
  classical
  have ex : x = ∑ a ∈ x.coeff.support, single a (x.coeff a) := (sum_coeff_single x).symm
  conv_lhs => rw [ex, mul_sum, map_sum]
  rw [fiber_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have e : (h (b*a)-m).toNat = (h b).toNat + (h a - m).toNat := by
    have := hx a ha
    rw [hmul]; omega
  rw [δ, single_mul_single, one_mul, fiber_single, map_mul, ← eq_inv_mul_iff_mul_eq, e, pow_add]
  split
  · rw [mul_left_comm]
  · rw [mul_zero]

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open A MonoidAlgebra Finset

theorem read_val (a : A) (g : H) :
    word (pr (val a) * g) = a :: word g ∨ (word (pr (val a) * g)).length ≤ (word g).length := by
  have hw : Alt (word g) := (g ⟨[], by simp [Alt]⟩).property
  cases a
  · rw [val, prs]
    change actS (word g) = _ ∨ (actS (word g)).length ≤ _
    generalize word g = w
    match w with
    | [] => exact Or.inl rfl
    | a :: w => cases a <;> simp [actS]
  · rw [val, prt]
    change actT (word g) = _ ∨ (actT (word g)).length ≤ _
    generalize word g = w
    match w with
    | [] => exact Or.inl rfl
    | a :: w => cases a <;> simp [actT]
  · rw [val, map_pow, prt, sq, mul_assoc]
    change actT (actT (word g)) = _ ∨ (actT (actT (word g))).length ≤ _
    generalize word g = w at hw ⊢
    match w with
    | [] => exact Or.inl rfl
    | [a] => cases a <;> simp [actT]
    | a :: b :: l => cases a <;> cases b <;> simp [actT, Alt, side] at hw ⊢

theorem read_prod (w : List A) (g : H) :
    word (pr (ev w) * g) = w ++ word g ∨
      (word (pr (ev w) * g)).length < w.length + (word g).length := by
  induction w with
  | nil => simp [ev]
  | cons a l ih =>
    rw [cons, map_mul, mul_assoc]
    rcases read_val a (pr (ev l)*g) with e|e
    · rw [e]
      rcases ih with ih|ih
      · exact Or.inl (by rw [ih]; rfl)
      · right; rw [List.length_cons, List.length_cons]; omega
    · right
      rw [List.length_cons]
      rcases ih with ih|ih
      · rw [ih, List.length_append] at e; omega
      · omega

def len (g : T) := (letters g).length

theorem pr_ev (g : T) : pr (ev (letters g)) = pr g := by
  obtain ⟨k,e⟩ := form g
  have hh := congrArg pr e
  rw [map_mul, map_zpow, prz, one_zpow, one_mul] at hh
  exact hh.symm

theorem product (x y : T) :
    letters (x*y) = letters x ++ letters y ∨ len (x*y) < len x + len y := by
  have h1 := read_prod (letters x) (pr y)
  rw [pr_ev, ← map_mul] at h1
  exact h1

theorem concatenate (x y : T) (ha : Alt (letters x ++ letters y)) :
    letters (x*y) = letters x ++ letters y := by
  have e := read_ev _ ha
  rw [append, map_mul, pr_ev, pr_ev, ← map_mul] at e
  exact e

theorem same_word {x y : T} (e : letters x = letters y) : pr x = pr y := by
  rw [← pr_ev x, e, pr_ev]

structure Top (x : MonoidAlgebra ℚ T) (a : T) : Prop where
  mem : a ∈ x.coeff.support
  longest : ∀ u ∈ x.coeff.support, len u ≤ len a
  highest : ∀ u ∈ x.coeff.support, len u = len a → h u ≤ h a

theorem exists_top (x : MonoidAlgebra ℚ T) (hx : x ≠ 0) : ∃ a, Top x a := by
  have hn : x.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (by rwa [Ne, coeff_eq_zero])
  obtain ⟨g,hg,hm⟩ := exists_max_image _ len hn
  have he : (x.coeff.support.filter fun a => len a = len g).Nonempty :=
    ⟨_,mem_filter.mpr ⟨hg,rfl⟩⟩
  obtain ⟨a,ha,hh⟩ := exists_max_image _ h he
  obtain ⟨ax,ea⟩ := mem_filter.mp ha
  exact ⟨a,ax,by rw [ea]; exact hm,fun u hu e => hh _ (mem_filter.mpr ⟨hu,e.trans ea⟩)⟩

theorem top_mul {x y : MonoidAlgebra ℚ T} {a b : T} (ha : Top x a) (hb : Top y b)
    (hw : Alt (letters a ++ letters b)) : a*b ∈ (x*y).coeff.support := by
  have eq := concatenate a b hw
  have u : UniqueMul x.coeff.support y.coeff.support a b := by
    intro c d hc hd he
    have h1 := ha.longest c hc
    have h2 := hb.longest d hd
    have h3 : len (c*d) = len a + len b := by
      rw [he, len, eq, List.length_append]; rfl
    have e : letters (c*d) = letters c ++ letters d := (product c d).resolve_right (by omega)
    have l : len (c*d) = len c + len d := by rw [len, e, List.length_append]; rfl
    have lc : len c = len a := by omega
    have ld : len d = len b := by omega
    rw [he, eq] at e
    have e' := congrArg (List.take (len a)) e
    have wc : letters a = letters c := by
      conv_lhs at e' => unfold len; rw [List.take_left]
      conv_rhs at e' => rw [← lc]; unfold len; rw [List.take_left]
      exact e'
    have ha' := ha.highest _ hc lc
    have hb' := hb.highest _ hd ld
    have ee := congrArg h he
    rw [hmul, hmul] at ee
    have ec : c = a := ext (same_word wc.symm) (by omega)
    exact ⟨ec, mul_left_cancel (ec ▸ he : a*d = a*b)⟩
  rw [Finsupp.mem_support_iff, coeff_mul_mul_of_uniqueMul u]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp ha.mem) (Finsupp.mem_support_iff.mp hb.mem)

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open A

def first (w : List A) := w.head?.elim false side
def last (w : List A) := !(w.getLast?.elim false side)
def pairW (a : A) : List A → List A
  | B :: l | C :: l => a :: l
  | w => w

theorem pair_spec {w : List A} (hw : Alt w) (a : A) (ha : side a = true) :
    Alt (pairW a w) ∧ (pairW a w).length = w.length ∧
      first (pairW a w) = first w ∧ last (pairW a w) = last w := by
  match w with
  | [] => exact ⟨hw,rfl,rfl,rfl⟩
  | [u] => cases a <;> cases u <;> simp [pairW, first, last, Alt, side] at ha ⊢
  | u :: v :: l =>
    cases a <;> cases u <;> simp [pairW, first, last, Alt, side] at ha hw ⊢ <;> exact hw

theorem pair_active (w : List A) : pairW B w = w ∨ pairW C w = w := by
  match w with
  | [] => exact Or.inl rfl
  | u :: l => cases u <;> simp [pairW]

theorem pair_step (w : List A) (hw : first w = true) :
    pt⁻¹ * pr (ev (pairW C w)) = pr (ev (pairW B w)) := by
  match w with
  | [] => simp [first] at hw
  | u :: l =>
    cases u <;> simp [first, side] at hw
    all_goals rw [pairW, pairW, cons, cons, val, val, map_mul, map_mul, map_pow, prt,
      sq, mul_assoc, inv_mul_cancel_left]

theorem sides (a b : List A) (ha : Alt a) (hb : Alt b)
    (he : last a = false) (hf : first b = false) : Alt (a ++ b) := by
  refine List.IsChain.append ha hb ?_
  intro u hu v hv
  rw [Option.mem_def] at hu hv
  simp [first, hv] at hf
  simp [last, hu] at he
  rw [hf, he]
  decide

theorem fresh_left {w : List A} (hw : Alt w) (a : A) (ha : side a ≠ first w) :
    Alt (a :: w) := by
  match w with
  | [] => simp [Alt]
  | u :: l => exact List.isChain_cons_cons.mpr ⟨ha, hw⟩

theorem fresh_right {w : List A} (hw : Alt w) (a : A) (ha : side a = last w) :
    Alt (w ++ [a]) := by
  refine List.IsChain.append hw (by simp) ?_
  intro u hu v hv
  rw [Option.mem_def] at hu
  simp at hv
  subst v
  rw [ha, last, hu]
  simp

def pick (x : R) : T := by
  classical
  exact if e : x ≠ 0 then (exists_top x e).choose else 1
def headW (x : R) := letters (pick x)
theorem pick_top {x : R} (e : x ≠ 0) : Top x (pick x) := by
  rw [pick, dif_pos e]
  exact (exists_top x e).choose_spec

theorem join {x y : R} (h0 : x*y ≠ 0) (hc : ∀ g ∈ (x*y).coeff.support, pr g = 1) :
    last (headW x) = true ∨ first (headW y) = true := by
  by_contra! hh
  have he := Bool.eq_false_iff.mpr hh.1
  have hf := Bool.eq_false_iff.mpr hh.2
  have hw := sides _ _ (alt _) (alt _) he hf
  have hg := hc _ (top_mul (pick_top (left_ne_zero_of_mul h0))
    (pick_top (right_ne_zero_of_mul h0)) hw)
  have ea := concatenate _ _ hw
  rw [letters, hg, show word 1 = [] from rfl] at ea
  have hn : headW x = [] := (List.append_eq_nil_iff.mp ea.symm).1
  rw [hn] at he
  contradiction

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open A Polynomial

def coord (x : R) (a : A) := pr (ev (pairW a (headW x)))
def component (x : R) (a : A) := fiber (low x) (coord x a) x

theorem component_active {x : R} (e : x ≠ 0) :
    component x B ≠ 0 ∨ component x A.C ≠ 0 := by
  have h0 := fiber_ne (pick_top e).mem
  unfold component coord
  rcases pair_active (headW x) with h1|h1
  · left; rw [h1, headW, pr_ev]; exact h0
  · right; rw [h1, headW, pr_ev]; exact h0

theorem longer {x : R} {w : List A} (hw : Alt w) (hl : (headW x).length < w.length) :
    fiber (low x) (pr (ev w)) x = 0 := by
  apply fiber_zero
  intro g hg he
  have hx : x ≠ 0 := fun e => by simp [e] at hg
  have hd := (pick_top hx).longest _ hg
  have e : letters g = w := by rw [letters, he, read_ev _ hw]
  rw [len, e] at hd
  exact hl.not_ge hd

theorem coord_left (x : R) {a : A} (ha : side a = true) {b : A}
    (hb : side b ≠ first (headW x)) :
    fiber (low x) (pr (val b) * coord x a) x = 0 := by
  obtain ⟨h1,h2,h3,_⟩ := pair_spec (alt (pick x)) a ha
  rw [coord, ← map_mul, ← cons]
  apply longer (fresh_left h1 b (by rw [h3]; exact hb))
  rw [List.length_cons, h2]
  exact Nat.lt_succ_self _

theorem coord_right (x : R) {a : A} (ha : side a = true) {b : A}
    (hb : side b = last (headW x)) :
    fiber (low x) (coord x a * pr (val b)) x = 0 := by
  obtain ⟨h1,h2,_,h3⟩ := pair_spec (alt (pick x)) a ha
  have e : val b = ev [b] := by rw [cons, show ev [] = 1 from rfl, mul_one]
  rw [coord, ← map_mul, e, ← append]
  apply longer (fresh_right h1 b (hb.trans h3.symm))
  rw [List.length_append, h2]
  exact Nat.lt_succ_self _

theorem invS : ps⁻¹ = pr (val S) := by
  rw [val, prs, inv_eq_iff_mul_eq_one, ← sq, ps2]

theorem invT : pt⁻¹ = pr (val A.C) := by
  rw [val, map_pow, prt, inv_eq_iff_mul_eq_one, ← pow_succ', pt3]

theorem invT2 : (pt^2)⁻¹ = pr (val B) := by
  rw [val, prt, inv_eq_iff_mul_eq_one, ← pow_succ, pt3]

theorem p_s (i : ℕ) : pr (s^(2*i+1)) = ps := by
  rw [pow_succ, pow_mul, map_mul, map_pow, ← show z = s^2 from rfl, prz, one_pow, one_mul, prs]

theorem p_t (i : ℕ) : pr (t^(3*i+1)) = pt := by
  rw [pow_succ, pow_mul, cube, map_mul, map_pow, prz, one_pow, one_mul, prt]

theorem height_s (i : ℕ) : 0 ≤ h (s^(2*i+1)) := by
  rw [show s^(2*i+1) = (s^2)^i*s by rw [← pow_mul, pow_succ], hmul, hs]
  change 0 ≤ h (z^i) + 3
  rw [h_nat, hz]; omega

theorem height_t (i : ℕ) : h (t^(3*i+1)) = 6*(i : ℤ)+2 := by
  rw [show t^(3*i+1) = (t^3)^i*t by rw [← pow_mul, pow_succ], cube, hmul, ht', h_nat, hz]
  omega

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open A

def cost : List A → ℤ
  | [] => 0
  | a :: l => (if a = S ∧ l ≠ [] then 1 else 0) + cost l

def Weak (x : T) := ∃ (k : ℤ) (w : List A), Alt w ∧ 0 ≤ k + cost w ∧ x = z^k * ev w

theorem weak_one : Weak 1 := ⟨0, [], by simp [Alt], by simp [cost], by simp [ev]⟩

theorem strict_mk (k : ℤ) (w : List A) (hw : Alt w)
    (hn : 0 ≤ k + cost w) (hp : w = [] → 0 < k) :
    Weak (z^k * ev w) ∧ z^k * ev w ≠ 1 := by
  refine ⟨⟨k,w,hw,hn,rfl⟩, fun h1 => ?_⟩
  have e := read_normal k w hw
  rw [h1, letters, map_one] at e
  have he : w = [] := e.symm
  have ha := hp he
  rw [he] at h1
  have hh := height_normal k []
  rw [h1, show ev [] = 1 from rfl] at hh
  omega

def pos : Submonoid T where
  carrier := {g | g = 1 ∨ ∀ x, Weak x → Weak (g*x) ∧ g*x ≠ 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro g f (rfl | hg) hf
    · rwa [one_mul]
    rcases hf with rfl | hf
    · rw [mul_one]; exact Or.inr hg
    exact Or.inr fun x hx => by rw [mul_assoc]; exact hg _ (hf _ hx).1

theorem proper (x : T) (hx : x ∈ pos) (hy : x⁻¹ ∈ pos) : x = 1 := by
  rcases hx with hx | hx
  · exact hx
  rcases hy with hy | hy
  · exact inv_eq_one.mp hy
  have H := (hy _ weak_one).1
  rw [mul_one] at H
  exact False.elim ((hx _ H).2 (mul_inv_cancel _))

theorem pos_t : t ∈ pos := by
  right
  rintro _ ⟨k,w,hw,hk,rfl⟩
  rw [push, reduceT, ← mul_assoc, ← zpow_add]
  apply strict_mk _ _ (step _ hw).2.1
  · match w with
    | [] => simp [carryT, actT, cost] at *; omega
    | a :: l => cases a <;> simp [carryT, actT, cost] at * <;> omega
  · match w with
    | [] => simp [actT]
    | a :: l =>
      cases a <;> simp [actT, carryT]
      rintro rfl
      simp [cost] at hk
      omega

def b := s⁻¹ * t

theorem pos_b : b ∈ pos := by
  right
  rintro _ ⟨k,w,hw,hk,rfl⟩
  have e : b = z^(-1 : ℤ) * (s*t) := by unfold z b; group
  rw [e, mul_assoc, mul_assoc, push, reduceT, ← mul_assoc (z^k), ← zpow_add, push,
    reduceS, ← mul_assoc (z^(k + carryT w)), ← zpow_add, ← mul_assoc, ← zpow_add]
  apply strict_mk _ _ (step _ (step _ hw).2.1).1
  · match w with
    | [] => simp [carryS, carryT, actT, actS, cost] at *; omega
    | a :: l =>
      cases a
      · simp [carryS, carryT, actT, actS, cost] at *; omega
      · simp [carryS, carryT, actT, actS, cost] at *; omega
      · match l with
        | [] => simp [carryS, carryT, actT, actS, cost] at *; omega
        | a :: l => cases a <;> simp [carryS, carryT, actT, actS, cost] at * <;> omega
  · match w with
    | [] => simp [actS, actT]
    | a :: l =>
      cases a <;> simp [actS, actT, carryT]
      match l with
      | [] => simp
      | a :: l =>
        cases a <;> simp [carryS]
        rintro rfl
        simp [cost] at hk
        omega

theorem pos_z : z ∈ pos := by rw [← cube]; exact pos.pow_mem pos_t _
theorem pos_s : s ∈ pos := by
  have e : b * t^2 = s := by
    rw [b, mul_assoc, ← pow_succ', cube, z, sq, inv_mul_cancel_left]
  exact e ▸ pos.mul_mem pos_b (pos.pow_mem pos_t 2)

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open A

def Ready (w : List A) (x : T) :=
  x ∈ pos ∧ x⁻¹*z ∈ pos ∧
  ((w = [] ∨ ∃ l, w = S :: l) → x⁻¹*s ∈ pos) ∧
  (∀ a l, w = a :: l → side a = true → t⁻¹*x ∈ pos)

theorem prepare (w : List A) (hw : Alt w) : ∃ k : ℤ, Ready w (z^k * ev w) := by
  induction w with
  | nil =>
    exact ⟨0, by simp [ev, Ready, pos_z, pos_s]⟩
  | cons a l ih =>
    obtain ⟨k,hx,hy,hs',ht''⟩ := ih (List.IsChain.tail hw)
    let x := z^k * ev l
    change x ∈ pos at hx
    change x⁻¹*z ∈ pos at hy
    cases a with
    | S =>
      cases l with
      | nil =>
        refine ⟨0, ?_⟩
        simp [Ready, ev, val, pos_s, z, sq, side]
      | cons a l =>
        have ha : side a = true := by
          have := (List.isChain_cons_cons.mp hw).1
          cases a <;> simp [side] at this ⊢
        refine ⟨-1+k, ?_⟩
        have he : z^(-1+k) * ev (S :: a :: l) = s⁻¹ * x := by
          rw [zpow_add, cons, val, mul_assoc, ← push s, ← mul_assoc]
          congr 1
          unfold z
          group
        rw [he]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [b, mul_assoc, x] using pos.mul_mem pos_b (ht'' a l rfl ha)
        · rw [mul_inv_rev, inv_inv, mul_assoc, ← (central s).eq, ← mul_assoc]
          exact pos.mul_mem hy pos_s
        · intro _
          rw [mul_inv_rev, inv_inv, mul_assoc, ← sq]
          exact hy
        · simp [side]
    | B | C =>
      all_goals
        have h1 : x⁻¹*s ∈ pos := by
          cases l with
          | nil => exact hs' (Or.inl rfl)
          | cons a l =>
            have := (List.isChain_cons_cons.mp hw).1
            cases a
            · exact hs' (Or.inr ⟨_, rfl⟩)
            · simp [side] at this
            · simp [side] at this
        have h2 : x⁻¹*t ∈ pos := by
          simpa [b, ← mul_assoc] using pos.mul_mem h1 pos_b
        refine ⟨k, ?_⟩
        rw [cons, ← push]
      first
      | change Ready _ (t*x)
        refine ⟨pos.mul_mem pos_t hx, ?_, by simp, ?_⟩
        · rw [mul_inv_rev, mul_assoc, ← cube, pow_succ', inv_mul_cancel_left, sq, ← mul_assoc]
          exact pos.mul_mem h2 pos_t
        · intro _ _ _ _; rwa [inv_mul_cancel_left]
      | change Ready _ (t^2*x)
        refine ⟨pos.mul_mem (pos.pow_mem pos_t 2) hx, ?_, by simp, ?_⟩
        · rw [mul_inv_rev, mul_assoc, ← cube, pow_succ t 2, inv_mul_cancel_left]
          exact h2
        · intro _ _ _ _; rw [sq, mul_assoc, inv_mul_cancel_left]; exact pos.mul_mem pos_t hx

theorem pos_power (k : ℤ) (hk : 0 ≤ k) : z^k ∈ pos := by
  lift k to ℕ using hk
  rw [zpow_natCast]
  exact pos.pow_mem pos_z _

theorem total (x : T) : x ∈ pos ∨ x⁻¹ ∈ pos := by
  obtain ⟨k,w,hw,rfl⟩ := normal x
  obtain ⟨j,hj,hj',_⟩ := prepare w hw
  by_cases h0 : j ≤ k
  · left
    have he := pos.mul_mem (pos_power (k-j) (by omega)) hj
    rwa [← mul_assoc, ← zpow_add, sub_add_cancel] at he
  · right
    have he := pos.mul_mem hj' (pos_power (j-k-1) (by omega))
    rw [mul_inv_rev, ← zpow_neg, mul_assoc (ev w)⁻¹, ← zpow_add_one, mul_assoc, ← zpow_add,
      show -j + 1 + (j-k-1) = -k by omega, zpow_neg, ← mul_inv_rev] at he
    exact he

abbrev ord : LinearOrder T where
  le x y := x⁻¹*y ∈ pos
  le_refl x := by simp
  le_trans x y z h1 h2 := by simpa [mul_assoc] using pos.mul_mem h1 h2
  le_antisymm x y h1 h2 := inv_mul_eq_one.mp (proper _ h1 (by simpa using h2))
  le_total x y := by simpa using total (x⁻¹*y)
  toDecidableLE _ _ := Classical.propDecidable _

theorem unique : UniqueProds T := by
  let _ := ord
  have : MulLeftMono T := ⟨fun a x y hxy => by
    change (a*x)⁻¹*(a*y) ∈ pos
    simpa [mul_assoc] using (show x⁻¹*y ∈ pos from hxy)⟩
  infer_instance

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open MonoidAlgebra Finset Polynomial

theorem Above.vanish {x : R} {m : ℤ} (hx : Above m x) (a : T) (ha : h a < m) :
    x.coeff a = 0 := by
  by_contra e
  exact ha.not_ge (hx a (Finsupp.mem_support_iff.mpr e))

theorem Above.add {x y : R} {m : ℤ} (hx : Above m x) (hy : Above m y) : Above m (x+y) := by
  intro a ha
  by_contra! he
  simp [hx.vanish a he, hy.vanish a he] at ha

theorem Above.sub {x y : R} {m : ℤ} (hx : Above m x) (hy : Above m y) : Above m (x-y) := by
  intro a ha
  by_contra! he
  simp [hx.vanish a he, hy.vanish a he] at ha

theorem Above.right {x : R} {m : ℤ} (hx : Above m x) {g : T} (hg : 0 ≤ h g) :
    Above m (x * δ g) := by
  intro a ha
  by_contra! he
  have hh : h (a*g⁻¹) < m := by
    have := hmul (a*g⁻¹) g
    rw [inv_mul_cancel_right] at this
    omega
  simp [δ, hx.vanish _ hh] at ha

theorem Above.left {x : R} {m : ℤ} (hx : Above m x) {g : T} (hg : 0 ≤ h g) :
    Above m (δ g * x) := by
  intro a ha
  by_contra! he
  have hh : h (g⁻¹*a) < m := by
    have := hmul g (g⁻¹*a)
    rw [mul_inv_cancel_left] at this
    omega
  simp [δ, hx.vanish _ hh] at ha

theorem Above.low_le {x : R} {m : ℤ} (hx : Above m x) (hne : x ≠ 0) :
    m ≤ low x := by
  obtain ⟨a,ha,e⟩ := (peak (fun g => -h g) hne).1
  unfold low
  rw [← e, neg_neg]
  exact hx a ha

def polyD (n : ℕ) : ℚ[X] := ∑ k ∈ range n, (X ^ 6 : ℚ[X]) ^ k

theorem divisible {x y : R} {n : ℕ} {m : ℤ} (hx : Above m x)
    (he : x = y * D (n+1)) (g : H) : polyD (n+1) ∣ fiber m g x := by
  have : UniqueProds T := unique
  by_cases e : y = 0
  · simp [he, e]
  have h0 := hx.low_le (by rw [he]; exact mul_ne_zero e (den_ne (Nat.succ_ne_zero _)))
  rw [he, low_mul e (den_ne (Nat.succ_ne_zero _)), (den_info n).1, add_zero] at h0
  have hy : Above m y := fun a ha => h0.trans (above_low y a ha)
  refine ⟨fiber m g y, ?_⟩
  rw [he, D, mul_sum, map_sum, polyD, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [← δ_pow, fiber_right hy _ _ (by rw [h_nat, hz]; omega), map_pow, prz, one_pow, inv_one,
    mul_one, h_nat, hz, ← pow_mul]
  rw [show ((k : ℤ)*6).toNat = 6*k by omega]

theorem D_comm (n : ℕ) (x : R) : Commute (D n) x :=
  Commute.sum_left (range n) (fun k => δ z ^ k) x fun k _ => (δ_central x).pow_left k

theorem divide_pre {x y : R} {n : ℕ} {a : T} (ha : 0 ≤ h a)
    (he : (δ a - 1) * x = D (n+1) * y) (g : H) :
    polyD (n+1) ∣ X^(h a).toNat * fiber (low x) ((pr a)⁻¹ * g) x - fiber (low x) g x := by
  rw [sub_mul, one_mul, (D_comm _ _).eq] at he
  have hm := above_low x
  rw [← fiber_left hm _ _ ha, ← map_sub]
  exact divisible ((hm.left ha).sub hm) he _

theorem divide_post {x y : R} {n : ℕ} {a : T} (ha : 0 ≤ h a)
    (he : x * (1 + δ a) = y * D (n+1)) (g : H) :
    polyD (n+1) ∣ fiber (low x) g x + X^(h a).toNat * fiber (low x) (g * (pr a)⁻¹) x := by
  rw [mul_add, mul_one] at he
  have hm := above_low x
  rw [← fiber_right hm _ _ ha, ← map_add]
  exact divisible (hm.add (hm.right ha)) he _

theorem divide_post' {x y : R} {n : ℕ} {a : T} (ha : 0 ≤ h a)
    (he : x * (1 + δ a + δ (a^2)) = y * D (n+1)) (g : H) :
    polyD (n+1) ∣ fiber (low x) g x + X^(h a).toNat * fiber (low x) (g * (pr a)⁻¹) x +
      X^(h (a^2)).toNat * fiber (low x) (g * (pr (a^2))⁻¹) x := by
  rw [mul_add, mul_add, mul_one] at he
  have hm := above_low x
  have ha' : 0 ≤ h (a^2) := by rw [sq, hmul]; omega
  rw [← fiber_right hm _ _ ha, ← fiber_right hm _ _ ha', ← map_add, ← map_add]
  exact divisible ((hm.add (hm.right ha)).add (hm.right ha')) he _

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open A Polynomial

theorem preS (x : R) (i : ℕ) (u : R)
    (e : (δ s ^ (2*i+1) - 1)*x = D (2*i+1)*u) (f : first (headW x) = true)
    (a : A) (ha : side a = true) : polyD (2*i+1) ∣ component x a := by
  rw [← δ_pow] at e
  have he := divide_pre (height_s i) e (coord x a)
  rw [p_s, invS, coord_left x ha (b := S) (by rw [f]; decide), mul_zero, zero_sub,
    dvd_neg] at he
  exact he

theorem preT (x : R) (i : ℕ) (u : R)
    (e : (δ t ^ (3*i+1) - 1)*x = D (3*i+1)*u) :
    if first (headW x) then
      polyD (3*i+1) ∣ X^(6*i+2) * component x B - component x A.C
    else polyD (3*i+1) ∣ component x B ∧ polyD (3*i+1) ∣ component x A.C := by
  rw [← δ_pow] at e
  have ht0 : 0 ≤ h (t^(3*i+1)) := by rw [height_t]; omega
  split
  · rename_i h1
    have he := divide_pre ht0 e (coord x A.C)
    rw [p_t, coord, pair_step _ h1, height_t,
      show (6*(i : ℤ)+2).toNat = 6*i+2 by omega] at he
    exact he
  · rename_i h1
    have both (a : A) (ha : side a = true) : polyD (3*i+1) ∣ component x a := by
      have he := divide_pre ht0 e (coord x a)
      rw [p_t, invT, coord_left x ha (b := A.C) (Ne.symm h1), mul_zero, zero_sub,
        dvd_neg] at he
      exact he
    exact ⟨both B rfl, both A.C rfl⟩

theorem postS (x : R) (i : ℕ) (u : R)
    (e : x*(1 + δ s ^ (2*i+1)) = u*D (2*i+1)) (f : last (headW x) = false)
    (a : A) (ha : side a = true) : polyD (2*i+1) ∣ component x a := by
  rw [← δ_pow] at e
  have he := divide_post (height_s i) e (coord x a)
  rw [p_s, invS, coord_right x ha (b := S) f.symm, mul_zero, add_zero] at he
  exact he

theorem postT (x : R) (i : ℕ) (u : R)
    (e : x*(1 + δ t ^ (3*i+1) + (δ t ^ (3*i+1))^2) = u*D (3*i+1))
    (f : last (headW x) = true) (a : A) (ha : side a = true) :
    polyD (3*i+1) ∣ component x a := by
  rw [← δ_pow, ← δ_pow] at e
  have ht0 : 0 ≤ h (t^(3*i+1)) := by rw [height_t]; omega
  have he := divide_post' ht0 e (coord x a)
  rw [map_pow pr _ 2, p_t, invT, invT2, coord_right x ha (b := A.C) f.symm,
    coord_right x ha (b := B) f.symm, mul_zero, mul_zero, add_zero, add_zero] at he
  exact he

def M (i : ℕ) := D (2*i+1) * D (3*i+1)

theorem M_ne (i : ℕ) : M i ≠ 0 := by
  have : UniqueProds T := unique
  exact mul_ne_zero (den_ne (Nat.succ_ne_zero _)) (den_ne (Nat.succ_ne_zero _))

theorem M_span (i : ℕ) : spanH (M i) = 30*i := by
  have : UniqueProds T := unique
  rw [M, span_mul _ _ (M_ne i), (den_info _).2, (den_info _).2]
  omega

theorem M_join (x y : R) (i j : ℕ) (he : x*y = M i * M j) :
    last (headW x) = true ∨ first (headW y) = true := by
  have : UniqueProds T := unique
  apply join
  · rw [he]; exact mul_ne_zero (M_ne i) (M_ne j)
  · rw [he]
    exact ((den_support _).mul (den_support _)).mul ((den_support _).mul (den_support _))

end
end Presentation428302.NF

namespace Presentation428302
open Polynomial Finset

noncomputable def series (n : ℕ) : ℚ[X] := ∑ k ∈ range n, (X ^ 6 : ℚ[X]) ^ k

theorem series_add (m n : ℕ) :
    series (m + n) = series m + X ^ (6 * m) * series n := by
  simp only [series, sum_range_add, pow_add, pow_mul, mul_sum]

theorem series_coprime (m n : ℕ) (h : m.Coprime n) : IsCoprime (series m) (series n) := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := by simpa using h
    subst n
    simpa only [series, geom_sum_one] using (isCoprime_one_right (x := series 0))
  by_cases hn : n = 0
  · subst n
    have hm' : m = 1 := by simpa using h
    subst m
    simpa only [series, geom_sum_one] using (isCoprime_one_left (x := series 0))
  rcases le_total n m with hnm | hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [Nat.add_comm, series_add]
    exact (series_coprime k n (Nat.coprime_self_add_left.mp h)).add_mul_right_left _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Nat.add_comm, series_add]
    exact (series_coprime m k (Nat.coprime_self_add_right.mp h)).add_mul_right_right _
termination_by m + n
decreasing_by all_goals omega

theorem series_degree (n : ℕ) : (series (n+1)).natDegree = 6*n := by
  have h : series (n+1) * (X ^ 6 - 1) = X ^ (6 * (n+1)) - 1 := by
    rw [series, geom_sum_mul, pow_mul]
  have deg (k : ℕ) : ((X : ℚ[X]) ^ k - 1).natDegree = k := by
    simpa only [map_one] using (natDegree_X_pow_sub_C (n := k) (r := (1 : ℚ)))
  have hn : (X : ℚ[X]) ^ (6 * (n+1)) - 1 ≠ 0 := by
    intro e
    have he := deg (6 * (n+1))
    rw [e, natDegree_zero] at he
    omega
  rw [← h] at hn
  have hd := congrArg natDegree h
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), deg, deg] at hd
  omega

theorem series_ne (n : ℕ) : series (n+1) ≠ 0 := by
  cases n with
  | zero => simp [series]
  | succ n =>
    intro e
    have h := series_degree (n+1)
    rw [e, natDegree_zero] at h
    omega

theorem large_pair (i : ℕ) (hi : 0 < i) (p q d : ℚ[X]) (hd : d ≠ 0)
    (hc : IsCoprime (series (3*i+1)) d)
    (hp : d ∣ p) (hq : d ∣ q) (hne : p ≠ 0 ∨ q ≠ 0)
    (hm : series (3*i+1) ∣ X ^ (6*i+2) * p - q) :
    d.natDegree + 6*i < max p.natDegree q.natDegree := by
  by_contra! h
  have dm := hc.mul_dvd hm (dvd_sub (dvd_mul_of_dvd_right hp _) hq)
  have he : X ^ (6*i+2) * p - q = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt dm
    rw [natDegree_mul (series_ne _) hd, series_degree]
    have h1 := natDegree_sub_le (X ^ (6*i+2) * p) q
    have h2 := natDegree_mul_le (p := X ^ (6*i+2)) (q := p)
    rw [natDegree_X_pow] at h2
    omega
  have hp0 : p ≠ 0 := by
    intro e
    rw [e, mul_zero, zero_sub, neg_eq_zero] at he
    exact hne.elim (· e) (· he)
  have hdp := natDegree_le_of_dvd hp hp0
  have heq := congrArg natDegree (sub_eq_zero.mp he)
  rw [natDegree_X_pow_mul _ hp0] at heq
  omega

def Cross (i j : ℕ) : Prop :=
  (2*i+1).Coprime (2*j+1) ∧ (2*i+1).Coprime (3*j+1) ∧
  (3*i+1).Coprime (2*j+1) ∧ (3*i+1).Coprime (3*j+1)

def EndIndex (j : ℕ) (lastS : Bool) := if lastS then 3*j else 2*j

def Leading (i j width : ℕ) (firstT lastS : Bool) : Prop :=
  ∃ p q : ℚ[X], (p ≠ 0 ∨ q ≠ 0) ∧ max p.natDegree q.natDegree ≤ width ∧
    series (EndIndex j lastS + 1) ∣ p ∧ series (EndIndex j lastS + 1) ∣ q ∧
    if firstT then
      series (2*i+1) ∣ p ∧ series (2*i+1) ∣ q ∧
      series (3*i+1) ∣ X ^ (6*i+2) * p - q
    else series (3*i+1) ∣ p ∧ series (3*i+1) ∣ q

theorem width_bound {i j width : ℕ} {firstT lastS : Bool}
    (hi : 0 < i) (hj : 0 < j) (hc : Cross i j) (hi' : (3*i+1).Coprime (2*i+1))
    (h : Leading i j width firstT lastS) :
    18*i + 12*j ≤ width ∧ (18*i + 12*j = width → firstT = false ∧ lastS = false) := by
  obtain ⟨p, q, hn, hw, hp, hq, ht⟩ := h
  have ca : IsCoprime (series (2*i+1)) (series (EndIndex j lastS + 1)) := by
    apply series_coprime
    cases lastS
    · exact hc.1
    · exact hc.2.1
  have cb : IsCoprime (series (3*i+1)) (series (EndIndex j lastS + 1)) := by
    apply series_coprime
    cases lastS
    · exact hc.2.2.1
    · exact hc.2.2.2
  cases firstT with
  | false =>
    change series (3*i+1) ∣ p ∧ series (3*i+1) ∣ q at ht
    have hd : (series (3*i+1) * series (EndIndex j lastS + 1)).natDegree ≤ width := by
      rcases hn with h | h
      · exact (natDegree_le_of_dvd (cb.mul_dvd ht.1 hp) h).trans (max_le_iff.mp hw).1
      · exact (natDegree_le_of_dvd (cb.mul_dvd ht.2 hq) h).trans (max_le_iff.mp hw).2
    rw [natDegree_mul (series_ne _) (series_ne _), series_degree, series_degree] at hd
    cases lastS
    · change 6 * (3*i) + 6 * (2*j) ≤ width at hd
      exact ⟨by omega, fun _ => ⟨rfl, rfl⟩⟩
    · change 6 * (3*i) + 6 * (3*j) ≤ width at hd
      omega
  | true =>
    simp only [↓reduceIte] at ht
    have hd := large_pair i hi p q _ (mul_ne_zero (series_ne _) (series_ne _))
      ((series_coprime _ _ hi').mul_right cb) (ca.mul_dvd ht.1 hp)
      (ca.mul_dvd ht.2.1 hq) hn ht.2.2
    rw [natDegree_mul (series_ne _) (series_ne _), series_degree, series_degree] at hd
    have he : 2*j ≤ EndIndex j lastS := by
      unfold EndIndex
      split <;> omega
    omega

theorem incompatible {w v : ℕ} {a b c d : Bool}
    (h : Leading 2 5 w a b) (k : Leading 5 2 v c d)
    (sum : w + v = 210) (join : b = true ∨ c = true) : False := by
  have hw := width_bound (by decide) (by decide) (by unfold Cross; decide) (by decide) h
  have hv := width_bound (by decide) (by decide) (by unfold Cross; decide) (by decide) k
  rcases join with e | e
  · exact Bool.noConfusion (e.symm.trans (hw.2 (by omega)).2)
  · exact Bool.noConfusion (e.symm.trans (hv.2 (by omega)).1)

end Presentation428302

namespace Presentation428302
open Finset

variable {R : Type*} [Ring R]

structure Trefoil (R : Type*) [Ring R] where
  s : R
  t : R
  z : R
  hs : s ^ 2 = z
  ht : t ^ 3 = z
  central : ∀ x, Commute z x
  regular : ∀ x y, x * (z - 1) = y * (z - 1) → x = y
  cancel : ∀ n x y, x * (∑ k ∈ range n, z ^ k) = y * (∑ k ∈ range n, z ^ k) → n ≠ 0 → x = y

namespace Trefoil
variable (T : Trefoil R)

def geom (x : R) (n : ℕ) := ∑ k ∈ range n, x ^ k
def den (n : ℕ) := geom T.z n
def left (i : ℕ) := T.s ^ (2*i+1)
def right (i : ℕ) := T.t ^ (3*i+1)
def scale (i : ℕ) := T.den (2*i+1) * T.den (3*i+1)

theorem den_central (n : ℕ) (x : R) : Commute (T.den n) x :=
  Commute.sum_left (range n) (fun k => T.z ^ k) x fun k _ => (T.central x).pow_left k

theorem scale_central (i : ℕ) (x : R) : Commute (T.scale i) x :=
  (T.den_central _ _).mul_left (T.den_central _ _)

theorem left_sq (i : ℕ) : (T.left i) ^ 2 = T.z ^ (2*i+1) := by
  rw [left, ← pow_mul, Nat.mul_comm, pow_mul, T.hs]

theorem right_cube (i : ℕ) : (T.right i) ^ 3 = T.z ^ (3*i+1) := by
  rw [right, ← pow_mul, Nat.mul_comm, pow_mul, T.ht]

def lattice (i : ℕ) (x : R) : Prop :=
  (∃ u, x * (T.z - 1) = u * (T.left i - 1)) ∧
  (∃ v, x * (T.z - 1) = v * (T.right i - 1))

theorem norm_iff {y : R} {m n : ℕ} (hy : y ^ m = T.z ^ n) (hn : n ≠ 0) (x : R) :
    (∃ v, x * (T.z - 1) = v * (y - 1)) ↔ ∃ v, x * geom y m = v * T.den n := by
  have he : T.den n * (T.z - 1) = y ^ m - 1 := (geom_sum_mul _ _).trans (by rw [hy])
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, T.regular _ _ ?_⟩
    rw [mul_assoc, mul_assoc, he, (Commute.sub_left (T.central (geom y m))
      (Commute.one_left _)).symm.eq, ← mul_assoc, hv, mul_assoc, geom, mul_geom_sum]
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have hh := congrArg (fun a => a * (y - 1)) hv
    change x * geom y m * (y - 1) = v * T.den n * (y - 1) at hh
    rw [mul_assoc, geom, geom_sum_mul, ← he, (T.den_central n (T.z - 1)).eq,
      ← mul_assoc, mul_assoc v, (T.den_central n (y - 1)).eq, ← mul_assoc] at hh
    exact T.cancel n _ _ hh hn

theorem scale_mem (i : ℕ) : T.lattice i (T.scale i) := by
  rw [lattice, T.norm_iff (T.left_sq i) (Nat.succ_ne_zero _), T.norm_iff (T.right_cube i) (Nat.succ_ne_zero _)]
  constructor
  · refine ⟨T.den (3*i+1) * geom (T.left i) 2, ?_⟩
    rw [scale, mul_assoc, (T.den_central _ _).eq]
  · refine ⟨T.den (2*i+1) * geom (T.right i) 3, ?_⟩
    rw [scale, mul_assoc, (T.den_central (3*i+1) _).eq, mul_assoc]

theorem left_mem (i : ℕ) : T.lattice i ((T.left i - 1) * T.den (3*i+1)) := by
  rw [lattice, T.norm_iff (T.right_cube i) (Nat.succ_ne_zero _)]
  constructor
  · refine ⟨T.den (3*i+1) * (T.z - 1), ?_⟩
    rw [mul_assoc, ((T.den_central _ _).mul_left
      ((T.central _).sub_left (Commute.one_left _))).eq]
  · refine ⟨(T.left i - 1) * geom (T.right i) 3, ?_⟩
    rw [mul_assoc, (T.den_central _ _).eq, mul_assoc]

theorem right_mem (i : ℕ) : T.lattice i ((T.right i - 1) * T.den (2*i+1)) := by
  rw [lattice, T.norm_iff (T.left_sq i) (Nat.succ_ne_zero _)]
  constructor
  · refine ⟨(T.right i - 1) * geom (T.left i) 2, ?_⟩
    rw [mul_assoc, (T.den_central _ _).eq, mul_assoc]
  · refine ⟨T.den (2*i+1) * (T.z - 1), ?_⟩
    rw [mul_assoc, ((T.den_central _ _).mul_left
      ((T.central _).sub_left (Commute.one_left _))).eq]

structure ActionMap (i j : ℕ) (F : R → R) : Prop where
  lands : ∀ x, T.lattice i x → T.lattice j (F x)
  equivariant : ∀ a x, T.lattice i x → F (a * x) = a * F x

def Constraints (i j : ℕ) (C : R) : Prop :=
  (∃ u, (T.left i - 1) * C = T.den (2*i+1) * u) ∧
  (∃ v, (T.right i - 1) * C = T.den (3*i+1) * v) ∧
  (∃ u, C * geom (T.left j) 2 = u * T.den (2*j+1)) ∧
  (∃ v, C * geom (T.right j) 3 = v * T.den (3*j+1))

theorem constraints {i j : ℕ} {F : R → R} (h : T.ActionMap i j F) :
    T.Constraints i j (F (T.scale i)) := by
  have hm := h.lands _ (T.scale_mem i)
  rw [lattice, T.norm_iff (T.left_sq j) (Nat.succ_ne_zero _), T.norm_iff (T.right_cube j) (Nat.succ_ne_zero _)] at hm
  refine ⟨⟨F ((T.left i - 1) * T.den (3*i+1)), ?_⟩,
    ⟨F ((T.right i - 1) * T.den (2*i+1)), ?_⟩, hm⟩
  · rw [← h.equivariant _ _ (T.scale_mem i), ← h.equivariant _ _ (T.left_mem i),
      scale, ← mul_assoc, ← (T.den_central (2*i+1) _).eq, mul_assoc]
  · rw [← h.equivariant _ _ (T.scale_mem i), ← h.equivariant _ _ (T.right_mem i),
      scale, (T.den_central (2*i+1) _).eq, ← mul_assoc, ← (T.den_central (3*i+1) _).eq,
      mul_assoc]

theorem composition {i j : ℕ} {F G : R → R} (f : T.ActionMap i j F)
    (g : T.ActionMap j i G) (h : ∀ x, T.lattice i x → G (F x) = x) :
    F (T.scale i) * G (T.scale j) = T.scale j * T.scale i := by
  rw [← g.equivariant _ _ (T.scale_mem j), ← (T.scale_central j _).eq,
    g.equivariant _ _ (f.lands _ (T.scale_mem i)), h _ (T.scale_mem i)]


open Polynomial

structure WordData (T : Trefoil R) where
  width : R → ℕ
  width_mul : ∀ x y, x * y ≠ 0 → width (x * y) = width x + width y
  width_scale : ∀ i, width (T.scale i) = 30*i
  nonzero : ∀ i j, T.scale i * T.scale j ≠ 0
  firstT : R → Bool
  lastS : R → Bool
  p : R → ℚ[X]
  q : R → ℚ[X]
  active : ∀ x, x ≠ 0 → p x ≠ 0 ∨ q x ≠ 0
  support : ∀ x, max (p x).natDegree (q x).natDegree ≤ width x
  join : ∀ x y i j, x * y = T.scale i * T.scale j → lastS x = true ∨ firstT y = true
  prefixS : ∀ x i u, (T.left i - 1) * x = T.den (2*i+1) * u →
    firstT x = true → series (2*i+1) ∣ p x ∧ series (2*i+1) ∣ q x
  prefixT : ∀ x i v, (T.right i - 1) * x = T.den (3*i+1) * v →
    if firstT x then series (3*i+1) ∣ X ^ (6*i+2) * p x - q x
    else series (3*i+1) ∣ p x ∧ series (3*i+1) ∣ q x
  suffixS : ∀ x j u, x * geom (T.left j) 2 = u * T.den (2*j+1) →
    lastS x = false → series (2*j+1) ∣ p x ∧ series (2*j+1) ∣ q x
  suffixT : ∀ x j v, x * geom (T.right j) 3 = v * T.den (3*j+1) →
    lastS x = true → series (3*j+1) ∣ p x ∧ series (3*j+1) ∣ q x

theorem leading (W : WordData T) {x : R} {i j : ℕ} (hx : x ≠ 0)
    (h : T.Constraints i j x) : Leading i j (W.width x) (W.firstT x) (W.lastS x) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨r, hr⟩, ⟨w, hw⟩⟩ := h
  have hlast : series (EndIndex j (W.lastS x) + 1) ∣ W.p x ∧
      series (EndIndex j (W.lastS x) + 1) ∣ W.q x := by
    cases he : W.lastS x
    · exact W.suffixS x j r hr he
    · exact W.suffixT x j w hw he
  refine ⟨_, _, W.active x hx, W.support x, hlast.1, hlast.2, ?_⟩
  have ht := W.prefixT x i v hv
  split
  · rename_i he
    have hs := W.prefixS x i u hu he
    rw [if_pos he] at ht
    exact ⟨hs.1, hs.2, ht⟩
  · rename_i he
    rw [if_neg he] at ht
    exact ht

theorem no_retraction (W : WordData T) {F G : R → R} (f : T.ActionMap 2 5 F)
    (g : T.ActionMap 5 2 G) (h : ∀ x, T.lattice 2 x → G (F x) = x) : False := by
  have eq := T.composition f g h
  have nz : F (T.scale 2) * G (T.scale 5) ≠ 0 := by rw [eq]; exact W.nonzero 5 2
  have hg := T.leading W (right_ne_zero_of_mul nz) (T.constraints g)
  have hf := T.leading W (left_ne_zero_of_mul nz) (T.constraints f)
  apply incompatible hf hg _ (W.join _ _ _ _ eq)
  rw [← W.width_mul _ _ nz, eq, W.width_mul _ _ (W.nonzero 5 2),
    W.width_scale, W.width_scale]

end Trefoil
end Presentation428302

namespace Presentation428302.Trefoil

variable {R : Type*} [Ring R] (T : Trefoil R)

def cycle (i : ℕ) (p : R × R) : Prop :=
  p.1 * (T.left i - 1) = p.2 * (T.right i - 1)

def linked (i : ℕ) (x : R) (p : R × R) : Prop :=
  x * (T.z - 1) = p.1 * (T.left i - 1) ∧ x * (T.z - 1) = p.2 * (T.right i - 1)

theorem linked_mul {i : ℕ} {x : R} {p : R × R} (h : T.linked i x p) (a : R) :
    T.linked i (a * x) (a * p.1, a * p.2) :=
  ⟨by rw [mul_assoc, h.1, ← mul_assoc], by rw [mul_assoc, h.2, ← mul_assoc]⟩

theorem linked_cycle {i : ℕ} {x : R} {p : R × R} (h : T.linked i x p) : T.cycle i p :=
  h.1.symm.trans h.2

theorem linked_lattice {i : ℕ} {x : R} {p : R × R} (h : T.linked i x p) : T.lattice i x :=
  ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩

theorem cancel_diff {y : R} {m n : ℕ} (hy : y ^ m = T.z ^ n) (hn : n ≠ 0)
    {a b : R} (h : a * (y - 1) = b * (y - 1)) : a = b := by
  have e : T.den n * (T.z - 1) = y ^ m - 1 := (geom_sum_mul _ _).trans (by rw [hy])
  apply T.cancel n _ _ _ hn
  apply T.regular
  change a * T.den n * (T.z - 1) = b * T.den n * (T.z - 1)
  rw [mul_assoc, mul_assoc, e, ← mul_geom_sum, ← mul_assoc, ← mul_assoc, h]

theorem unique_pair {i : ℕ} {x : R} {p q : R × R}
    (hp : T.linked i x p) (hq : T.linked i x q) : p = q :=
  Prod.ext (T.cancel_diff (T.left_sq i) (Nat.succ_ne_zero _) (hp.1.symm.trans hq.1))
    (T.cancel_diff (T.right_cube i) (Nat.succ_ne_zero _) (hp.2.symm.trans hq.2))

def Intersection : Prop :=
  ∀ u v : R, u * (T.s - 1) = v * (T.t - 1) → ∃ x, x * (T.z - 1) = u * (T.s - 1)

theorem cycle_exists (H : T.Intersection) {i : ℕ} {p : R × R} (h : T.cycle i p) :
    ∃ x, T.linked i x p := by
  have a : p.1 * geom T.s (2*i+1) * (T.s-1) = p.1 * (T.left i-1) := by
    rw [mul_assoc, geom, geom_sum_mul, left]
  have b : p.2 * geom T.t (3*i+1) * (T.t-1) = p.2 * (T.right i-1) := by
    rw [mul_assoc, geom, geom_sum_mul, right]
  obtain ⟨x, hx⟩ := H _ _ (a.trans (h.trans b.symm))
  exact ⟨x, hx.trans a, (hx.trans a).trans h⟩

theorem lattice_exists {i : ℕ} {x : R} (h : T.lattice i x) : ∃ p, T.linked i x p := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  exact ⟨(u, v), hu, hv⟩

structure CycleMap (i j : ℕ) (f : R × R → R × R) : Prop where
  lands : ∀ p, T.cycle i p → T.cycle j (f p)
  equivariant : ∀ a p, T.cycle i p → f (a * p.1, a * p.2) = (a * (f p).1, a * (f p).2)

theorem transfer (H : T.Intersection) {i j : ℕ} {f : R × R → R × R}
    (hf : T.CycleMap i j f) :
    ∃ F, T.ActionMap i j F ∧ ∀ x p, T.linked i x p → T.linked j (F x) (f p) := by
  classical
  have hex : ∀ x, ∃ y, ∀ p, T.linked i x p → T.linked j y (f p) := by
    intro x
    by_cases h : T.lattice i x
    · obtain ⟨p, hp⟩ := T.lattice_exists h
      obtain ⟨y, hy⟩ := T.cycle_exists H (hf.lands p (T.linked_cycle hp))
      refine ⟨y, fun q hq => ?_⟩
      rw [T.unique_pair hq hp]
      exact hy
    · exact ⟨0, fun _ hp => False.elim (h (T.linked_lattice hp))⟩
  choose F hF using hex
  refine ⟨F, ⟨?_, ?_⟩, hF⟩
  · intro x hx
    obtain ⟨p, hp⟩ := T.lattice_exists hx
    exact T.linked_lattice (hF x p hp)
  · intro a x hx
    obtain ⟨p, hp⟩ := T.lattice_exists hx
    have h1 := hF _ _ (T.linked_mul hp a)
    rw [hf.equivariant a p (T.linked_cycle hp)] at h1
    exact T.regular _ _ (h1.1.trans (T.linked_mul (hF x p hp) a).1.symm)

theorem no_cycle_retraction (W : WordData T) (H : T.Intersection)
    {f g : R × R → R × R} (hf : T.CycleMap 2 5 f) (hg : T.CycleMap 5 2 g)
    (h : ∀ p, T.cycle 2 p → g (f p) = p) : False := by
  obtain ⟨F, hF, h1⟩ := T.transfer H hf
  obtain ⟨G, hG, h2⟩ := T.transfer H hg
  apply T.no_retraction W hF hG
  intro x hx
  obtain ⟨p, hp⟩ := T.lattice_exists hx
  have he := h2 _ _ (h1 x p hp)
  rw [h p (T.linked_cycle hp)] at he
  exact T.regular _ _ (he.1.trans hp.1.symm)

end Presentation428302.Trefoil

namespace Presentation428302.NF
noncomputable section
open A Finset

def model : Trefoil R where
  s := δ s
  t := δ t
  z := δ z
  hs := (δ_pow s 2).symm
  ht := by rw [← δ_pow, cube]
  central := δ_central
  regular := by
    have : UniqueProds T := unique
    intro x y e
    exact mul_right_cancel₀ diff_ne e
  cancel := by
    have : UniqueProds T := unique
    intro n x y e hn
    exact mul_right_cancel₀ (den_ne hn) e

theorem model_intersection : model.Intersection := intersection

theorem geom2 (x : R) : Trefoil.geom x 2 = 1 + x := by
  simp [Trefoil.geom, Finset.sum_range_succ]

theorem geom3 (x : R) : Trefoil.geom x 3 = 1 + x + x^2 := by
  simp [Trefoil.geom, Finset.sum_range_succ]

def dataT : model.WordData where
  width := spanH
  width_mul := by
    have : UniqueProds T := unique
    exact span_mul
  width_scale := M_span
  nonzero := by
    have : UniqueProds T := unique
    exact fun i j => mul_ne_zero (M_ne i) (M_ne j)
  firstT := fun x => first (headW x)
  lastS := fun x => last (headW x)
  p := fun x => component x B
  q := fun x => component x A.C
  active := fun _ e => component_active e
  support := fun x => max_le (fiber_degree x _) (fiber_degree x _)
  join := M_join
  prefixS := by
    intro x i u e hf
    exact ⟨preS x i u e hf B rfl, preS x i u e hf A.C rfl⟩
  prefixT := preT
  suffixS := by
    intro x i u e hf
    rw [geom2] at e
    exact ⟨postS x i u e hf B rfl, postS x i u e hf A.C rfl⟩
  suffixT := by
    intro x i u e hf
    rw [geom3] at e
    exact ⟨postT x i u e hf B rfl, postT x i u e hf A.C rfl⟩

theorem no_split {f g : R × R → R × R} (hf : model.CycleMap 2 5 f)
    (hg : model.CycleMap 5 2 g) (e : ∀ p, model.cycle 2 p → g (f p) = p) : False :=
  model.no_cycle_retraction dataT model_intersection hf hg e

theorem no_split_explicit {f g : R × R → R × R}
    (hf : ∀ p : R × R, p.1 * (δ s ^ 5 - 1) = p.2 * (δ t ^ 7 - 1) →
      (f p).1 * (δ s ^ 11 - 1) = (f p).2 * (δ t ^ 16 - 1))
    (hg : ∀ p : R × R, p.1 * (δ s ^ 11 - 1) = p.2 * (δ t ^ 16 - 1) →
      (g p).1 * (δ s ^ 5 - 1) = (g p).2 * (δ t ^ 7 - 1))
    (ef : ∀ a (p : R × R), p.1 * (δ s ^ 5 - 1) = p.2 * (δ t ^ 7 - 1) →
      f (a*p.1, a*p.2) = (a*(f p).1, a*(f p).2))
    (eg : ∀ a (p : R × R), p.1 * (δ s ^ 11 - 1) = p.2 * (δ t ^ 16 - 1) →
      g (a*p.1, a*p.2) = (a*(g p).1, a*(g p).2))
    (e : ∀ p : R × R, p.1 * (δ s ^ 5 - 1) = p.2 * (δ t ^ 7 - 1) → g (f p) = p) :
    False := no_split (f := f) (g := g) ⟨hf,ef⟩ ⟨hg,eg⟩ e

end
end Presentation428302.NF

namespace Presentation428302
open OMA.S_mo_428302

variable {G : Type*} [Group G]

theorem recover (x s t : G) (i : ℕ) (h : s ^ 2 = t ^ 3)
    (hs : Commute x (s ^ (2 * i + 1))) (ht : Commute x (t ^ (3 * i + 1))) :
    Commute x s ∧ Commute x t := by
  have ha : Commute x ((s ^ 2) ^ (2 * i + 1)) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact hs.pow_right _
  have hb : Commute x ((s ^ 2) ^ (3 * i + 1)) := by
    rw [h, ← pow_mul, Nat.mul_comm, pow_mul]
    exact ht.pow_right _
  have hi : Commute x ((s ^ 2) ^ i) := by
    have he : 3 * i + 1 = 2 * i + 1 + i := by omega
    rw [he, pow_add] at hb
    simpa only [inv_mul_cancel_left] using ha.inv_right.mul_right hb
  rw [pow_succ, pow_mul] at hs ht
  refine ⟨?_, ?_⟩
  · simpa only [inv_mul_cancel_left] using hi.inv_right.mul_right hs
  · rw [h] at hi
    simpa only [inv_mul_cancel_left] using hi.inv_right.mul_right ht

def relations (i : ℕ) : Set (FreeGroup (Fin 3)) :=
  Set.range fun m => FreeGroup.mk (relator i m)

theorem evalPow (f : FreeGroup (Fin 3) →* G) (a : Fin 3) (e : Bool) (n : ℕ) :
    f (FreeGroup.mk (OMA.S_mo_428302.pow a e n)) =
      (if e then f (FreeGroup.of a) else (f (FreeGroup.of a))⁻¹) ^ n := by
  induction n with
  | zero => exact (map_one f).trans (pow_zero _).symm
  | succ n ih =>
    have h : f (FreeGroup.mk [(a, e)]) =
        (if e then f (FreeGroup.of a) else (f (FreeGroup.of a))⁻¹) := by
      cases e
      · exact map_inv f (FreeGroup.of a)
      · rfl
    change f (FreeGroup.mk [(a, e)] * FreeGroup.mk (OMA.S_mo_428302.pow a e n)) = _
    rw [map_mul, h, ih, pow_succ']

theorem evalComm (f : FreeGroup (Fin 3) →* G) (a b : Fin 3) (m n : ℕ) :
    f (FreeGroup.mk (comm a m b n)) = 1 ↔
      Commute (f (FreeGroup.of a) ^ m) (f (FreeGroup.of b) ^ n) := by
  simp only [OMA.S_mo_428302.comm, ← FreeGroup.mul_mk, map_mul, evalPow, Bool.false_eq_true,
    ↓reduceIte, inv_pow, one_mul, mul_inv_eq_iff_eq_mul, Commute, SemiconjBy]

theorem factors (f : FreeGroup (Fin 3) →* G) (i : ℕ) :
    (∀ w ∈ relations i, f w = 1) ↔
      f (FreeGroup.of 1) ^ 2 = f (FreeGroup.of 2) ^ 3 ∧
      Commute (f (FreeGroup.of 0) ^ 2) (f (FreeGroup.of 1)) ∧
      Commute (f (FreeGroup.of 0) ^ 2) (f (FreeGroup.of 2)) := by
  have h0 : f (FreeGroup.mk (relator i 0)) = 1 ↔
      f (FreeGroup.of 1) ^ 2 = f (FreeGroup.of 2) ^ 3 := by
    simp only [relator, ← FreeGroup.mul_mk, map_mul, evalPow, Bool.false_eq_true,
      ↓reduceIte, inv_pow, mul_inv_eq_one]
  simp only [relations, Set.forall_mem_range]
  constructor
  · intro h
    exact ⟨h0.mp (h 0), recover _ _ _ i (h0.mp (h 0))
      ((evalComm f 0 1 2 (2 * i + 1)).mp (h 1))
      ((evalComm f 0 2 2 (3 * i + 1)).mp (h 2))⟩
  · rintro ⟨h, hs, ht⟩ m
    fin_cases m
    · exact h0.mpr h
    · exact (evalComm f 0 1 2 (2 * i + 1)).mpr (hs.pow_right _)
    · exact (evalComm f 0 2 2 (3 * i + 1)).mpr (ht.pow_right _)

theorem included (i j : ℕ) :
    Subgroup.normalClosure (relations i) ≤ Subgroup.normalClosure (relations j) := by
  apply Subgroup.normalClosure_le_normal
  intro w hw
  apply PresentedGroup.mk_eq_one_iff.mp
  exact ((factors _ i).mpr ((factors _ j).mp fun _ h => PresentedGroup.one_of_mem h)) w hw

theorem sameRelations (i j : ℕ) :
    Subgroup.normalClosure (relations i) = Subgroup.normalClosure (relations j) :=
  le_antisymm (included i j) (included j i)

end Presentation428302

namespace Presentation428302.NF
noncomputable section

abbrev G (i : ℕ) := PresentedGroup (relations i)
def gen (i : ℕ) (a : Fin 3) : G i := PresentedGroup.of a

def mkG {L : Type} [Group L] (i : ℕ) (r a b : L)
    (he : a^2 = b^3) (hr : r^2 = 1) : G i →* L :=
  PresentedGroup.toGroup (f := fun j => if j = 0 then r else if j = 1 then a else b)
    ((factors _ i).mpr (by
      simp only [FreeGroup.lift_apply_of]
      change a^2 = b^3 ∧ Commute (r^2) a ∧ Commute (r^2) b
      rw [hr]
      exact ⟨he, Commute.one_left _, Commute.one_left _⟩))

theorem mk_gen {L : Type} [Group L] (i : ℕ) (r a b : L)
    (he : a^2 = b^3) (hr : r^2 = 1) (j : Fin 3) :
    mkG i r a b he hr (gen i j) = if j = 0 then r else if j = 1 then a else b :=
  PresentedGroup.toGroup.of _

def q (i : ℕ) : G i →* T := mkG i 1 s t cube.symm (one_pow _)
theorem qr (i : ℕ) : q i (gen i 0) = 1 := mk_gen _ _ _ _ _ _ _
theorem qs (i : ℕ) : q i (gen i 1) = s := mk_gen _ _ _ _ _ _ _
theorem qt (i : ℕ) : q i (gen i 2) = t := mk_gen _ _ _ _ _ _ _

theorem relG (i : ℕ) : gen i 1 ^ 2 = gen i 2 ^ 3 ∧
    Commute (gen i 0 ^ 2) (gen i 1) ∧ Commute (gen i 0 ^ 2) (gen i 2) :=
  (factors (PresentedGroup.mk (relations i)) i).mp fun _ e => PresentedGroup.one_of_mem e

theorem r_central (i : ℕ) (g : G i) : Commute (gen i 0 ^ 2) g := by
  refine Subgroup.mem_centralizer_iff.mp (PresentedGroup.generated_by (relations i)
    (Subgroup.centralizer {gen i 0 ^ 2}) ?_ g) _ rfl
  intro j
  rw [Subgroup.mem_centralizer_iff]
  rintro _ (rfl : _ = gen i 0 ^ 2)
  fin_cases j
  · exact (Commute.refl (gen i 0)).pow_left 2
  · exact (relG i).2.1
  · exact (relG i).2.2

abbrev F := T × Bool
open scoped Classical in
def sw (p : F) : F := if p.1 = 1 then (p.1,!p.2) else p

theorem sw2 (p : F) : sw (sw p) = p := by
  rcases p with ⟨a,b⟩
  by_cases e : a = 1 <;> simp [sw,e]

def swapF : Equiv.Perm F := ⟨sw,sw,sw2,sw2⟩
def transF : T →* Equiv.Perm F where
  toFun g := (Equiv.mulLeft g).prodCongr (Equiv.refl Bool)
  map_one' := by ext p <;> simp
  map_mul' := by intro g k; ext p <;> simp [mul_assoc]

def actionG (i : ℕ) := mkG i swapF (transF s) (transF t)
  (by rw [← map_pow, ← map_pow, cube]; rfl) (by rw [sq]; exact Equiv.ext sw2)

theorem act_r (i : ℕ) : actionG i (gen i 0) = swapF := mk_gen _ _ _ _ _ _ _
theorem act_s (i : ℕ) : actionG i (gen i 1) = transF s := mk_gen _ _ _ _ _ _ _
theorem act_t (i : ℕ) : actionG i (gen i 2) = transF t := mk_gen _ _ _ _ _ _ _

theorem act_fst (i : ℕ) (g : G i) (p : F) : (actionG i g p).1 = q i g * p.1 := by
  let J : Subgroup (G i) := {
    carrier := {u | ∀ x : F, (actionG i u x).1 = q i u * x.1}
    one_mem' := by intro x; simp
    mul_mem' := by
      intro u v hu hv x
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, hu, hv, mul_assoc]
    inv_mem' := by
      intro u hu x
      rw [map_inv, map_inv, eq_inv_mul_iff_mul_eq, ← hu]
      simp }
  suffices g ∈ J from this p
  refine PresentedGroup.generated_by _ _ ?_ g
  intro j
  change ∀ x : F, (actionG i (gen i j) x).1 = q i (gen i j) * x.1
  intro x
  fin_cases j
  · change (actionG i (gen i 0) x).1 = q i (gen i 0) * x.1
    rw [act_r, qr, one_mul]
    change (sw x).1 = _
    unfold sw; split <;> rfl
  · change (actionG i (gen i 1) x).1 = q i (gen i 1) * x.1
    rw [act_s, qs]; rfl
  · change (actionG i (gen i 2) x).1 = q i (gen i 2) * x.1
    rw [act_t, qt]; rfl

theorem center_killed (i : ℕ) (g : G i) (hg : Commute g (gen i 0)) : q i g = 1 := by
  have e := (hg.map (actionG i)).eq
  rw [act_r] at e
  let p : F := (1,false)
  have h1 := congrArg (fun a : Equiv.Perm F => a p) e
  change actionG i g (sw p) = sw (actionG i g p) at h1
  by_contra hn
  have h2 : (actionG i g p).1 ≠ 1 := by rw [act_fst]; simpa [p] using hn
  have h3 : sw (actionG i g p) = actionG i g p := if_neg h2
  rw [h3] at h1
  have h4 := (actionG i g).injective h1
  simp [p,sw] at h4

theorem kills_r {i j : ℕ} (φ : G i →* G j) (hf : Function.Surjective φ) :
    q j (φ (gen i 0)) = 1 := by
  obtain ⟨a,ha⟩ := hf (gen j 0)
  have hc := (r_central i a).map φ
  rw [ha] at hc
  have h1 := center_killed j _ hc
  rw [map_pow, map_pow, sq] at h1
  have eq := (inv_eq_iff_mul_eq_one).mpr h1
  rcases total (q j (φ (gen i 0))) with h|h
  · exact proper _ h (eq.symm ▸ h)
  · exact proper _ (eq ▸ h) h

theorem q_surjective (i : ℕ) : Function.Surjective (q i) := by
  let r := lift (gen i 1) (gen i 2) (relG i).1
  have e : (q i).comp r = MonoidHom.id T := by
    apply PresentedGroup.ext
    intro a
    cases a
    · change q i (r s) = s
      unfold r; rw [lift_s, qs]
    · change q i (r t) = t
      unfold r; rw [lift_t, qt]
  exact fun x => ⟨r x, DFunLike.congr_fun e x⟩

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open A

theorem letter_val (a : A) : letters (val a) = [a] := by
  have e : ev [a] = val a := by rw [cons, show ev [] = 1 from rfl, mul_one]
  rw [← e]
  exact read_ev _ (by simp [Alt])

theorem commute_empty (g : T) (hc : ∀ x, Commute g x) : letters g = [] := by
  by_contra hn
  obtain ⟨a,ha⟩ : ∃ a : A, side a ≠ first (letters g) := by
    cases first (letters g)
    · exact ⟨B, by decide⟩
    · exact ⟨S, by decide⟩
  have he := concatenate (val a) g (by rw [letter_val]; exact fresh_left (alt g) a ha)
  rw [letter_val, ← (hc _).eq] at he
  rcases product g (val a) with h1|h1
  · rw [he, letter_val] at h1
    have hh := congrArg first h1
    rw [first, first, List.head?_append_of_ne_nil _ hn] at hh
    exact ha hh
  · rw [len, he, List.length_append, len, len, letter_val] at h1
    omega

theorem center (g : T) (hc : ∀ x, Commute g x) : ∃ k : ℤ, g = z^k := by
  obtain ⟨k,e⟩ := form g
  rw [commute_empty g hc, show ev [] = 1 from rfl, mul_one] at e
  exact ⟨k,e⟩

theorem attach (x y : T) (e : last (letters x) = first (letters y)) :
    letters (x*y) = letters x ++ letters y := by
  apply concatenate
  refine List.IsChain.append (alt x) (alt y) ?_
  intro a ha b hb
  rw [Option.mem_def] at ha hb
  simp [first,last,ha,hb] at e
  exact fun eq => by rw [eq] at e; cases side b <;> simp_all

theorem empty_pr {x : T} (e : pr x = 1) : letters x = [] := by rw [letters,e]; rfl

theorem nonempty_h {x : T} (hh : ¬ (6 : ℤ) ∣ h x) : letters x ≠ [] := by
  intro e
  obtain ⟨k,he⟩ := form x
  apply hh
  rw [he,height_normal,e,show ev [] = 1 from rfl,h_one,add_zero]
  exact ⟨k,mul_comm _ _⟩

theorem ends {x : T} (hn : letters x ≠ []) (hp : pr (x^2) = 1 ∨ pr (x^3) = 1) :
    last (letters x) ≠ first (letters x) := by
  intro e
  have h1 := attach x x e
  rcases hp with hp|hp
  · rw [sq] at hp
    rw [empty_pr hp] at h1
    exact hn (List.append_eq_nil_iff.mp h1.symm).1
  · have h2 := attach (x*x) x (by
      rw [h1, last, List.getLast?_append_of_ne_nil _ hn]; exact e)
    rw [pow_succ, sq] at hp
    rw [empty_pr hp] at h2
    exact hn (List.append_eq_nil_iff.mp h2.symm).2

theorem shorten {x : T} {a : A} {l : List A} (e : letters x = a :: l) (hl : l ≠ [])
    (hp : pr (x^2) = 1 ∨ pr (x^3) = 1) :
    len ((val a)⁻¹ * x * val a) < len x := by
  have he : pr x = pr (val a) * pr (ev l) := by
    rw [← pr_ev x, e, cons, map_mul]
  have er : letters ((val a)⁻¹ * x * val a) = letters (ev l * val a) := by
    simp only [letters, map_mul, map_inv, he, inv_mul_cancel_left]
  have hw : Alt l := List.IsChain.tail (show Alt (a::l) by rw [← e]; exact alt _)
  have el : letters (ev l) = l := read_ev _ hw
  rw [len, er, len, e, List.length_cons]
  rcases product (ev l) (val a) with h|h
  · have h1 := alt (ev l * val a)
    rw [h, el, letter_val] at h1
    have h2 := (List.isChain_append.mp h1).2.2
    have ne := ends (show letters x ≠ [] by rw [e]; simp) hp
    apply False.elim
    apply ne
    rw [e, first, last, show (a::l) = [a] ++ l from rfl,
      List.getLast?_append_of_ne_nil _ hl]
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hl)
    have h3 := h2 u hu a rfl
    rw [hu]
    change (!side u) = side a
    cases h4 : side u <;> cases h5 : side a <;> simp_all
  · rw [len, len, el, len, letter_val] at h
    exact h

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open A

theorem h_inv (x : T) : h x⁻¹ = -h x := by
  have e := hmul x x⁻¹
  rw [mul_inv_cancel, h_one] at e
  omega

structure Signed (σ : T →* T) (k : ℤ) : Prop where
  onto : Function.Surjective σ
  sign : k = 1 ∨ k = -1
  zval : σ z = z^k
  sval : h (σ s) = k*3
  tval : h (σ t) = k*2

theorem signed {σ : T →* T} (hsur : Function.Surjective σ) : ∃ k, Signed σ k := by
  have hc (g : T) : Commute (σ z) g := by
    obtain ⟨u,rfl⟩ := hsur g
    exact (central u).map σ
  obtain ⟨k,hk⟩ := center _ hc
  have hz' : h (σ z) = k * 6 := by rw [hk,hpow,hz]
  have ha : h (σ s) = k * 3 := by
    have he : σ z = (σ s)^2 := map_pow σ s 2
    rw [he, sq, hmul] at hz'
    omega
  have hb : h (σ t) = k * 2 := by
    rw [← cube, map_pow, pow_succ, sq, hmul, hmul] at hz'
    omega
  have hh (x : T) : h (σ x) = k * h x := by
    induction x using gen_ind with
    | a => rw [map_one,h_one,mul_zero]
    | b x ih => rw [map_mul, hmul, hmul, ih, ha, hs, mul_add]
    | c x ih => rw [map_mul, hmul, hmul, ih, hb, ht', mul_add]
    | d x ih => rw [map_mul, hmul, hmul, ih, map_inv, h_inv, h_inv, hz', hz, mul_add, mul_neg]
  refine ⟨k,hsur,?_,hk,ha,hb⟩
  obtain ⟨g,hg⟩ := hsur (s*t⁻¹)
  have he := hh g
  rw [hg, hmul, h_inv, hs, ht'] at he
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_,he⟩)

def turn (σ : T →* T) (u : T) : T →* T where
  toFun x := u⁻¹ * σ x * u
  map_one' := by simp
  map_mul' := by intro x y; simp [mul_assoc]

theorem turn_apply (σ : T →* T) (u x : T) : turn σ u x = u⁻¹ * σ x * u := rfl

theorem turn_turn (σ : T →* T) (u v : T) : turn (turn σ u) v = turn σ (u*v) := by
  apply MonoidHom.ext
  intro x
  simp [turn_apply,mul_assoc]

variable {σ : T →* T} {k : ℤ}

theorem Signed.turns (e : Signed σ k) (u : T) : Signed (turn σ u) k := by
  refine ⟨?_,e.sign,?_,?_,?_⟩
  · intro x
    obtain ⟨a,ha⟩ := e.onto (u*x*u⁻¹)
    exact ⟨a, by rw [turn_apply, ha]; group⟩
  · rw [turn_apply, e.zval, mul_assoc, ((central u).zpow_left k).eq, inv_mul_cancel_left]
  · rw [turn_apply, hmul, hmul, h_inv, e.sval]; omega
  · rw [turn_apply, hmul, hmul, h_inv, e.tval]; omega

theorem Signed.powS (e : Signed σ k) : pr ((σ s)^2) = 1 := by
  rw [← map_pow, ← show z = s^2 from rfl, e.zval, map_zpow, prz, one_zpow]

theorem Signed.powT (e : Signed σ k) : pr ((σ t)^3) = 1 := by
  rw [← map_pow, cube, e.zval, map_zpow, prz, one_zpow]

theorem Signed.neS (e : Signed σ k) : letters (σ s) ≠ [] := by
  apply nonempty_h
  rw [e.sval]
  have := e.sign
  omega

theorem Signed.neT (e : Signed σ k) : letters (σ t) ≠ [] := by
  apply nonempty_h
  rw [e.tval]
  have := e.sign
  omega

theorem Signed.shortS (e : Signed σ k) : ∃ u a, letters (turn σ u s) = [a] := by
  classical
  have ex : ∃ n, ∃ u, len (turn σ u s) = n := ⟨_,1,rfl⟩
  obtain ⟨u,hu⟩ := Nat.find_spec ex
  have he := e.turns u
  cases hw : letters (turn σ u s) with
  | nil => exact False.elim (he.neS hw)
  | cons a l =>
    by_cases h0 : l = []
    · exact ⟨u,a,by rw [hw,h0]⟩
    have hlt := shorten hw h0 (Or.inl he.powS)
    have hge := Nat.find_min' ex (m := len (turn σ (u*val a) s)) ⟨_,rfl⟩
    rw [← turn_turn, turn_apply (turn σ u)] at hge
    omega

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open A

theorem singleton_height {x : T} {a : A} (e : letters x = [a]) :
    ∃ j : ℤ, x = z^j * val a ∧ h x = j*6 + h (val a) := by
  obtain ⟨j,hj⟩ := form x
  rw [e, cons, show ev [] = 1 from rfl, mul_one] at hj
  exact ⟨j,hj,by rw [hj,hmul,hpow,hz]⟩

theorem onlyS {x : T} {a : A} {k : ℤ} (ek : k = 1 ∨ k = -1)
    (e : letters x = [a]) (hh : h x = k*3) : x = s^k ∧ a = S := by
  obtain ⟨j,hj,h1⟩ := singleton_height e
  cases a with
  | S =>
    rw [val, hs] at h1
    rw [val] at hj
    refine ⟨?_,rfl⟩
    rcases ek with rfl|rfl
    · rw [hj,show j = 0 by omega,zpow_zero,one_mul,zpow_one]
    · rw [hj,show j = -1 by omega,z]
      group
  | B => rw [val,ht'] at h1; omega
  | C => rw [val,sq,hmul,ht'] at h1; omega

theorem onlyT {x : T} {a : A} (e : letters x = [a]) (hh : h x = 2) : x = t := by
  obtain ⟨j,hj,h1⟩ := singleton_height e
  cases a with
  | S => rw [val,hs] at h1; omega
  | B =>
    rw [val,ht'] at h1
    rw [hj,show j = 0 by omega,zpow_zero,one_mul,val]
  | C => rw [val,sq,hmul,ht'] at h1; omega

variable {σ : T →* T} {k : ℤ}

theorem Signed.height (e : Signed σ k) (x : T) : h (σ x) = k * h x := by
  induction x using gen_ind with
  | a => rw [map_one,h_one,mul_zero]
  | b x ih => rw [map_mul, hmul, hmul, ih, e.sval, hs, mul_add]
  | c x ih => rw [map_mul, hmul, hmul, ih, e.tval, ht', mul_add]
  | d x ih => rw [map_mul, hmul, hmul, ih, map_inv, h_inv, h_inv, e.zval, hpow, mul_add, mul_neg]

theorem Signed.orient (e : Signed σ k) :
    ∃ u : T, letters (turn σ u s) = [S] ∧ first (letters (turn σ u t)) = true := by
  classical
  obtain ⟨v,a,ha⟩ := e.shortS
  have hs0 := onlyS e.sign ha (e.turns v).sval
  rw [hs0.2] at ha
  have ex : ∃ n, ∃ u, letters (turn σ u s) = [S] ∧ len (turn σ u t) = n :=
    ⟨_,v,ha,rfl⟩
  obtain ⟨u,hu,hn⟩ := Nat.find_spec ex
  have hu' := e.turns u
  refine ⟨u,hu,?_⟩
  cases hw : letters (turn σ u t) with
  | nil => exact False.elim (hu'.neT hw)
  | cons a l =>
    cases a with
    | B => rfl
    | C => rfl
    | S =>
      have hl : l ≠ [] := by
        intro h0
        rw [h0] at hw
        obtain ⟨j,_,h1⟩ := singleton_height hw
        rw [val, hs, hu'.tval] at h1
        have := e.sign
        omega
      have hs1 := (onlyS e.sign hu hu'.sval).1
      have he : letters (turn σ (u*s) s) = [S] := by
        rw [← turn_turn, turn_apply (turn σ u), hs1, mul_assoc,
          (Commute.zpow_left (Commute.refl s) k).eq, inv_mul_cancel_left, ← hs1, hu]
      have hlt := shorten hw hl (Or.inr hu'.powT)
      have hge := Nat.find_min' ex (m := len (turn σ (u*s) t)) ⟨_,he,rfl⟩
      rw [← turn_turn, turn_apply (turn σ u)] at hge
      rw [val] at hlt
      omega

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open A

variable {σ : T →* T} {k : ℤ}

structure Aligned (σ : T →* T) (k : ℤ) : Prop extends Signed σ k where
  oneS : letters (σ s) = [S]
  startsT : first (letters (σ t)) = true

theorem Aligned.image (e : Aligned σ k) (a : A) :
    letters (σ (val a)) ≠ [] ∧ first (letters (σ (val a))) = side a ∧
      last (letters (σ (val a))) ≠ side a := by
  cases a with
  | S => rw [val, e.oneS]; exact ⟨by simp,rfl,by decide⟩
  | B =>
    exact ⟨e.neT,e.startsT,(e.startsT ▸ ends e.neT (Or.inr e.powT) :
      last (letters (σ t)) ≠ true)⟩
  | C =>
    rw [val,map_pow]
    have hn : letters (σ t ^ 2) ≠ [] := by
      apply nonempty_h
      rw [sq,hmul,e.tval]
      have := e.sign
      omega
    have h1 : first (letters (σ t ^ 2)) = true := by
      have ha := ends e.neT (Or.inr e.powT)
      rw [e.startsT] at ha
      by_contra h0
      have hw := attach (σ t) (σ t ^ 2)
        ((Bool.eq_false_iff.mpr ha).trans (Bool.eq_false_iff.mpr h0).symm)
      rw [← pow_succ',empty_pr e.powT] at hw
      exact e.neT (List.append_eq_nil_iff.mp hw.symm).1
    have h2 : pr ((σ t ^ 2)^3) = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, map_pow, e.powT, one_pow]
    have h3 := ends hn (Or.inr h2)
    rw [h1] at h3
    exact ⟨hn,h1,h3⟩

theorem Aligned.expands (e : Aligned σ k) (w : List A) (hw : Alt w) :
    w.length ≤ len (σ (ev w)) ∧ first (letters (σ (ev w))) = first w := by
  induction w with
  | nil => simp [ev,first,letters,len,word]
  | cons a l ih =>
    obtain ⟨hn,hf,hl⟩ := e.image a
    rw [cons,map_mul]
    have hd := List.length_pos_iff.mpr hn
    cases l with
    | nil =>
      rw [show ev [] = 1 from rfl, map_one, mul_one]
      exact ⟨hd,hf⟩
    | cons b l =>
      obtain ⟨il,ihf⟩ := ih (List.IsChain.tail hw)
      have he : last (letters (σ (val a))) = first (letters (σ (ev (b::l)))) := by
        rw [ihf]
        change _ = side b
        have hab := (List.isChain_cons_cons.mp hw).1
        revert hl hab
        generalize last (letters (σ (val a))) = u
        cases u <;> cases a <;> cases b <;> decide
      rw [len, attach _ _ he, List.length_append]
      constructor
      · unfold len at il
        rw [List.length_cons]; omega
      · rw [first, List.head?_append_of_ne_nil _ hn]
        exact hf

theorem Aligned.preserves_length (e : Aligned σ k) (x : T) : len x ≤ len (σ x) := by
  have hp : pr (σ x) = pr (σ (ev (letters x))) := by
    obtain ⟨j,hj⟩ := form x
    have hh := congrArg (fun y => pr (σ y)) hj
    simp only [map_mul,map_zpow,e.zval,prz,one_zpow,one_mul] at hh
    exact hh
  change (letters x).length ≤ (word (pr (σ x))).length
  rw [hp]
  exact (e.expands (letters x) (alt x)).1

theorem Aligned.exactT (e : Aligned σ k) : σ t = t^k := by
  obtain ⟨x,hx⟩ := e.onto (t^k)
  have he := e.height x
  rw [hx,hpow,ht'] at he
  have hh : h x = 2 := by
    rcases e.sign with hk|hk <;> rw [hk] at he <;> omega
  have hl := e.preserves_length x
  rw [hx] at hl
  have h1 : len (t^k) = 1 := by
    rcases e.sign with rfl|rfl
    · rw [zpow_one]; exact congrArg List.length (letter_val B)
    · have hp : pr (t^(-1 : ℤ)) = pr (val C) := by rw [zpow_neg_one,map_inv,prt,invT]
      rw [len,letters,hp]
      exact congrArg List.length (letter_val C)
  rw [h1,len] at hl
  have hn := nonempty_h (x := x) (by rw [hh]; decide)
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (show (letters x).length = 1 by
    have := List.length_pos_iff.mpr hn
    omega)
  rwa [onlyT ha hh] at hx

theorem classify (hσ : Function.Surjective σ) :
    ∃ u : T, ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
      σ s = u*s^k*u⁻¹ ∧ σ t = u*t^k*u⁻¹ := by
  obtain ⟨k,hk⟩ := signed hσ
  obtain ⟨u,hs',ht0⟩ := hk.orient
  have e : Aligned (turn σ u) k := ⟨hk.turns u,hs',ht0⟩
  have h1 := (onlyS e.sign hs' e.sval).1
  have h2 := e.exactT
  refine ⟨u,k,e.sign,?_,?_⟩
  · rw [← h1,turn_apply]; group
  · rw [← h2,turn_apply]; group

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section

variable {i j : ℕ} (φ : G i →* G j)

theorem relation_images : q j (φ (gen i 1)) ^ 2 = q j (φ (gen i 2)) ^ 3 := by
  rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, (relG i).1]

def induced : T →* T := lift _ _ (relation_images φ)

theorem induced_s : induced φ s = q j (φ (gen i 1)) := lift_s _ _ _
theorem induced_t : induced φ t = q j (φ (gen i 2)) := lift_t _ _ _

theorem factors_q (hf : Function.Surjective φ) :
    (q j).comp φ = (induced φ).comp (q i) := by
  apply PresentedGroup.ext
  intro a
  change q j (φ (gen i a)) = induced φ (q i (gen i a))
  fin_cases a
  · change q j (φ (gen i 0)) = induced φ (q i (gen i 0))
    rw [qr,map_one,kills_r φ hf]
  · change q j (φ (gen i 1)) = induced φ (q i (gen i 1))
    rw [qs,induced_s]
  · change q j (φ (gen i 2)) = induced φ (q i (gen i 2))
    rw [qt,induced_t]

theorem induced_onto (hf : Function.Surjective φ) : Function.Surjective (induced φ) := by
  intro y
  obtain ⟨a,rfl⟩ := q_surjective j y
  obtain ⟨b,rfl⟩ := hf a
  exact ⟨q i b, (DFunLike.congr_fun (factors_q φ hf) b).symm⟩

theorem classify_surjection (hf : Function.Surjective φ) :
    q j (φ (gen i 0)) = 1 ∧
    ∃ u : T, ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
      q j (φ (gen i 1)) = u*s^k*u⁻¹ ∧ q j (φ (gen i 2)) = u*t^k*u⁻¹ := by
  rw [← induced_s, ← induced_t]
  exact ⟨kills_r φ hf,classify (induced_onto φ hf)⟩

theorem classify_split (ψ : G j →* G i) (e : φ.comp ψ = MonoidHom.id (G j)) :
    q j (φ (gen i 0)) = 1 ∧
    ∃ u : T, ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
      q j (φ (gen i 1)) = u*s^k*u⁻¹ ∧ q j (φ (gen i 2)) = u*t^k*u⁻¹ :=
  classify_surjection φ (fun g => ⟨ψ g, DFunLike.congr_fun e g⟩)

theorem split_coefficients (ψ : G j →* G i) (e : φ.comp ψ = MonoidHom.id (G j)) :
    (induced φ).comp ((q i).comp ψ) = q j := by
  have hf : Function.Surjective φ := fun g => ⟨ψ g,DFunLike.congr_fun e g⟩
  rw [← MonoidHom.comp_assoc, ← factors_q φ hf, MonoidHom.comp_assoc, e, MonoidHom.comp_id]

theorem onto_injective (σ : T →* T) (hσ : Function.Surjective σ) : Function.Injective σ := by
  obtain ⟨u,k,hk,hs0,ht0⟩ := classify hσ
  have e1 : turn σ u s = s^k := by rw [turn_apply,hs0]; group
  have e2 : turn σ u t = t^k := by rw [turn_apply,ht0]; group
  have e3 : (turn σ u).comp (turn σ u) = MonoidHom.id T := by
    apply PresentedGroup.ext
    intro a
    cases a
    · change turn σ u (turn σ u s) = s
      rw [e1,map_zpow,e1,← zpow_mul, show k*k = 1 by rcases hk with rfl|rfl <;> decide, zpow_one]
    · change turn σ u (turn σ u t) = t
      rw [e2,map_zpow,e2,← zpow_mul, show k*k = 1 by rcases hk with rfl|rfl <;> decide, zpow_one]
  intro x y he
  have eq : turn σ u x = turn σ u y := by rw [turn_apply,turn_apply,he]
  exact (DFunLike.congr_fun e3 x).symm.trans
    ((congrArg (turn σ u) eq).trans (DFunLike.congr_fun e3 y))

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open CategoryTheory AlgebraicTopology

def H₂ : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj (ModuleCat.of ℚ ℚ)

variable {X Y Z : TopCat.{0}}

theorem H₂_congr {f g : X ⟶ Y} (e : TopCat.Homotopy f g) : H₂.map f = H₂.map g :=
  e.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℚ ℚ) 2

theorem H₂_split (f : X ⟶ Y) (g : Y ⟶ X) (e : TopCat.Homotopy (f ≫ g) (𝟙 X))
    (x : H₂.obj X) : H₂.map g (H₂.map f x) = x := by
  have he := H₂_congr e
  rw [Functor.map_comp, H₂.map_id] at he
  change (H₂.map f ≫ H₂.map g) x = _
  rw [he]
  rfl

structure Deck (X : TopCat.{0}) where
  act : T → (X ⟶ X)
  one : act 1 = 𝟙 X
  mul : ∀ g h, act (g*h) = act h ≫ act g

def Deck.apply (d : Deck X) (a : R) (x : H₂.obj X) : H₂.obj X :=
  ∑ u ∈ a.coeff.support, a.coeff u • H₂.map (d.act u) x

def Respects (d : Deck X) (e : Deck Y) (f : X ⟶ Y) :=
  ∀ g, d.act g ≫ f = f ≫ e.act g

theorem Respects.map {d : Deck X} {e : Deck Y} {f : X ⟶ Y} (hf : Respects d e f)
    (a : R) (x : H₂.obj X) : H₂.map f (d.apply a x) = e.apply a (H₂.map f x) := by
  have h (u : T) : H₂.map f (H₂.map (d.act u) x) = H₂.map (e.act u) (H₂.map f x) := by
    change (H₂.map (d.act u) ≫ H₂.map f) x = (H₂.map f ≫ H₂.map (e.act u)) x
    rw [← Functor.map_comp, hf, Functor.map_comp]
  change (H₂.map f).hom _ = _
  rw [Deck.apply, Deck.apply, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul]
  exact congrArg (fun y : H₂.obj Y => a.coeff u • y) (h u)

theorem Deck.one_apply (d : Deck X) (x : H₂.obj X) : d.apply 1 x = x := by
  classical
  simp [Deck.apply, MonoidAlgebra.one_def, d.one]

theorem Deck.single_apply (d : Deck X) (u : T) (x : H₂.obj X) :
    d.apply (δ u) x = H₂.map (d.act u) x := by
  classical
  simp [Deck.apply, δ]

theorem Deck.single_comp (d : Deck X) (g h : T) (x : H₂.obj X) :
    d.apply (δ (g*h)) x = d.apply (δ g) (d.apply (δ h) x) := by
  rw [d.single_apply, d.single_apply, d.single_apply, d.mul, Functor.map_comp]
  rfl

theorem Deck.cancel (d : Deck X) (g : T) (x : H₂.obj X) :
    d.apply (δ g⁻¹) (d.apply (δ g) x) = x := by
  rw [← d.single_comp,inv_mul_cancel]
  exact d.one_apply x

theorem Respects.comp {d : Deck X} {e : Deck Y} {k : Deck Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Respects d e f) (hg : Respects e k g) : Respects d k (f ≫ g) := by
  intro u
  rw [← Category.assoc,hf,Category.assoc,hg,Category.assoc]

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302

def aff (g : T) (a : R) : Equiv.Perm R where
  toFun x := a + δ g * x
  invFun y := δ g⁻¹ * (y-a)
  left_inv x := by dsimp only; rw [add_sub_cancel_left, ← mul_assoc, ← δ_mul, inv_mul_cancel, δ_one, one_mul]
  right_inv y := by dsimp only; rw [← mul_assoc, ← δ_mul, mul_inv_cancel, δ_one, one_mul]; abel

theorem aff_apply (g : T) (a x : R) : aff g a x = a + δ g*x := rfl

theorem aff_mul (g h : T) (a b : R) : aff g a * aff h b = aff (g*h) (a+δ g*b) := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply, aff_apply, aff_apply, aff_apply, δ_mul, mul_add, mul_assoc, add_assoc]

theorem aff_pow (g : T) (a : R) (n : ℕ) : ∃ b, (aff g a)^n = aff (g^n) b := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_zero]
    apply Equiv.ext; intro x
    rw [aff_apply, δ_one, zero_add, one_mul]; rfl
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    rw [pow_succ, hb, aff_mul, pow_succ]
    exact ⟨_,rfl⟩

theorem aff_div (g : T) (a b : R) : (aff g a * (aff g b)⁻¹) 0 = a-b := by
  change a + δ g * (δ g⁻¹ * (0-b)) = _
  rw [← mul_assoc, ← δ_mul, mul_inv_cancel, δ_one, one_mul, zero_sub, sub_eq_add_neg]

def marks (u v : T) (a b c : R) : FreeGroup (Fin 3) →* Equiv.Perm R :=
  FreeGroup.lift fun j => if j = 0 then aff 1 a else if j = 1 then aff u b else aff v c

def row (i : ℕ) (u v : T) (m : Fin 3) (a b c : R) :=
  marks u v a b c (FreeGroup.mk (relator i m)) 0

theorem markR (u v : T) (a b c : R) :
    marks u v a b c (FreeGroup.of 0) = aff 1 a := FreeGroup.lift_apply_of
theorem markS (u v : T) (a b c : R) :
    marks u v a b c (FreeGroup.of 1) = aff u b := FreeGroup.lift_apply_of
theorem markT (u v : T) (a b c : R) :
    marks u v a b c (FreeGroup.of 2) = aff v c := FreeGroup.lift_apply_of

theorem row0 (i : ℕ) (u v : T) (e : u^2 = v^3) (a b c : R) :
    row i u v 0 a b c = (1 + δ u)*b - (1 + δ v + δ v^2)*c := by
  simp only [row, relator, ← FreeGroup.mul_mk, map_mul, evalPow, Bool.false_eq_true,
    ↓reduceIte, inv_pow, markS, markT]
  rw [show aff u b ^ 2 = aff (u^2) (b+δ u*b) by rw [sq,aff_mul,sq],
      show aff v c ^ 3 = aff (v^3) ((c+δ v*c)+δ v^2*c) by
        rw [pow_succ, sq, aff_mul, aff_mul, ← sq, δ_pow, pow_succ v 2],
      e, aff_div, add_mul, add_mul, add_mul, one_mul, one_mul]

theorem rowComm (f : FreeGroup (Fin 3) →* Equiv.Perm R) (j : Fin 3) (n : ℕ)
    (g : T) (a b : R) (hr : f (FreeGroup.of 0) = aff 1 a)
    (hj : f (FreeGroup.of j) = aff g b) :
    f (FreeGroup.mk (OMA.S_mo_428302.comm 0 2 j n)) 0 = (1 - δ (g^n)) * (a+a) := by
  simp only [OMA.S_mo_428302.comm, ← FreeGroup.mul_mk, map_mul, evalPow, Bool.false_eq_true,
    ↓reduceIte, inv_pow, hr, hj]
  obtain ⟨d,hd⟩ := aff_pow g b n
  rw [hd, sq, aff_mul, one_mul, δ_one, one_mul, mul_assoc (_ * _), ← mul_inv_rev,
    aff_mul, aff_mul, one_mul, mul_one, δ_one, one_mul, aff_div, sub_mul, one_mul]
  abel

theorem row1 (i : ℕ) (u v : T) (a b c : R) :
    row i u v 1 a b c = (1 - δ (u^(2*i+1))) * (a+a) :=
  rowComm _ _ _ _ _ _ (markR _ _ _ _ _) (markS _ _ _ _ _)

theorem row2 (i : ℕ) (u v : T) (a b c : R) :
    row i u v 2 a b c = (1 - δ (v^(3*i+1))) * (a+a) :=
  rowComm _ _ _ _ _ _ (markR _ _ _ _ _) (markT _ _ _ _ _)

def Closed (i : ℕ) (u v : T) (x : R × R × R) :=
  ∀ a b c, x.1 * row i u v 0 a b c + x.2.1 * row i u v 1 a b c +
    x.2.2 * row i u v 2 a b c = 0

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section

theorem plus_ne (u : T) : 1 + δ u ≠ 0 := by
  classical
  intro he
  have hh := congrArg (fun x : R => x.coeff 1) he
  by_cases e : u = 1 <;> simp [δ, MonoidAlgebra.one_def, e] at hh

theorem closed_iff {i : ℕ} {u v : T} (he : u^2 = v^3) (x : R × R × R) :
    Closed i u v x ↔ x.1 = 0 ∧
      x.2.1 * (δ (u^(2*i+1))-1) = -x.2.2 * (δ (v^(3*i+1))-1) := by
  have : UniqueProds T := unique
  simp only [Closed,row0 i u v he,row1,row2]
  constructor
  · intro hx
    have h1 := hx 0 1 0
    simp only [mul_zero,mul_one,sub_zero,add_zero] at h1
    have h2 := hx 1 0 0
    rw [mul_zero,mul_zero,sub_zero,mul_zero,zero_add,← mul_assoc,← mul_assoc,
      ← add_mul] at h2
    have hh := (mul_eq_zero.mp h2).resolve_right (show (1:R)+1 ≠ 0 from plus_ne 1)
    refine ⟨(mul_eq_zero.mp h1).resolve_right (plus_ne _),?_⟩
    rw [← neg_sub (1:R), ← neg_sub (1:R) (δ (v^(3*i+1))), mul_neg, mul_neg, neg_mul,
      neg_neg, neg_eq_iff_add_eq_zero]
    exact hh
  · rintro ⟨hx,heq⟩ a b c
    rw [hx,zero_mul,zero_add,← mul_assoc,← mul_assoc,← add_mul,← neg_sub _ (1:R),
      ← neg_sub (δ (v^(3*i+1))) (1:R),mul_neg,mul_neg,heq,neg_mul,neg_neg,add_neg_cancel,zero_mul]

def adjust (k : ℤ) (g : T) := if k = 1 then (1:R) else -δ g⁻¹

theorem adjust_inv (k : ℤ) (g : T) : adjust k g * adjust k g⁻¹ = 1 := by
  unfold adjust
  split
  · exact one_mul _
  · rw [neg_mul_neg,inv_inv,← δ_mul, inv_mul_cancel, δ_one]

theorem adjust_diff {k : ℤ} (hk : k = 1 ∨ k = -1) (g : T) (n : ℕ) :
    δ ((g^k)^n) - 1 = adjust k (g^n) * (δ g^n - 1) := by
  rcases hk with rfl|rfl
  · rw [zpow_one,adjust,if_pos rfl,one_mul,δ_pow]
  · rw [zpow_neg_one,inv_pow,adjust,if_neg (by decide), ← δ_pow, neg_mul,mul_sub,
      ← δ_mul,inv_mul_cancel,δ_one,mul_one,neg_sub]

def normCycle (i : ℕ) (k : ℤ) (x : R × R × R) : R × R :=
  (x.2.1 * adjust k (s^(2*i+1)), -x.2.2 * adjust k (t^(3*i+1)))

def unCycle (i : ℕ) (k : ℤ) (p : R × R) : R × R × R :=
  (0, p.1 * adjust k (s^(2*i+1))⁻¹, -p.2 * adjust k (t^(3*i+1))⁻¹)

theorem norm_un (i : ℕ) (k : ℤ) (p : R × R) : normCycle i k (unCycle i k p) = p := by
  have h1 (g : T) : adjust k g⁻¹ * adjust k g = 1 := by simpa using adjust_inv k g⁻¹
  simp [normCycle,unCycle,neg_mul,mul_assoc,h1]

theorem un_norm (i : ℕ) (k : ℤ) (x : R × R × R) (hx : x.1 = 0) :
    unCycle i k (normCycle i k x) = x := by
  simp [normCycle,unCycle,neg_mul,mul_assoc,adjust_inv,← hx]

theorem sign_rel (k : ℤ) : (s^k)^2 = (t^k)^3 := by
  rw [← zpow_natCast (s^k), ← zpow_natCast (t^k), ← zpow_mul, ← zpow_mul, mul_comm k,
    mul_comm k, zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,cube]; rfl

theorem normalized {k : ℤ} (hk : k = 1 ∨ k = -1) (i : ℕ) (x : R × R × R) :
    Closed i (s^k) (t^k) x ↔ x.1 = 0 ∧ model.cycle i (normCycle i k x) := by
  rw [closed_iff (sign_rel k),adjust_diff hk,adjust_diff hk,← mul_assoc,← mul_assoc]
  rfl

theorem norm_action (i : ℕ) (k : ℤ) (a : R) (x : R × R × R) :
    normCycle i k (a*x.1,a*x.2.1,a*x.2.2) =
      (a*(normCycle i k x).1,a*(normCycle i k x).2) := by
  simp [normCycle, mul_assoc, mul_neg, neg_mul]

theorem un_action (i : ℕ) (k : ℤ) (a : R) (x : R × R) :
    unCycle i k (a*x.1,a*x.2) =
      (a*(unCycle i k x).1,a*(unCycle i k x).2.1,a*(unCycle i k x).2.2) := by
  simp [unCycle,mul_assoc,mul_neg,neg_mul]

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : C(Y,X)} {g : C(X,Y)}

def returnMap (H : (f.comp g).Homotopy (ContinuousMap.id X)) (x : X) :
    FundamentalGroup Y (g x) →* FundamentalGroup X x :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt x)).toMonoidHom.comp
    (FundamentalGroup.map f (g x))

theorem based_split (H : (f.comp g).Homotopy (ContinuousMap.id X)) (x : X) :
    (returnMap H x).comp (FundamentalGroup.map g x) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro u
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := x) (x₁ := x) u
  let w : Path.Homotopic.Quotient ((f.comp g) x) x := Path.Homotopic.Quotient.mk (H.evalAt x)
  let v := Path.Homotopic.Quotient.mk p
  let y := Path.Homotopic.Quotient.mk (p.map (f.comp g).continuous)
  have e : y.trans w = w.trans v :=
    Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p)
  change w.symm.trans (y.trans w) = v
  rw [e, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

variable {i j : ℕ}

def vertex (i : ℕ) : K i := Quot.mk _ (Sum.inl (0,0))


def forward {f : C(K j,K i)} {g : C(K i,K j)}
    (H : (f.comp g).Homotopy (ContinuousMap.id (K i)))
    (a : FundamentalGroup (K i) (vertex i) ≃* G i)
    (b : FundamentalGroup (K j) (g (vertex i)) ≃* G j) : G j →* G i :=
  a.toMonoidHom.comp ((returnMap H (vertex i)).comp b.symm.toMonoidHom)

def backward (g : C(K i,K j)) (a : FundamentalGroup (K i) (vertex i) ≃* G i)
    (b : FundamentalGroup (K j) (g (vertex i)) ≃* G j) : G i →* G j :=
  b.toMonoidHom.comp ((FundamentalGroup.map g (vertex i)).comp a.symm.toMonoidHom)

theorem marked_split {f : C(K j,K i)} {g : C(K i,K j)}
    (H : (f.comp g).Homotopy (ContinuousMap.id (K i)))
    (a : FundamentalGroup (K i) (vertex i) ≃* G i)
    (b : FundamentalGroup (K j) (g (vertex i)) ≃* G j) :
    (forward H a b).comp (backward g a b) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  change a (returnMap H _ (b.symm (b (FundamentalGroup.map g _ (a.symm x))))) = x
  rw [b.symm_apply_apply]
  change a (((returnMap H _).comp (FundamentalGroup.map g _)) (a.symm x)) = x
  rw [based_split, MonoidHom.id_apply, a.apply_symm_apply]

theorem marked_images {f : C(K j,K i)} {g : C(K i,K j)}
    (H : (f.comp g).Homotopy (ContinuousMap.id (K i)))
    (a : FundamentalGroup (K i) (vertex i) ≃* G i)
    (b : FundamentalGroup (K j) (g (vertex i)) ≃* G j) :
    q i (forward H a b (gen j 0)) = 1 ∧
    ∃ u : T, ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
      q i (forward H a b (gen j 1)) = u*s^k*u⁻¹ ∧
      q i (forward H a b (gen j 2)) = u*t^k*u⁻¹ :=
  classify_split _ _ (marked_split H a b)

theorem marked_transport {f : C(K j,K i)} {g : C(K i,K j)}
    (H : (f.comp g).Homotopy (ContinuousMap.id (K i)))
    (a : FundamentalGroup (K i) (vertex i) ≃* G i)
    (b : FundamentalGroup (K j) (g (vertex i)) ≃* G j) :
    (induced (forward H a b)).comp ((q j).comp (backward g a b)) = q i :=
  split_coefficients _ _ (marked_split H a b)

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302

abbrev Disc := Metric.closedBall (0 : ℂ) 1

def edge (i : ℕ) (a : Fin 3) : Path (vertex i) (vertex i) where
  toFun u := Quot.mk (Glue i) (Sum.inl (a,u))
  continuous_toFun := continuous_quot_mk.comp (continuous_inl.comp
    (continuous_const.prodMk continuous_id))
  source' := Quot.sound (Glue.base a 0)
  target' := (Quot.sound (Glue.loop a)).symm.trans (Quot.sound (Glue.base a 0))

def disc (i : ℕ) (m : Fin 3) : C(Disc,K i) :=
  ⟨fun z => Quot.mk (Glue i) (Sum.inr (m,z)),
    continuous_quot_mk.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))⟩

theorem rel_pos (i : ℕ) (m : Fin 3) : 0 < (relator i m).length := by
  fin_cases m <;> simp [relator, OMA.S_mo_428302.comm, OMA.S_mo_428302.pow]

def tip : Disc := ⟨1, by simp⟩

theorem disc_tip (i : ℕ) (m : Fin 3) : disc i m tip = vertex i := by
  have he := Quot.sound (Glue.attach (i := i) m 0 (rel_pos i m) 0 tip (by simp [tip]))
  refine he.trans ?_
  split
  · exact Quot.sound (Glue.base _ 0)
  · rw [unitInterval.symm_zero]
    exact (Quot.sound (Glue.loop _)).symm.trans (Quot.sound (Glue.base _ 0))

theorem joined_vertex (i : ℕ) (x : K i) : Joined x (vertex i) := by
  induction x using Quot.inductionOn with
  | h c =>
    rcases c with ⟨a,u⟩ | ⟨m,z⟩
    · have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,by simp⟩)
      have e := (PathConnectedSpace.joined u (0 : unitInterval)).map (edge i a).continuous
      rw [(edge i a).source] at e
      exact e
    · have : PathConnectedSpace Disc := isPathConnected_iff_pathConnectedSpace.mp
        ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨1,by simp⟩)
      have e := (PathConnectedSpace.joined z tip).map (disc i m).continuous
      rw [disc_tip] at e
      exact e

theorem connectedK (i : ℕ) : PathConnectedSpace (K i) :=
  ⟨⟨vertex i⟩, fun x y => (joined_vertex i x).trans (joined_vertex i y).symm⟩

def moveBase {i : ℕ} (x : K i) (a : FundamentalGroup (K i) (vertex i) ≃* G i) :
    FundamentalGroup (K i) x ≃* G i :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (joined_vertex i x).somePath).trans a

def edgeClass (i : ℕ) (a : Fin 3) : FundamentalGroup (K i) (vertex i) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (edge i a).symm)

def Marking (i : ℕ) :=
  {e : FundamentalGroup (K i) (vertex i) ≃* G i // ∀ a, e (edgeClass i a) = gen i a}

theorem marked_domination {i j : ℕ} (a : Marking i) (b : Marking j)
    (hd : HomotopyDominatedBy (K i) (K j)) :
    ∃ (f : C(K j,K i)) (g : C(K i,K j)) (H : (f.comp g).Homotopy (ContinuousMap.id (K i))),
      let φ := forward H a.val (moveBase (g (vertex i)) b.val)
      let ψ := backward g a.val (moveBase (g (vertex i)) b.val)
      φ.comp ψ = MonoidHom.id _ ∧ q i (φ (gen j 0)) = 1 ∧
      ∃ u : T, ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ q i (φ (gen j 1)) = u*s^k*u⁻¹ ∧
        q i (φ (gen j 2)) = u*t^k*u⁻¹ := by
  obtain ⟨f,g,⟨H⟩⟩ := hd
  exact ⟨f,g,H,marked_split H _ _,marked_images H _ _⟩

def point (n : ℕ) (r : ℝ) : Disc :=
  ⟨Complex.exp (((2 * Real.pi * r / n : ℝ) : ℂ) * Complex.I), by
    rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_exp_ofReal_mul_I]⟩

theorem point_zero (n : ℕ) : point n 0 = tip := by
  apply Subtype.ext
  simp [point,tip]

theorem point_last (n : ℕ) (hn : 0 < n) : point n n = tip := by
  apply Subtype.ext
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [point,tip,mul_div_cancel_right₀ _ h,Complex.exp_two_pi_mul_I]

def arc (n k : ℕ) : Path (point n k) (point n (k+1 : ℕ)) where
  toFun u := point n (k+(u : ℝ))
  continuous_toFun := by unfold point; fun_prop
  source' := by simp
  target' := by simp

def letterPath (i : ℕ) (l : Letter) : Path (vertex i) (vertex i) :=
  if l.2 then edge i l.1 else (edge i l.1).symm

theorem attach_arc (i : ℕ) (m : Fin 3) (k : ℕ) (hk : k < (relator i m).length)
    (u : unitInterval) : disc i m (arc (relator i m).length k u) =
      letterPath i (relator i m)[k] u := by
  have he := Quot.sound (Glue.attach (i := i) m k hk u (arc (relator i m).length k u) (by
    change Complex.exp ((((2*Real.pi*((k : ℝ) + (u : ℝ)) / (relator i m).length : ℝ) : ℂ)
      * Complex.I)) = _
    congr 1
    push_cast
    ring))
  refine he.trans ?_
  unfold letterPath
  split <;> rfl

def readEdge (i : ℕ) := FreeGroup.lift (edgeClass i)

theorem read_single (i : ℕ) (l : Letter) :
    readEdge i (FreeGroup.mk [l]) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (letterPath i l).symm) := by
  rcases l with ⟨a,e⟩
  cases e
  · change readEdge i (FreeGroup.of a)⁻¹ = _
    rw [map_inv,readEdge,FreeGroup.lift_apply_of]
    rfl
  · exact FreeGroup.lift_apply_of

def imagePath {i : ℕ} {m : Fin 3} {a b : Disc} (p : Path a b)
    (ha : disc i m a = vertex i) (hb : disc i m b = vertex i) :=
  ((p.map (disc i m).continuous).cast ha.symm hb.symm)

def pathValue {i : ℕ} (p : Path (vertex i) (vertex i)) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p.symm)

theorem value_trans {i : ℕ} (p q : Path (vertex i) (vertex i)) :
    pathValue (p.trans q) = pathValue p * pathValue q := by
  rw [pathValue,Path.trans_symm]
  rfl

theorem disc_null (i : ℕ) (m : Fin 3) (p : Path tip tip) :
    pathValue (imagePath p (disc_tip i m) (disc_tip i m)) = 1 := by
  have : ContractibleSpace Disc := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨1,by simp⟩
  have eq := Subsingleton.elim (Path.Homotopic.Quotient.mk p)
    (Path.Homotopic.Quotient.mk (Path.refl tip))
  let act (w : Path.Homotopic.Quotient tip tip) :=
    ((w.map (disc i m)).cast (disc_tip i m).symm (disc_tip i m).symm).symm
  have hh := congrArg act eq
  change Path.Homotopic.Quotient.mk (imagePath p (disc_tip i m) (disc_tip i m)).symm =
    Path.Homotopic.Quotient.mk (imagePath (Path.refl tip) (disc_tip i m) (disc_tip i m)).symm at hh
  have e : imagePath (Path.refl tip) (disc_tip i m) (disc_tip i m) = Path.refl (vertex i) :=
    Path.ext (funext fun _ => disc_tip i m)
  rw [e] at hh
  exact hh

theorem lift_prefix (i : ℕ) (m : Fin 3) (k : ℕ) (hk : k ≤ (relator i m).length) :
    ∃ (p : Path tip (point (relator i m).length k))
      (hp : disc i m (point (relator i m).length k) = vertex i),
      pathValue (imagePath p (disc_tip i m) hp) =
        readEdge i (FreeGroup.mk ((relator i m).take k)) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, point_zero,List.take_zero,show FreeGroup.mk ([] : List Letter) = 1 from rfl,
      map_one]
    exact ⟨Path.refl tip,disc_tip i m,disc_null i m _⟩
  | succ k ih =>
    obtain ⟨p,hp,he⟩ := ih (by omega)
    let q := arc (relator i m).length k
    have hl : k < (relator i m).length := hk
    have hq : disc i m (point (relator i m).length (k+1 : ℕ)) = vertex i := by
      have eq := attach_arc i m k hl 1
      rwa [Path.target,Path.target] at eq
    have eq : imagePath q hp hq = letterPath i (relator i m)[k] :=
      Path.ext (funext (attach_arc i m k hl))
    refine ⟨p.trans q,hq,?_⟩
    rw [List.take_succ_eq_append_getElem hl, ← FreeGroup.mul_mk,map_mul,read_single,← he]
    have hcat : imagePath (p.trans q) (disc_tip i m) hq =
        (imagePath p (disc_tip i m) hp).trans (imagePath q hp hq) := by
      unfold imagePath
      rw [Path.map_trans]
      rfl
    rw [hcat,value_trans,eq]; rfl

theorem kill_relator (i : ℕ) (m : Fin 3) :
    readEdge i (FreeGroup.mk (relator i m)) = 1 := by
  have h0 := lift_prefix i m (relator i m).length le_rfl
  rw [point_last _ (rel_pos i m),List.take_length] at h0
  obtain ⟨p,hp,he⟩ := h0
  exact he.symm.trans (disc_null i m p)

def present (i : ℕ) : G i →* FundamentalGroup (K i) (vertex i) :=
  PresentedGroup.toGroup (f := edgeClass i) (by
    rintro _ ⟨m,rfl⟩
    exact kill_relator i m)

theorem present_gen (i : ℕ) (j : Fin 3) : present i (gen i j) = edgeClass i j :=
  PresentedGroup.toGroup.of _

def markingOfBijective (i : ℕ) (h : Function.Bijective (present i)) : Marking i :=
  ⟨(MulEquiv.ofBijective _ h).symm, fun j => by
    rw [← present_gen]
    exact (MulEquiv.ofBijective (present i) h).symm_apply_apply (gen i j)⟩

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 CategoryTheory

abbrev Sheets := Σ _ : T, Cells

def label (k : ℤ) (a : Fin 3) : T := if a = 0 then 1 else if a = 1 then s^k else t^k

def prefixAt (i : ℕ) (k : ℤ) (m : Fin 3) (j : ℕ) : T :=
  FreeGroup.lift (label k) (FreeGroup.mk ((relator i m).take j))

inductive Ident (i : ℕ) (k : ℤ) : Sheets → Sheets → Prop
  | base (u : T) (a b : Fin 3) : Ident i k ⟨u,.inl (a,0)⟩ ⟨u,.inl (b,0)⟩
  | loop (u : T) (a : Fin 3) : Ident i k ⟨u,.inl (a,1)⟩ ⟨u*label k a,.inl (a,0)⟩
  | attach (u : T) (m : Fin 3) (j : ℕ) (hj : j < (relator i m).length)
      (r : unitInterval) (p : Metric.closedBall (0 : ℂ) 1)
      (hp : (p : ℂ) = Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + ((r : ℝ) : ℂ)) /
        (((relator i m).length : ℕ) : ℂ))) :
      Ident i k ⟨u,.inr (m,p)⟩
        ⟨u * prefixAt i k m (if (relator i m)[j].2 then j else j+1),
          .inl ((relator i m)[j].1, if (relator i m)[j].2 then r else unitInterval.symm r)⟩

abbrev E (i : ℕ) (k : ℤ) := Quot (Ident i k)

def projectE (i : ℕ) (k : ℤ) : C(E i k,K i) where
  toFun := Quot.lift (fun x : Sheets => Quot.mk (Glue i) x.2) (by
    intro x y h
    cases h with
    | base u a b => exact Quot.sound (Glue.base a b)
    | loop u a => exact (Quot.sound (Glue.loop a)).symm
    | attach u m j hj r p hp => exact Quot.sound (Glue.attach m j hj r p hp))
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sigma_iff.mpr
    intro a
    exact continuous_quot_mk

def shiftSheet (g : T) (x : Sheets) : Sheets := ⟨g*x.1,x.2⟩

theorem shift_ident {i : ℕ} {k : ℤ} (g : T) (a b : Sheets) (hab : Ident i k a b) :
    Ident i k (shiftSheet g a) (shiftSheet g b) := by
  cases hab with
  | base u a b => exact Ident.base (g*u) a b
  | loop u a =>
    simp only [shiftSheet,← mul_assoc]
    exact Ident.loop _ _
  | attach u m j hj r p hp =>
    simp only [shiftSheet,← mul_assoc]
    exact Ident.attach _ m j hj r p hp

def shiftE (i : ℕ) (k : ℤ) (g : T) : C(E i k,E i k) where
  toFun := Quot.map (shiftSheet g) (shift_ident g)
  continuous_toFun := by
    apply continuous_quot_map
    apply continuous_sigma_iff.mpr
    intro a
    exact continuous_sigmaMk (σ := fun _ : T => Cells) (i := g*a)

theorem project_shift (i : ℕ) (k : ℤ) (g : T) (x : E i k) :
    projectE i k (shiftE i k g x) = projectE i k x := by
  induction x using Quot.inductionOn
  rfl

theorem shift_one (i : ℕ) (k : ℤ) (x : E i k) : shiftE i k 1 x = x := by
  induction x using Quot.inductionOn with
  | h a =>
    change Quot.mk _ (shiftSheet 1 a) = Quot.mk _ a
    simp [shiftSheet]

theorem shift_mul (i : ℕ) (k : ℤ) (g h : T) (x : E i k) :
    shiftE i k (g*h) x = shiftE i k g (shiftE i k h x) := by
  induction x using Quot.inductionOn with
  | h a =>
    change Quot.mk _ (shiftSheet (g*h) a) = Quot.mk _ (shiftSheet g (shiftSheet h a))
    simp [shiftSheet,mul_assoc]

def deckE (i : ℕ) (k : ℤ) : Deck (TopCat.of (E i k)) where
  act g := TopCat.ofHom (shiftE i k g)
  one := by ext x; exact shift_one i k x
  mul g h := by ext x; exact shift_mul i k g h x

theorem project_onto (i : ℕ) (k : ℤ) : Function.Surjective (projectE i k) := by
  intro x
  induction x using Quot.inductionOn with
  | h a => exact ⟨Quot.mk _ ⟨1,a⟩,rfl⟩


def orb (i : ℕ) (k : ℤ) : Setoid (E i k) where
  r x y := ∃ g, shiftE i k g x = y
  iseqv := {
    refl := fun x => ⟨1,shift_one i k x⟩
    symm := by
      rintro x _ ⟨g,rfl⟩
      exact ⟨g⁻¹,by rw [← shift_mul,inv_mul_cancel,shift_one]⟩
    trans := by
      rintro x _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
      exact ⟨h*g,shift_mul _ _ _ _ _⟩ }

def orbitClass (i : ℕ) (k : ℤ) (a : Cells) : Quotient (orb i k) :=
  Quotient.mk _ (Quot.mk _ ⟨1,a⟩)

theorem orbit_eq (i : ℕ) (k : ℤ) (u : T) (a : Cells) :
    orbitClass i k a = Quotient.mk (orb i k) (Quot.mk _ ⟨u,a⟩) := by
  apply Quotient.sound
  refine ⟨u,?_⟩
  change Quot.mk (Ident i k) ⟨u*1,a⟩ = _
  rw [mul_one]

def fromBase (i : ℕ) (k : ℤ) : K i → Quotient (orb i k) :=
  Quot.lift (orbitClass i k) (by
    intro a b h
    cases h with
    | base a b =>
      exact congrArg (Quotient.mk (orb i k)) (Quot.sound (Ident.base 1 a b))
    | loop a =>
      have he := congrArg (Quotient.mk (orb i k)) (Quot.sound (Ident.loop 1 a))
      exact (orbit_eq i k (1*label k a) _).trans he.symm
    | attach m j hj r p hp =>
      have he := congrArg (Quotient.mk (orb i k)) (Quot.sound (Ident.attach 1 m j hj r p hp))
      exact he.trans (orbit_eq i k _ _).symm)

theorem orbit_project (i : ℕ) (k : ℤ) (x : E i k) :
    fromBase i k (projectE i k x) = Quotient.mk (orb i k) x := by
  induction x using Quot.inductionOn with
  | h a => exact orbit_eq i k a.1 a.2

theorem fiber_transitive {i : ℕ} {k : ℤ} {x y : E i k}
    (h : projectE i k x = projectE i k y) : ∃ g, shiftE i k g x = y := by
  have he := congrArg (fromBase i k) h
  rw [orbit_project,orbit_project] at he
  exact Quotient.exact he

theorem prefix_step (i : ℕ) (k : ℤ) (m : Fin 3) (j : ℕ) (hj : j < (relator i m).length) :
    prefixAt i k m (j+1) = prefixAt i k m j *
      (if (relator i m)[j].2 then label k (relator i m)[j].1
        else (label k (relator i m)[j].1)⁻¹) := by
  rw [prefixAt, List.take_succ_eq_append_getElem hj, ← FreeGroup.mul_mk, map_mul]
  congr 1
  generalize (relator i m)[j] = l
  rcases l with ⟨a,e⟩
  cases e
  · change FreeGroup.lift (label k) (FreeGroup.of a)⁻¹ = (label k a)⁻¹
    rw [map_inv,FreeGroup.lift_apply_of]
  · exact FreeGroup.lift_apply_of

theorem prefix_last (i : ℕ) (k : ℤ) (m : Fin 3) :
    prefixAt i k m (relator i m).length = 1 := by
  rw [prefixAt,List.take_length]
  apply (factors _ i).mpr _ _ ⟨m,rfl⟩
  simp only [FreeGroup.lift_apply_of]
  change (s^k)^2 = (t^k)^3 ∧ Commute ((1:T)^2) _ ∧ Commute ((1:T)^2) _
  rw [one_pow]
  refine ⟨?_,Commute.one_left _,Commute.one_left _⟩
  rw [← zpow_natCast (s^k), ← zpow_natCast (t^k), ← zpow_mul, ← zpow_mul, mul_comm k,
    mul_comm k, zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,cube]; rfl

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open CategoryTheory

variable {X Y : TopCat.{0}} {i j : ℕ} {k l : ℤ} {d : Deck X} {e : Deck Y}

structure Cellular (d : Deck X) (i : ℕ) (k : ℤ) where
  sign : k = 1 ∨ k = -1
  coeff : H₂.obj X → R × R × R
  inj : Function.Injective coeff
  image : ∀ x, (∃ y, coeff y = x) ↔ Closed i (s^k) (t^k) x
  equiv : ∀ a y, coeff (d.apply a y) =
    (a*(coeff y).1,a*(coeff y).2.1,a*(coeff y).2.2)

namespace Cellular

variable (c : Cellular d i k)

def out (y : H₂.obj X) := normCycle i k (c.coeff y)

theorem normalized_out (y : H₂.obj X) : (c.coeff y).1 = 0 ∧ model.cycle i (c.out y) :=
  (normalized c.sign i _).mp ((c.image _).mp ⟨y,rfl⟩)

theorem out_injective : Function.Injective c.out := by
  intro x y h
  have he := congrArg (unCycle i k) h
  unfold out at he
  rw [un_norm _ _ _ (c.normalized_out x).1,un_norm _ _ _ (c.normalized_out y).1] at he
  exact c.inj he

theorem out_equiv (a : R) (x : H₂.obj X) :
    c.out (d.apply a x) = (a*(c.out x).1,a*(c.out x).2) := by
  unfold out
  rw [c.equiv,norm_action]

theorem onto (p : R × R) (hp : model.cycle i p) : ∃ y, c.out y = p := by
  have hc : Closed i (s^k) (t^k) (unCycle i k p) :=
    (normalized c.sign _ _).mpr ⟨rfl,by rw [norm_un]; exact hp⟩
  obtain ⟨y,hy⟩ := (c.image _).mpr hc
  exact ⟨y,by rw [out,hy,norm_un]⟩

def back (p : R × R) : H₂.obj X := by
  classical
  exact if hp : model.cycle i p then (c.onto p hp).choose else 0

theorem out_back {p : R × R} (hp : model.cycle i p) : c.out (c.back p) = p := by
  rw [back,dif_pos hp]
  exact (c.onto p hp).choose_spec

theorem back_out (y : H₂.obj X) : c.back (c.out y) = y :=
  c.out_injective (c.out_back (c.normalized_out y).2)

theorem back_equiv (a : R) {p : R × R} (hp : model.cycle i p) :
    c.back (a*p.1,a*p.2) = d.apply a (c.back p) := by
  have he := c.out_equiv a (c.back p)
  rw [c.out_back hp] at he
  rw [← he,c.back_out]

variable (c' : Cellular e j l)

def via (f : X ⟶ Y) (p : R × R) := c'.out (H₂.map f (c.back p))

theorem via_map {f : X ⟶ Y} (hf : Respects d e f) :
    model.CycleMap i j (c.via c' f) := by
  constructor
  · exact fun p _ => (c'.normalized_out _).2
  · intro a p hp
    unfold via
    rw [c.back_equiv _ hp,hf.map,c'.out_equiv]

theorem via_split {f : X ⟶ Y} {g : Y ⟶ X} (H : TopCat.Homotopy (f ≫ g) (𝟙 X))
    (p : R × R) (hp : model.cycle i p) : c'.via c g (c.via c' f p) = p := by
  unfold via
  rw [c'.back_out,H₂_split f g H,c.out_back hp]

end Cellular

theorem no_equivariant_domination (c : Cellular d 2 k) (c' : Cellular e 5 l)
    {f : X ⟶ Y} {g : Y ⟶ X} (hf : Respects d e f) (hg : Respects e d g)
    (H : TopCat.Homotopy (f ≫ g) (𝟙 X)) : False :=
  no_split (c.via_map c' hf) (c'.via_map c hg) (c.via_split c' H)

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {B : Type} [Group B]

structure RegularAction (p : C(X,Y)) (d : B → C(X,X)) : Prop where
  cov : IsCoveringMap p
  one : ∀ x, d 1 x = x
  mul : ∀ g h x, d (g*h) x = d g (d h x)
  overBase : ∀ g x, p (d g x) = p x
  transitive : ∀ x y, p x = p y → ∃ g, d g x = y

variable {p : C(X,Y)} {d : B → C(X,X)}

theorem RegularAction.liftEnd [ConnectedSpace X] (a : RegularAction p d)
    (f : C(X,X)) (u : C(Y,Y)) (hf : ∀ x, p (f x) = u (p x))
    (H : u.Homotopy (ContinuousMap.id Y)) (he : ∀ g x, f (d g x) = d g (f x)) :
    ∃ v, Nonempty (f.Homotopy (d v)) ∧ ∀ g x, d v (d g x) = d g (d v x) := by
  let h : C(unitInterval × X,Y) :=
    ⟨fun t => H (t.1,p t.2),
      H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩
  have h0 : ∀ x, h (0,x) = p (f x) :=
    fun x => (H.apply_zero (p x)).trans (hf x).symm
  let L := a.cov.liftHomotopy h f h0
  have l0 : ∀ x, L (0,x) = f x := a.cov.liftHomotopy_zero h f h0
  have hl (t : unitInterval) (x : X) : p (L (t,x)) = H (t,p x) :=
    congrFun (a.cov.liftHomotopy_lifts h f h0) (t,x)
  have l1 (x : X) : p (L (1,x)) = p x := (hl 1 x).trans (H.apply_one (p x))
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨v,hv⟩ := a.transitive x (L (1,x)) (l1 x).symm
  have endEq : (fun y => L (1,y)) = d v := by
    exact a.cov.eq_of_comp_eq (L.continuous.comp (continuous_const.prodMk continuous_id))
      (d v).continuous (funext fun y => (l1 y).trans (a.overBase v y).symm) x hv.symm
  refine ⟨v, ⟨⟨L, l0, congrFun endEq⟩⟩, ?_⟩
  intro g y
  have e : (fun t => L (t,d g y)) = fun t => d g (L (t,y)) := by
    apply a.cov.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      ((d g).continuous.comp (L.continuous.comp (continuous_id.prodMk continuous_const))) _ 0
    · change L (0,d g y) = d g (L (0,y))
      rw [l0,l0,he]
    · funext t
      simp only [Function.comp_apply,hl,a.overBase]
  exact (congrFun endEq (d g y)).symm.trans
    ((congrFun e 1).trans (congrArg (d g) (congrFun endEq y)))

theorem RegularAction.correct [ConnectedSpace X] (a : RegularAction p d)
    (f : C(X,X)) (u : C(Y,Y)) (hf : ∀ x, p (f x) = u (p x))
    (H : u.Homotopy (ContinuousMap.id Y)) (he : ∀ g x, f (d g x) = d g (f x)) :
    ∃ w, Nonempty (((d w).comp f).Homotopy (ContinuousMap.id X)) ∧
      ∀ g x, d w (d g x) = d g (d w x) := by
  obtain ⟨v,⟨L⟩,hv⟩ := a.liftEnd f u hf H he
  have cancel (x : X) : d v⁻¹ (d v x) = x := by rw [← a.mul, inv_mul_cancel,a.one]
  have cancel' (x : X) : d v (d v⁻¹ x) = x := by rw [← a.mul,mul_inv_cancel,a.one]
  refine ⟨v⁻¹,⟨⟨(d v⁻¹).comp L.toContinuousMap,
    fun x => congrArg (d v⁻¹) (L.apply_zero x),
    fun x => (congrArg (d v⁻¹) (L.apply_one x)).trans (cancel x)⟩⟩,?_⟩
  intro g x
  have e := hv g (d v⁻¹ x)
  rw [cancel'] at e
  exact (congrArg (d v⁻¹) e.symm).trans (cancel _)

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302

def vertexE (i : ℕ) (g : T) : E i 1 := Quot.mk _ ⟨g,.inl (0,0)⟩

theorem joined_edge (i : ℕ) (g : T) (a : Fin 3) (u : unitInterval) :
    Joined (vertexE i g) (Quot.mk _ ⟨g,.inl (a,u)⟩) := by
  have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,by simp⟩)
  let f (t : unitInterval) : E i 1 := Quot.mk _ ⟨g,.inl (a,t)⟩
  have hf : Continuous f := continuous_quot_mk.comp
    ((continuous_sigmaMk (σ := fun _ : T => Cells) (i := g)).comp
      (continuous_inl.comp (continuous_const.prodMk continuous_id)))
  have h0 : f 0 = vertexE i g := Quot.sound (Ident.base g a 0)
  rw [← h0]
  exact (PathConnectedSpace.joined 0 u).map hf

theorem vertex_walk (i : ℕ) (g : T) : Joined (vertexE i 1) (vertexE i g) := by
  have oneStep (a : Fin 3) : Joined (vertexE i 1) (vertexE i (label 1 a)) := by
    have he := joined_edge i 1 a 1
    have hh : Quot.mk (Ident i 1) ⟨1,.inl (a,1)⟩ = vertexE i (label 1 a) :=
      (Quot.sound (Ident.loop 1 a)).trans (by rw [one_mul]; exact Quot.sound (Ident.base _ a 0))
    rwa [hh] at he
  have mult {u v : T} (hu : Joined (vertexE i 1) (vertexE i u))
      (hv : Joined (vertexE i 1) (vertexE i v)) : Joined (vertexE i 1) (vertexE i (u*v)) := by
    have h : Joined (vertexE i (u*1)) (vertexE i (u*v)) := hv.map (shiftE i 1 u).continuous
    rw [mul_one] at h
    exact hu.trans h
  have hs' : Joined (vertexE i 1) (vertexE i s) := by
    have he := oneStep 1
    rwa [show label 1 1 = s from zpow_one s] at he
  have ht0 : Joined (vertexE i 1) (vertexE i t) := by
    have he := oneStep 2
    rwa [show label 1 2 = t from zpow_one t] at he
  have hz' : Joined (vertexE i 1) (vertexE i z⁻¹) := by
    have he : Joined (vertexE i 1) (vertexE i z) := by rw [z,sq]; exact mult hs' hs'
    have h : Joined (vertexE i (z⁻¹*1)) (vertexE i (z⁻¹*z)) := he.map (shiftE i 1 z⁻¹).continuous
    rw [mul_one,inv_mul_cancel] at h
    exact h.symm
  exact gen_ind (P := fun u => Joined (vertexE i 1) (vertexE i u)) (Joined.refl _)
    (fun _ => mult hs') (fun _ => mult ht0) (fun _ => mult hz') g

theorem connectedE (i : ℕ) : PathConnectedSpace (E i 1) := by
  have all (x : E i 1) : Joined (vertexE i 1) x := by
    induction x using Quot.inductionOn with
    | h a =>
      rcases a with ⟨g,c⟩
      rcases c with ⟨a,u⟩ | ⟨m,r⟩
      · exact (vertex_walk _ _).trans (joined_edge i g a u)
      · let f (p : Disc) : E i 1 := Quot.mk _ ⟨g,.inr (m,p)⟩
        have hf : Continuous f := continuous_quot_mk.comp
          ((continuous_sigmaMk (σ := fun _ : T => Cells) (i := g)).comp
            (continuous_inr.comp (continuous_const.prodMk continuous_id)))
        have : PathConnectedSpace Disc := isPathConnected_iff_pathConnectedSpace.mp
          ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨1,by simp⟩)
        have ht : Joined (vertexE i 1) (f tip) := by
          have he := Quot.sound (Ident.attach (i := i) (k := 1) g m 0 (rel_pos i m) 0 tip
            (by simp [tip]))
          unfold f
          rw [he]
          exact (vertex_walk _ _).trans (joined_edge i _ _ _)
        exact ht.trans ((PathConnectedSpace.joined tip r).map hf)
  exact ⟨⟨vertexE i 1⟩,fun x y => (all x).symm.trans (all y)⟩

def Lifts (a : Marking 2) (b : Marking 5) : Prop :=
  ∀ (f : C(K 5,K 2)) (g : C(K 2,K 5)) (H : (f.comp g).Homotopy (ContinuousMap.id (K 2))),
    let φ := forward H a.val (moveBase (g (vertex 2)) b.val)
    ∀ (u : T) (k : ℤ), (k = 1 ∨ k = -1) → q 2 (φ (gen 5 0)) = 1 →
      q 2 (φ (gen 5 1)) = u*s^k*u⁻¹ → q 2 (φ (gen 5 2)) = u*t^k*u⁻¹ →
      ∃ (F : C(E 5 k,E 2 1)) (J : C(E 2 1,E 5 k)),
        (∀ x, projectE 2 1 (F x) = f (projectE 5 k x)) ∧
        (∀ x, projectE 5 k (J x) = g (projectE 2 1 x)) ∧
        (∀ h x, F (shiftE 5 k h x) = shiftE 2 1 h (F x)) ∧
        (∀ h x, J (shiftE 2 1 h x) = shiftE 5 k h (J x))

theorem reduction (a : Marking 2) (b : Marking 5) (liftMaps : Lifts a b)
    (cov : IsCoveringMap (projectE 2 1)) (c : Cellular (deckE 2 1) 2 1)
    (c' : ∀ k : ℤ, k = 1 ∨ k = -1 → Cellular (deckE 5 k) 5 k) :
    ¬ HomotopyDominatedBy (K 2) (K 5) := by
  intro hd
  obtain ⟨f,g,H,_,hr,u,k,hk,hs0,ht0⟩ := marked_domination a b hd
  obtain ⟨F,J,hF,hJ,eF,eJ⟩ := liftMaps f g H u k hk hr hs0 ht0
  have : PathConnectedSpace (E 2 1) := connectedE 2
  have hreg : RegularAction (projectE 2 1) (shiftE 2 1) :=
    ⟨cov,shift_one _ _,shift_mul _ _,project_shift _ _, fun _ _ => fiber_transitive⟩
  have h1 (x : E 2 1) : projectE 2 1 ((F.comp J) x) = (f.comp g) (projectE 2 1 x) := by
    rw [ContinuousMap.comp_apply,hF,hJ,ContinuousMap.comp_apply]
  have h2 (h : T) (x : E 2 1) : F.comp J (shiftE 2 1 h x) = shiftE 2 1 h (F.comp J x) := by
    rw [ContinuousMap.comp_apply,eJ,eF,ContinuousMap.comp_apply]
  obtain ⟨w,⟨hw⟩,he⟩ := hreg.correct (F.comp J) (f.comp g) h1 H h2
  apply no_equivariant_domination c (c' k hk) (f := TopCat.ofHom J)
    (g := TopCat.ofHom ((shiftE 2 1 w).comp F))
  · intro h; ext x; exact eJ h x
  · intro h; ext x
    change shiftE 2 1 w (F (shiftE 5 k h x)) = shiftE 2 1 h (shiftE 2 1 w (F x))
    rw [eF, he]
  · exact hw

end
end Presentation428302.NF

namespace Presentation428302.NF.Generic
noncomputable section
open OMA.S_mo_428302 Topology

variable {Γ : Type} [Group Γ]

abbrev Sheets (Γ : Type) := Σ _ : Γ, Cells

def prefixAt (i : ℕ) (d : Fin 3 → Γ) (m : Fin 3) (j : ℕ) : Γ :=
  FreeGroup.lift (d) (FreeGroup.mk ((relator i m).take j))

inductive Ident (i : ℕ) (d : Fin 3 → Γ) : Sheets Γ → Sheets Γ → Prop
  | base (u : Γ) (a b : Fin 3) : Ident i d ⟨u,.inl (a,0)⟩ ⟨u,.inl (b,0)⟩
  | loop (u : Γ) (a : Fin 3) : Ident i d ⟨u,.inl (a,1)⟩ ⟨u*d a,.inl (a,0)⟩
  | attach (u : Γ) (m : Fin 3) (j : ℕ) (hj : j < (relator i m).length)
      (r : unitInterval) (p : Metric.closedBall (0 : ℂ) 1)
      (hp : (p : ℂ) = Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + ((r : ℝ) : ℂ)) /
        (((relator i m).length : ℕ) : ℂ))) :
      Ident i d ⟨u,.inr (m,p)⟩
        ⟨u * prefixAt i d m (if (relator i m)[j].2 then j else j+1),
          .inl ((relator i m)[j].1, if (relator i m)[j].2 then r else unitInterval.symm r)⟩

abbrev E (i : ℕ) (d : Fin 3 → Γ) := Quot (Ident i d)

def projectE (i : ℕ) (d : Fin 3 → Γ) : C(E i d,K i) where
  toFun := Quot.lift (fun x : Sheets Γ => Quot.mk (Glue i) x.2) (by
    intro x y h
    cases h with
    | base u a b => exact Quot.sound (Glue.base a b)
    | loop u a => exact (Quot.sound (Glue.loop a)).symm
    | attach u m j hj r p hp => exact Quot.sound (Glue.attach m j hj r p hp))
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sigma_iff.mpr
    intro a
    exact continuous_quot_mk

def shiftSheet (g : Γ) (x : Sheets Γ) : Sheets Γ := ⟨g*x.1,x.2⟩

theorem shift_ident {i : ℕ} {d : Fin 3 → Γ} (g : Γ) (a b : Sheets Γ) (hab : Ident i d a b) :
    Ident i d (shiftSheet g a) (shiftSheet g b) := by
  cases hab with
  | base u a b => exact Ident.base (g*u) a b
  | loop u a =>
    simp only [shiftSheet,← mul_assoc]
    exact Ident.loop _ _
  | attach u m j hj r p hp =>
    simp only [shiftSheet,← mul_assoc]
    exact Ident.attach _ m j hj r p hp

def shiftE (i : ℕ) (d : Fin 3 → Γ) (g : Γ) : C(E i d,E i d) where
  toFun := Quot.map (shiftSheet g) (shift_ident g)
  continuous_toFun := by
    apply continuous_quot_map
    apply continuous_sigma_iff.mpr
    intro a
    exact continuous_sigmaMk (σ := fun _ : Γ => Cells) (i := g*a)

theorem project_shift (i : ℕ) (d : Fin 3 → Γ) (g : Γ) (x : E i d) :
    projectE i d (shiftE i d g x) = projectE i d x := by
  induction x using Quot.inductionOn
  rfl

theorem shift_one (i : ℕ) (d : Fin 3 → Γ) (x : E i d) : shiftE i d 1 x = x := by
  induction x using Quot.inductionOn with
  | h a =>
    change Quot.mk _ (shiftSheet 1 a) = Quot.mk _ a
    simp [shiftSheet]

theorem shift_mul (i : ℕ) (d : Fin 3 → Γ) (g h : Γ) (x : E i d) :
    shiftE i d (g*h) x = shiftE i d g (shiftE i d h x) := by
  induction x using Quot.inductionOn with
  | h a =>
    change Quot.mk _ (shiftSheet (g*h) a) = Quot.mk _ (shiftSheet g (shiftSheet h a))
    simp [shiftSheet,mul_assoc]

theorem project_onto (i : ℕ) (d : Fin 3 → Γ) : Function.Surjective (projectE i d) := by
  intro x
  induction x using Quot.inductionOn with
  | h a => exact ⟨Quot.mk _ ⟨1,a⟩,rfl⟩


def orb (i : ℕ) (d : Fin 3 → Γ) : Setoid (E i d) where
  r x y := ∃ g, shiftE i d g x = y
  iseqv := {
    refl := fun x => ⟨1,shift_one i d x⟩
    symm := by
      rintro x _ ⟨g,rfl⟩
      exact ⟨g⁻¹,by rw [← shift_mul,inv_mul_cancel,shift_one]⟩
    trans := by
      rintro x _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
      exact ⟨h*g,shift_mul _ _ _ _ _⟩ }

def orbitClass (i : ℕ) (d : Fin 3 → Γ) (a : Cells) : Quotient (orb i d) :=
  Quotient.mk _ (Quot.mk _ ⟨1,a⟩)

theorem orbit_eq (i : ℕ) (d : Fin 3 → Γ) (u : Γ) (a : Cells) :
    orbitClass i d a = Quotient.mk (orb i d) (Quot.mk _ ⟨u,a⟩) := by
  apply Quotient.sound
  refine ⟨u,?_⟩
  change Quot.mk (Ident i d) ⟨u*1,a⟩ = _
  rw [mul_one]

def fromBase (i : ℕ) (d : Fin 3 → Γ) : K i → Quotient (orb i d) :=
  Quot.lift (orbitClass i d) (by
    intro a b h
    cases h with
    | base a b =>
      exact congrArg (Quotient.mk (orb i d)) (Quot.sound (Ident.base 1 a b))
    | loop a =>
      have he := congrArg (Quotient.mk (orb i d)) (Quot.sound (Ident.loop 1 a))
      exact (orbit_eq i d (1*d a) _).trans he.symm
    | attach m j hj r p hp =>
      have he := congrArg (Quotient.mk (orb i d)) (Quot.sound (Ident.attach 1 m j hj r p hp))
      exact he.trans (orbit_eq i d _ _).symm)

theorem orbit_project (i : ℕ) (d : Fin 3 → Γ) (x : E i d) :
    fromBase i d (projectE i d x) = Quotient.mk (orb i d) x := by
  induction x using Quot.inductionOn with
  | h a => exact orbit_eq i d a.1 a.2

theorem fiber_transitive {i : ℕ} {d : Fin 3 → Γ} {x y : E i d}
    (h : projectE i d x = projectE i d y) : ∃ g, shiftE i d g x = y := by
  have he := congrArg (fromBase i d) h
  rw [orbit_project,orbit_project] at he
  exact Quotient.exact he

theorem prefix_step (i : ℕ) (d : Fin 3 → Γ) (m : Fin 3) (j : ℕ) (hj : j < (relator i m).length) :
    prefixAt i d m (j+1) = prefixAt i d m j *
      (if (relator i m)[j].2 then d (relator i m)[j].1
        else (d (relator i m)[j].1)⁻¹) := by
  rw [prefixAt, List.take_succ_eq_append_getElem hj, ← FreeGroup.mul_mk, map_mul]
  congr 1
  generalize (relator i m)[j] = l
  rcases l with ⟨a,e⟩
  cases e
  · change FreeGroup.lift (d) (FreeGroup.of a)⁻¹ = (d a)⁻¹
    rw [map_inv,FreeGroup.lift_apply_of]
  · exact FreeGroup.lift_apply_of


abbrev action (i : ℕ) (d : Fin 3 → Γ) : MulAction Γ (E i d) where
  smul g x := shiftE i d g x
  one_smul := shift_one i d
  mul_smul := shift_mul i d

theorem quotient (i : ℕ) (d : Fin 3 → Γ) : IsQuotientMap (projectE i d) := by
  let f (a : Cells) : E i d := Quot.mk _ ⟨1,a⟩
  have hf : Continuous f := continuous_quot_mk.comp continuous_sigmaMk
  exact IsQuotientMap.of_comp hf (projectE i d).continuous
    (show IsQuotientMap (Quot.mk (Glue i)) from isQuotientMap_quot_mk)

end
end Presentation428302.NF.Generic

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 Topology

open Real

abbrev Sector (n : ℕ) := Σ _ : Fin n, unitInterval × unitInterval

def polar (n : ℕ) (x : Sector n) : Disc :=
  ⟨((x.2.2 : ℝ) : ℂ) * (arc n x.1.val x.2.1 : ℂ), by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg x.2.2.property.1]
    change _ * ‖Complex.exp _‖ ≤ _
    rw [Complex.norm_exp_ofReal_mul_I,mul_one]
    exact x.2.2.property.2⟩

theorem polar_radius (n : ℕ) (x : Sector n) : ‖(polar n x : ℂ)‖ = x.2.2.val := by
  simp only [polar,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg x.2.2.property.1]
  change _ * ‖Complex.exp _‖ = _
  rw [Complex.norm_exp_ofReal_mul_I,mul_one]

theorem polar_one (n : ℕ) (j : Fin n) (u : unitInterval) :
    polar n ⟨j,u,1⟩ = arc n j.val u := by
  apply Subtype.ext
  simp [polar]

theorem polar_onto (n : ℕ) (hn : 0 < n) : Function.Surjective (polar n) := by
  intro z
  have hp : 0 < 2 * π := by positivity
  have hn' : 0 < (n : ℝ) := by positivity
  let a := toIcoMod hp 0 (Complex.arg z)
  have ha : a ∈ Set.Ico 0 (2 * π) := toIcoMod_mem_Ico' hp _
  have he : Circle.exp a = Circle.exp (Complex.arg z) := by
    apply Circle.exp_eq_exp.mpr
    exact ⟨-toIcoDiv hp 0 (Complex.arg z), by
      rw [← sub_eq_iff_eq_add', ← zsmul_eq_mul]; exact toIcoMod_sub_self hp _ _⟩
  let b := a * n / (2 * π)
  have hb : 0 ≤ b := div_nonneg (mul_nonneg ha.1 hn'.le) hp.le
  have hb' : b < n := (div_lt_iff₀ hp).mpr (by
    rw [mul_comm (n : ℝ)]
    exact mul_lt_mul_of_pos_right ha.2 hn')
  let j : Fin n := ⟨⌊b⌋₊, Nat.floor_lt hb |>.mpr hb'⟩
  let u : unitInterval := ⟨b - ⌊b⌋₊, sub_nonneg.mpr (Nat.floor_le hb),
    by linarith [Nat.lt_floor_add_one b]⟩
  let r : unitInterval := ⟨‖(z : ℂ)‖,norm_nonneg _, by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property⟩
  refine ⟨⟨j,u,r⟩,Subtype.ext ?_⟩
  change ((‖(z : ℂ)‖ : ℝ) : ℂ) * (Circle.exp (2 * π * (j.val + u.val) / n) : ℂ) = _
  have e : 2 * π * (j.val + u.val) / n = a := by
    change 2 * π * (↑⌊b⌋₊ + (b - ↑⌊b⌋₊)) / n = a
    rw [show (↑⌊b⌋₊ : ℝ) + (b - ↑⌊b⌋₊) = b by ring]
    unfold b
    field_simp
  rw [e,he]
  exact Complex.norm_mul_exp_arg_mul_I _

theorem polar_quot (n : ℕ) (hn : 0 < n) : IsQuotientMap (polar n) := by
  have hc : Continuous (polar n) := by
    apply continuous_sigma_iff.mpr
    intro j
    unfold polar
    fun_prop
  exact hc.isClosedMap.isQuotientMap hc (polar_onto n hn)

theorem point_period {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ n)
    (hab : a ≤ b) (e : point n a = point n b) : a = b ∨ a = 0 ∧ b = n := by
  have he : Circle.exp (2 * π * b / n) = Circle.exp (2 * π * a / n) :=
    Subtype.ext (congrArg (fun z : Disc => z.val) e.symm)
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp he
  have hn' : 0 < (n : ℝ) := by positivity
  have h : b = a + k * n := by
    field_simp at hk
    linarith
  rcases lt_trichotomy k 0 with h'|h'|h'
  · have hneg : (k : ℝ) < 0 := by exact_mod_cast h'
    linarith [mul_neg_of_neg_of_pos hneg hn']
  · left; simpa [h'] using h.symm
  · have hpos : (1 : ℝ) ≤ k := by exact_mod_cast h'
    have := mul_le_mul_of_nonneg_right hpos hn'.le
    right; constructor <;> linarith

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 Topology

variable {n : ℕ} {Y : Type}

theorem arc_ordered (f : Fin n → unitInterval → Y) (v : ℕ → Y)
    (h₀ : ∀ j : Fin n, f j 0 = v j.val) (h₁ : ∀ j : Fin n, f j 1 = v (j.val+1))
    (hv : v n = v 0) (j k : Fin n) (u w : unitInterval)
    (h : j.val + u.val ≤ (k.val : ℝ) + w.val) (e : arc n j.val u = arc n k.val w) :
    f j u = f k w := by
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  have hj' : (0 : ℝ) ≤ j.val := by positivity
  have hu := u.property
  have hw := w.property
  rcases point_period (Nat.zero_lt_of_lt j.isLt)
      (show 0 ≤ (j.val : ℝ) + u.val by linarith [hu.1])
      (show (k.val : ℝ) + w.val ≤ n by linarith [hw.2]) h e with eq | ⟨e₁,e₂⟩
  · rcases lt_trichotomy j.val k.val with hlt|he|hgt
    · have hl : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt hlt
      have ee : j.val + 1 = k.val := by
        exact_mod_cast (show (j.val : ℝ) + 1 = k.val by linarith [hu.2,hw.1])
      rw [show u = 1 from Subtype.ext (show u.val = 1 by linarith [hw.1,hu.2]),
        show w = 0 from Subtype.ext (show w.val = 0 by linarith [hw.1,hu.2]),h₁,h₀,ee]
    · have eu : u.val = w.val := by rw [he] at eq; exact add_left_cancel eq
      rw [Fin.ext he,Subtype.ext eu]
    · have hl : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hgt
      have ee : k.val + 1 = j.val := by
        exact_mod_cast (show (k.val : ℝ) + 1 = j.val by linarith [hu.1,hw.2])
      rw [show u = 0 from Subtype.ext (show u.val = 0 by linarith [hw.2,hu.1]),
        show w = 1 from Subtype.ext (show w.val = 1 by linarith [hw.2,hu.1]),h₀,h₁,ee]
  · have ej : j.val = 0 := by exact_mod_cast (show (j.val : ℝ) = 0 by linarith [hu.1])
    have ek : k.val + 1 = n := by
      exact_mod_cast (show (k.val : ℝ) + 1 = n by linarith [hw.2])
    rw [show u = 0 from Subtype.ext (show u.val = 0 by linarith [hu.1]),
      show w = 1 from Subtype.ext (show w.val = 1 by linarith [hw.2]),h₀,h₁,ej,ek,hv]

theorem arc_agree (f : Fin n → unitInterval → Y) (v : ℕ → Y)
    (h₀ : ∀ j : Fin n, f j 0 = v j.val) (h₁ : ∀ j : Fin n, f j 1 = v (j.val+1))
    (hv : v n = v 0) (j k : Fin n) (u w : unitInterval)
    (e : arc n j.val u = arc n k.val w) : f j u = f k w := by
  rcases le_total ((j.val : ℝ) + u.val) ((k.val : ℝ) + w.val) with h|h
  · exact arc_ordered f v h₀ h₁ hv j k u w h e
  · exact (arc_ordered f v h₀ h₁ hv k j w u h e.symm).symm

def repSector (hn : 0 < n) (z : Disc) : Sector n := (polar_onto n hn z).choose

theorem rep_eq (hn : 0 < n) (z : Disc) : polar n (repSector hn z) = z :=
  (polar_onto n hn z).choose_spec

theorem polar_eq {x y : Sector n} (h : polar n x = polar n y) :
    x.2.2 = y.2.2 ∧ (x.2.2 = 0 ∨ arc n x.1.val x.2.1 = arc n y.1.val y.2.1) := by
  have hr : x.2.2 = y.2.2 := Subtype.ext (by rw [← polar_radius,← polar_radius,h])
  refine ⟨hr, or_iff_not_imp_left.mpr fun hx => ?_⟩
  have hne : ((x.2.2.val : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fun he => hx (Subtype.ext he))
  have he := congrArg Subtype.val h
  simp only [polar,← hr] at he
  exact Subtype.ext (mul_left_cancel₀ hne he)

theorem glue_arc_eq {n k : ℕ} {u : unitInterval} {z : Disc}
    (h : (z : ℂ) = Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + ((u : ℝ) : ℂ)) /
      (n : ℂ))) : z = arc n k u := by
  apply Subtype.ext
  rw [h]
  change _ = Complex.exp ((((2*Real.pi*((k : ℝ) + (u : ℝ)) / n : ℝ) : ℂ) * Complex.I))
  congr 1
  push_cast
  ring

end
end Presentation428302.NF

namespace Presentation428302.NF.Generic
noncomputable section
open OMA.S_mo_428302 Topology

variable {Γ : Type} [Group Γ] {i : ℕ} {d : Fin 3 → Γ}

def ClosedWord (i : ℕ) (d : Fin 3 → Γ) : Prop :=
  ∀ m, prefixAt i d m (relator i m).length = 1

abbrev Cut := Set.Ioo (0 : ℝ) 1

def side (c : Cut) (a : Γ) (u : unitInterval) : Option Γ :=
  if u.val < c.val then some 1 else if c.val < u.val then some a else none

theorem side_zero (c : Cut) (a : Γ) : side c a 0 = some 1 :=
  if_pos c.property.1

theorem side_one (c : Cut) (a : Γ) : side c a 1 = some a := by
  unfold side
  rw [show (1 : unitInterval).val = 1 by rfl,if_neg (not_lt.mpr c.property.2.le),if_pos c.property.2]

theorem side_open (c : Cut) (a b : Γ) : Continuous fun u => side c a u = some b := by
  have h : (fun u => side c a u = some b) = fun u : unitInterval =>
      (u.val < c.val ∧ (1 : Γ) = b) ∨ (c.val < u.val ∧ a = b) := by
    funext u
    rcases lt_trichotomy u.val c.val with h|h|h
    · simp [side,h,not_lt.mpr h.le]
    · simp [side,h]
    · simp [side,h,not_lt.mpr h.le]
  rw [h]
  exact continuous_Prop.mpr (((isOpen_lt continuous_subtype_val continuous_const).inter
    isOpen_const).union ((isOpen_lt continuous_const continuous_subtype_val).inter
      isOpen_const))

abbrev Idx (i : ℕ) (m : Fin 3) := Fin (relator i m).length

def start (i : ℕ) (d : Fin 3 → Γ) (m : Fin 3) (j : Idx i m) : Γ :=
  prefixAt i d m (if (relator i m)[j.val].2 then j.val else j.val+1)

def along (i : ℕ) (d : Fin 3 → Γ) (c : Cut) (m : Fin 3) (j : Idx i m)
    (u : unitInterval) : Option Γ :=
  (side c (d (relator i m)[j.val].1)
    (if (relator i m)[j.val].2 then u else unitInterval.symm u)).map (start i d m j * ·)

theorem along_zero (i : ℕ) (d : Fin 3 → Γ) (c : Cut) (m : Fin 3) (j : Idx i m) :
    along i d c m j 0 = some (prefixAt i d m j.val) := by
  unfold along start
  split
  · simp [side_zero]
  · rename_i h
    simp [unitInterval.symm_zero,side_one,prefix_step i d m j.val j.isLt,h]

theorem along_one (i : ℕ) (d : Fin 3 → Γ) (c : Cut) (m : Fin 3) (j : Idx i m) :
    along i d c m j 1 = some (prefixAt i d m (j.val+1)) := by
  unfold along start
  split
  · rename_i h
    simp [side_one,prefix_step i d m j.val j.isLt,h]
  · simp [unitInterval.symm_one,side_zero]

def readSector (i : ℕ) (d : Fin 3 → Γ) (c : Cut) (m : Fin 3)
    (x : Sector (relator i m).length) : Option Γ :=
  if x.2.2 = 0 then none else along i d c m x.1 x.2.1

def readDisc (i : ℕ) (d : Fin 3 → Γ) (c : Cut) (m : Fin 3) (z : Disc) : Option Γ :=
  readSector i d c m (repSector (rel_pos i m) z)

theorem read_polar (hd : ClosedWord i d) (c : Cut) (m : Fin 3)
    (x : Sector (relator i m).length) :
    readDisc i d c m (polar _ x) = readSector i d c m x := by
  obtain ⟨hr,h⟩ := polar_eq (rep_eq (rel_pos i m) (polar _ x))
  unfold readDisc readSector
  rw [hr]
  split
  · rfl
  · rename_i hn
    exact arc_agree (along i d c m) (fun j => some (prefixAt i d m j))
      (along_zero i d c m) (along_one i d c m)
      (by rw [hd m]; simp [prefixAt]) _ _ _ _ (h.resolve_left (fun h0 => hn (hr.symm.trans h0)))

theorem read_arc (hd : ClosedWord i d) (c : Cut) (m : Fin 3) (j : Idx i m)
    (u : unitInterval) :
    readDisc i d c m (arc (relator i m).length j.val u) = along i d c m j u := by
  rw [← polar_one _ j u,read_polar hd]
  exact if_neg one_ne_zero

end
end Presentation428302.NF.Generic

namespace Presentation428302.NF.Generic
noncomputable section
open OMA.S_mo_428302 Topology

variable {Γ : Type} [Group Γ] {i : ℕ} {d : Fin 3 → Γ}

theorem left_option (a b : Γ) (x : Option Γ) :
    x.map (a * ·) = some b ↔ x = some (a⁻¹ * b) := by
  cases x <;> simp [eq_inv_mul_iff_mul_eq]

theorem along_open (i : ℕ) (d : Fin 3 → Γ) (c : Cut) (m : Fin 3) (j : Idx i m)
    (b : Γ) : Continuous fun u => along i d c m j u = some b := by
  simp only [along,left_option]
  by_cases h : (relator i m)[j.val].2 = true
  · simp only [if_pos h]
    exact side_open _ _ _
  · simp only [if_neg h]
    exact (side_open _ _ _).comp unitInterval.continuous_symm

theorem disc_open (hd : ClosedWord i d) (c : Cut) (m : Fin 3) (b : Γ) :
    Continuous fun z => readDisc i d c m z = some b := by
  apply (polar_quot _ (rel_pos i m)).continuous_iff.mpr
  simp only [Function.comp_def,read_polar hd]
  apply continuous_sigma_iff.mpr
  intro j
  have e (x : unitInterval × unitInterval) :
      readSector i d c m ⟨j,x⟩ = some b ↔
        x.2 ≠ 0 ∧ along i d c m j x.1 = some b := by
    unfold readSector
    split <;> simp_all
  simp only [e]
  exact continuous_Prop.mpr ((isOpen_ne_fun continuous_snd continuous_const).inter
    (continuous_Prop.mp ((along_open i d c m j b).comp continuous_fst)))

structure Chart (i : ℕ) (d : Fin 3 → Γ) where
  val : Cells → Option Γ
  cont : ∀ b : Γ, Continuous fun x => val x = some b
  consistent : ∀ x y : Sheets Γ, Ident i d x y →
    (val x.2).map (x.1 * ·) = (val y.2).map (y.1 * ·)

def outer (hd : ClosedWord i d) (c : Cut) : Chart i d where
  val := Sum.elim (fun x => side c (d x.1) x.2) (fun x => readDisc i d c x.1 x.2)
  cont b := by
    apply continuous_sum_dom.mpr
    constructor
    · apply continuous_prod_of_discrete_left.mpr
      intro a
      exact side_open c (d a) b
    · apply continuous_prod_of_discrete_left.mpr
      intro m
      exact disc_open hd c m b
  consistent := by
    intro x y h
    cases h with
    | base u a b => simp [side_zero]
    | loop u a => simp [side_one,side_zero]
    | attach u m j hj r p hp =>
      have e := read_arc hd c m ⟨j,hj⟩ r
      rw [glue_arc_eq hp]
      simp only [Sum.elim_inr,Sum.elim_inl,e,along,start,Option.map_map,Function.comp_def,
        mul_assoc]

def inner (i : ℕ) (d : Fin 3 → Γ) : Chart i d where
  val := Sum.elim (fun _ => none) (fun x => if ‖(x.2 : ℂ)‖ < 1 then some 1 else none)
  cont := by
    intro b
    apply continuous_sum_dom.mpr
    refine ⟨?_,?_⟩
    · change Continuous fun _ : Fin 3 × unitInterval => (none : Option Γ) = some b
      exact continuous_const
    apply continuous_prod_of_discrete_left.mpr
    intro m
    change Continuous fun z : Disc => (if ‖(z : ℂ)‖ < 1 then some (1 : Γ) else none) = some b
    have e (z : Disc) : (if ‖(z : ℂ)‖ < 1 then some (1 : Γ) else none) = some b ↔
        ‖(z : ℂ)‖ < 1 ∧ (1 : Γ) = b := by split <;> simp_all
    simp only [e]
    exact continuous_Prop.mpr ((isOpen_lt continuous_subtype_val.norm continuous_const).inter
      isOpen_const)
  consistent := by
    intro x y h
    cases h with
    | base => rfl
    | loop => rfl
    | attach u m j hj r p hp =>
      have he : ‖(p : ℂ)‖ = 1 := by
        rw [glue_arc_eq hp, ← polar_one _ ⟨j,hj⟩ r,polar_radius]
        rfl
      simp [he]

theorem chart_cover (hd : ClosedWord i d) (x : Cells) :
    ∃ (a : Chart i d) (b : Γ), a.val x = some b := by
  rcases x with ⟨a,u⟩ | ⟨m,z⟩
  · by_cases h : u.val < 1/2
    · exact ⟨outer hd ⟨1/2, by constructor <;> norm_num⟩,1,if_pos h⟩
    · have h' : 1/3 < u.val := by linarith
      exact ⟨outer hd ⟨1/3, by constructor <;> norm_num⟩,d a,
        (if_neg (not_lt.mpr h'.le)).trans (if_pos h')⟩
  · by_cases h : ‖(z : ℂ)‖ < 1
    · exact ⟨inner i d,1,if_pos h⟩
    · obtain ⟨⟨j,u,r⟩,rfl⟩ := polar_onto _ (rel_pos i m) z
      rw [polar_radius] at h
      have hr : r = 1 := Subtype.ext (le_antisymm r.property.2 (le_of_not_gt h))
      subst r
      rw [polar_one]
      let w := if (relator i m)[j.val].2 then u else unitInterval.symm u
      have ex : ∃ (c : Cut) (b : Γ), side c (d (relator i m)[j.val].1) w = some b := by
        by_cases hw : w.val < 1/2
        · exact ⟨⟨1/2, by constructor <;> norm_num⟩,1,if_pos hw⟩
        · have hw' : 1/3 < w.val := by linarith
          exact ⟨⟨1/3, by constructor <;> norm_num⟩,d (relator i m)[j.val].1,
            (if_neg (not_lt.mpr hw'.le)).trans (if_pos hw')⟩
      obtain ⟨c,b,hb⟩ := ex
      refine ⟨outer hd c,start i d m j * b,?_⟩
      change readDisc i d c m _ = _
      rw [read_arc hd c m j u]
      exact congrArg (Option.map (start i d m j * ·)) hb

end
end Presentation428302.NF.Generic

namespace Presentation428302.NF.Generic
noncomputable section
open OMA.S_mo_428302 Topology

variable {Γ : Type} [Group Γ] {i : ℕ} {d : Fin 3 → Γ}

def Chart.coord (a : Chart i d) : E i d → Option Γ :=
  Quot.lift (fun x : Sheets Γ => (a.val x.2).map (x.1 * ·)) a.consistent

theorem Chart.open_fiber (a : Chart i d) (b : Γ) :
    IsOpen {x | a.coord x = some b} := by
  apply continuous_Prop.mp
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro u
  change Continuous fun x => (a.val x).map (u * ·) = some b
  simp only [left_option]
  exact a.cont _

theorem Chart.coord_shift (a : Chart i d) (g : Γ) (x : E i d) :
    a.coord (shiftE i d g x) = (a.coord x).map (g * ·) := by
  induction x using Quot.inductionOn with
  | h z =>
    change (a.val z.2).map (g*z.1 * ·) = ((a.val z.2).map (z.1 * ·)).map (g * ·)
    simp [Option.map_map,Function.comp_def,mul_assoc]

theorem charts (hd : ClosedWord i d) (x : E i d) :
    ∃ (a : Chart i d) (b : Γ), a.coord x = some b := by
  induction x using Quot.inductionOn with
  | h z =>
    obtain ⟨a,b,h⟩ := chart_cover hd z.2
    exact ⟨a,z.1*b,congrArg (Option.map (z.1 * ·)) h⟩

theorem regular (hd : ClosedWord i d) :
    letI := action i d
    IsQuotientCoveringMap (projectE i d) Γ := by
  let : MulAction Γ (E i d) := action i d
  refine { toIsQuotientMap := quotient i d
           continuous_const_smul := fun g => (shiftE i d g).continuous
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · intro x y
    constructor
    · exact fun h => fiber_transitive h.symm
    · rintro ⟨g,rfl⟩
      exact project_shift _ _ _ _
  · intro x
    obtain ⟨a,b,h⟩ := charts hd x
    refine ⟨_, (a.open_fiber b).mem_nhds h, ?_⟩
    rintro g ⟨_,⟨y,hy,rfl⟩,he⟩
    change a.coord (shiftE i d g y) = some b at he
    change a.coord y = some b at hy
    rw [Chart.coord_shift,hy,Option.map_some,Option.some.injEq] at he
    exact mul_right_cancel (he.trans (one_mul b).symm)

theorem covering (hd : ClosedWord i d) : IsCoveringMap (projectE i d) := by
  let : MulAction Γ (E i d) := action i d
  exact (regular hd).isCoveringMap

theorem equal_ident (i : ℕ) (k : ℤ) : Ident i (label k) = NF.Ident i k := by
  funext x y
  apply propext
  constructor
  · intro h
    cases h with
    | base u a b => exact NF.Ident.base u a b
    | loop u a => exact NF.Ident.loop u a
    | attach u m j hj r p hp => exact NF.Ident.attach u m j hj r p hp
  · intro h
    cases h with
    | base u a b => exact Ident.base u a b
    | loop u a => exact Ident.loop u a
    | attach u m j hj r p hp => exact Ident.attach u m j hj r p hp

omit [Group Γ] in
theorem transfer {R S : Sheets Γ → Sheets Γ → Prop} (e : R = S)
    (p : Quot R → K i) (q : Quot S → K i)
    (hp : ∀ x, p (Quot.mk R x) = Quot.mk (Glue i) x.2)
    (hq : ∀ x, q (Quot.mk S x) = Quot.mk (Glue i) x.2)
    (hc : IsCoveringMap p) : IsCoveringMap q := by
  subst S
  have he : p = q := funext fun x => Quot.inductionOn x fun a => (hp a).trans (hq a).symm
  rwa [← he]

theorem coveringE (i : ℕ) (k : ℤ) : IsCoveringMap (NF.projectE i k) :=
  transfer (equal_ident i k) (projectE i (label k)) (NF.projectE i k)
    (fun _ => rfl) (fun _ => rfl) (covering (i := i) (d := label k) (NF.prefix_last i k))

theorem locally_cells : LocallyPathConnectedSpace Cells := by
  have : LocallyPathConnectedSpace unitInterval :=
    Convex.locallyPathConnectedSpace ℝ (convex_Icc (0 : ℝ) 1)
  have : LocallyPathConnectedSpace Disc :=
    Convex.locallyPathConnectedSpace ℂ (convex_closedBall (0 : ℂ) 1)
  infer_instance

theorem locally_K (i : ℕ) : LocallyPathConnectedSpace (K i) := by
  have := locally_cells
  infer_instance

theorem locally_E (i : ℕ) (k : ℤ) : LocallyPathConnectedSpace (NF.E i k) := by
  have := locally_cells
  infer_instance

end
end Presentation428302.NF.Generic

namespace Presentation428302.NF.Generic
noncomputable section
open OMA.S_mo_428302 Topology

variable {Γ : Type} [Group Γ] {i : ℕ} {d : Fin 3 → Γ}

variable {X : Type} [TopologicalSpace X] {p : X → K i}

theorem eval_edges (cov : IsCoveringMap p) (v : Γ → p ⁻¹' {vertex i})
    (ρ : G i →* Γ)
    (edges : ∀ (g : Γ) (a : Fin 3),
      cov.monodromyPerm (vertex i) (edgeClass i a) (v (g * ρ (gen i a))) = v g)
    (x : G i) (g : Γ) :
    cov.monodromyPerm (vertex i) (present i x) (v g) = v (g * (ρ x)⁻¹) := by
  let f := (cov.monodromyPerm (vertex i)).comp (present i)
  let H : Subgroup (G i) := {
    carrier := {x | ∀ g, f x (v g) = v (g * (ρ x)⁻¹)}
    one_mem' := by intro g; simp
    mul_mem' := by
      intro a b ha hb g
      rw [map_mul,Equiv.Perm.mul_apply,hb,ha,map_mul,mul_inv_rev,mul_assoc]
    inv_mem' := by
      intro a ha g
      rw [map_inv,map_inv,inv_inv]
      apply (f a).injective
      rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,ha,mul_inv_cancel_right] }
  suffices x ∈ H from this g
  apply PresentedGroup.generated_by
  intro a
  change ∀ u, cov.monodromyPerm (vertex i) (present i (gen i a)) (v u) =
    v (u * (ρ (gen i a))⁻¹)
  intro u
  rw [present_gen]
  have h := edges (u * (ρ (gen i a))⁻¹) a
  rwa [inv_mul_cancel_right] at h

def rootV (i : ℕ) (d : Fin 3 → Γ) (g : Γ) :
    (projectE i d) ⁻¹' {vertex i} := ⟨Quot.mk _ ⟨g,.inl (0,0)⟩,rfl⟩

def walkEdge (i : ℕ) (d : Fin 3 → Γ) (g : Γ) (a : Fin 3) :
    Path (rootV i d g).val (rootV i d (g * d a)).val where
  toFun r := Quot.mk _ ⟨g,.inl (a,r)⟩
  continuous_toFun := continuous_quot_mk.comp
    ((continuous_sigmaMk (σ := fun _ : Γ => Cells) (i := g)).comp
      (continuous_inl.comp (continuous_const.prodMk continuous_id)))
  source' := Quot.sound (Ident.base g a 0)
  target' := (Quot.sound (Ident.loop g a)).trans (Quot.sound (Ident.base _ a 0))

theorem walk_edge (cov : IsCoveringMap (projectE i d)) (g : Γ) (a : Fin 3) :
    cov.monodromyPerm (vertex i) (edgeClass i a) (rootV i d (g * d a)) =
      rootV i d g := by
  change cov.monodromy (Path.Homotopic.Quotient.mk (edge i a).symm) _ = _
  apply cov.monodromy_eq_of_map_eq (.mk (walkEdge i d g a).symm)
  rfl

theorem rootV_inj (hd : ClosedWord i d) : Function.Injective (rootV i d) := by
  intro g h e
  let c : Cut := ⟨1/2,by constructor <;> norm_num⟩
  have hh := congrArg (fun z => (outer hd c).coord z) (congrArg Subtype.val e)
  change (side c (d 0) 0).map (g * ·) = (side c (d 0) 0).map (h * ·) at hh
  simpa [side_zero] using hh

theorem universal_closed (i : ℕ) : ClosedWord i (gen i) := by
  intro m
  rw [prefixAt,List.take_length]
  have e : FreeGroup.lift (gen i) = PresentedGroup.mk (relations i) := by
    apply FreeGroup.ext_hom
    intro a
    rw [FreeGroup.lift_apply_of]
    rfl
  rw [e]
  exact PresentedGroup.one_of_mem (show FreeGroup.mk (relator i m) ∈ relations i from ⟨m,rfl⟩)

theorem present_injective (i : ℕ) : Function.Injective (present i) := by
  have hc := universal_closed i
  have cov := covering hc
  intro x y h
  have he (z : G i) := eval_edges cov (rootV i (gen i)) (MonoidHom.id _)
    (walk_edge cov) z 1
  have hh := he x
  rw [h,he y] at hh
  simpa using (rootV_inj hc hh).symm

end
end Presentation428302.NF.Generic

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 Topology

open Path.Homotopic.Quotient

variable {A B X Y : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
variable {p : C(X,A)} {q' : C(Y,B)} {D : T → C(X,X)} {D' : T → C(Y,Y)}

theorem mono_range (cov : IsCoveringMap q') {b : B} (e : q' ⁻¹' {b})
    (γ : FundamentalGroup B b) (h : cov.monodromy γ e = e) :
    γ ∈ (FundamentalGroup.mapOfEq q' e.property).range := by
  let w := cov.liftPathQuotient γ e
  refine ⟨FundamentalGroup.fromPath (w.cast rfl (congrArg Subtype.val h.symm)),?_⟩
  erw [FundamentalGroup.mapOfEq_apply]
  erw [map_cast]
  have he : w.map q' = (FundamentalGroup.toPath γ).cast e.property (cov.monodromy γ e).property :=
    cov.map_liftPathQuotient γ e
  erw [he,Path.Homotopic.Quotient.cast_cast,Path.Homotopic.Quotient.cast_cast,cast_rfl_rfl]

theorem mono_mapped (cov : IsCoveringMap p) {a : A} (e l : p ⁻¹' {a})
    (w : Path e.val l.val) :
    cov.monodromy (mk ((w.map p.continuous).cast e.property.symm l.property.symm)) e = l := by
  apply cov.monodromy_eq_of_map_eq (mk w)
  rfl

theorem lift_criterion [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (r : RegularAction p D) (s' : RegularAction q' D') (f : C(A,B))
    {a : A} (e : p ⁻¹' {a}) (l : q' ⁻¹' {f a})
    (transport : ∀ (γ : FundamentalGroup A a) (t : T),
      (r.cov.monodromy γ e).val = D t e.val →
      (s'.cov.monodromy (FundamentalGroup.map f a γ) l).val = D' t l.val) :
    ∃ F : C(X,Y), (∀ x, q' (F x) = f (p x)) ∧ (∀ t x, F (D t x) = D' t (F x)) := by
  have hl : q' l.val = (f.comp p) e.val := l.property.trans (congrArg f e.property.symm)
  have range_le : (FundamentalGroup.map (f.comp p) e.val).range ≤
      (FundamentalGroup.mapOfEq q' hl).range := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := e.val) (x₁ := e.val) z
    let γ := FundamentalGroup.fromPath (mk ((w.map p.continuous).cast
      e.property.symm e.property.symm))
    have hx : (r.cov.monodromy γ e).val = D 1 e.val :=
      (congrArg Subtype.val (mono_mapped r.cov e e w)).trans (r.one _).symm
    have hm : s'.cov.monodromy (FundamentalGroup.map f a γ) l = l :=
      Subtype.ext ((transport γ 1 hx).trans (s'.one _))
    obtain ⟨v,hv⟩ := mono_range s'.cov l _ hm
    refine ⟨v,?_⟩
    erw [FundamentalGroup.mapOfEq_apply] at hv ⊢
    have hc := congrArg (fun z : Path.Homotopic.Quotient (f a) (f a) =>
      z.cast (congrArg f e.property) (congrArg f e.property)) hv
    dsimp only at hc
    erw [Path.Homotopic.Quotient.cast_cast] at hc
    exact hc
  obtain ⟨F,⟨hf,hp⟩,_⟩ := s'.cov.existsUnique_continuousMap_lifts_of_range_le
    (f := f.comp p) hl range_le
  have hF (x : X) : q' (F x) = f (p x) := congrFun hp x
  refine ⟨F,hF,?_⟩
  intro t
  let endX : p ⁻¹' {a} := ⟨D t e.val,(r.overBase t _).trans e.property⟩
  let endY : q' ⁻¹' {f a} := ⟨F endX.val,(hF _).trans (congrArg f endX.property)⟩
  let w := PathConnectedSpace.somePath e.val endX.val
  let γ := FundamentalGroup.fromPath (mk ((w.map p.continuous).cast
    e.property.symm endX.property.symm))
  have hx : (r.cov.monodromy γ e).val = D t e.val :=
    congrArg Subtype.val (mono_mapped r.cov e endX w)
  have hy : s'.cov.monodromy (FundamentalGroup.map f a γ) l = endY := by
    apply s'.cov.monodromy_eq_of_map_eq (mk ((w.map F.continuous).cast hf.symm rfl))
    change mk _ = mk _
    apply congrArg mk
    exact Path.ext (funext fun u => hF (w u))
  have he : F (D t e.val) = D' t (F e.val) := by
    rw [hf]
    exact (congrArg Subtype.val hy).symm.trans (transport γ t hx)
  have hh : (fun x => F (D t x)) = fun x => D' t (F x) :=
    s'.cov.eq_of_comp_eq (F.continuous.comp (D t).continuous)
      ((D' t).continuous.comp F.continuous)
      (funext fun x => by simp only [Function.comp_apply,hF,r.overBase,s'.overBase]) e.val he
  exact congrFun hh

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 Topology

open Path.Homotopic.Quotient

variable {A B X Y : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
variable {p : C(X,A)} {q' : C(Y,B)} {D : T → C(X,X)} {D' : T → C(Y,Y)}
  {a b : A} {r : RegularAction p D} {s' : RegularAction q' D'}

structure Frame (r : RegularAction p D) (a : A) (χ : FundamentalGroup A a → T) where
  v : T → p ⁻¹' {a}
  inj : Function.Injective v
  shift : ∀ t, (v t).val = D t (v 1).val
  value : ∀ γ : FundamentalGroup A a, r.cov.monodromy γ (v 1) = v (χ γ)⁻¹

theorem mono_shift (r : RegularAction p D) (w : Path a b) (t : T)
    (x y : p ⁻¹' {a}) (h : x.val = D t y.val) :
    (r.cov.monodromy (Path.Homotopic.Quotient.mk w) x).val = D t (r.cov.monodromy (Path.Homotopic.Quotient.mk w) y).val := by
  let u := r.cov.liftPath w y.val (w.source.trans y.property.symm)
  have he : (D t).comp u = r.cov.liftPath w x.val (w.source.trans x.property.symm) := by
    apply (r.cov.eq_liftPath_iff' _).mpr
    constructor
    · funext z
      change p (D t (u z)) = w z
      rw [r.overBase]
      exact congrFun (r.cov.liftPath_lifts w y.val (w.source.trans y.property.symm)) z
    · change D t (u 0) = x.val
      unfold u
      rw [r.cov.liftPath_zero,h]
  exact (DFunLike.congr_fun he 1).symm

variable {χ : FundamentalGroup A a → T}

def Frame.move (c : Frame r a χ) (w : Path b a) :
    Frame r b (fun γ => χ (FundamentalGroup.fundamentalGroupMulEquivOfPath w γ)) where
  v t := r.cov.monodromy (Path.Homotopic.Quotient.mk w.symm) (c.v t)
  inj := (r.cov.monodromy_bijective _).1.comp c.inj
  shift t := mono_shift r w.symm t _ _ (c.shift t)
  value γ := by
    have e := c.value (FundamentalGroup.fundamentalGroupMulEquivOfPath w γ)
    change r.cov.monodromy ((Path.Homotopic.Quotient.mk w).symm.trans ((FundamentalGroup.toPath γ).trans (Path.Homotopic.Quotient.mk w)))
      (c.v 1) = _ at e
    rw [r.cov.monodromy_trans_apply,r.cov.monodromy_trans_apply] at e
    change r.cov.monodromy γ (r.cov.monodromy (Path.Homotopic.Quotient.mk w).symm (c.v 1)) =
      r.cov.monodromy (Path.Homotopic.Quotient.mk w).symm _
    rw [← e,← r.cov.monodromy_trans_apply (Path.Homotopic.Quotient.mk w)
      (Path.Homotopic.Quotient.mk w).symm,trans_symm,r.cov.monodromy_refl]
    rfl

theorem Frame.lift [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (f : C(A,B)) {ψ : FundamentalGroup B (f a) → T}
    (c : Frame r a χ) (c' : Frame s' (f a) ψ)
    (h : ∀ γ, ψ (FundamentalGroup.map f a γ) = χ γ) :
    ∃ F : C(X,Y), (∀ x, q' (F x) = f (p x)) ∧ (∀ t x, F (D t x) = D' t (F x)) := by
  apply lift_criterion r s' f (c.v 1) (c'.v 1)
  intro γ t ht
  rw [c.value,← c.shift] at ht
  have et := c.inj (Subtype.ext ht)
  rw [c'.value,h,et,c'.shift]

theorem Frame.connected [PathConnectedSpace A] (c : Frame r a χ) (hχ : Function.Surjective χ) :
    PathConnectedSpace X := by
  have walk (x : X) : Joined (c.v 1).val x := by
    let w := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (p x) a)
    let e : p ⁻¹' {p x} := ⟨x,rfl⟩
    let y := r.cov.monodromy w e
    obtain ⟨t,ht⟩ := r.transitive (c.v 1).val y.val ((c.v 1).property.trans y.property.symm)
    obtain ⟨γ,hγ⟩ := hχ t⁻¹
    have he : r.cov.monodromy γ (c.v 1) = y := by
      rw [c.value,hγ,inv_inv]
      exact Subtype.ext ((c.shift t).trans ht)
    obtain ⟨p₁,_⟩ := Path.Homotopic.Quotient.mk_surjective (r.cov.liftPathQuotient γ (c.v 1))
    obtain ⟨p₂,_⟩ := Path.Homotopic.Quotient.mk_surjective (r.cov.liftPathQuotient w e)
    exact ⟨(p₁.cast rfl (congrArg Subtype.val he.symm)).trans p₂.symm⟩
  exact ⟨⟨(c.v 1).val⟩,fun x y => (walk x).symm.trans (walk y)⟩

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 Topology

variable {i : ℕ} {k : ℤ}

theorem regularE (i : ℕ) (k : ℤ) : RegularAction (projectE i k) (shiftE i k) :=
  ⟨Generic.coveringE i k,shift_one _ _,shift_mul _ _,project_shift _ _,
    fun _ _ => fiber_transitive⟩

def vE (i : ℕ) (k : ℤ) (g : T) : (projectE i k) ⁻¹' {vertex i} :=
  ⟨Quot.mk _ ⟨g,.inl (0,0)⟩,rfl⟩

theorem vE_inj (i : ℕ) (k : ℤ) : Function.Injective (vE i k) := by
  intro g h e
  have he : Quot.mk (Ident i k) ⟨g,.inl (0,0)⟩ = Quot.mk (Ident i k) ⟨h,.inl (0,0)⟩ :=
    congrArg Subtype.val e
  rw [← Generic.equal_ident] at he
  exact Generic.rootV_inj (i := i) (d := label k) (prefix_last i k) (Subtype.ext he)

def edgeUp (i : ℕ) (k : ℤ) (g : T) (a : Fin 3) :
    Path (vE i k g).val (vE i k (g * label k a)).val where
  toFun r := Quot.mk _ ⟨g,.inl (a,r)⟩
  continuous_toFun := continuous_quot_mk.comp
    ((continuous_sigmaMk (σ := fun _ : T => Cells) (i := g)).comp
      (continuous_inl.comp (continuous_const.prodMk continuous_id)))
  source' := Quot.sound (Ident.base g a 0)
  target' := (Quot.sound (Ident.loop g a)).trans (Quot.sound (Ident.base _ a 0))

theorem edgeUp_mono (i : ℕ) (k : ℤ) (g : T) (a : Fin 3) :
    (regularE i k).cov.monodromyPerm (vertex i) (edgeClass i a)
      (vE i k (g * label k a)) = vE i k g := by
  change (regularE i k).cov.monodromy (Path.Homotopic.Quotient.mk (edge i a).symm) _ = _
  apply (regularE i k).cov.monodromy_eq_of_map_eq (.mk (edgeUp i k g a).symm)
  rfl

theorem marking_inv (a : Marking i) : a.val.symm.toMonoidHom = present i := by
  apply PresentedGroup.ext
  intro j
  change a.val.symm (gen i j) = present i (gen i j)
  rw [present_gen,← a.property j,a.val.symm_apply_apply]

def vertexFrame (a : Marking i) (ρ : G i →* T) (u : T)
    (hρ : ∀ j, ρ (gen i j) = label k j) :
    Frame (regularE i k) (vertex i) (fun γ => u⁻¹ * ρ (a.val γ) * u) where
  v g := vE i k (g * u⁻¹)
  inj := (vE_inj i k).comp (fun _ _ h => mul_right_cancel h)
  shift g := by
    rw [one_mul]
    rfl
  value γ := by
    have edges (g : T) (j : Fin 3) :
        (regularE i k).cov.monodromyPerm (vertex i) (edgeClass i j)
          (vE i k (g * ρ (gen i j))) = vE i k g := by
      rw [hρ]
      exact edgeUp_mono _ _ _ _
    have he := Generic.eval_edges (regularE i k).cov (vE i k) ρ edges (a.val γ) u⁻¹
    have h : present i (a.val γ) = γ := by
      rw [← marking_inv a]
      exact a.val.symm_apply_apply γ
    rw [h] at he
    rw [one_mul]
    refine he.trans (congrArg (vE i k) ?_)
    group

theorem one_label (i : ℕ) (j : Fin 3) : q i (gen i j) = label 1 j := by
  fin_cases j
  · exact qr i
  · exact (qs i).trans (zpow_one s).symm
  · exact (qt i).trans (zpow_one t).symm

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 Topology

theorem lifts_marked (a : Marking 2) (b : Marking 5) : Lifts a b := by
  intro f g H φ u k _ hr hs ht
  let v := vertex 2
  let B := moveBase (g v) b.val
  let ψ := backward g a.val B
  have split : φ.comp ψ = MonoidHom.id _ := marked_split H _ _
  let ρ := (MulAut.conj u⁻¹).toMonoidHom.comp ((q 2).comp φ)
  have coeff (x : G 5) : ρ x = u⁻¹ * q 2 (φ x) * u := by
    change u⁻¹ * q 2 (φ x) * (u⁻¹)⁻¹ = _
    rw [inv_inv]
  have hρ (j : Fin 3) : ρ (gen 5 j) = label k j := by
    rw [coeff]
    fin_cases j
    · change u⁻¹ * q 2 (φ (gen 5 0)) * u = 1
      rw [hr]; group
    · change u⁻¹ * q 2 (φ (gen 5 1)) * u = s^k
      rw [hs]; group
    · change u⁻¹ * q 2 (φ (gen 5 2)) * u = t^k
      rw [ht]; group
  have hsur : Function.Surjective ρ := by
    intro z
    obtain ⟨x,hx⟩ := q_surjective 2 (u * z * u⁻¹)
    have he : φ (ψ x) = x := DFunLike.congr_fun split x
    exact ⟨ψ x,by rw [coeff,he,hx]; group⟩
  let c := vertexFrame a (q 2) u (one_label 2)
  let c' := (vertexFrame b ρ 1 hρ).move (joined_vertex 5 (g v)).somePath
  have : PathConnectedSpace (K 5) := connectedK 5
  have : PathConnectedSpace (E 5 k) := by
    apply c'.connected
    intro z
    obtain ⟨x,hx⟩ := hsur z
    refine ⟨B.symm x,?_⟩
    change (1 : T)⁻¹ * ρ (B (B.symm x)) * 1 = z
    rw [B.apply_symm_apply,hx,inv_one,one_mul,mul_one]
  have : PathConnectedSpace (E 2 1) := connectedE 2
  have := Generic.locally_E 5 k
  have := Generic.locally_E 2 1
  obtain ⟨F,hF,eF⟩ := Frame.lift f c' (c.move (H.evalAt v)) (by
    intro γ
    change u⁻¹ * q 2 (a.val (returnMap H v γ)) * u =
      (1 : T)⁻¹ * ρ (B γ) * 1
    rw [inv_one,one_mul,mul_one,coeff]
    have eq : φ (B γ) = a.val (returnMap H v γ) := by
      change a.val (returnMap H v (B.symm (B γ))) = _
      rw [B.symm_apply_apply]
    rw [eq])
  obtain ⟨J,hJ,eJ⟩ := Frame.lift g c c' (by
    intro γ
    change (1 : T)⁻¹ * ρ (B (FundamentalGroup.map g v γ)) * 1 =
      u⁻¹ * q 2 (a.val γ) * u
    have he : φ (ψ (a.val γ)) = a.val γ := DFunLike.congr_fun split _
    have eq : ψ (a.val γ) = B (FundamentalGroup.map g v γ) := by
      change B (FundamentalGroup.map g v (a.val.symm (a.val γ))) = _
      rw [a.val.symm_apply_apply]
    rw [inv_one,one_mul,mul_one,coeff,← eq,he])
  exact ⟨F,J,hF,hJ,eF,eJ⟩

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 Topology
open Path.Homotopic.Quotient
variable {i : ℕ} {x y z : K i}

abbrev Routes (i : ℕ) := Σ x : K i, Path.Homotopic.Quotient (vertex i) x
abbrev Tags (i : ℕ) := Set (Routes i)

def tag {i : ℕ} {x : K i} (p : Path.Homotopic.Quotient (vertex i) x) : Tags i :=
  Set.range fun g : G i => (⟨x,(present i g).toPath.trans p⟩ : Routes i)

def origin (i : ℕ) := tag (refl (vertex i))

theorem tag_eq (p q : Path.Homotopic.Quotient (vertex i) x) :
    tag p = tag q ↔ ∃ g, (present i g).toPath.trans q = p := by
  constructor
  · intro h
    have he : (⟨x,p⟩ : Routes i) ∈ tag p := by
      refine ⟨1,?_⟩
      dsimp only
      rw [map_one]
      exact congrArg (Sigma.mk x) (refl_trans p)
    rw [h] at he
    obtain ⟨g,hg⟩ := he
    exact ⟨g,eq_of_heq (Sigma.mk.inj hg).2⟩
  · rintro ⟨g,rfl⟩
    have eq (k : G i) : (present i k).toPath.trans ((present i g).toPath.trans q) =
        (present i (g*k)).toPath.trans q := by
      rw [← Path.Homotopic.Quotient.trans_assoc,map_mul]
      rfl
    apply Set.Subset.antisymm
    · rintro _ ⟨k,rfl⟩
      exact ⟨g*k,congrArg (Sigma.mk x) (eq k).symm⟩
    · rintro _ ⟨k,rfl⟩
      exact ⟨g⁻¹*k,congrArg (Sigma.mk x) (by rw [eq,mul_inv_cancel_left])⟩

theorem tag_cast {x' : K i} (p : Path.Homotopic.Quotient (vertex i) x) (h : x' = x) :
    tag (p.cast rfl h) = tag p := by
  subst x'
  rw [cast_rfl_rfl]

theorem tag_extend (p q : Path.Homotopic.Quotient (vertex i) x)
    (w : Path.Homotopic.Quotient x y) :
    tag (p.trans w) = tag (q.trans w) ↔ tag p = tag q := by
  rw [tag_eq,tag_eq]
  apply exists_congr
  intro g
  rw [← Path.Homotopic.Quotient.trans_assoc]
  constructor
  · intro he
    have h := congrArg (fun a => Path.Homotopic.Quotient.trans a w.symm) he
    simpa only [Path.Homotopic.Quotient.trans_assoc,trans_symm,trans_refl] using h
  · exact fun h => congrArg (fun a => Path.Homotopic.Quotient.trans a w) h

def Carries (w : Path.Homotopic.Quotient x y) (s t : Tags i) : Prop :=
  ∀ p : Path.Homotopic.Quotient (vertex i) x, tag p = s ↔ tag (p.trans w) = t

variable {s₀ s₁ s₂ : Tags i}

theorem carry_start (w : Path.Homotopic.Quotient x y) (p : Path.Homotopic.Quotient (vertex i) x) :
    Carries w (tag p) (tag (p.trans w)) := fun q => (tag_extend q p w).symm

theorem Carries.trans {w : Path.Homotopic.Quotient x y} {u : Path.Homotopic.Quotient y z}
    (hw : Carries w s₀ s₁) (hu : Carries u s₁ s₂) : Carries (w.trans u) s₀ s₂ := by
  intro p
  rw [← Path.Homotopic.Quotient.trans_assoc]
  exact (hw p).trans (hu _)

theorem Carries.cancel {w : Path.Homotopic.Quotient x y} {u : Path.Homotopic.Quotient y z}
    (hw : Carries (w.trans u) s₀ s₂) (hu : Carries u s₁ s₂) : Carries w s₀ s₁ := by
  intro p
  rw [hw p,← Path.Homotopic.Quotient.trans_assoc]
  exact (hu _).symm

theorem carry_refl (x : K i) (s : Tags i) : Carries (refl x) s s := by
  intro p
  rw [trans_refl]

theorem carry_constant (w : Path x y) (h : ∀ t, w t = x) (s : Tags i) :
    Carries (mk w) s s := by
  have e : y = x := w.target.symm.trans (h 1)
  subst y
  rw [show w = Path.refl x from Path.ext (funext h),mk_refl]
  exact carry_refl _ _

theorem carry_cast {x' y' : K i} {w : Path x y} (hx : x' = x) (hy : y' = y) :
    Carries (mk (w.cast hx hy)) s₀ s₁ ↔ Carries (mk w) s₀ s₁ := by
  subst x' y'
  rw [mk_cast,cast_rfl_rfl]

theorem carry_congr {x' y' : K i} (w : Path x y) (u : Path x' y')
    (h : ∀ t, w t = u t) (hw : Carries (mk w) s₀ s₁) : Carries (mk u) s₀ s₁ := by
  have hx := w.source.symm.trans ((h 0).trans u.source)
  have hy := w.target.symm.trans ((h 1).trans u.target)
  subst x' y'
  rwa [← show w = u from Path.ext (funext h)]

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 Topology
open Path.Homotopic.Quotient
variable {i : ℕ} {x y z : K i}

variable {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A]
  (f : C(A,K i)) {o : A} (h : f o = vertex i)

def cellRoute (a : A) : Path.Homotopic.Quotient (vertex i) (f a) :=
  mk (((PathConnectedSpace.somePath o a).map f.continuous).cast h.symm rfl)

def cellTag (a : A) := tag (cellRoute f h a)

theorem cell_route (a : A) (p : Path o a) :
    cellRoute f h a = mk ((p.map f.continuous).cast h.symm rfl) := by
  have eq := Subsingleton.elim (mk (PathConnectedSpace.somePath o a)) (mk p)
  exact congrArg (fun w : Path.Homotopic.Quotient o a => (w.map f).cast h.symm rfl) eq

theorem cell_zero : cellTag f h o = origin i := by
  rw [cellTag,cell_route f h o (Path.refl o)]
  have he : (((Path.refl o).map f.continuous).cast h.symm h.symm) = Path.refl (vertex i) :=
    Path.ext (funext fun _ => h)
  have ht := tag_cast (mk (((Path.refl o).map f.continuous).cast h.symm rfl)) h.symm
  rw [← ht]
  change tag (mk (((Path.refl o).map f.continuous).cast h.symm h.symm)) = _
  rw [he]
  rfl

theorem cell_carries {a b : A} (w : Path a b) :
    Carries (mk (w.map f.continuous)) (cellTag f h a) (cellTag f h b) := by
  let p := PathConnectedSpace.somePath o a
  rw [cellTag,cellTag,cell_route f h b (p.trans w),Path.map_trans]
  exact carry_start (mk (w.map f.continuous)) (cellRoute f h a)

theorem interval_sc : SimplyConnectedSpace unitInterval := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  infer_instance

theorem disc_sc : SimplyConnectedSpace Disc := by
  have : ContractibleSpace Disc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨1,by simp⟩
  infer_instance

def edgeTag (i : ℕ) (a : Fin 3) : unitInterval → Tags i :=
  letI := interval_sc
  cellTag (edge i a).toContinuousMap (o := 0) (edge i a).source

def discTag (i : ℕ) (m : Fin 3) : Disc → Tags i :=
  letI := disc_sc
  cellTag (disc i m) (disc_tip i m)

theorem edge_zero (i : ℕ) (a : Fin 3) : edgeTag i a 0 = origin i := by
  have := interval_sc
  exact cell_zero (edge i a).toContinuousMap (o := 0) (edge i a).source

theorem disc_zero (i : ℕ) (m : Fin 3) : discTag i m tip = origin i := by
  have := disc_sc
  exact cell_zero (disc i m) (disc_tip i m)

theorem edge_one (i : ℕ) (a : Fin 3) : edgeTag i a 1 = origin i := by
  have := interval_sc
  let w : Path (0 : unitInterval) 1 := ⟨⟨id,continuous_id⟩,rfl,rfl⟩
  have he : Carries (mk (edge i a)) (edgeTag i a 0) (edgeTag i a 1) :=
    carry_congr (w.map (edge i a).continuous) (edge i a) (fun _ => rfl)
      (cell_carries (edge i a).toContinuousMap (o := 0) (edge i a).source w)
  rw [edge_zero] at he
  have hh := (he (refl _)).mp rfl
  rw [refl_trans] at hh
  rw [← hh,origin,tag_eq]
  refine ⟨(gen i a)⁻¹,?_⟩
  rw [map_inv,present_gen,trans_refl]
  change mk (edge i a).symm.symm = _
  rw [Path.symm_symm]

theorem tag_unique {w : Path x y} {s t : Tags i} (hx : x = vertex i)
    (h₁ : Carries (mk w) (origin i) s) (h₂ : Carries (mk w) (origin i) t) : s = t := by
  subst x
  exact ((h₁ (refl _)).mp rfl).symm.trans ((h₂ (refl _)).mp rfl)

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 Topology
open Path.Homotopic.Quotient
variable {i : ℕ} {x y z : K i}

def oriented (b : Bool) (u : unitInterval) := if b then u else unitInterval.symm u

theorem continuous_oriented (b : Bool) : Continuous (oriented b) := by
  cases b
  · exact unitInterval.continuous_symm
  · exact continuous_id

theorem attach_edge (i : ℕ) (m : Fin 3) (j : ℕ) (hj : j < (relator i m).length)
    (u : unitInterval) :
    disc i m (arc (relator i m).length j u) =
      edge i (relator i m)[j].1 (oriented (relator i m)[j].2 u) := by
  rw [attach_arc _ _ _ hj]
  unfold letterPath oriented
  split <;> rfl

theorem tag_arc_from (i : ℕ) (m : Fin 3) (j : ℕ) (hj : j < (relator i m).length)
    (hz : discTag i m (point (relator i m).length j) = origin i)
    (u : unitInterval) :
    discTag i m (arc (relator i m).length j u) =
      edgeTag i (relator i m)[j].1 (oriented (relator i m)[j].2 u) := by
  have := interval_sc
  have := disc_sc
  let w := PathConnectedSpace.somePath (0 : unitInterval) u
  let b := (relator i m)[j].2
  let a := (relator i m)[j].1
  let z := arc (relator i m).length j
  let p := (w.map z.continuous).map (disc i m).continuous
  let q := (w.map (continuous_oriented b)).map (edge i a).continuous
  have hp : Carries (mk p) (discTag i m (z 0)) (discTag i m (z u)) :=
    cell_carries (disc i m) (disc_tip i m) (w.map z.continuous)
  have hq : Carries (mk q) (edgeTag i a (oriented b 0)) (edgeTag i a (oriented b u)) :=
    cell_carries (edge i a).toContinuousMap (o := 0) (edge i a).source
      (w.map (continuous_oriented b))
  rw [show discTag i m (z 0) = origin i by rw [z.source,hz]] at hp
  have h₀ : edgeTag i a (oriented b 0) = origin i := by
    cases b <;> simp [oriented,edge_zero,edge_one]
  rw [h₀] at hq
  have he : edge i a (oriented b 0) = vertex i := by
    cases b <;> simp [oriented]
  exact tag_unique he (carry_congr p q (fun t => attach_edge i m j hj (w t)) hp) hq

theorem tag_point (i : ℕ) (m : Fin 3) (j : ℕ) (hj : j ≤ (relator i m).length) :
    discTag i m (point (relator i m).length j) = origin i := by
  induction j with
  | zero => rw [Nat.cast_zero,point_zero,disc_zero]
  | succ j ih =>
    have e := tag_arc_from i m j hj (ih (by omega)) 1
    rw [Path.target] at e
    rw [e]
    unfold oriented
    split <;> simp [edge_zero,edge_one]

def address (i : ℕ) : K i → Tags i :=
  Quot.lift (Sum.elim (fun x => edgeTag i x.1 x.2) (fun x => discTag i x.1 x.2)) (by
    intro x y h
    cases h with
    | base a b => exact (edge_zero i a).trans (edge_zero i b).symm
    | loop a => exact (edge_zero i a).trans (edge_one i a).symm
    | attach m j hj u z hz =>
      rw [glue_arc_eq hz]
      exact tag_arc_from i m j hj (tag_point i m j hj.le) u)

theorem good_edge (i : ℕ) (a : Fin 3) {u v : unitInterval} (p : Path u v) :
    Carries (mk (p.map (edge i a).continuous)) (address i (edge i a u)) (address i (edge i a v)) := by
  have := interval_sc
  exact cell_carries (edge i a).toContinuousMap (o := 0) (edge i a).source p

theorem good_disc (i : ℕ) (m : Fin 3) {u v : Disc} (p : Path u v) :
    Carries (mk (p.map (disc i m).continuous)) (address i (disc i m u)) (address i (disc i m v)) := by
  have := disc_sc
  exact cell_carries (disc i m) (disc_tip i m) p

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 Topology
open Path.Homotopic.Quotient
variable {i : ℕ} {x y z : K i}

abbrev ArcIndex (i : ℕ) (m : Fin 3) := Fin (relator i m).length
abbrev letter (m : Fin 3) (j : ArcIndex i m) := (relator i m)[j.val]
abbrev face (i : ℕ) (m : Fin 3) (j : ArcIndex i m) (u r : unitInterval) :=
  disc i m (polar _ ⟨j,u,r⟩)

theorem face_edge (i : ℕ) (m : Fin 3) (j : ArcIndex i m) (u : unitInterval) :
    face i m j u 1 = edge i (letter m j).1 (oriented (letter m j).2 u) := by
  unfold face
  rw [polar_one]
  exact attach_edge i m j.val j.isLt u

theorem all_cells (i : ℕ) (x : K i) :
    (∃ a u, x = edge i a u) ∨ (∃ m j u r, x = face i m j u r) := by
  induction x using Quot.inductionOn with
  | h c =>
    rcases c with ⟨a,u⟩|⟨m,z⟩
    · exact Or.inl ⟨a,u,rfl⟩
    · obtain ⟨⟨j,u,r⟩,rfl⟩ := polar_onto _ (rel_pos i m) z
      exact Or.inr ⟨m,j,u,r,rfl⟩

theorem glue_family {Y : Type} [TopologicalSpace Y] (i : ℕ)
    (e : Fin 3 → C(unitInterval,Y))
    (f : ∀ m, ArcIndex i m → C(unitInterval × unitInterval,Y))
    (base : Y) (center : Fin 3 → Y)
    (v : Fin 3 → ℕ → unitInterval → Y)
    (he₀ : ∀ a, e a 0 = base) (he₁ : ∀ a, e a 1 = base)
    (hcenter : ∀ m j u, f m j (u,0) = center m)
    (h₀ : ∀ m j r, f m j (0,r) = v m j.val r)
    (h₁ : ∀ m j r, f m j (1,r) = v m (j.val+1) r)
    (hv : ∀ m r, v m (relator i m).length r = v m 0 r)
    (hb : ∀ m j u, f m j (u,1) = e (letter m j).1 (oriented (letter m j).2 u)) :
    ∃ F : C(K i,Y), (∀ a u, F (edge i a u) = e a u) ∧
      ∀ m j u r, F (face i m j u r) = f m j (u,r) := by
  let g (m : Fin 3) (z : Disc) :=
    f m (repSector (rel_pos i m) z).1 (repSector (rel_pos i m) z).2
  have hg (m : Fin 3) (s : Sector (relator i m).length) :
      g m (polar _ s) = f m s.1 s.2 := by
    let w := repSector (rel_pos i m) (polar _ s)
    have he : polar _ w = polar _ s := rep_eq _ _
    obtain ⟨hr,ha⟩ := polar_eq he
    change f m w.1 (w.2.1,w.2.2) = f m s.1 (s.2.1,s.2.2)
    rw [hr]
    rcases ha with h|h
    · rw [← hr,h,hcenter,hcenter]
    · exact arc_agree (fun j u => f m j (u,s.2.2)) (fun l => v m l s.2.2)
        (fun j => h₀ m j _) (fun j => h₁ m j _) (hv m _) _ _ _ _ h
  have cont (m : Fin 3) : Continuous (g m) := by
    apply (polar_quot _ (rel_pos i m)).continuous_iff.mpr
    simp only [Function.comp_def,hg]
    exact continuous_sigma_iff.mpr fun j => (f m j).continuous
  let cells : Cells → Y := Sum.elim (fun x => e x.1 x.2) (fun x => g x.1 x.2)
  have agree (x y : Cells) (h : Glue i x y) : cells x = cells y := by
    cases h with
    | base a b => exact (he₀ a).trans (he₀ b).symm
    | loop a => exact (he₀ a).trans (he₁ a).symm
    | attach m j hj u z hz =>
      rw [glue_arc_eq hz,← polar_one _ ⟨j,hj⟩ u]
      exact (hg m ⟨⟨j,hj⟩,u,1⟩).trans (hb m ⟨j,hj⟩ u)
  have hc : Continuous cells := by
    apply continuous_sum_dom.mpr
    constructor
    · exact continuous_prod_of_discrete_left.mpr fun a => (e a).continuous
    · exact continuous_prod_of_discrete_left.mpr cont
  exact ⟨⟨Quot.lift cells agree,continuous_quot_lift _ hc⟩,fun _ _ => rfl,
    fun m j u r => hg m ⟨j,u,r⟩⟩

end
end Presentation428302.NF

namespace Presentation428302.NF.Squeeze
noncomputable section
open OMA.S_mo_428302 Topology
open Path.Homotopic.Quotient
variable {i : ℕ} {x y z : K i}

abbrev Pin := Set.Icc (1 : ℝ) 4
def early : Pin := ⟨1, by constructor <;> norm_num⟩
def late : Pin := ⟨4, by constructor <;> norm_num⟩

def pinch (c : Pin) (u : unitInterval) : unitInterval :=
  ⟨max 0 (min 1 (6*u.val - c.val)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

def low (c : Pin) (u : unitInterval) := 6*u.val < c.val
def high (c : Pin) (u : unitInterval) := c.val + 1 < 6*u.val
def ends (c : Pin) (u : unitInterval) := low c u ∨ high c u

theorem low_zero (c : Pin) : low c 0 := by
  change 6 * (0 : ℝ) < c.val
  linarith [c.property.1]

theorem high_one (c : Pin) : high c 1 := by
  change c.val + 1 < 6 * (1 : ℝ)
  linarith [c.property.2]

theorem pinch_low {c : Pin} {u : unitInterval} (h : low c u) : pinch c u = 0 := by
  exact Subtype.ext (max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (le_of_lt h))))

theorem pinch_high {c : Pin} {u : unitInterval} (h : high c u) : pinch c u = 1 := by
  unfold high at h
  apply Subtype.ext
  change max 0 (min 1 (6*u.val - c.val)) = (1 : ℝ)
  rw [min_eq_left (by linarith : 1 ≤ 6*u.val - c.val),max_eq_right zero_le_one]

theorem ends_cover (u : unitInterval) : low late u ∨ high early u := by
  change 6 * u.val < 4 ∨ 1 + 1 < 6 * u.val
  by_cases h : 6 * u.val < 4
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem ends_open (c : Pin) : IsOpen {u | ends c u} :=
  (isOpen_lt (continuous_const.mul continuous_subtype_val) continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val))

def pushI (c : Pin) (u t : unitInterval) := Set.Icc.convexComb u (pinch c u) t

theorem push_cont (c : Pin) : Continuous fun x : unitInterval × unitInterval =>
    pushI c x.1 x.2 := by
  apply Set.Icc.continuous_convexComb_prod.comp
    (f := fun x : unitInterval × unitInterval => (x.1,pinch c x.1,x.2))
  unfold pinch
  fun_prop

theorem push_zero (c : Pin) (t : unitInterval) : pushI c 0 t = 0 := by
  rw [pushI,pinch_low (low_zero c),Set.Icc.convexComb_eq]

theorem push_one (c : Pin) (t : unitInterval) : pushI c 1 t = 1 := by
  rw [pushI,pinch_high (high_one c),Set.Icc.convexComb_eq]

def turnI (c : Pin) (b : Bool) (u t : unitInterval) :=
  oriented b (pushI c (oriented b u) t)

theorem orient_twice (b : Bool) (u : unitInterval) : oriented b (oriented b u) = u := by
  cases b <;> simp [oriented]

theorem turn_zero (c : Pin) (b : Bool) (t : unitInterval) : turnI c b 0 t = 0 := by
  cases b <;> simp [turnI,oriented,push_zero,push_one]

theorem turn_one (c : Pin) (b : Bool) (t : unitInterval) : turnI c b 1 t = 1 := by
  cases b <;> simp [turnI,oriented,push_zero,push_one]

def radial (z : Disc) (r : unitInterval) : Disc :=
  ⟨(r.val : ℂ) * z.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg r.property.1]
    exact mul_le_one₀ r.property.2 (norm_nonneg _) (by
      simpa only [Metric.mem_closedBall,dist_zero_right] using z.property)⟩

def centerD : Disc := ⟨0,by simp⟩

theorem radial_zero (z : Disc) : radial z 0 = centerD := by
  apply Subtype.ext
  simp [radial,centerD]

theorem polar_cont {n : ℕ} (j : Fin n) :
    Continuous fun x : unitInterval × unitInterval => polar n ⟨j,x⟩ := by
  unfold polar
  fun_prop

def flowD (i : ℕ) (m : Fin 3) (j : ArcIndex i m) (c d : Pin) (u r t : unitInterval) : Disc :=
  polar _ ⟨j,turnI c (letter m j).2 u t,pushI d r t⟩

theorem flow_cont (i : ℕ) (m : Fin 3) (j : ArcIndex i m) (c d : Pin) :
    Continuous fun x : (unitInterval × unitInterval) × unitInterval =>
      flowD i m j c d x.1.1 x.1.2 x.2 :=
  (polar_cont j).comp (((continuous_oriented _).comp ((push_cont c).comp
    (((continuous_oriented _).comp (continuous_fst.fst)).prodMk continuous_snd))).prodMk
    ((push_cont d).comp (continuous_fst.snd.prodMk continuous_snd)))

end
end Presentation428302.NF.Squeeze

namespace Presentation428302.NF.Squeeze
noncomputable section
open OMA.S_mo_428302 Topology
open Path.Homotopic.Quotient
variable {i : ℕ} {x y z : K i}

theorem deform (i : ℕ) (c d : Pin) :
    ∃ H : C(K i,C(unitInterval,K i)),
      (∀ a u t, H (edge i a u) t = edge i a (pushI c u t)) ∧
      ∀ m j u r t, H (face i m j u r) t = disc i m (flowD i m j c d u r t) := by
  let e (a : Fin 3) : C(unitInterval,C(unitInterval,K i)) :=
    ContinuousMap.curry ⟨_, (edge i a).continuous.comp (push_cont c)⟩
  let f (m : Fin 3) (j : ArcIndex i m) : C(unitInterval × unitInterval,C(unitInterval,K i)) :=
    ContinuousMap.curry ⟨_, (disc i m).continuous.comp (flow_cont i m j c d)⟩
  let v (m : Fin 3) (l : ℕ) (r : unitInterval) : C(unitInterval,K i) :=
    ⟨fun t => disc i m (radial (point (relator i m).length l) (pushI d r t)),by
      apply (disc i m).continuous.comp
      have hc : Continuous (pushI d r) :=
        (push_cont d).comp (continuous_const.prodMk continuous_id)
      unfold radial
      fun_prop⟩
  suffices ∃ H : C(K i,C(unitInterval,K i)),
      (∀ a u, H (edge i a u) = e a u) ∧
        ∀ m j u r, H (face i m j u r) = f m j (u,r) by
    obtain ⟨H,he,hf⟩ := this
    exact ⟨H,fun a u t => DFunLike.congr_fun (he a u) t,
      fun m j u r t => DFunLike.congr_fun (hf m j u r) t⟩
  apply glue_family i e f (.const _ (vertex i)) (fun m => .const _ (disc i m centerD)) v
  · intro a
    ext t
    change edge i a (pushI c 0 t) = vertex i
    rw [push_zero,Path.source]
  · intro a
    ext t
    change edge i a (pushI c 1 t) = vertex i
    rw [push_one,Path.target]
  · intro m j u
    ext t
    change disc i m (flowD i m j c d u 0 t) = disc i m centerD
    unfold flowD
    rw [push_zero]
    exact congrArg (disc i m) (radial_zero _)
  · intro m j r
    ext t
    change disc i m (flowD i m j c d 0 r t) = _
    unfold flowD
    rw [turn_zero]
    exact congrArg (fun z => disc i m (radial z (pushI d r t))) (arc _ j.val).source
  · intro m j r
    ext t
    change disc i m (flowD i m j c d 1 r t) = _
    unfold flowD
    rw [turn_one]
    exact congrArg (fun z => disc i m (radial z (pushI d r t))) (arc _ j.val).target
  · intro m r
    ext t
    simp only [v,ContinuousMap.coe_mk,point_last _ (rel_pos i m),Nat.cast_zero,point_zero]
  · intro m j u
    ext t
    change face i m j (turnI c (letter m j).2 u t) (pushI d 1 t) = _
    rw [push_one,face_edge,turnI,orient_twice]
    rfl

def Good (i : ℕ) {x y : K i} (w : Path x y) :=
  Carries (mk w) (address i x) (address i y)

theorem good_congr {x' y' : K i} (p : Path x y) (q : Path x' y')
    (h : ∀ t, p t = q t) (hp : Good i p) : Good i q := by
  have hx := p.source.symm.trans ((h 0).trans q.source)
  have hy := p.target.symm.trans ((h 1).trans q.target)
  subst x' y'
  exact carry_congr p q h hp

set_option maxHeartbeats 700000 in
theorem tracks (i : ℕ) (c d : Pin) (H : C(K i,C(unitInterval,K i)))
    (he : ∀ a u t, H (edge i a u) t = edge i a (pushI c u t))
    (hf : ∀ m j u r t, H (face i m j u r) t = disc i m (flowD i m j c d u r t)) :
    ∃ (F : C(K i,K i)) (W : (ContinuousMap.id (K i)).Homotopy F),
      (∀ x, Good i (W.evalAt x)) ∧ ∀ x, F x = H x 1 := by
  let F : C(K i,K i) := ⟨fun x => H x 1,by fun_prop⟩
  have h₀ (x : K i) : H x 0 = x := by
    rcases all_cells i x with ⟨a,u,rfl⟩|⟨m,j,u,r,rfl⟩
    · rw [he,pushI,Set.Icc.convexComb_zero]
    · simp only [hf,flowD,turnI,pushI,Set.Icc.convexComb_zero,orient_twice]
  let W : (ContinuousMap.id (K i)).Homotopy F :=
    ⟨⟨fun x => H x.2 x.1,by fun_prop⟩,h₀,fun _ => rfl⟩
  refine ⟨F,W,?_,fun _ => rfl⟩
  intro x
  rcases all_cells i x with ⟨a,u,rfl⟩|⟨m,j,u,r,rfl⟩
  · let p : Path (pushI c u 0) (pushI c u 1) :=
      ⟨⟨pushI c u,(push_cont c).comp ((continuous_const (y := u)).prodMk continuous_id)⟩,rfl,rfl⟩
    exact good_congr (p.map (edge i a).continuous) _ (fun t => (he a u t).symm) (good_edge i a p)
  · let p : Path (flowD i m j c d u r 0) (flowD i m j c d u r 1) :=
      ⟨⟨flowD i m j c d u r,(flow_cont i m j c d).comp ((continuous_const (y := (u,r))).prodMk continuous_id)⟩,rfl,rfl⟩
    exact good_congr (p.map (disc i m).continuous) _ (fun t => (hf m j u r t).symm)
      (good_disc i m p)

end
end Presentation428302.NF.Squeeze

namespace Presentation428302.NF.Squeeze
noncomputable section
open OMA.S_mo_428302 Topology
open Path.Homotopic.Quotient
variable {i : ℕ} {x y z : K i}

theorem ends_orient_zero (c : Pin) (b : Bool) : ends c (oriented b 0) := by
  cases b
  · exact Or.inr (by rw [oriented,if_neg (by decide),unitInterval.symm_zero]; exact high_one c)
  · exact Or.inl (low_zero c)

theorem ends_orient_one (c : Pin) (b : Bool) : ends c (oriented b 1) := by
  cases b
  · exact Or.inl (by rw [oriented,if_neg (by decide),unitInterval.symm_one]; exact low_zero c)
  · exact Or.inr (high_one c)

theorem outer_zone (i : ℕ) (c : Pin) :
    ∃ U : Set (K i), IsOpen U ∧ (∀ a u, edge i a u ∈ U ↔ ends c u) ∧
      ∀ m j u r, face i m j u r ∈ U ↔
        high early r ∧ ends c (oriented (letter m j).2 u) := by
  let e : C(unitInterval,Prop) := ⟨ends c,continuous_Prop.mpr (ends_open c)⟩
  let f (m : Fin 3) (j : ArcIndex i m) : C(unitInterval × unitInterval,Prop) :=
    ⟨fun p => high early p.2 ∧ ends c (oriented (letter m j).2 p.1),
      continuous_Prop.mpr ((isOpen_lt continuous_const
        (continuous_const.mul continuous_snd.subtype_val)).inter
        ((ends_open c).preimage ((continuous_oriented _).comp continuous_fst)))⟩
  have h0 : ¬high early 0 := by change ¬(1 : ℝ) + 1 < 6*0; norm_num
  obtain ⟨F,h₁,h₂⟩ := glue_family i (fun _ => e) f True (fun _ => False)
    (fun _ _ => high early)
    (fun _ => eq_true (show ends c 0 from Or.inl (low_zero c)))
    (fun _ => eq_true (show ends c 1 from Or.inr (high_one c)))
    (by intros; simp [f,h0])
    (by intros; simp [f,ends_orient_zero])
    (by intros; simp [f,ends_orient_one])
    (fun _ _ => rfl) (by intros; simp [f,e,high_one])
  exact ⟨{x | F x},continuous_Prop.mp F.continuous,fun a u => iff_of_eq (h₁ a u),
    fun m j u r => iff_of_eq (h₂ m j u r)⟩

theorem inner_zone (i : ℕ) (a : Fin 3) :
    ∃ U : Set (K i), IsOpen U ∧ (∀ b u, edge i b u ∉ U) ∧
      ∀ m j u r, face i m j u r ∈ U ↔ m = a ∧ low late r := by
  let f (m : Fin 3) (_ : ArcIndex i m) : C(unitInterval × unitInterval,Prop) :=
    ⟨fun p => m = a ∧ low late p.2,continuous_Prop.mpr (isOpen_const.inter
      (isOpen_lt (continuous_const.mul continuous_snd.subtype_val) continuous_const))⟩
  have h1 : ¬low late 1 := by change ¬6 * (1 : ℝ) < 4; norm_num
  obtain ⟨F,h₁,h₂⟩ := glue_family i (fun _ => .const _ False) f False (fun m => m = a)
    (fun m _ r => m = a ∧ low late r)
    (fun _ => rfl) (fun _ => rfl) (by intros; simp [f,low_zero])
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (by intros; simp [f,h1])
  exact ⟨{x | F x},continuous_Prop.mp F.continuous,fun b u => fun h => (iff_of_eq (h₁ b u)).mp h,
    fun m j u r => iff_of_eq (h₂ m j u r)⟩

def Safe (i : ℕ) (U : Set (K i)) :=
  ∀ {x y : K i} (p : Path x y), Set.range p ⊆ U → Good i p

theorem safe_of_constant {U : Set (K i)} (c d : Pin) (z : K i)
    (he : ∀ a u, edge i a u ∈ U → edge i a (pinch c u) = z)
    (hf : ∀ m j u r, face i m j u r ∈ U → disc i m (flowD i m j c d u r 1) = z) :
    Safe i U := by
  obtain ⟨H,ha,hb⟩ := deform i c d
  obtain ⟨F,W,hw,hF⟩ := tracks i c d H ha hb
  have hconst (x : K i) (hx : x ∈ U) : F x = z := by
    rw [hF]
    rcases all_cells i x with ⟨a,u,rfl⟩|⟨m,j,u,r,rfl⟩
    · rw [ha,pushI,Set.Icc.convexComb_one]
      exact he a u hx
    · rw [hb]
      exact hf m j u r hx
  intro x y p hp
  have h (t : unitInterval) : F (p t) = z := hconst _ (hp ⟨t,rfl⟩)
  have hx : F x = z := by simpa using h 0
  have hy : F y = z := by simpa using h 1
  have hgood : Good i (p.map F.continuous) := by
    unfold Good
    rw [show address i (F y) = address i (F x) by rw [hx,hy]]
    exact carry_constant _ (fun t => (h t).trans hx.symm) _
  have eq : (mk p).trans (mk (W.evalAt y)) =
      (mk (W.evalAt x)).trans (mk (p.map F.continuous)) :=
    Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt W p)
  apply Carries.cancel _ (hw y)
  erw [eq]
  exact Carries.trans (hw x) hgood

end
end Presentation428302.NF.Squeeze

namespace Presentation428302.NF.Squeeze
noncomputable section
open OMA.S_mo_428302 Topology
open Path.Homotopic.Quotient

theorem safe_outer (i : ℕ) (c : Pin) :
    ∃ U : Set (K i), IsOpen U ∧ Safe i U ∧ (∀ a u, ends c u → edge i a u ∈ U) ∧
      ∀ m j u r, high early r → ends c (oriented (letter m j).2 u) → face i m j u r ∈ U := by
  obtain ⟨U,ho,he,hf⟩ := outer_zone i c
  have hv (a : Fin 3) (u : unitInterval) (h : ends c u) :
      edge i a (pinch c u) = vertex i := by
    rcases h with h|h
    · rw [pinch_low h,Path.source]
    · rw [pinch_high h,Path.target]
  refine ⟨U,ho,safe_of_constant c early (vertex i) (fun a u h => hv a u ((he a u).mp h)) ?_,
    fun a u => (he a u).mpr,fun m j u r hr hu => (hf m j u r).mpr ⟨hr,hu⟩⟩
  intro m j u r h
  obtain ⟨hr,hu⟩ := (hf m j u r).mp h
  change face i m j (turnI c (letter m j).2 u 1) (pushI early r 1) = _
  rw [pushI,Set.Icc.convexComb_one,pinch_high hr,face_edge,turnI,orient_twice,
    pushI,Set.Icc.convexComb_one]
  exact hv _ _ hu

theorem safe_local (i : ℕ) (x : K i) : ∃ U : Set (K i), IsOpen U ∧ Safe i U ∧ x ∈ U := by
  have hc (u : unitInterval) : ∃ c, ends c u := by
    rcases ends_cover u with h|h
    · exact ⟨late,Or.inl h⟩
    · exact ⟨early,Or.inr h⟩
  rcases all_cells i x with ⟨a,u,rfl⟩|⟨m,j,u,r,rfl⟩
  · obtain ⟨c,h⟩ := hc u
    obtain ⟨U,ho,hs,he,_⟩ := safe_outer i c
    exact ⟨U,ho,hs,he a u h⟩
  rcases ends_cover r with h|h
  · obtain ⟨U,ho,he,hf⟩ := inner_zone i m
    refine ⟨U,ho,safe_of_constant early late (disc i m centerD)
      (fun a t ha => (he a t ha).elim) ?_,(hf m j u r).mpr ⟨rfl,h⟩⟩
    intro n l v w hn
    obtain ⟨rfl,hw⟩ := (hf n l v w).mp hn
    rw [flowD,pushI,Set.Icc.convexComb_one,pinch_low hw]
    exact congrArg (disc i _ ) (radial_zero _)
  · obtain ⟨c,hu⟩ := hc (oriented (letter m j).2 u)
    obtain ⟨U,ho,hs,_,hf⟩ := safe_outer i c
    exact ⟨U,ho,hs,hf m j u r h hu⟩

theorem good_all {i : ℕ} {x y : K i} (p : Path x y) : Good i p := by
  choose U ho hs hx using safe_local i
  obtain ⟨t,h₀,hm,⟨n,hn⟩,ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun z => p ⁻¹' U z) (fun z => (ho z).preimage p.continuous)
    (fun r _ => Set.mem_iUnion.mpr ⟨p r,hx (p r)⟩)
  have step (m : ℕ) : Good i (p.subpath (t 0) (t m)) := by
    induction m with
    | zero =>
      rw [Path.subpath_self]
      exact carry_refl _ _
    | succ m ih =>
      obtain ⟨z,hz⟩ := ht m
      have h := hs z (p.subpath (t m) (t (m+1))) (by
        rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ m))]
        exact Set.image_subset_iff.mpr hz)
      unfold Good
      rw [← Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath p (t 0)
        (t m) (t (m+1))⟩,mk_trans]
      exact Carries.trans ih h
  have he := step n
  rw [h₀,hn n le_rfl,Path.subpath_zero_one] at he
  exact good_congr (p.cast p.source p.target) p (fun _ => rfl) he

theorem present_surjective (i : ℕ) : Function.Surjective (present i) := by
  intro γ
  have hc : Carries γ.toPath (origin i) (origin i) := by
    have e : address i (vertex i) = origin i := edge_zero i 0
    rw [← e]
    induction γ.toPath using Path.Homotopic.Quotient.ind with
    | _ p => exact good_all p
  have h := (hc (refl _)).mp rfl
  rw [refl_trans,origin,tag_eq] at h
  obtain ⟨g,hg⟩ := h
  rw [trans_refl] at hg
  exact ⟨g,hg⟩

def marking (i : ℕ) := markingOfBijective i ⟨Generic.present_injective i,present_surjective i⟩

end
end Presentation428302.NF.Squeeze

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302

theorem canonicalLifts : Lifts (Squeeze.marking 2) (Squeeze.marking 5) :=
  lifts_marked _ _

theorem markedReduction (c : Cellular (deckE 2 1) 2 1)
    (c' : ∀ k : ℤ, k = 1 ∨ k = -1 → Cellular (deckE 5 k) 5 k) :
    ¬ HomotopyDominatedBy (K 2) (K 5) :=
  reduction _ _ canonicalLifts (Generic.coveringE 2 1) c c'

theorem refute_of_cellular (c : Cellular (deckE 2 1) 2 1)
    (c' : ∀ k : ℤ, k = 1 ∨ k = -1 → Cellular (deckE 5 k) 5 k) :
    ¬ (type_of% @OMA.S_mo_428302.main) :=
  fun h => markedReduction c c' (h 2 5 (by decide) (by decide) (by decide))

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302

def edgeWeight (a b c : R) (l : Fin 3) : R :=
  if l = 0 then a else if l = 1 then b else c

def arcWeight (i : ℕ) (k : ℤ) (m : Fin 3) (a b c : R) (j : ℕ) : R :=
  if hj : j < (relator i m).length then
    let l := (relator i m)[j]
    let v := edgeWeight a b c l.1
    if l.2 then δ (prefixAt i k m j) * v else -(δ (prefixAt i k m (j+1)) * v)
  else 0

theorem aff_inverse (g : T) (a : R) : (aff g a)⁻¹ = aff g⁻¹ (-(δ g⁻¹ * a)) := by
  apply Equiv.ext
  intro x
  change δ g⁻¹ * (x-a) = -(δ g⁻¹ * a) + δ g⁻¹ * x
  rw [mul_sub,sub_eq_add_neg,add_comm]

theorem aff_letter (k : ℤ) (a b c : R) (l : Letter) :
    marks (s^k) (t^k) a b c (FreeGroup.mk [l]) =
      if l.2 then aff (label k l.1) (edgeWeight a b c l.1)
      else (aff (label k l.1) (edgeWeight a b c l.1))⁻¹ := by
  have h (j : Fin 3) : marks (s^k) (t^k) a b c (FreeGroup.of j) =
      aff (label k j) (edgeWeight a b c j) := by
    fin_cases j
    · exact markR _ _ _ _ _
    · exact markS _ _ _ _ _
    · exact markT _ _ _ _ _
  rcases l with ⟨j,e⟩
  cases e
  · change marks _ _ _ _ _ (FreeGroup.of j)⁻¹ = _
    rw [map_inv,h]
    rfl
  · exact h j

theorem aff_prefix (i : ℕ) (k : ℤ) (m : Fin 3) (a b c : R) (n : ℕ)
    (hn : n ≤ (relator i m).length) :
    marks (s^k) (t^k) a b c (FreeGroup.mk ((relator i m).take n)) =
      aff (prefixAt i k m n) (∑ j ∈ Finset.range n, arcWeight i k m a b c j) := by
  induction n with
  | zero =>
    apply Equiv.ext
    intro x
    simp [prefixAt,aff_apply,δ_one,show FreeGroup.mk ([] : List Letter) = 1 from rfl]
  | succ n ih =>
    have hj : n < (relator i m).length := hn
    rw [List.take_succ_eq_append_getElem hj,← FreeGroup.mul_mk,map_mul,ih hj.le,
      aff_letter,Finset.sum_range_succ,arcWeight,dif_pos hj,prefix_step i k m n hj]
    dsimp only
    split
    · rw [aff_mul]
    · rw [aff_inverse,aff_mul,mul_neg,← mul_assoc,← δ_mul]

theorem row_sum (i : ℕ) (k : ℤ) (m : Fin 3) (a b c : R) :
    row i (s^k) (t^k) m a b c =
      ∑ j ∈ Finset.range (relator i m).length, arcWeight i k m a b c j := by
  have h := aff_prefix i k m a b c _ le_rfl
  rw [List.take_length] at h
  rw [row,h,aff_apply,mul_zero,add_zero]

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section

variable {A C D H : Type} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D] [AddCommGroup H]

structure SmallChains (d : C →+ D) (π : C → H) (U V : AddSubgroup C) : Prop where
  surj : ∀ y, ∃ c ∈ U ⊔ V, d c = 0 ∧ π c = y
  ker : ∀ c ∈ U ⊔ V, d c = 0 → π c = 0 →
    c ∈ (U ⊓ d.ker) ⊔ (V ⊓ d.ker)

structure Subdivision (b : A →+ C) (d : C →+ D) (π : C → H)
    (U V : AddSubgroup C) where
  top : A →+ A
  mid : C →+ C
  comm : ∀ a, mid (b a) = b (top a)
  cycles : ∀ c, d c = 0 → d (mid c) = 0
  small : ∀ c ∈ U ⊔ V, mid c ∈ U ⊔ V
  hom : ∀ c, d c = 0 → π (mid c) = π c
  homSmall : ∀ c ∈ U ⊔ V, d c = 0 → mid c - c ∈ (U ⊓ d.ker) ⊔ (V ⊓ d.ker)
  fine : ∀ c, ∃ n : ℕ, mid^[n] c ∈ U ⊔ V
  fineTop : ∀ a, ∃ n : ℕ, b (top^[n] a) ∈ (U ⊓ d.ker) ⊔ (V ⊓ d.ker)

variable {b : A →+ C} {d : C →+ D} {π : C → H} {U V : AddSubgroup C}

theorem Subdivision.comparison (S : Subdivision b d π U V)
    (onto : ∀ y, ∃ c, d c = 0 ∧ π c = y)
    (exactness : ∀ c, d c = 0 → π c = 0 → ∃ a, b a = c) :
    SmallChains d π U V := by
  constructor
  · intro y
    obtain ⟨c,hc,hy⟩ := onto y
    obtain ⟨n,hn⟩ := S.fine c
    refine ⟨_,hn,?_⟩
    clear hn
    induction n with
    | zero => exact ⟨hc,hy⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨S.cycles _ ih.1,(S.hom _ ih.1).trans ih.2⟩
  · intro c hs hc hy
    obtain ⟨a,rfl⟩ := exactness c hc hy
    obtain ⟨n,hn⟩ := S.fineTop a
    clear hy
    induction n generalizing a with
    | zero => exact hn
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hn
      have h := ih (S.top a) (by rw [← S.comm]; exact S.small _ hs)
        (by rw [← S.comm]; exact S.cycles _ hc) hn
      rw [← S.comm] at h
      simpa only [sub_sub_cancel] using
        AddSubgroup.sub_mem _ h (S.homSmall _ hs hc)

theorem finite_refinement {ι : Type} (s : C →+ C) (U : AddSubgroup C)
    (hs : ∀ c ∈ U, s c ∈ U) (f : ι → C) (hf : ∀ i, ∃ n : ℕ, s^[n] (f i) ∈ U)
    (t : Finset ι) : ∃ n : ℕ, s^[n] (∑ i ∈ t, f i) ∈ U := by
  classical
  have later (c : C) (n m : ℕ) (h : s^[n] c ∈ U) : s^[m+n] c ∈ U := by
    rw [Function.iterate_add_apply]
    induction m with
    | zero => exact h
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hs _ ih
  have add (c e : C) (n : ℕ) : s^[n] (c + e) = s^[n] c + s^[n] e := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a t ha ih =>
    obtain ⟨n,hn⟩ := hf a
    obtain ⟨m,hm⟩ := ih
    refine ⟨m+n,?_⟩
    rw [Finset.sum_insert ha,add]
    exact U.add_mem (later _ _ _ hn) (by rw [Nat.add_comm]; exact later _ _ _ hm)

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
variable {C D H L : Type} [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup H] [AddCommGroup L]

structure MV (C D H L : Type) [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup H] [AddCommGroup L] where
  U : AddSubgroup C
  V : AddSubgroup C
  I : AddSubgroup D
  d : C →+ D
  π : C →+ H
  ρ : D →+ L
  small : SmallChains d π U V
  both : ∀ u ∈ U, ∀ v ∈ V, d u = d v → d u ∈ I
  killU : ∀ u ∈ U, d u = 0 → π u = 0
  killV : ∀ v ∈ V, d v = 0 → π v = 0
  boundary : ∀ w ∈ U ⊓ V, ρ (d w) = 0
  exactI : ∀ x ∈ I, ρ x = 0 → ∃ w ∈ U ⊓ V, d w = x
  onto : ∀ l, ∃ x ∈ I, ρ x = l

namespace MV
variable (M : MV C D H L)

def Match (y : H) (l : L) : Prop :=
  ∃ u ∈ M.U, ∃ v ∈ M.V, M.d u = M.d v ∧ M.π (u-v) = y ∧ M.ρ (M.d u) = l

theorem exists_match (y : H) : ∃ l, M.Match y l := by
  obtain ⟨c,hc,hd,hy⟩ := M.small.surj y
  obtain ⟨u,hu,v,hv,rfl⟩ := AddSubgroup.mem_sup.mp hc
  refine ⟨_,u,hu,-v,M.V.neg_mem hv,?_,by rw [sub_neg_eq_add,hy],rfl⟩
  rw [map_neg]
  rw [map_add] at hd
  exact eq_neg_of_add_eq_zero_left hd

theorem sub {y z : H} {l r : L} (a : M.Match y l) (b : M.Match z r) :
    M.Match (y-z) (l-r) := by
  obtain ⟨u,hu,v,hv,h,rfl,rfl⟩ := a
  obtain ⟨s₀,hs,t₀,ht,k,rfl,rfl⟩ := b
  refine ⟨u-s₀,M.U.sub_mem hu hs,v-t₀,M.V.sub_mem hv ht,?_,?_,?_⟩
  · rw [map_sub,map_sub,h,k]
  · rw [← map_sub]; congr 1; abel
  · rw [map_sub,map_sub]

theorem right_zero {l : L} (a : M.Match 0 l) : l = 0 := by
  obtain ⟨u,hu,v,hv,h,he,rfl⟩ := a
  have hm : u-v ∈ M.U ⊔ M.V := AddSubgroup.sub_mem _
    (AddSubgroup.mem_sup_left hu) (AddSubgroup.mem_sup_right hv)
  obtain ⟨w,hw,z,hz,heq⟩ := AddSubgroup.mem_sup.mp
    (M.small.ker _ hm (by rw [map_sub,h,sub_self]) he)
  have eq : u-w = v+z := by have h₀ := sub_eq_zero.mpr heq.symm; rw [← sub_eq_zero]; convert h₀ using 1; abel
  have hv' : u-w ∈ M.V := eq.symm ▸ M.V.add_mem hv hz.1
  have hb := M.boundary (u-w) ⟨M.U.sub_mem hu hw.1,hv'⟩
  rwa [map_sub,show M.d w = 0 from hw.2,sub_zero] at hb

theorem left_zero {y : H} (a : M.Match y 0) : y = 0 := by
  obtain ⟨u,hu,v,hv,h,rfl,he⟩ := a
  obtain ⟨w,hw,hw'⟩ := M.exactI _ (M.both u hu v hv h) he
  have h₁ := M.killU (u-w) (M.U.sub_mem hu hw.1) (by rw [map_sub,hw',sub_self])
  have h₂ := M.killV (v-w) (M.V.sub_mem hv hw.2) (by rw [map_sub,hw',h,sub_self])
  rw [show u-v = (u-w)-(v-w) by abel,map_sub,h₁,h₂,sub_self]

def connect (y : H) : L := (M.exists_match y).choose

theorem spec (y : H) : M.Match y (M.connect y) := (M.exists_match y).choose_spec

theorem unique {y : H} {l : L} (a : M.Match y l) : M.connect y = l := by
  have h := M.sub (M.spec y) a
  rw [sub_self] at h
  exact sub_eq_zero.mp (M.right_zero h)

theorem injective : Function.Injective M.connect := by
  intro y z h
  have he := M.sub (M.spec y) (M.spec z)
  rw [h,sub_self] at he
  exact sub_eq_zero.mp (M.left_zero he)

theorem image (l : L) (P : L → Prop) (hP : ∀ x ∈ M.I, P (M.ρ x) ↔
    (∃ u ∈ M.U, M.d u = x) ∧ (∃ v ∈ M.V, M.d v = x)) :
    (∃ y, M.connect y = l) ↔ P l := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨u,hu,v,hv,h,_,he⟩ := M.spec y
    rw [← he,hP _ (M.both u hu v hv h)]
    exact ⟨⟨u,hu,rfl⟩,⟨v,hv,h.symm⟩⟩
  · intro hl
    obtain ⟨x,hx,rfl⟩ := M.onto l
    obtain ⟨⟨u,hu,he⟩,⟨v,hv,hf⟩⟩ := (hP x hx).mp hl
    exact ⟨_,M.unique ⟨u,hu,v,hv,he.trans hf.symm,rfl,congrArg M.ρ he⟩⟩

end MV
end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section

variable {C D H L : Type} [AddCommGroup C] [AddCommGroup D] [AddCommGroup H] [AddCommGroup L]

def MV.connection (M : MV C D H L) : H →+ L :=
  AddMonoidHom.mk' M.connect (by
    intro a b
    have h := M.sub (M.spec (a+b)) (M.spec b)
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp (M.unique h)).symm)

structure MV.Action (M : MV C D H L) (h : H → H) (l : L → L) where
  top : C →+ C
  low : D →+ D
  comm : ∀ u, M.d (top u) = low (M.d u)
  left : ∀ u ∈ M.U, top u ∈ M.U
  right : ∀ v ∈ M.V, top v ∈ M.V
  cycles : ∀ z, M.d z = 0 → M.π (top z) = h (M.π z)
  overlap : ∀ x ∈ M.I, M.ρ (low x) = l (M.ρ x)

theorem MV.natural (M : MV C D H L) {h : H → H} {l : L → L} (a : M.Action h l)
    (y : H) : M.connection (h y) = l (M.connection y) := by
  obtain ⟨u,hu,v,hv,he,hy,hl⟩ := M.spec y
  apply M.unique
  refine ⟨_,a.left u hu,_,a.right v hv,?_,?_,?_⟩
  · rw [a.comm,a.comm,he]
  · rw [← map_sub,a.cycles _ (by rw [map_sub,he,sub_self]),hy]
  · rw [a.comm,a.overlap _ (M.both _ hu _ hv he),hl]
    rfl

abbrev Rows := R × R × R

def translateRows (a : R) (x : Rows) : Rows := (a*x.1,a*x.2.1,a*x.2.2)

theorem translate_sum (a : R) (x : Rows) :
    ∑ u ∈ a.coeff.support, a.coeff u • translateRows (δ u) x = translateRows a x := by
  let f : R →+ Rows := AddMonoidHom.mk' (fun b => translateRows b x) (by
    intro b c
    simp [translateRows,add_mul])
  change ∑ u ∈ a.coeff.support, a.coeff u • f (δ u) = f a
  simp_rw [← map_rat_smul,← map_sum]
  apply congrArg f
  have h (u : T) : a.coeff u • δ u = MonoidAlgebra.single u (a.coeff u) := by
    simp [δ]
  simp_rw [h]
  exact MonoidAlgebra.sum_coeff_single a

variable {X : TopCat.{0}}

theorem deck_natural (d : Deck X) (M : MV C D (H₂.obj X) Rows)
    (action : ∀ g, M.Action (H₂.map (d.act g)) (translateRows (δ g)))
    (a : R) (y : H₂.obj X) : M.connect (d.apply a y) = translateRows a (M.connect y) := by
  change M.connection (d.apply a y) = translateRows a (M.connection y)
  rw [Deck.apply,map_sum]
  simp_rw [map_rat_smul]
  rw [← translate_sum]
  exact Finset.sum_congr rfl fun g _ => congrArg (fun x : Rows => a.coeff g • x)
    (M.natural (action g) y)

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section

abbrev GraphEnds := (Fin 3 → R) × (Fin 3 → R)

def graphCycle (k : ℤ) (a : Fin 3 → R) :=
  ∑ j, a j * (δ (label k j) - 1) = 0

def graphAtVertex (k : ℤ) (w : GraphEnds) :=
  ∑ j, (w.1 j + w.2 j * δ (label k j)) = 0

def graphAtMiddle (w : GraphEnds) := w.1 + w.2 = 0

theorem graph_balance (k : ℤ) (w : GraphEnds) :
    graphAtVertex k w ∧ graphAtMiddle w ↔ w.1 = -w.2 ∧ graphCycle k w.2 := by
  have he : graphAtMiddle w ↔ w.1 = -w.2 := eq_neg_iff_add_eq_zero.symm
  rw [he,and_comm]
  exact and_congr_right fun h => by
    simp only [graphAtVertex,graphCycle,h,Pi.neg_apply,mul_sub,mul_one]
    simp only [sub_eq_add_neg,
      add_comm]

variable {C D H : Type} [AddCommGroup C] [AddCommGroup D] [AddCommGroup H]

structure GraphCover (M : MV C D H GraphEnds) (k : ℤ) : Prop where
  vertex : ∀ x ∈ M.I, graphAtVertex k (M.ρ x) ↔ ∃ u ∈ M.U, M.d u = x
  middle : ∀ x ∈ M.I, graphAtMiddle (M.ρ x) ↔ ∃ v ∈ M.V, M.d v = x

namespace GraphCover
variable {M : MV C D H GraphEnds} {k : ℤ} (G : GraphCover M k)
include G

theorem image (w : GraphEnds) :
    (∃ y, M.connect y = w) ↔ w.1 = -w.2 ∧ graphCycle k w.2 := by
  rw [← graph_balance]
  exact M.image w (fun a => graphAtVertex k a ∧ graphAtMiddle a)
    (fun x hx => and_congr (G.vertex x hx) (G.middle x hx))

theorem injective : Function.Injective (fun y => (M.connect y).2) := by
  intro x y h
  have hx := ((G.image _).mp ⟨x,rfl⟩).1
  have hy := ((G.image _).mp ⟨y,rfl⟩).1
  exact M.injective (Prod.ext (hx.trans ((congrArg Neg.neg h).trans hy.symm)) h)

theorem image_edges (a : Fin 3 → R) :
    (∃ y, (M.connect y).2 = a) ↔ graphCycle k a := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ((G.image _).mp ⟨y,rfl⟩).2
  · intro h
    obtain ⟨y,hy⟩ := (G.image (-a,a)).mpr ⟨rfl,h⟩
    exact ⟨y,congrArg Prod.snd hy⟩

end GraphCover
end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section

def readGraph (x : Fin 3 → R) (a b c : R) := x 0 * a + x 1 * b + x 2 * c

theorem graph_zero (x : Fin 3 → R) : x = 0 ↔ ∀ a b c, readGraph x a b c = 0 := by
  constructor
  · rintro rfl a b c
    simp [readGraph]
  · intro h
    funext j
    fin_cases j
    · simpa [readGraph] using h 1 0 0
    · simpa [readGraph] using h 0 1 0
    · simpa [readGraph] using h 0 0 1

def readDiscSum (i : ℕ) (k : ℤ) (m : Fin 3) (a b c : R) :=
  ∑ j ∈ Finset.range (OMA.S_mo_428302.relator i m).length, arcWeight i k m a b c j

abbrev Hcover (i : ℕ) (k : ℤ) := H₂.obj (TopCat.of (E i k))

structure DiscGraph (i : ℕ) (k : ℤ) where
  C : Type
  D : Type
  A : Type
  B : Type
  H : Type
  [c : AddCommGroup C]
  [d : AddCommGroup D]
  [a : AddCommGroup A]
  [b : AddCommGroup B]
  [h : AddCommGroup H]
  M : MV C D (Hcover i k) Rows
  N : MV A B H GraphEnds
  graph : GraphCover N k
  act : ∀ g, M.Action (H₂.map ((deckE i k).act g)) (translateRows (δ g))
  fill : ∀ x ∈ M.I, ∃ u ∈ M.U, M.d u = x
  inc : D → H
  vanishes : ∀ x ∈ M.I, inc x = 0 ↔ ∃ v ∈ M.V, M.d v = x
  arcs : ∀ x ∈ M.I, ∀ r s₁ t₁ : R, readGraph (N.connect (inc x)).2 r s₁ t₁ =
    (M.ρ x).1 * readDiscSum i k 0 r s₁ t₁ + (M.ρ x).2.1 * readDiscSum i k 1 r s₁ t₁ +
      (M.ρ x).2.2 * readDiscSum i k 2 r s₁ t₁

variable {i : ℕ} {k : ℤ}

def DiscGraph.cellular (G : DiscGraph i k) (hk : k = 1 ∨ k = -1) :
    Cellular (deckE i k) i k := by
  letI := G.c
  letI := G.d
  letI := G.a
  letI := G.b
  letI := G.h
  refine ⟨hk,G.M.connect,G.M.injective,?_,deck_natural _ G.M G.act⟩
  intro p
  apply G.M.image p (Closed i (s^k) (t^k))
  intro x hx
  have e : G.N.connect 0 = 0 := map_zero G.N.connection
  have hz : (G.N.connect (G.inc x)).2 = 0 ↔ G.inc x = 0 := by
    constructor
    · intro he
      apply G.graph.injective
      change (G.N.connect (G.inc x)).2 = (G.N.connect 0).2
      rw [he,e]; rfl
    · intro he
      rw [he,e]; rfl
  rw [and_iff_right (G.fill x hx),← G.vanishes x hx,← hz,graph_zero]
  simp only [G.arcs x hx,readDiscSum,Closed,row_sum]

theorem refute_of_discGraph (a : DiscGraph 2 1) (b : DiscGraph 5 1) (c : DiscGraph 5 (-1)) :
    ¬ (type_of% @OMA.S_mo_428302.main) := by
  apply refute_of_cellular (a.cellular (Or.inl rfl))
  intro k hk
  exact (show DiscGraph 5 k from by
    by_cases he : k = 1
    · exact he.symm ▸ b
    · exact (hk.resolve_left he).symm ▸ c).cellular hk

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 Topology

variable {i : ℕ} {k : ℤ}

def radius (i : ℕ) (k : ℤ) : C(E i k,ℝ) where
  toFun := Quot.lift (fun x : Sheets => Sum.elim (fun _ => 1) (fun p => ‖(p.2 : ℂ)‖) x.2)
    (by
      intro x y h
      cases h with
      | base => rfl
      | loop => rfl
      | attach u m j hj r p hp =>
        change ‖(p : ℂ)‖ = 1
        rw [glue_arc_eq hp, ← polar_one _ ⟨j,hj⟩ r,polar_radius]
        rfl)
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sigma_iff.mpr
    intro g
    exact continuous_sum_dom.mpr ⟨continuous_const,continuous_snd.subtype_val.norm⟩

theorem radius_shift (x : E i k) (g : T) : radius i k (shiftE i k g x) = radius i k x := by
  induction x using Quot.inductionOn
  rfl

def Udisc (i : ℕ) (k : ℤ) : Set (E i k) := {x | radius i k x < 1}
def Vgraph (i : ℕ) (k : ℤ) : Set (E i k) := {x | 0 < radius i k x}

theorem open_pair (i : ℕ) (k : ℤ) :
    IsOpen (Udisc i k) ∧ IsOpen (Vgraph i k) ∧ Udisc i k ∪ Vgraph i k = Set.univ := by
  refine ⟨isOpen_lt (radius i k).continuous continuous_const,
    isOpen_lt continuous_const (radius i k).continuous,Set.eq_univ_of_forall ?_⟩
  intro x
  exact (lt_or_ge (radius i k x) 1).imp id (fun e => zero_lt_one.trans_le e)

def liftDisc (i : ℕ) (k : ℤ) (g : T) (m : Fin 3) : C(Disc,E i k) :=
  ⟨fun z => Quot.mk _ ⟨g,.inr (m,z)⟩,continuous_quot_mk.comp
    ((continuous_sigmaMk (σ := fun _ : T => Cells) (i := g)).comp
      (continuous_inr.comp (continuous_const.prodMk continuous_id)))⟩

abbrev Inside := {z : Disc | ‖(z : ℂ)‖ < 1}

def openSheet (i : ℕ) (k : ℤ) (g : T) (m : Fin 3) : Inside → E i k :=
  fun z => liftDisc i k g m z.val

def discCode (i : ℕ) (k : ℤ) : E i k → Option (T × Fin 3 × Disc) :=
  Quot.lift (fun x : Sheets => Sum.elim (fun _ => none)
    (fun p => if ‖(p.2 : ℂ)‖ < 1 then some (x.1,p) else none) x.2) (by
      intro x y h
      cases h with
      | base => rfl
      | loop => rfl
      | attach u m j hj r p hp =>
        have he : ‖(p : ℂ)‖ = 1 := by
          rw [glue_arc_eq hp, ← polar_one _ ⟨j,hj⟩ r,polar_radius]
          rfl
        simp [he])

theorem code_sheet (g : T) (m : Fin 3) (z : Inside) :
    discCode i k (openSheet i k g m z) = some (g,m,z.val) := if_pos z.property

theorem disc_union (x : E i k) :
    x ∈ Udisc i k ↔ ∃ g m z, openSheet i k g m z = x := by
  constructor
  · induction x using Quot.inductionOn with
    | h a =>
      rcases a with ⟨g,⟨a,u⟩|⟨m,z⟩⟩
      · exact fun h => (lt_irrefl (1 : ℝ) h).elim
      · exact fun h => ⟨g,m,⟨z,h⟩,rfl⟩
  · rintro ⟨g,m,z,rfl⟩
    exact z.property

end
end Presentation428302.NF

namespace Presentation428302.NF
noncomputable section
open OMA.S_mo_428302 Topology

variable {i : ℕ} {k : ℤ}

theorem sheet_injective {g h : T} {m n : Fin 3} {z w : Inside}
    (he : openSheet i k g m z = openSheet i k h n w) :
    g = h ∧ m = n ∧ z = w := by
  have e := congrArg (discCode i k) he
  simpa [code_sheet,Subtype.val_inj] using e

theorem raw_disc {g : T} {m : Fin 3} {z : Disc} {h : T} {n : Fin 3} {w : Inside}
    (he : openSheet i k h n w = liftDisc i k g m z) :
    h = g ∧ n = m ∧ w.val = z := by
  have e := congrArg (discCode i k) he
  rw [code_sheet] at e
  change some (h,n,w.val) = if ‖(z : ℂ)‖ < 1 then some (g,m,z) else none at e
  split at e <;> simp_all

theorem sheet_embedding (i : ℕ) (k : ℤ) (g : T) (m : Fin 3) :
    IsOpenEmbedding (openSheet i k g m) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((liftDisc i k g m).continuous.comp continuous_subtype_val)
    (fun _ _ h => (sheet_injective h).2.2) ?_
  intro s hs
  have ho : IsOpen (Subtype.val '' s : Set Disc) :=
    (show IsOpen {z : Disc | ‖(z : ℂ)‖ < 1} from
      isOpen_lt continuous_subtype_val.norm continuous_const).isOpenEmbedding_subtypeVal.isOpenMap s hs
  apply continuous_Prop.mp
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro h
  apply continuous_sum_dom.mpr
  constructor
  · have e (x : Fin 3 × unitInterval) :
        Quot.mk (Ident i k) ⟨h,.inl x⟩ ∈ openSheet i k g m '' s ↔ False := by
      rw [iff_false]
      rintro ⟨z,_,hz⟩
      have hh := congrArg (discCode i k) hz
      rw [code_sheet] at hh
      have hf : some (g,m,z.val) = none := hh
      cases hf
    change Continuous fun x : Fin 3 × unitInterval =>
      Quot.mk (Ident i k) ⟨h,.inl x⟩ ∈ openSheet i k g m '' s
    simp only [e]
    exact continuous_const
  · apply continuous_prod_of_discrete_left.mpr
    intro n
    have e (z : Disc) : liftDisc i k h n z ∈ openSheet i k g m '' s ↔
        (g = h ∧ m = n) ∧ z ∈ Subtype.val '' s := by
      constructor
      · rintro ⟨w,hw,he⟩
        obtain ⟨rfl,rfl,rfl⟩ := raw_disc he
        exact ⟨⟨rfl,rfl⟩,w,hw,rfl⟩
      · rintro ⟨⟨rfl,rfl⟩,w,hw,rfl⟩
        exact ⟨w,hw,rfl⟩
    change Continuous fun z : Disc => liftDisc i k h n z ∈ openSheet i k g m '' s
    simp only [e]
    exact continuous_Prop.mpr (isOpen_const.inter ho)

theorem sheet_shift (i : ℕ) (k : ℤ) (g h : T) (m : Fin 3) (z : Inside) :
    shiftE i k h (openSheet i k g m z) = openSheet i k (h*g) m z := rfl

end
end Presentation428302.NF

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory

abbrev Triple := ShortComplex (ModuleCat.{0} ℚ)
variable (S : Triple)

theorem extension : ∃ f : S.X₂ →ₗ[ℚ] S.homology,
    f.comp (LinearMap.ker S.g.hom).subtype = (S.moduleCatCyclesIso.inv ≫ S.homologyπ).hom :=
  LinearMap.exists_extend (p := LinearMap.ker S.g.hom)
    (S.moduleCatCyclesIso.inv ≫ S.homologyπ).hom

def project : S.X₂ →+ S.homology := (extension S).choose.toAddMonoidHom

theorem project_spec (x : S.X₂) (hx : S.g x = 0) :
    S.homologyι (project S x) = S.pOpcycles x := by
  let y : LinearMap.ker S.g.hom := ⟨x,hx⟩
  have h : project S x = (S.moduleCatCyclesIso.inv ≫ S.homologyπ) y :=
    DFunLike.congr_fun (extension S).choose_spec y
  rw [h]
  change ((S.moduleCatCyclesIso.inv ≫ S.homologyπ) ≫ S.homologyι) y = _
  rw [Category.assoc,ShortComplex.homology_π_ι,← Category.assoc,
    ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

theorem project_onto (y : S.homology) : ∃ x, S.g x = 0 ∧ project S x = y := by
  obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance y
  have h : S.g (S.iCycles w) = 0 := DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom S.iCycles_g) w
  refine ⟨_,h,(ModuleCat.mono_iff_injective S.homologyι).mp inferInstance ?_⟩
  rw [project_spec S _ h]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.homology_π_ι.symm) w

theorem project_zero (x : S.X₂) (hx : S.g x = 0) :
    project S x = 0 ↔ ∃ a, S.f a = x := by
  rw [← ((ModuleCat.mono_iff_injective S.homologyι).mp inferInstance).eq_iff,
    map_zero,project_spec S _ hx,S.moduleCat_pOpcycles_eq_zero_iff]
  rfl

theorem project_map {P : Triple} (f : S ⟶ P) (x : S.X₂) (hx : S.g x = 0) :
    project P (f.τ₂ x) = ShortComplex.homologyMap f (project S x) := by
  have h : P.g (f.τ₂ x) = 0 := by
    change (f.τ₂ ≫ P.g) x = _
    rw [f.comm₂₃]
    change f.τ₃ (S.g x) = _
    rw [hx,map_zero]
  apply (ModuleCat.mono_iff_injective P.homologyι).mp inferInstance
  rw [project_spec P _ h]
  change (f.τ₂ ≫ P.pOpcycles) x = (ShortComplex.homologyMap f ≫ P.homologyι) _
  rw [ShortComplex.homologyι_naturality,← ShortComplex.p_opcyclesMap]
  exact congrArg (ShortComplex.opcyclesMap f) (project_spec S _ hx).symm

theorem small {U V : AddSubgroup S.X₂}
    (sd : Subdivision S.f.hom.toAddMonoidHom S.g.hom.toAddMonoidHom (project S) U V) :
    SmallChains S.g.hom.toAddMonoidHom (project S) U V :=
  sd.comparison (project_onto S) (fun x hx => (project_zero S x hx).mp)

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial

abbrev Q := ModuleCat.of ℚ ℚ
abbrev simplices (X : TopCat.{0}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌
abbrev complex (X : TopCat.{0}) := (TopCat.toSSet.obj X).chainComplex Q
abbrev ChainsAt (X : TopCat.{0}) (n : ℕ) := (complex X).X n
abbrev vector (X : TopCat.{0}) (n : ℕ) := simplices X n →₀ ℚ

variable {X Y : TopCat.{0}} {n : ℕ}

def coordinates (X : TopCat.{0}) (n : ℕ) :
    ChainsAt X n ≅ ModuleCat.of ℚ (vector X n) :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan Q n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (simplices X n))

def basis (s : simplices X n) (a : ℚ) : ChainsAt X n :=
  ((TopCat.toSSet.obj X).ιChainComplex (R := Q) s) a

theorem coordinates_basis (s : simplices X n) (a : ℚ) :
    (coordinates X n).hom (basis s a) = Finsupp.single s a := by
  have h := ((TopCat.toSSet.obj X).isColimitChainComplexXCofan Q n).comp_coconePointUniqueUpToIso_hom
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (simplices X n)) (Discrete.mk s)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) a

theorem inverse_single (s : simplices X n) (a : ℚ) :
    (coordinates X n).inv (Finsupp.single s a) = basis s a := by
  rw [← coordinates_basis]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (coordinates X n).hom_inv_id) _

def push (f : X ⟶ Y) (n : ℕ) : ChainsAt X n ⟶ ChainsAt Y n :=
  (SSet.chainComplexMap (TopCat.toSSet.map f) Q).f n

theorem push_basis (f : X ⟶ Y) (s : simplices X n) (a : ℚ) :
    push f n (basis s a) = basis ((TopCat.toSSet.map f).app _ s) a := by
  have h := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map f) Q s
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) a

def class₂ (X : TopCat.{0}) : ChainsAt X 2 →+ H₂.obj X := project ((complex X).sc 2)

theorem sc_cycle (x : ChainsAt X 2) :
    ((complex X).sc 2).g x = 0 ↔ (complex X).d 2 1 x = 0 := by
  change (complex X).d 2 ((ComplexShape.down ℕ).next 2) x = 0 ↔ _
  rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)]

theorem class₂_map (f : X ⟶ Y) (x : ChainsAt X 2) (hx : (complex X).d 2 1 x = 0) :
    class₂ Y (push f 2 x) = H₂.map f (class₂ X x) :=
  project_map ((complex X).sc 2)
    ((HomologicalComplex.shortComplexFunctor _ _ 2).map
      (SSet.chainComplexMap (TopCat.toSSet.map f) Q)) x ((sc_cycle x).mpr hx)

theorem class₂_onto (y : H₂.obj X) :
    ∃ c : ChainsAt X 2, (complex X).d 2 1 c = 0 ∧ class₂ X c = y  := by
  obtain ⟨x,hx,he⟩ := project_onto ((complex X).sc 2) y
  exact ⟨x,(sc_cycle x).mp hx,he⟩

theorem class₂_zero (x : ChainsAt X 2) (hx : (complex X).d 2 1 x = 0) :
    class₂ X x = 0 ↔ ∃ a : ChainsAt X 3, (complex X).d 3 2 a = x := by
  have h := project_zero ((complex X).sc 2) x ((sc_cycle x).mpr hx)
  change _ ↔ ∃ a, (complex X).d ((ComplexShape.down ℕ).prev 2) 2 a = x at h
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl)] at h
  exact h

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory AlgebraicTopology Simplicial

variable {X Y : TopCat.{0}} {n : ℕ}

def coeff (x : ChainsAt X n) : vector X n := (coordinates X n).hom x

theorem expansion (x : ChainsAt X n) :
    ∑ s ∈ (coeff x).support, basis s (coeff x s) = x := by
  simp_rw [← inverse_single,← map_sum]
  have h : ∑ s ∈ (coeff x).support, Finsupp.single s (coeff x s) = coeff x :=
    Finsupp.sum_single _
  rw [h]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (coordinates X n).hom_inv_id) x

def Within (s : simplices X n) (U : Set X) : Prop :=
  ∀ p, (show SimplexCategory.toTop.obj ⦋n⦌ ⟶ X from s.down) p ∈ U

def carried (U : Set X) (n : ℕ) : AddSubgroup (ChainsAt X n) where
  carrier := {x | ∀ s, ¬ Within s U → coeff x s = 0}
  zero_mem' := by intro s _; simp [coeff]
  add_mem' := by
    intro x y hx hy s h
    have e : coeff (x+y) = coeff x + coeff y := map_add (coordinates X n).hom.hom x y
    rw [e,Finsupp.add_apply,hx s h,hy s h,add_zero]
  neg_mem' := by
    intro x hx s h
    have e : coeff (-x) = -coeff x := map_neg (coordinates X n).hom.hom x
    rw [e,Finsupp.neg_apply,hx s h,neg_zero]

theorem basis_mem (s : simplices X n) (a : ℚ) {U : Set X} (h : Within s U) :
    basis s a ∈ carried U n := by
  intro t ht
  unfold coeff
  rw [coordinates_basis]
  exact Finsupp.single_eq_of_ne (show t ≠ s by rintro rfl; exact ht h)

theorem support_mem {U : Set X} {x : ChainsAt X n} (hx : x ∈ carried U n)
    (s : simplices X n) (hs : s ∈ (coeff x).support) : Within s U := by
  by_contra h
  exact (Finsupp.mem_support_iff.mp hs) (hx s h)

theorem carried_mono {U V : Set X} (h : U ⊆ V) : carried U n ≤ carried V n := by
  intro x hx s hs
  exact hx s fun hu => hs (fun p => h (hu p))

theorem carried_inter (U V : Set X) (n : ℕ) :
    carried (U ∩ V) n = carried U n ⊓ carried V n := by
  refine le_antisymm (le_inf (carried_mono Set.inter_subset_left)
    (carried_mono Set.inter_subset_right)) ?_
  intro x hx s hs
  by_contra h
  have he := Finsupp.mem_support_iff.mpr h
  exact hs fun p => ⟨support_mem hx.1 s he p,support_mem hx.2 s he p⟩

theorem carried_push (f : X ⟶ Y) {U : Set X} {V : Set Y} (h : Set.MapsTo f U V)
    {x : ChainsAt X n} (hx : x ∈ carried U n) : push f n x ∈ carried V n := by
  rw [← expansion x,map_sum]
  refine AddSubgroup.sum_mem _ fun s hs => ?_
  rw [push_basis]
  exact basis_mem _ _ fun p => h (support_mem hx s hs p)

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory AlgebraicTopology Simplicial

variable {X Y : TopCat.{0}} {n : ℕ}

def bd (X : TopCat.{0}) (n : ℕ) : ChainsAt X (n+1) →+ ChainsAt X n :=
  ((complex X).d (n+1) n).hom.toAddMonoidHom

def faceAt (s : simplices X (n+1)) (j : Fin (n+2)) : simplices X n :=
  (TopCat.toSSet.obj X).δ j s

theorem faceWithin {s : simplices X (n+1)} {U : Set X} (h : Within s U) (j : Fin (n+2)) :
    Within (faceAt s j) U :=
  fun p => h (SimplexCategory.toTop.map (SimplexCategory.δ j) p)

theorem bd_basis (s : simplices X (n+1)) (a : ℚ) :
    bd X n (basis s a) = ∑ j : Fin (n+2), (-1 : ℤ) ^ j.val • basis (faceAt s j) a := by
  have he := congrArg ModuleCat.Hom.hom
    (SSet.ιChainComplex_d (TopCat.toSSet.obj X) Q s)
  have hh := DFunLike.congr_fun he (show Q from a)
  simp only [ModuleCat.hom_sum,LinearMap.sum_apply,ModuleCat.hom_zsmul,
    LinearMap.smul_apply] at hh
  exact hh

theorem bd_carried {U : Set X} {c : ChainsAt X (n+1)} (hc : c ∈ carried U (n+1)) :
    bd X n c ∈ carried U n := by
  rw [← expansion c,map_sum]
  refine AddSubgroup.sum_mem _ fun s hs => ?_
  rw [bd_basis]
  exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _
    (basis_mem _ _ (faceWithin (support_mem hc s hs) j)) _

theorem bd_sq (c : ChainsAt X (n+2)) : bd X n (bd X (n+1) c) = 0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((complex X).d_comp_d (n+2) (n+1) n)) c

theorem push_bd (f : X ⟶ Y) (c : ChainsAt X (n+1)) :
    bd Y n (push f (n+1) c) = push f n (bd X n c) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((SSet.chainComplexMap (TopCat.toSSet.map f) Q).comm (n+1) n)) c

def localCycles (U : Set X) (n : ℕ) := carried U (n+1) ⊓ (bd X n).ker

theorem common_bd {U V : Set X} {u v : ChainsAt X (n+2)}
    (hu : u ∈ carried U (n+2)) (hv : v ∈ carried V (n+2))
    (he : bd X (n+1) u = bd X (n+1) v) :
    bd X (n+1) u ∈ localCycles (U ∩ V) n := by
  refine ⟨?_,bd_sq u⟩
  rw [carried_inter]
  exact ⟨bd_carried hu,he.symm ▸ bd_carried hv⟩

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory

variable {X : TopCat.{0}} {L : Type} [AddCommGroup L]

def Bounds (U : Set X) {n : ℕ} (x : ChainsAt X n) :=
  ∃ u ∈ carried U (n+1), bd X n u = x

structure Overlap (U V : Set X) (L : Type) [AddCommGroup L] where
  ρ : ChainsAt X 1 →+ L
  onto : ∀ l, ∃ x ∈ localCycles (U ∩ V) 0, ρ x = l
  zero : ∀ x ∈ localCycles (U ∩ V) 0, ρ x = 0 ↔ Bounds (U ∩ V) x

structure Pair (U V : Set X) (L : Type) [AddCommGroup L] extends Overlap U V L where
  sd : Subdivision (bd X 2) (bd X 1) (class₂ X) (carried U 2) (carried V 2)
  left : ∀ x ∈ localCycles U 1, Bounds U x
  right : ∀ x ∈ localCycles V 1, Bounds V x

variable {U V : Set X}

theorem null_of_bounds {x : ChainsAt X 2} (h : Bounds U x) : class₂ X x = 0 := by
  obtain ⟨a,_,rfl⟩ := h
  exact (class₂_zero _ (bd_sq a)).mpr ⟨a,rfl⟩

def Pair.mv (P : Pair U V L) : MV (ChainsAt X 2) (ChainsAt X 1) (H₂.obj X) L where
  U := carried U 2
  V := carried V 2
  I := localCycles (U ∩ V) 0
  d := bd X 1
  π := class₂ X
  ρ := P.ρ
  small := P.sd.comparison class₂_onto (fun x hx => (class₂_zero x hx).mp)
  both _ hu _ hv he := common_bd hu hv he
  killU u hu h := null_of_bounds (P.left u ⟨hu,h⟩)
  killV v hv h := null_of_bounds (P.right v ⟨hv,h⟩)
  boundary w hw := by
    rw [← carried_inter] at hw
    exact (P.zero _ ⟨bd_carried hw,bd_sq w⟩).mpr ⟨w,hw,rfl⟩
  exactI x hx he := by
    rw [← carried_inter]
    exact (P.zero x hx).mp he
  onto := P.onto

def Pair.action (P : Pair U V L) (f : X ⟶ X) (l : L → L)
    (hu : Set.MapsTo f U U) (hv : Set.MapsTo f V V)
    (h : ∀ x ∈ localCycles (U ∩ V) 0, P.ρ (push f 1 x) = l (P.ρ x)) :
    P.mv.Action (H₂.map f) l where
  top := (push f 2).hom.toAddMonoidHom
  low := (push f 1).hom.toAddMonoidHom
  comm := push_bd f
  left _ hx := carried_push f hu hx
  right _ hx := carried_push f hv hx
  cycles := class₂_map f
  overlap := h

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial

variable {X Y : TopCat.{0}} {n : ℕ}

abbrev singular := (singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj Q

theorem push_inj (f : X ⟶ Y) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (push f n) := by
  have : Mono f := (TopCat.mono_iff_injective f).mpr hf
  have h : Mono ((HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).map
      (singular.map f)) := inferInstance
  exact (ModuleCat.mono_iff_injective (push f n)).mp h

def subtypeMap (U : Set X) : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

theorem carried_iff (U : Set X) (x : ChainsAt X n) :
    x ∈ carried U n ↔ ∃ y, push (subtypeMap U) n y = x := by
  constructor
  · intro hx
    let P := (push (subtypeMap U) n).hom.toAddMonoidHom.range
    change x ∈ P
    rw [← expansion x]
    refine AddSubgroup.sum_mem _ fun s hs => ?_
    let σ : SimplexCategory.toTop.obj ⦋n⦌ ⟶ X := s.down
    let τ : SimplexCategory.toTop.obj ⦋n⦌ ⟶ TopCat.of U :=
      TopCat.ofHom ⟨fun p => ⟨σ p,support_mem hx s hs p⟩,
        σ.hom.continuous.subtype_mk _⟩
    let t : simplices (TopCat.of U) n := ULift.up τ
    refine ⟨basis t (coeff x s),?_⟩
    change push (subtypeMap U) n _ = _
    rw [push_basis]
    rfl
  · rintro ⟨y,rfl⟩
    exact carried_push (subtypeMap U) (U := Set.univ) (fun p _ => p.property)
      (fun _ h => (h fun _ => Set.mem_univ _).elim)

theorem bounds_iff (U : Set X) (x : ChainsAt (TopCat.of U) n) :
    Bounds U (push (subtypeMap U) n x) ↔ ∃ y, bd (TopCat.of U) n y = x := by
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨y,rfl⟩ := (carried_iff U a).mp ha
    rw [push_bd] at he
    exact ⟨y,push_inj _ (show Function.Injective (subtypeMap U) from Subtype.val_injective) n he⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,(carried_iff U _).mpr ⟨y,rfl⟩,push_bd _ _⟩

theorem local_exact {U : Set X} (h : (complex (TopCat.of U)).ExactAt (n+1))
    (x : ChainsAt X (n+1)) (hx : x ∈ localCycles U n) : Bounds U x := by
  let Y := TopCat.of U
  obtain ⟨y,rfl⟩ := (carried_iff _ _).mp hx.1
  have e : bd X n (push (subtypeMap U) (n+1) y) = 0 := hx.2
  rw [push_bd] at e
  have hy : bd Y n y = 0 := by
    apply push_inj (subtypeMap U) Subtype.val_injective n
    rw [e,map_zero]
  have he : ((complex Y).sc' (n+2) (n+1) n).Exact :=
    ((complex Y).exactAt_iff' _ _ _ ((ComplexShape.down ℕ).prev_eq' rfl)
      ((ComplexShape.down ℕ).next_eq' rfl)).mp h
  exact (bounds_iff U y).mpr ((ShortComplex.moduleCat_exact_iff _).mp he y hy)

theorem discrete_retract [TotallyDisconnectedSpace Y] (f : X ⟶ Y) (g : Y ⟶ X)
    (h : TopCat.Homotopy (f ≫ g) (𝟙 X)) (n : ℕ) : (complex X).ExactAt (n+1) := by
  let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) (n+1)).obj Q
  have hz : IsZero (F.obj Y) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _ (Nat.succ_ne_zero n)
  have e : F.map (f ≫ g) = F.map (𝟙 X) := h.congr_homologyMap_singularChainComplexFunctor Q _
  rw [F.map_comp,F.map_id,hz.eq_of_tgt (F.map f) 0,zero_comp] at e
  exact ((complex X).exactAt_iff_isZero_homology _).mpr ((IsZero.iff_id_eq_zero _).mpr e.symm)

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory Simplicial

abbrev Δtop (n : ℕ) : TopCat.{0} := SimplexCategory.toTop.obj ⦋n⦌
variable {X Y Z : TopCat.{0}} {n m : ℕ}

def simplexMap (s : simplices X n) : Δtop n ⟶ X := s.down

def simplexId (n : ℕ) : simplices (Δtop n) n := ULift.up (𝟙 (Δtop n))

def unitChain (n : ℕ) : ChainsAt (Δtop n) n := basis (simplexId n) 1

theorem push_unit (s : simplices X n) :
    push (simplexMap s) n (unitChain n) = basis s 1 := by
  rw [unitChain,push_basis]
  rfl

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : ChainsAt X n) :
    push (f ≫ g) n x = push g n (push f n x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (congrArg (fun a => HomologicalComplex.Hom.f a n) (singular.map_comp f g))) x

theorem push_id (x : ChainsAt X n) : push (𝟙 X) n x = x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (congrArg (fun a => HomologicalComplex.Hom.f a n) (singular.map_id X))) x

def applyChain (X : TopCat.{0}) (c : ChainsAt (Δtop n) m) :
    ChainsAt X n →+ ChainsAt X m :=
  ((Finsupp.lift (ChainsAt X m) ℚ (simplices X n) (fun s => push (simplexMap s) m c)).comp
    (coordinates X n).hom.hom).toAddMonoidHom

theorem apply_basis (s : simplices X n) (a : ℚ) (c : ChainsAt (Δtop n) m) :
    applyChain X c (basis s a) = a • push (simplexMap s) m c := by
  change (Finsupp.lift (ChainsAt X m) ℚ (simplices X n) (fun s => push (simplexMap s) m c))
    ((coordinates X n).hom (basis s a)) = _
  rw [coordinates_basis,Finsupp.lift_apply]
  simp

theorem apply_comm (f : X ⟶ Y) (x : ChainsAt X n) (c : ChainsAt (Δtop n) m) :
    applyChain Y c (push f n x) = push f m (applyChain X c x) := by
  rw [← expansion x,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [push_basis,apply_basis,apply_basis]
  change _ • push (simplexMap s ≫ f) m c = (push f m).hom _
  rw [push_comp,map_smul]

theorem apply_small (c : ChainsAt (Δtop n) m) {U : Set X} {x : ChainsAt X n}
    (hx : x ∈ carried U n) : applyChain X c x ∈ carried U m := by
  rw [← expansion x,map_sum]
  refine AddSubgroup.sum_mem _ fun s hs => ?_
  rw [apply_basis]
  have hf : Set.MapsTo (simplexMap s) Set.univ U := fun p _ => support_mem hx s hs p
  rw [← map_smul (push (simplexMap s) m).hom]
  exact carried_push _ hf (fun _ h => (h fun _ => Set.mem_univ _).elim)

theorem simplex_fill {r : ℕ} (x : ChainsAt (Δtop n) (r+1)) (hx : bd (Δtop n) r x = 0) :
    ∃ y, bd (Δtop n) (r+1) y = x := by
  have h : ContractibleSpace (stdSimplex ℝ (Fin (n+1))) :=
    (convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace (Set.nonempty_coe_sort.mp inferInstance)
  have : ContractibleSpace (Δtop n) := (Homeomorph.ulift (X := ↥(stdSimplex ℝ (Fin (n+1))))).contractibleSpace
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (Δtop n)
  obtain ⟨H⟩ := e.left_inv
  have he : (complex (Δtop n)).ExactAt (r+1) :=
    discrete_retract (X := Δtop n) (Y := TopCat.of Unit) (TopCat.ofHom e.toFun)
      (TopCat.ofHom e.invFun) H _
  have hh : ((complex (Δtop n)).sc' (r+2) (r+1) r).Exact :=
    ((complex (Δtop n)).exactAt_iff' _ _ _ ((ComplexShape.down ℕ).prev_eq' rfl)
      ((ComplexShape.down ℕ).next_eq' rfl)).mp he
  exact (ShortComplex.moduleCat_exact_iff _).mp hh x hx

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory

variable {X : TopCat.{0}} {n m : ℕ}

theorem apply_ext {f g : ChainsAt X n →+ ChainsAt X m}
    (h : ∀ s : simplices X n, f (basis s 1) = g (basis s 1)) (x : ChainsAt X n) :
    f x = g x := by
  rw [← expansion x,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e (a : ℚ) : basis s a = a • basis s 1 := by
    unfold basis
    change ((TopCat.toSSet.obj X).ιChainComplex (R := Q) s).hom a = _ •
      ((TopCat.toSSet.obj X).ιChainComplex (R := Q) s).hom (1 : ℚ)
    rw [← map_smul,smul_eq_mul,mul_one]
  rw [e,map_rat_smul,map_rat_smul,h]

theorem apply_bd (u : ChainsAt (Δtop n) (m+1)) (x : ChainsAt X n) :
    bd X m (applyChain X u x) = applyChain X (bd _ m u) x := by
  refine apply_ext (f := (bd X m).comp (applyChain X u))
    (g := applyChain X (bd _ m u)) ?_ x
  intro s
  rw [AddMonoidHom.comp_apply,apply_basis,one_smul,apply_basis,one_smul,push_bd]

theorem apply_unit (x : ChainsAt X n) : applyChain X (unitChain n) x = x := by
  refine apply_ext (f := applyChain X (unitChain n)) (g := AddMonoidHom.id _) ?_ x
  intro s
  rw [apply_basis,one_smul,push_unit]
  rfl

theorem apply_after_bd (c : ChainsAt (Δtop n) m) (x : ChainsAt X (n+1)) :
    applyChain X c (bd X n x) = applyChain X
      (applyChain (Δtop (n+1)) c (bd _ n (unitChain (n+1)))) x := by
  refine apply_ext (f := (applyChain X c).comp (bd X n)) (g := applyChain X _) ?_ x
  intro s
  rw [AddMonoidHom.comp_apply,apply_basis,one_smul,← apply_comm,← push_bd,push_unit]

theorem apply_sub (u v : ChainsAt (Δtop n) m) (x : ChainsAt X n) :
    applyChain X (u-v) x = applyChain X u x - applyChain X v x := by
  refine apply_ext (f := applyChain X (u-v)) (g := applyChain X u - applyChain X v) ?_ x
  intro s
  simp only [AddMonoidHom.sub_apply,apply_basis,one_smul,map_sub]

structure Templates where
  line : ChainsAt (Δtop 1) 1
  triangle : ChainsAt (Δtop 2) 2
  tetra : ChainsAt (Δtop 3) 3
  bd1 : bd _ 0 line = bd _ 0 (unitChain 1)
  bd2 : bd _ 1 triangle = applyChain _ line (bd _ 1 (unitChain 2))
  bd3 : bd _ 2 tetra = applyChain _ triangle (bd _ 2 (unitChain 3))

namespace Templates
variable (w : Templates)

theorem comm2 (x : ChainsAt X 2) :
    bd X 1 (applyChain X w.triangle x) = applyChain X w.line (bd X 1 x) := by
  rw [apply_bd,w.bd2,← apply_after_bd]

theorem comm3 (x : ChainsAt X 3) :
    applyChain X w.triangle (bd X 2 x) = bd X 2 (applyChain X w.tetra x) := by
  rw [apply_bd,w.bd3,← apply_after_bd]

theorem prism : ∃ p : ChainsAt (Δtop 2) 3, ∀ (Y : TopCat.{0}) (x : ChainsAt Y 2),
    bd Y 1 x = 0 → bd Y 2 (applyChain Y p x) = applyChain Y w.triangle x - x := by
  obtain ⟨a,ha⟩ := simplex_fill (n := 1) (r := 0) (w.line - unitChain 1) (by
    rw [map_sub,w.bd1,sub_self])
  let z := bd (Δtop 2) 1 (unitChain 2)
  obtain ⟨p,hp⟩ := simplex_fill (n := 2) (r := 1)
    (w.triangle - unitChain 2 - applyChain (Δtop 2) a z) (by
      rw [map_sub,map_sub,w.bd2,apply_bd,ha,apply_sub,apply_unit]
      exact sub_self _)
  refine ⟨p,?_⟩
  intro Y x hx
  rw [apply_bd,hp,apply_sub,apply_sub,apply_unit]
  unfold z
  rw [← apply_after_bd,hx,map_zero,sub_zero]

end Templates
end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory

variable {X Y : TopCat.{0}} {n m : ℕ} {U V : Set X}

abbrev smallAt (U V : Set X) (n : ℕ) := carried U n ⊔ carried V n

theorem apply_pair (p : ChainsAt (Δtop n) m) {x : ChainsAt X n} (hx : x ∈ smallAt U V n) :
    applyChain X p x ∈ smallAt U V m := by
  obtain ⟨u,hu,v,hv,rfl⟩ := AddSubgroup.mem_sup.mp hx
  exact AddSubgroup.mem_sup.mpr ⟨_,apply_small p hu,_,apply_small p hv,(map_add _ _ _).symm⟩

theorem boundary_pair {x : ChainsAt X (n+2)} (hx : x ∈ smallAt U V (n+2)) :
    bd X (n+1) x ∈ (carried U (n+1) ⊓ (bd X n).ker) ⊔ (carried V (n+1) ⊓ (bd X n).ker) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := AddSubgroup.mem_sup.mp hx
  exact AddSubgroup.mem_sup.mpr ⟨_,⟨bd_carried hu,bd_sq u⟩,_,⟨bd_carried hv,bd_sq v⟩,
    (map_add _ _ _).symm⟩

def Fine (p : ChainsAt (Δtop n) n) : Prop :=
  ∀ A B : Set (Δtop n), IsOpen A → IsOpen B → A ∪ B = Set.univ →
    ∃ j : ℕ, (applyChain (Δtop n) p)^[j] (unitChain n) ∈ smallAt A B n

theorem refine_basis {p : ChainsAt (Δtop n) n} (hp : Fine p)
    (hu : IsOpen U) (hv : IsOpen V) (h : U ∪ V = Set.univ) (s : simplices X n) (a : ℚ) :
    ∃ j : ℕ, (applyChain X p)^[j] (basis s a) ∈ smallAt U V n := by
  let f := simplexMap s
  obtain ⟨j,hj⟩ := hp (f ⁻¹' U) (f ⁻¹' V) (hu.preimage f.hom.continuous)
    (hv.preimage f.hom.continuous) (by rw [← Set.preimage_union,h,Set.preimage_univ])
  have e (l : ℕ) : (applyChain X p)^[l] (basis s a) =
      push f n (a • (applyChain (Δtop n) p)^[l] (unitChain n)) := by
    induction l with
    | zero =>
      change basis s a = (push (simplexMap s) n).hom (a • unitChain n)
      rw [map_smul]
      have he : (push (simplexMap s) n).hom (unitChain n) = basis s 1 := push_unit _
      rw [he]
      unfold basis
      change ((TopCat.toSSet.obj X).ιChainComplex (R := Q) s).hom a = a •
        ((TopCat.toSSet.obj X).ιChainComplex (R := Q) s).hom (1 : ℚ)
      rw [← map_smul,smul_eq_mul,mul_one]
    | succ l ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,apply_comm,map_rat_smul]
  have scale {A : Set (Δtop n)} {x : ChainsAt (Δtop n) n} (hx : x ∈ carried A n) :
      a • x ∈ carried A n := by
    intro t ht
    have he : coeff (a • x) = a • coeff x := map_smul (coordinates _ n).hom.hom _ _
    rw [he,Finsupp.smul_apply,hx t ht,smul_zero]
  refine ⟨j,?_⟩
  rw [e]
  obtain ⟨u,hu',v,hv',he⟩ := AddSubgroup.mem_sup.mp hj
  rw [← he,smul_add,map_add]
  exact AddSubgroup.mem_sup.mpr ⟨_,carried_push f (Set.mapsTo_preimage _ _) (scale hu'),
    _,carried_push f (Set.mapsTo_preimage _ _) (scale hv'),rfl⟩

theorem refine_all {p : ChainsAt (Δtop n) n} (hp : Fine p)
    (hu : IsOpen U) (hv : IsOpen V) (h : U ∪ V = Set.univ) (x : ChainsAt X n) :
    ∃ j : ℕ, (applyChain X p)^[j] x ∈ smallAt U V n := by
  have he := finite_refinement (applyChain X p) (smallAt U V n)
    (fun _ => apply_pair p) (fun s => basis s (coeff x s))
    (fun s => refine_basis hp hu hv h s _) (coeff x).support
  rwa [expansion] at he

def Templates.subdivide (w : Templates) (h₂ : Fine w.triangle) (h₃ : Fine w.tetra)
    (hu : IsOpen U) (hv : IsOpen V) (h : U ∪ V = Set.univ) :
    Subdivision (bd X 2) (bd X 1) (class₂ X) (carried U 2) (carried V 2) where
  top := applyChain X w.tetra
  mid := applyChain X w.triangle
  comm := w.comm3
  cycles x hx := by rw [w.comm2,hx,map_zero]
  small _ hx := apply_pair _ hx
  hom x hx := by
    obtain ⟨p,hp⟩ := w.prism
    have he : class₂ X (bd X 2 (applyChain X p x)) = 0 :=
      (class₂_zero _ (bd_sq _)).mpr ⟨_,rfl⟩
    rw [hp _ _ hx,map_sub] at he
    exact sub_eq_zero.mp he
  homSmall x hx he := by
    obtain ⟨p,hp⟩ := w.prism
    rw [← hp _ _ he]
    exact boundary_pair (apply_pair p hx)
  fine := refine_all h₂ hu hv h
  fineTop x := by
    obtain ⟨j,hj⟩ := refine_all h₃ hu hv h x
    exact ⟨j,boundary_pair hj⟩

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory Simplicial

abbrev Δ (n : ℕ) := ↥(stdSimplex ℝ (Fin (n+1)))
abbrev Verts (n m : ℕ) := Fin (n+1) → Δ m
variable {n m l : ℕ}

def mix (v : Verts n m) (x : Δ n) : Δ m :=
  ⟨fun j => ∑ i, x.val i * (v i).val j, by
    constructor
    · intro j
      exact Finset.sum_nonneg fun i _ => mul_nonneg (x.property.1 i) ((v i).property.1 j)
    · rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,fun i => (v i).property.2,mul_one,x.property.2]⟩

theorem mix_apply (v : Verts n m) (x : Δ n) (j : Fin (m+1)) :
    (mix v x).val j = ∑ i, x.val i * (v i).val j := rfl

theorem mix_vertex (v : Verts n m) (i : Fin (n+1)) : mix v (stdSimplex.vertex i) = v i := by
  apply Subtype.ext
  funext j
  simp [mix_apply,stdSimplex.vertex,Pi.single_apply]

theorem mix_id (x : Δ n) : mix stdSimplex.vertex x = x := by
  apply Subtype.ext
  funext j
  simp [mix_apply,Pi.single_apply]

theorem mix_map (f : Fin (l+1) → Fin (n+1)) (v : Verts n m) (x : Δ l) :
    mix v (stdSimplex.map f x) = mix (v ∘ f) x := by
  apply Subtype.ext
  funext j
  simp only [mix_apply, stdSimplex.map,FunOnFinite.linearMap_apply_apply,Function.comp_apply,Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ f (fun i => x.val i * (v (f i)).val j)]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]
  rfl

theorem mix_comp (v : Verts n m) (w : Verts l n) (x : Δ l) :
    mix v (mix w x) = mix (mix v ∘ w) x := by
  apply Subtype.ext
  funext j
  simp only [mix_apply, Function.comp_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

def straight (v : Verts n m) : simplices (Δtop m) n :=
  let f : Δtop n ⟶ Δtop m := TopCat.ofHom
    (show C(ULift.{0} (Δ n),ULift.{0} (Δ m)) from
      ⟨fun x => ULift.up (mix v x.down),by
        apply continuous_uliftUp.comp
        apply Continuous.subtype_mk
        apply continuous_pi
        intro j
        exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
          (continuous_subtype_val.comp continuous_uliftDown)).mul continuous_const⟩)
  ULift.up f

def corners (s : simplices (Δtop m) n) : Verts n m :=
  fun i => (show ULift.{0} (Δ m) from simplexMap s (ULift.up (stdSimplex.vertex i))).down

theorem corners_straight (v : Verts n m) : corners (straight v) = v :=
  funext fun i => mix_vertex v i

theorem simplex_ext {s t : simplices (Δtop m) n}
    (h : ∀ x : Δ n, simplexMap s (ULift.up x) = simplexMap t (ULift.up x)) : s = t := by
  have he : simplexMap s = simplexMap t := by
    ext x
    exact h x.down
  exact ULift.ext _ _ he

theorem straight_id (n : ℕ) : straight stdSimplex.vertex = (simplexId n) := by
  apply simplex_ext
  intro x
  exact congrArg ULift.up (mix_id x)

theorem face_straight (j : Fin (n+2)) (v : Verts (n+1) m) :
    faceAt (straight v) j = straight (v ∘ j.succAbove) := by
  apply simplex_ext
  intro x
  exact congrArg ULift.up (mix_map j.succAbove v x)

theorem corners_face (s : simplices (Δtop m) (n+1)) (j : Fin (n+2)) :
    corners (faceAt s j) = corners s ∘ j.succAbove := by
  funext i
  change (show ULift.{0} (Δ m) from simplexMap s
    (ULift.up (stdSimplex.map j.succAbove (stdSimplex.vertex i)))).down = _
  rw [stdSimplex.map_vertex]
  rfl

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory

variable {m n l r : ℕ}

abbrev piece (v : Verts n m) := basis (straight v) 1

def Built (P : Verts n m → Prop) (x : ChainsAt (Δtop m) n) : Prop :=
  ∀ A : AddSubgroup (ChainsAt (Δtop m) n), (∀ v, P v → piece v ∈ A) → x ∈ A

variable {P : Verts n m → Prop} {x : ChainsAt (Δtop m) n}

theorem Built.map {R : Verts r l → Prop} (h : Built P x)
    (f : ChainsAt (Δtop m) n →+ ChainsAt (Δtop l) r)
    (hf : ∀ v, P v → Built R (f (piece v))) : Built R (f x) :=
  fun A ha => h (A.comap f) fun v hv => hf v hv A ha

theorem Built.equal (h : Built P x) {f g : ChainsAt (Δtop m) n →+ ChainsAt (Δtop l) r}
    (hf : ∀ v, P v → f (piece v) = g (piece v)) : f x = g x := by
  have he := h (f-g).ker fun v hv => sub_eq_zero.mpr (hf v hv)
  exact sub_eq_zero.mp he

theorem Built.weaken (h : Built P x) {R : Verts n m → Prop} (hpr : ∀ v, P v → R v) :
    Built R x := fun A ha => h A fun v hv => ha v (hpr v hv)

theorem built_piece {v : Verts n m} (hv : P v) : Built P (piece v) :=
  fun _ ha => ha v hv

def apex (m : ℕ) : Δ m := stdSimplex.barycenter

def crown (v : Verts n m) : Verts (n+1) m := Fin.cons (apex m) v

def coneOp (m n : ℕ) : ChainsAt (Δtop m) n →+ ChainsAt (Δtop m) (n+1) :=
  ((Finsupp.lift (ChainsAt (Δtop m) (n+1)) ℚ (simplices (Δtop m) n)
    (fun s => piece (crown (corners s)))).comp (coordinates (Δtop m) n).hom.hom).toAddMonoidHom

theorem cone_piece (v : Verts n m) : coneOp m n (piece v) = piece (crown v) := by
  change (Finsupp.lift (ChainsAt (Δtop m) (n+1)) ℚ (simplices (Δtop m) n)
    (fun s => piece (crown (corners s)))) ((coordinates (Δtop m) n).hom (basis (straight v) 1)) = _
  rw [coordinates_basis,Finsupp.lift_apply]
  simp [corners_straight]

theorem crown_tail (v : Verts n m) : crown v ∘ (0 : Fin (n+2)).succAbove = v := by
  funext j
  simp [crown]

theorem crown_skip (v : Verts (n+1) m) (j : Fin (n+2)) :
    crown v ∘ j.succ.succAbove = crown (v ∘ j.succAbove) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [crown]
  | succ i => simp [crown]

theorem bd_piece (v : Verts (n+1) m) :
    bd (Δtop m) n (piece v) = ∑ j : Fin (n+2), (-1 : ℤ)^j.val • piece (v ∘ j.succAbove) := by
  simp only [piece,bd_basis,face_straight]

theorem bd_cone_piece (v : Verts (n+1) m) :
    bd (Δtop m) (n+1) (coneOp m (n+1) (piece v)) =
      piece v - coneOp m n (bd (Δtop m) n (piece v)) := by
  rw [cone_piece,bd_piece,Fin.sum_univ_succ,bd_piece,map_sum]
  simp only [Fin.val_zero,pow_zero,one_smul,crown_tail,Fin.val_succ,pow_succ,
    mul_neg_one,neg_smul,crown_skip,Finset.sum_neg_distrib,map_zsmul,cone_piece,sub_eq_add_neg]

theorem bd_cone {z : ChainsAt (Δtop m) (n+1)} {F : Verts (n+1) m → Prop}
    (hz : Built F z) (hc : bd (Δtop m) n z = 0) :
    bd (Δtop m) (n+1) (coneOp m (n+1) z) = z := by
  have h := hz.equal (f := (bd (Δtop m) (n+1)).comp (coneOp m (n+1)))
    (g := AddMonoidHom.id _ - (coneOp m n).comp (bd (Δtop m) n))
    (fun v _ => bd_cone_piece v)
  simpa only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,
    hc,map_zero,sub_zero] using h

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory

variable {m n l : ℕ}

def Shared (v : Verts n m) : Prop := ∃ j, ∀ i, (1:ℝ)/4 ≤ (v i).val j

theorem mix_shared {v : Verts n m} (hv : Shared v) (x : Δ n) :
    ∃ j, (1:ℝ)/4 ≤ (mix v x).val j := by
  obtain ⟨j,h⟩ := hv
  refine ⟨j,?_⟩
  rw [mix_apply]
  calc
    (1:ℝ)/4 = ∑ i, x.val i * (1/4) := by rw [← Finset.sum_mul,x.property.2,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (x.property.1 i)

theorem shared_face (v : Verts n n) (hv : Shared v) (j : Fin (n+2)) :
    Shared (mix (stdSimplex.vertex ∘ j.succAbove) ∘ v) := by
  obtain ⟨a,ha⟩ := hv
  refine ⟨j.succAbove a,?_⟩
  intro i
  change 1 / (4 : ℝ) ≤ (mix _ (v i)).val _
  rw [mix_apply]
  apply (ha i).trans
  apply le_trans _ (Finset.single_le_sum
    (f := fun b => (v i).val b * (stdSimplex.vertex (S := ℝ) (j.succAbove b)).val (j.succAbove a))
    (fun b _ => mul_nonneg ((v i).property.1 _) (stdSimplex.zero_le _ _)) (Finset.mem_univ a))
  simp

theorem shared_apex (h : m ≤ 3) (v : Verts n m) (hv : Shared v) : Shared (crown v) := by
  obtain ⟨j,hj⟩ := hv
  refine ⟨j,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [crown,Fin.cons_zero,apex,stdSimplex.barycenter_apply,Fintype.card_fin]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show m + 1 ≤ 4 by omega))
  | succ i => simpa only [crown,Fin.cons_succ] using hj i

theorem push_piece (v : Verts n m) (w : Verts l n) :
    push (simplexMap (straight v)) l (piece w) = piece (mix v ∘ w) := by
  rw [piece,push_basis]
  refine congrArg (fun s : simplices (Δtop m) l => basis s 1) ?_
  apply simplex_ext
  intro x
  exact congrArg ULift.up (mix_comp v w x)

theorem apply_piece (p : ChainsAt (Δtop n) n) (v : Verts n m) :
    applyChain (Δtop m) p (piece v) = push (simplexMap (straight v)) n p := by
  rw [piece,apply_basis,one_smul]

theorem unit_piece (n : ℕ) : unitChain n = piece (m := n) (n := n) stdSimplex.vertex := by
  rw [piece,straight_id]
  rfl

def nextChain (p : ChainsAt (Δtop n) n) : ChainsAt (Δtop (n+1)) (n+1) :=
  coneOp _ _ (applyChain _ p (bd _ n (unitChain (n+1))))

theorem shared_boundary {p : ChainsAt (Δtop n) n} (h : Built Shared p) :
    Built Shared (applyChain _ p (bd _ n (unitChain (n+1)))) := by
  intro A ha
  rw [unit_piece,bd_piece,map_sum]
  refine A.sum_mem fun j _ => ?_
  rw [map_zsmul,apply_piece]
  apply A.zsmul_mem
  exact h (A.comap (push (simplexMap (straight (stdSimplex.vertex ∘ j.succAbove))) n).hom.toAddMonoidHom)
    (fun v hv => by
      change push _ _ _ ∈ A
      rw [push_piece]
      exact ha _ (shared_face v hv j))

theorem shared_next {p : ChainsAt (Δtop n) n} (h : Built Shared p) (hn : n+1 ≤ 3) :
    Built Shared (nextChain p) := by
  apply (shared_boundary h).map (coneOp _ _)
  intro v hv
  rw [cone_piece]
  exact built_piece (shared_apex hn v hv)

def seg := nextChain (unitChain 0)
def tri := nextChain seg
def tet := nextChain tri

theorem shared_seg : Built Shared seg := by
  apply shared_next _ (by decide)
  rw [unit_piece]
  apply built_piece
  refine ⟨0,?_⟩
  intro i
  rw [show i = 0 by omega]
  simp only [Pi.single_eq_same]
  norm_num

theorem shared_tri : Built Shared tri := shared_next shared_seg (by decide)
theorem shared_tet : Built Shared tet := shared_next shared_tri (by decide)

theorem bd_seg : bd _ 0 seg = bd _ 0 (unitChain 1) := by
  have edge (v : Verts 0 1) : bd (Δtop 1) 0 (piece (crown v)) =
      piece v + -piece (crown v ∘ (1 : Fin 2).succAbove) := by
    rw [bd_piece,Fin.sum_univ_two,crown_tail,Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,
      neg_smul,one_smul]
  rw [seg,nextChain,apply_unit,unit_piece,bd_piece,Fin.sum_univ_two]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul,map_add,map_neg,
    cone_piece,edge]
  have e (v w : Verts 0 1) :
      crown v ∘ (1 : Fin 2).succAbove = crown w ∘ (1 : Fin 2).succAbove := by
    funext i
    fin_cases i
    rfl
  rw [e (stdSimplex.vertex ∘ (0 : Fin 2).succAbove) (stdSimplex.vertex ∘ (1 : Fin 2).succAbove)]
  abel

theorem bd_tri : bd _ 1 tri = applyChain _ seg (bd _ 1 (unitChain 2)) := by
  apply bd_cone (shared_boundary shared_seg)
  rw [apply_bd,bd_seg,← apply_unit (bd _ 0 (unitChain 1)),← apply_after_bd,bd_sq,map_zero]

theorem bd_tet : bd _ 2 tet = applyChain _ tri (bd _ 2 (unitChain 3)) := by
  apply bd_cone (shared_boundary shared_tri)
  rw [apply_bd,bd_tri,← apply_after_bd,bd_sq,map_zero]

def bary : Templates := ⟨seg,tri,tet,bd_seg,bd_tri,bd_tet⟩

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section

variable {n m : ℕ}

def Box (d : ℝ) (v : Verts n m) := ∀ j, ∃ a : ℝ, ∀ i, (v i).val j ∈ Set.Icc a (a+d)

theorem residual (f : Fin (n+1) → ℝ) (x : Δ n) (hf : ∀ i, 0 ≤ f i)
    (a : Fin (n+1)) (b : ℝ) (hb : b ≤ x.val a) :
    b * f a ≤ ∑ i, x.val i * f i :=
  (mul_le_mul_of_nonneg_right hb (hf a)).trans
    (Finset.single_le_sum (f := fun i => x.val i * f i)
      (fun i _ => mul_nonneg (x.property.1 i) (hf i)) (Finset.mem_univ a))

theorem mix_range {v : Verts n m} (j : Fin (m+1)) {a d : ℝ}
    (h : ∀ i, (v i).val j ∈ Set.Icc a (a+d)) (x : Δ n) (r : Fin (n+1))
    {b : ℝ} (hb : b ≤ x.val r) :
    (mix v x).val j ∈ Set.Icc (a + b * ((v r).val j - a))
      (a + b * ((v r).val j - a) + (1-b)*d) := by
  have h₁ := residual (fun i => (v i).val j - a) x
    (fun i => sub_nonneg.mpr (h i).1) r b hb
  have h₂ := residual (fun i => a+d - (v i).val j) x
    (fun i => sub_nonneg.mpr (h i).2) r b hb
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,x.property.2,one_mul] at h₁ h₂
  rw [mix_apply]
  constructor <;> linarith

theorem mix_box {v : Verts n m} {d : ℝ} (hv : Box d v) {w : Verts n n}
    (hw : Shared w) : Box ((3/4)*d) (mix v ∘ w) := by
  obtain ⟨r,hr⟩ := hw
  intro j
  obtain ⟨a,ha⟩ := hv j
  refine ⟨a + (1/4) * ((v r).val j - a),fun i => ?_⟩
  have h := mix_range j ha (w i) r (hr i)
  rwa [show (1:ℝ) - 1/4 = 3/4 by norm_num] at h

theorem mix_dist {v : Verts n m} {d : ℝ} (hv : Box d v) (x : Δ n) {ε : ℝ}
    (he : 0 < ε) (hd : d < ε) : dist (mix v x) (v 0) < ε := by
  change dist (mix v x).val (v 0).val < ε
  rw [dist_pi_lt_iff he]
  intro j
  obtain ⟨a,ha⟩ := hv j
  have h := mix_range j ha x 0 (x.property.1 0)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [h.1,h.2,(ha 0).1,(ha 0).2]

theorem box_iterate {p : ChainsAt (Δtop n) n} (h : Built Shared p) (r : ℕ) :
    Built (Box ((3/4)^r)) ((applyChain (Δtop n) p)^[r] (unitChain n)) := by
  induction r with
  | zero =>
    rw [pow_zero,Function.iterate_zero_apply,unit_piece]
    apply built_piece
    intro j
    exact ⟨0,fun i => ⟨stdSimplex.zero_le _ _,by rw [zero_add]; exact stdSimplex.le_one _ _⟩⟩
  | succ r ih =>
    rw [pow_succ',Function.iterate_succ_apply']
    apply ih.map
    intro v hv
    rw [apply_piece]
    apply h.map (push (simplexMap (straight v)) n).hom.toAddMonoidHom
    intro w hw
    change Built _ (push _ _ (piece w))
    rw [push_piece]
    exact built_piece (mix_box hv hw)

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section

variable {n : ℕ} {X : TopCat.{0}}

theorem fine_shared {p : ChainsAt (Δtop n) n} (hp : Built Shared p) : Fine p := by
  intro A B ha hb hc
  let up : Δ n → Δtop n := ULift.up
  have hu : Continuous up := continuous_uliftUp
  let cover : Bool → Set (Δ n) := fun b => if b then up ⁻¹' A else up ⁻¹' B
  have ho (b : Bool) : IsOpen (cover b) := by
    cases b
    · exact hb.preimage hu
    · exact ha.preimage hu
  have hcov : Set.univ ⊆ ⋃ b, cover b := by
    intro x _
    have hx : up x ∈ A ∪ B := by rw [hc]; trivial
    rcases hx with h|h
    · exact Set.mem_iUnion.mpr ⟨true,h⟩
    · exact Set.mem_iUnion.mpr ⟨false,h⟩
  obtain ⟨ε,hε,he⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hcov
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3:ℝ)/4 < 1)
  refine ⟨r,box_iterate hp r _ ?_⟩
  intro v hv
  obtain ⟨b,hb'⟩ := he (v 0) (Set.mem_univ _)
  have h (x : Δ n) : mix v x ∈ cover b := hb' (mix_dist hv x hε hr)
  cases b
  · apply AddSubgroup.mem_sup_right
    exact basis_mem _ _ (fun x => h x.down)
  · apply AddSubgroup.mem_sup_left
    exact basis_mem _ _ (fun x => h x.down)

def subdivision {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (h : U ∪ V = Set.univ) :
    Subdivision (bd X 2) (bd X 1) (class₂ X) (carried U 2) (carried V 2) :=
  bary.subdivide (fine_shared shared_tri) (fine_shared shared_tet) hu hv h

theorem small_chains {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (h : U ∪ V = Set.univ) :
    SmallChains (bd X 1) (class₂ X) (carried U 2) (carried V 2) :=
  (subdivision hu hv h).comparison class₂_onto (fun x hx => (class₂_zero x hx).mp)

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory

abbrev H₁ (X : TopCat.{0}) := (complex X).homology 1
def class₁ (X : TopCat.{0}) : ChainsAt X 1 →+ H₁ X := project ((complex X).sc 1)

variable {X : TopCat.{0}} {U V : Set X}

theorem sc_line (x : ChainsAt X 1) :
    ((complex X).sc 1).g x = 0 ↔ bd X 0 x = 0 := by
  change (complex X).d 1 ((ComplexShape.down ℕ).next 1) x = 0 ↔ _
  rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)]
  rfl

theorem class₁_onto (y : H₁ X) :
    ∃ c : ChainsAt X 1, bd X 0 c = 0 ∧ class₁ X c = y := by
  obtain ⟨x,hx,he⟩ := project_onto ((complex X).sc 1) y
  exact ⟨x,(sc_line x).mp hx,he⟩

theorem class₁_zero (x : ChainsAt X 1) (hx : bd X 0 x = 0) :
    class₁ X x = 0 ↔ ∃ a : ChainsAt X 2, bd X 1 a = x := by
  have h := project_zero ((complex X).sc 1) x ((sc_line x).mpr hx)
  change _ ↔ ∃ a, (complex X).d ((ComplexShape.down ℕ).prev 1) 1 a = x at h
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at h
  exact h

theorem line_prism : ∃ p : ChainsAt (Δtop 1) 2, ∀ (Y : TopCat.{0}) (x : ChainsAt Y 1),
    bd Y 1 (applyChain Y p x) = applyChain Y seg x - x := by
  obtain ⟨a,ha⟩ := simplex_fill (n := 1) (r := 0) (seg - unitChain 1) (by
    rw [map_sub,bd_seg,sub_self])
  exact ⟨a,fun Y x => by rw [apply_bd,ha,apply_sub,apply_unit]⟩

def subdivision₁ (hu : IsOpen U) (hv : IsOpen V) (h : U ∪ V = Set.univ) :
    Subdivision (bd X 1) (bd X 0) (class₁ X) (carried U 1) (carried V 1) where
  top := applyChain X tri
  mid := applyChain X seg
  comm x := (bary.comm2 x).symm
  cycles x hx := by
    rw [apply_bd,bd_seg,← apply_unit (bd _ 0 (unitChain 1)),← apply_after_bd,hx,map_zero]
  small _ hx := apply_pair _ hx
  hom x _ := by
    obtain ⟨p,hp⟩ := line_prism
    have he : class₁ X (bd X 1 (applyChain X p x)) = 0 :=
      (class₁_zero _ (bd_sq _)).mpr ⟨_,rfl⟩
    rw [hp,map_sub] at he
    exact sub_eq_zero.mp he
  homSmall x hx _ := by
    obtain ⟨p,hp⟩ := line_prism
    rw [← hp X x]
    exact boundary_pair (apply_pair p hx)
  fine := refine_all (fine_shared shared_seg) hu hv h
  fineTop x := by
    obtain ⟨j,hj⟩ := refine_all (fine_shared shared_tri) hu hv h x
    exact ⟨j,boundary_pair hj⟩

theorem small_lines (hu : IsOpen U) (hv : IsOpen V) (h : U ∪ V = Set.univ) :
    SmallChains (bd X 0) (class₁ X) (carried U 1) (carried V 1) :=
  (subdivision₁ hu hv h).comparison class₁_onto (fun x hx => (class₁_zero x hx).mp)

def Acyclic (U : Set X) (n : ℕ) := ∀ x ∈ localCycles U n, Bounds U x

theorem vanish₂ (hu : IsOpen U) (hv : IsOpen V) (h : U ∪ V = Set.univ)
    (lu : Acyclic U 1) (lv : Acyclic V 1) (li : Acyclic (U ∩ V) 0)
    (x : ChainsAt X 2) (hx : bd X 1 x = 0) : ∃ a, bd X 2 a = x := by
  obtain ⟨y,hy,hd,he⟩ := (small_chains hu hv h).surj (class₂ X x)
  obtain ⟨u,h₁,v,h₂,rfl⟩ := AddSubgroup.mem_sup.mp hy
  rw [map_add] at hd
  have e : bd X 1 u = bd X 1 (-v) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hd
  obtain ⟨w,hw,hw'⟩ := li _ (common_bd h₁ ((carried V 2).neg_mem h₂) e)
  rw [carried_inter] at hw
  have hf := null_of_bounds (lu (u-w)
    ⟨(carried U 2).sub_mem h₁ hw.1,by change bd X 1 (u-w) = 0; rw [map_sub,hw',sub_self]⟩)
  have hg := null_of_bounds (lv (v+w)
    ⟨(carried V 2).add_mem h₂ hw.2,by change bd X 1 (v+w) = 0; rw [map_add,hw',add_comm,hd]⟩)
  apply (class₂_zero x hx).mp
  rw [← he,show u+v = (u-w)+(v+w) by abel,map_add,hf,hg,add_zero]

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory AlgebraicTopology Simplicial

variable {X Y Z : TopCat.{0}}

theorem zero_faces (s : simplices Y 1) [TotallyDisconnectedSpace Y] :
    faceAt s 0 = faceAt s 1 := by
  have h (x y : Δtop 1) : simplexMap s x = simplexMap s y :=
    (isPreconnected_range (simplexMap s).hom.continuous).subsingleton
      (Set.mem_range_self x) (Set.mem_range_self y)
  have e : simplexMap (faceAt s 0) = simplexMap (faceAt s 1) := by
    ext x
    exact h (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 2)) x)
      (SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 2)) x)
  exact ULift.ext _ _ e

theorem bd_discrete [TotallyDisconnectedSpace Y] (x : ChainsAt Y 1) :
    bd Y 0 x = 0 := by
  rw [← expansion x,map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [bd_basis,Fin.sum_univ_two,zero_faces]
  simp

def class₀ (X : TopCat.{0}) : ChainsAt X 0 →+ (complex X).homology 0 :=
  project ((complex X).sc 0)

theorem sc_point (x : ChainsAt X 0) : ((complex X).sc 0).g x = 0 := by
  change (complex X).d 0 ((ComplexShape.down ℕ).next 0) x = 0
  rw [HomologicalComplex.shape _ _ _ (by simp [ComplexShape.down])]
  rfl

theorem class₀_zero (x : ChainsAt X 0) :
    class₀ X x = 0 ↔ ∃ a : ChainsAt X 1, bd X 0 a = x := by
  have h := project_zero ((complex X).sc 0) x (sc_point x)
  change _ ↔ ∃ a, (complex X).d ((ComplexShape.down ℕ).prev 0) 0 a = x at h
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] at h
  exact h

theorem class₀_map (f : X ⟶ Y) (x : ChainsAt X 0) :
    class₀ Y (push f 0 x) = HomologicalComplex.homologyMap (singular.map f) 0 (class₀ X x) :=
  project_map ((complex X).sc 0) ((HomologicalComplex.shortComplexFunctor _ _ 0).map
    (singular.map f)) x (sc_point x)

theorem components [TotallyDisconnectedSpace Y] (f : X ⟶ Y) (g : Y ⟶ X)
    (H : TopCat.Homotopy (f ≫ g) (𝟙 X)) (x : ChainsAt X 0) :
    push f 0 x = 0 ↔ ∃ a, bd X 0 a = x := by
  constructor
  · intro hx
    have e : HomologicalComplex.homologyMap (singular.map (f ≫ g)) 0 =
        HomologicalComplex.homologyMap (singular.map (𝟙 X)) 0 :=
      H.congr_homologyMap_singularChainComplexFunctor Q _
    apply (class₀_zero x).mp
    have h := class₀_map (f ≫ g) x
    rw [e,← class₀_map,push_id,push_comp,hx,map_zero,map_zero] at h
    exact h.symm
  · rintro ⟨a,rfl⟩
    rw [← push_bd,bd_discrete]

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory

variable {X Y : TopCat.{0}} {U V : Set X} {n : ℕ}

def restrictChain (U : Set X) (n : ℕ) : ChainsAt X n →+ ChainsAt (TopCat.of U) n :=
  (push (subtypeMap U) n).hom.leftInverse.toAddMonoidHom

theorem restrict_push (U : Set X) (y : ChainsAt (TopCat.of U) n) :
    restrictChain U n (push (subtypeMap U) n y) = y := by
  let f := (push (subtypeMap U) n).hom
  have h : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr
    (push_inj _ (show Function.Injective (subtypeMap U) from Subtype.val_injective) n)
  exact f.leftInverse_apply_of_inj h y

theorem push_restrict {x : ChainsAt X n} (h : x ∈ carried U n) :
    push (subtypeMap U) n (restrictChain U n x) = x := by
  obtain ⟨y,rfl⟩ := (carried_iff U x).mp h
  rw [restrict_push]

structure Pieces (U : Set X) (Y : TopCat.{0}) where
  tag : TopCat.of U ⟶ Y
  rep : Y ⟶ TopCat.of U
  right : rep ≫ tag = 𝟙 Y
  left : TopCat.Homotopy (tag ≫ rep) (𝟙 (TopCat.of U))

namespace Pieces
variable (P : Pieces U Y)

def count : ChainsAt X 0 →+ ChainsAt Y 0 :=
  (push P.tag 0).hom.toAddMonoidHom.comp (restrictChain U 0)

theorem count_push (x : ChainsAt (TopCat.of U) 0) :
    P.count (push (subtypeMap U) 0 x) = push P.tag 0 x := by
  change push P.tag 0 (restrictChain U 0 _) = _
  rw [restrict_push]

theorem onto (y : ChainsAt Y 0) : ∃ x ∈ carried U 0, P.count x = y := by
  refine ⟨_,(carried_iff U _).mpr ⟨push P.rep 0 y,rfl⟩,?_⟩
  rw [count_push,← push_comp,P.right,push_id]

theorem zero [TotallyDisconnectedSpace Y] {x : ChainsAt X 0} (hx : x ∈ carried U 0) :
    P.count x = 0 ↔ Bounds U x := by
  obtain ⟨y,rfl⟩ := (carried_iff U x).mp hx
  rw [count_push,bounds_iff]
  exact components P.tag P.rep P.left y

theorem acyclic [TotallyDisconnectedSpace Y] (D : Pieces U Y) (n : ℕ) : Acyclic U n :=
  local_exact (discrete_retract D.tag D.rep D.left n)

end Pieces

theorem positive_line (U : Set X) (x : ChainsAt X 1)
    (hx : x ∈ localCycles U 0) :
    bd (TopCat.of U) 0 (restrictChain U 1 x) = 0 := by
  apply push_inj (subtypeMap U) Subtype.val_injective 0
  rw [← push_bd,push_restrict hx.1,map_zero]
  exact hx.2

def lineClass (U : Set X) : ChainsAt X 1 →+ H₁ (TopCat.of U) :=
  (class₁ (TopCat.of U)).comp (restrictChain U 1)

theorem line_zero {x : ChainsAt X 1} (hx : x ∈ localCycles U 0) :
    lineClass U x = 0 ↔ Bounds U x := by
  rw [lineClass,AddMonoidHom.comp_apply,class₁_zero _ (positive_line U x hx),
    ← bounds_iff U,push_restrict hx.1]

theorem line_onto (U : Set X) (y : H₁ (TopCat.of U)) :
    ∃ x ∈ localCycles U 0, lineClass U x = y := by
  obtain ⟨x,hx,rfl⟩ := class₁_onto y
  refine ⟨push (subtypeMap U) 1 x,⟨(carried_iff _ _).mpr ⟨x,rfl⟩,?_⟩,?_⟩
  · change bd X 0 _ = 0
    rw [push_bd,hx,map_zero]
  · rw [lineClass,AddMonoidHom.comp_apply,restrict_push]

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory Squeeze

def shrinkInside (t : unitInterval) (p : Inside) : Inside :=
  ⟨radial p.val t,by
    change ‖(t.val : ℂ) * (p.val : ℂ)‖ < 1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt p.property⟩

def centerIn : Inside := ⟨centerD,by simp [centerD]⟩

theorem shrink_zero (p : Inside) : shrinkInside 0 p = centerIn :=
  Subtype.ext (radial_zero _)

theorem shrink_one (p : Inside) : shrinkInside 1 p = p := by
  apply Subtype.ext
  apply Subtype.ext
  simp [shrinkInside,radial]

theorem shrink_cont : Continuous fun x : unitInterval × Inside => shrinkInside x.1 x.2 := by
  unfold shrinkInside radial
  fun_prop

theorem product_exact {X J : Type} [TopologicalSpace X] [TopologicalSpace J]
    [DiscreteTopology J] (e : J × Inside ≃ₜ X) (n : ℕ) : (complex (TopCat.of X)).ExactAt (n+1) := by
  let f : TopCat.of X ⟶ TopCat.of J :=
    TopCat.ofHom ⟨fun x => (e.symm x).1,e.symm.continuous.fst⟩
  let g : TopCat.of J ⟶ TopCat.of X :=
    TopCat.ofHom ⟨fun j => e (j,centerIn),continuous_of_discreteTopology⟩
  refine discrete_retract f g ?_ n
  let H : C(unitInterval × X,X) :=
    ⟨fun p => e ((e.symm p.2).1,shrinkInside p.1 (e.symm p.2).2),
      e.continuous.comp ((e.symm.continuous.comp continuous_snd).fst.prodMk
        (shrink_cont.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd).snd)))⟩
  refine ⟨H,?_,?_⟩
  · intro x
    change e ((e.symm x).1,shrinkInside 0 (e.symm x).2) = _
    rw [shrink_zero]
    rfl
  · intro x
    change e ((e.symm x).1,shrinkInside 1 (e.symm x).2) = x
    rw [shrink_one,Prod.mk.eta,e.apply_symm_apply]

theorem discs_exact (i : ℕ) (k : ℤ) (n : ℕ) :
    (complex (TopCat.of (Udisc i k))).ExactAt (n+1) := by
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  let f : (T × Fin 3) × Inside → E i k := fun x => openSheet i k x.1.1 x.1.2 x.2
  have hc : Continuous f := continuous_prod_of_discrete_left.mpr
    fun j => (sheet_embedding i k j.1 j.2).continuous
  have ho : IsOpenMap f := isOpenMap_prod_of_discrete_left.mpr
    fun j => (sheet_embedding i k j.1 j.2).isOpenMap
  have h (x) : f x ∈ Udisc i k := x.2.property
  have bij : Function.Bijective ((Udisc i k).codRestrict f h) := by
    constructor
    · rintro ⟨⟨g,m⟩,z⟩ ⟨⟨g',m'⟩,w⟩ he
      obtain ⟨rfl,rfl,rfl⟩ := sheet_injective (show openSheet i k g m z =
        openSheet i k g' m' w from congrArg Subtype.val he)
      rfl
    · intro x
      obtain ⟨g,m,z,hz⟩ := (disc_union x.val).mp x.property
      exact ⟨((g,m),z),Subtype.ext hz⟩
  exact product_exact ((Equiv.ofBijective _ bij).toHomeomorphOfContinuousOpen
    (hc.subtype_mk h) (ho.codRestrict h)) n

theorem disc_bounds {i : ℕ} {k : ℤ} {n : ℕ} (x : ChainsAt (TopCat.of (E i k)) (n+1))
    (h : x ∈ localCycles (X := TopCat.of (E i k)) (Udisc i k) n) :
    Bounds (X := TopCat.of (E i k)) (Udisc i k) x :=
  local_exact (X := TopCat.of (E i k)) (U := Udisc i k) (n := n) (discs_exact i k n) x h

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section

abbrev space (i : ℕ) (k : ℤ) : TopCat.{0} := TopCat.of (E i k)
abbrev inner (i : ℕ) (k : ℤ) : Set (space i k) := Udisc i k
abbrev outer (i : ℕ) (k : ℤ) : Set (space i k) := Vgraph i k

variable {i : ℕ} {k : ℤ}

theorem shift_inner (i : ℕ) (k : ℤ) (g : T) :
    Set.MapsTo ((deckE i k).act g) (inner i k) (inner i k) := by
  intro x hx
  change radius i k (shiftE i k g x) < 1
  rw [radius_shift]
  exact hx

theorem shift_outer (i : ℕ) (k : ℤ) (g : T) :
    Set.MapsTo ((deckE i k).act g) (outer i k) (outer i k) := by
  intro x hx
  change 0 < radius i k (shiftE i k g x)
  rw [radius_shift]
  exact hx

structure Comparison (i : ℕ) (k : ℤ) extends Overlap (inner i k) (outer i k) Rows where
  sd : Subdivision (bd (space i k) 2) (bd (space i k) 1) (class₂ (space i k))
    (carried (inner i k) 2) (carried (outer i k) 2)
  graph : ∀ x ∈ localCycles (outer i k) 1, Bounds (outer i k) x
  shift : ∀ g, ∀ x ∈ localCycles (inner i k ∩ outer i k) 0,
    ρ (push ((deckE i k).act g) 1 x) = translateRows (δ g) (ρ x)
  attach : ∀ x ∈ localCycles (inner i k ∩ outer i k) 0,
    Closed i (s^k) (t^k) (ρ x) ↔ Bounds (outer i k) x

def Comparison.pair (P : Comparison i k) : Pair (inner i k) (outer i k) Rows :=
  ⟨P.toOverlap,P.sd,disc_bounds (i := i) (k := k) (n := 1),P.graph⟩

theorem inner_fills {x : ChainsAt (space i k) 1}
    (h : x ∈ localCycles (inner i k ∩ outer i k) 0) : Bounds (inner i k) x :=
  disc_bounds (i := i) (k := k) (n := 0) x
    ⟨carried_mono (X := space i k) Set.inter_subset_left h.1,h.2⟩

def Comparison.cellular (P : Comparison i k) (hk : k = 1 ∨ k = -1) :
    Cellular (deckE i k) i k := by
  refine ⟨hk,P.pair.mv.connect,P.pair.mv.injective,?_,?_⟩
  · intro p
    apply P.pair.mv.image p (Closed i (s^k) (t^k))
    intro x hx
    exact (P.attach x hx).trans (and_iff_right (inner_fills (i := i) (k := k) hx)).symm
  · exact deck_natural (deckE i k) P.pair.mv (fun g =>
      P.pair.action ((deckE i k).act g) (translateRows (δ g))
        (shift_inner i k g) (shift_outer i k g) (P.shift g))

theorem refute_of_comparison (a : Comparison 2 1) (b : Comparison 5 1)
    (c : Comparison 5 (-1)) : ¬ (type_of% @OMA.S_mo_428302.main) := by
  apply refute_of_cellular (a.cellular (Or.inl rfl))
  intro k hk
  by_cases h : k = 1
  · subst k
    exact b.cellular hk
  · have e := hk.resolve_left h
    subst k
    exact c.cellular hk

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory

structure Cuts (X : TopCat.{0}) where
  U : Set X
  V : Set X
  ho : IsOpen U
  ho' : IsOpen V
  all : U ∪ V = Set.univ
  A : TopCat.{0}
  B : TopCat.{0}
  J : TopCat.{0}
  [da : TotallyDisconnectedSpace A]
  [db : TotallyDisconnectedSpace B]
  [dj : TotallyDisconnectedSpace J]
  a : Pieces U A
  b : Pieces V B
  j : Pieces (U ∩ V) J

variable {X Y : TopCat.{0}}

theorem Cuts.vanish (C : Cuts X) (x : ChainsAt X 2) (hx : bd X 1 x = 0) :
    ∃ y, bd X 2 y = x := by
  have := C.da
  have := C.db
  have := C.dj
  exact vanish₂ C.ho C.ho' C.all (C.a.acyclic 1) (C.b.acyclic 1) (C.j.acyclic 0) x hx

theorem acyclic_of_cuts {W : Set X} (C : Cuts (TopCat.of W)) : Acyclic W 1 := by
  intro x hx
  obtain ⟨y,rfl⟩ := (carried_iff _ _).mp hx.1
  apply (bounds_iff W y).mpr
  apply C.vanish
  apply push_inj (subtypeMap W) Subtype.val_injective 1
  rw [← push_bd,map_zero]
  exact hx.2

theorem line_null {U : Set X} {x : ChainsAt X 1} (h : Bounds U x) : class₁ X x = 0 := by
  obtain ⟨a,_,rfl⟩ := h
  exact (class₁_zero _ (bd_sq a)).mpr ⟨a,rfl⟩

def Cuts.mv (C : Cuts X) : MV (ChainsAt X 1) (ChainsAt X 0) (H₁ X) (ChainsAt C.J 0) := by
  letI := C.da
  letI := C.db
  letI := C.dj
  refine {
    U := carried C.U 1
    V := carried C.V 1
    I := carried (C.U ∩ C.V) 0
    d := bd X 0
    π := class₁ X
    ρ := C.j.count
    small := small_lines C.ho C.ho' C.all
    both := ?_
    killU := fun u hu h => line_null (C.a.acyclic 0 u ⟨hu,h⟩)
    killV := fun u hu h => line_null (C.b.acyclic 0 u ⟨hu,h⟩)
    boundary := ?_
    exactI := ?_
    onto := C.j.onto }
  · intro u hu v hv he
    rw [carried_inter]
    exact ⟨bd_carried hu,he.symm ▸ bd_carried hv⟩
  · intro w hw
    rw [← carried_inter] at hw
    exact (C.j.zero (bd_carried hw)).mpr ⟨w,hw,rfl⟩
  · intro x hx h
    rw [← carried_inter]
    exact (C.j.zero hx).mp h

def Cuts.record (C : Cuts X) := C.mv.connection

theorem Cuts.record_inj (C : Cuts X) : Function.Injective C.record := C.mv.injective

theorem Cuts.detect (C : Cuts X) (x : ChainsAt X 1) (hx : bd X 0 x = 0) :
    C.record (class₁ X x) = 0 ↔ ∃ a, bd X 1 a = x := by
  rw [← class₁_zero x hx]
  simpa only [map_zero] using (C.record_inj.eq_iff (a := class₁ X x) (b := 0))

theorem Cuts.image (C : Cuts X) (l : ChainsAt C.J 0) :
    (∃ y, C.record y = l) ↔
    ∃ x ∈ carried (C.U ∩ C.V) 0, C.j.count x = l ∧ C.a.count x = 0 ∧ C.b.count x = 0 := by
  have := C.da
  have := C.db
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨u,hu,v,hv,he,_,hl⟩ := C.mv.spec y
    exact ⟨_,C.mv.both u hu v hv he,hl,(C.a.zero (bd_carried hu)).mpr ⟨u,hu,rfl⟩,
      (C.b.zero (show bd X 0 u ∈ carried C.V 0 from he.symm ▸ bd_carried hv)).mpr ⟨v,hv,he.symm⟩⟩
  · rintro ⟨x,hx,rfl,ha,hb⟩
    rw [carried_inter] at hx
    obtain ⟨u,hu,he⟩ := (C.a.zero hx.1).mp ha
    obtain ⟨v,hv,hf⟩ := (C.b.zero hx.2).mp hb
    exact ⟨_,C.mv.unique ⟨u,hu,v,hv,he.trans hf.symm,rfl,congrArg C.j.count he⟩⟩

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory

variable {X Y : TopCat.{0}} {U V : Set X} {U' : Set Y}

theorem push_bounds (f : X ⟶ Y) (hf : Set.MapsTo f U U') {n : ℕ}
    {x : ChainsAt X n} (h : Bounds U x) : Bounds U' (push f n x) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨_,carried_push _ hf ha,push_bd _ _⟩

def Pieces.chooseRep {J : TopCat.{0}} (P : Pieces U J) (l : ChainsAt J 0) :=
  push (subtypeMap U) 0 (push P.rep 0 l)

theorem Pieces.choose_mem {J : TopCat.{0}} (P : Pieces U J) (l : ChainsAt J 0) :
    P.chooseRep l ∈ carried U 0 := (carried_iff _ _).mpr ⟨_,rfl⟩

theorem Pieces.choose_count {J : TopCat.{0}} (P : Pieces U J) (l : ChainsAt J 0) :
    P.count (P.chooseRep l) = l := by
  rw [chooseRep,count_push,← push_comp,P.right,push_id]

theorem Pieces.replace {J K : TopCat.{0}} [TotallyDisconnectedSpace J]
    [TotallyDisconnectedSpace K] (P : Pieces U J) (Q' : Pieces U' K)
    (f : X ⟶ Y) (hf : Set.MapsTo f U U') (x : ChainsAt X 0) (hx : x ∈ carried U 0) :
    Q'.count (push f 0 (P.chooseRep (P.count x))) = Q'.count (push f 0 x) := by
  have he := (carried U 0).sub_mem (P.choose_mem (P.count x)) hx
  have hb := (P.zero he).mp (by rw [map_sub,choose_count,sub_self])
  have h := (Q'.zero (carried_push f hf he)).mpr (push_bounds f hf hb)
  rwa [map_sub,map_sub,sub_eq_zero] at h

def Cuts.Balanced (C : Cuts X) (l : ChainsAt C.J 0) :=
  C.a.count (C.j.chooseRep l) = 0 ∧ C.b.count (C.j.chooseRep l) = 0

theorem Cuts.range_record (C : Cuts X) (l : ChainsAt C.J 0) :
    (∃ y, C.record y = l) ↔ C.Balanced l := by
  have := C.da
  have := C.db
  have := C.dj
  rw [C.image]
  constructor
  · rintro ⟨x,hx,rfl,ha,hb⟩
    have ea := C.j.replace C.a (𝟙 X) (fun _ h => h.1) x hx
    have eb := C.j.replace C.b (𝟙 X) (fun _ h => h.2) x hx
    rw [push_id,push_id,ha] at ea
    rw [push_id,push_id,hb] at eb
    exact ⟨ea,eb⟩
  · exact fun h => ⟨_,C.j.choose_mem l,C.j.choose_count l,h⟩

def Cuts.transfer (C : Cuts X) (D : Cuts Y) (f : X ⟶ Y) (l : ChainsAt C.J 0) :=
  D.j.count (push f 0 (C.j.chooseRep l))

theorem Cuts.natural (C : Cuts X) (D : Cuts Y) (f : X ⟶ Y)
    (ha : Set.MapsTo f C.U D.U) (hb : Set.MapsTo f C.V D.V)
    (x : ChainsAt X 1) (hx : bd X 0 x = 0) :
    D.record (class₁ Y (push f 1 x)) = C.transfer D f (C.record (class₁ X x)) := by
  have := C.dj
  have := D.dj
  obtain ⟨u,hu,v,hv,he,hy,hl⟩ := C.mv.spec (class₁ X x)
  change bd X 0 u = bd X 0 v at he
  change class₁ X (u-v) = class₁ X x at hy
  change C.j.count (bd X 0 u) = C.record (class₁ X x) at hl
  have h : bd X 0 ((u-v)-x) = 0 := by rw [map_sub,map_sub,he,hx,sub_self,sub_self]
  obtain ⟨a,ea⟩ := (class₁_zero _ h).mp (by rw [map_sub,hy,sub_self])
  apply D.mv.unique
  refine ⟨_,carried_push _ ha hu,_,carried_push _ hb hv,?_,?_,?_⟩
  · change bd Y 0 _ = bd Y 0 _
    rw [push_bd,push_bd,he]
  · have hz := (class₁_zero _ (bd_sq (push f 2 a))).mpr ⟨_,rfl⟩
    rw [push_bd,ea,map_sub,map_sub,map_sub] at hz
    exact sub_eq_zero.mp hz
  · change D.j.count (bd Y 0 (push f 1 u)) = _
    rw [push_bd,Cuts.transfer,← hl]
    exact (C.j.replace D.j f (fun _ h => ⟨ha h.1,hb h.2⟩) _ (C.mv.both _ hu _ hv he)).symm

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains
noncomputable section
open CategoryTheory

variable {X Y : TopCat.{0}} {U : Set X} {V : Set Y}

def cutRecord (C : Cuts (TopCat.of U)) := C.record.comp (lineClass U)

theorem cut_zero (C : Cuts (TopCat.of U)) {x : ChainsAt X 1} (hx : x ∈ localCycles U 0) :
    cutRecord C x = 0 ↔ Bounds U x := by
  rw [← line_zero hx]
  simpa only [cutRecord,AddMonoidHom.comp_apply,map_zero] using (C.record_inj.eq_iff (a := lineClass U x) (b := 0))

theorem cut_image (C : Cuts (TopCat.of U)) (l : ChainsAt C.J 0) :
    (∃ x ∈ localCycles U 0, cutRecord C x = l) ↔ C.Balanced l := by
  rw [← C.range_record]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨lineClass U x,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,hx,rfl⟩ := line_onto U y
    exact ⟨x,hx,rfl⟩

def onSet (f : X ⟶ Y) (h : Set.MapsTo f U V) : TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨f x.val,h x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

structure Compatible (C : Cuts (TopCat.of U)) (D : Cuts (TopCat.of V)) (f : X ⟶ Y) where
  into : Set.MapsTo f U V
  left : Set.MapsTo (onSet f into) C.U D.U
  right : Set.MapsTo (onSet f into) C.V D.V

theorem cut_transport {C : Cuts (TopCat.of U)} {D : Cuts (TopCat.of V)}
    {f : X ⟶ Y} (H : Compatible C D f)
    (x : ChainsAt X 1) (hx : x ∈ localCycles U 0) :
    cutRecord D (push f 1 x) = C.transfer D (onSet f H.into) (cutRecord C x) := by
  have e : restrictChain V 1 (push f 1 x) = push (onSet f H.into) 1 (restrictChain U 1 x) := by
    apply push_inj (subtypeMap V) Subtype.val_injective 1
    rw [push_restrict (carried_push f H.into hx.1),← push_comp,
      show onSet f H.into ≫ subtypeMap V = subtypeMap U ≫ f from rfl,push_comp,push_restrict hx.1]
  simp only [cutRecord,lineClass,AddMonoidHom.comp_apply,e]
  exact C.natural D _ H.left H.right _ (positive_line U x hx)

abbrev ann (i : ℕ) (k : ℤ) := inner i k ∩ outer i k

structure CutData (i : ℕ) (k : ℤ) where
  A : Cuts (TopCat.of (ann i k))
  G : Cuts (TopCat.of (outer i k))
  inc : Compatible A G (𝟙 (space i k))
  deck : ∀ g, Compatible A A ((deckE i k).act g)
  read : ChainsAt A.J 0 →+ Rows
  onto : ∀ p, ∃ l, A.Balanced l ∧ read l = p
  detect : ∀ l, A.Balanced l → read l = 0 → l = 0
  equiv : ∀ g l, A.Balanced l →
    read (A.transfer A (onSet ((deckE i k).act g) (deck g).into) l) = translateRows (δ g) (read l)
  boundary : ∀ l, A.Balanced l → (Closed i (s^k) (t^k) (read l) ↔
    A.transfer G (onSet (𝟙 (space i k)) inc.into) l = 0)

variable {i : ℕ} {k : ℤ}

def CutData.compare (W : CutData i k) : Comparison i k := by
  obtain ⟨hu,hv,h⟩ := open_pair i k
  refine {
    ρ := W.read.comp (cutRecord W.A)
    sd := subdivision (U := inner i k) (V := outer i k) hu hv h
    graph := acyclic_of_cuts W.G
    onto := ?_
    zero := ?_
    shift := ?_
    attach := ?_ }
  · intro p
    obtain ⟨l,hl,rfl⟩ := W.onto p
    obtain ⟨x,hx,rfl⟩ := (cut_image W.A l).mpr hl
    exact ⟨x,hx,rfl⟩
  · intro x hx
    rw [← cut_zero W.A hx,AddMonoidHom.comp_apply]
    exact ⟨W.detect _ ((cut_image W.A _).mp ⟨x,hx,rfl⟩),fun h₀ => by rw [h₀,map_zero]⟩
  · intro g x hx
    rw [AddMonoidHom.comp_apply,cut_transport (W.deck g) x hx]
    exact W.equiv _ _ ((cut_image W.A _).mp ⟨x,hx,rfl⟩)
  · intro x hx
    have hv' : x ∈ localCycles (outer i k) 0 :=
      ⟨carried_mono (X := space i k) Set.inter_subset_right hx.1,hx.2⟩
    rw [← cut_zero W.G hv',AddMonoidHom.comp_apply,
      W.boundary _ ((cut_image W.A _).mp ⟨x,hx,rfl⟩),← cut_transport W.inc x hx,push_id]

theorem refute_of_cuts (a : CutData 2 1) (b : CutData 5 1) (c : CutData 5 (-1)) :
    ¬ (type_of% @OMA.S_mo_428302.main) :=
  refute_of_comparison a.compare b.compare c.compare

end
end Presentation428302.NF.Chains

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

abbrev I := unitInterval

inductive Zone where
  | endcap | middle | joint
  deriving DecidableEq

open Zone

def win : Zone → Bool → I → Prop
  | endcap, false, u => u.val < 1/3
  | endcap, true, u => 2/3 < u.val
  | middle, b, u => b = false ∧ 1/4 < u.val ∧ u.val < 3/4
  | joint, false, u => 1/4 < u.val ∧ u.val < 1/3
  | joint, true, u => 2/3 < u.val ∧ u.val < 3/4

def half : I := ⟨1/2,by constructor <;> norm_num⟩
def fifth : I := ⟨3/10,by constructor <;> norm_num⟩

def tipAt (b : Bool) : I := if b then 1 else 0
def pivot : Zone → Bool → I
  | endcap, b => tipAt b
  | middle, _ => half
  | joint, false => fifth
  | joint, true => unitInterval.symm fifth

def flip (z : Zone) (s b : Bool) := if s || z == middle then b else !b

theorem unique_win {z : Zone} {u : I} {a b : Bool} (h : win z a u) (g : win z b u) :
    a = b := by
  cases z <;> cases a <;> cases b <;> simp_all [win] <;> linarith

theorem ends_win (b : Bool) : win endcap b (tipAt b) := by
  cases b <;> norm_num [tipAt,win]

theorem only_end {z : Zone} {b c : Bool} (h : win z b (tipAt c)) :
    z = endcap ∧ b = c := by
  cases z <;> cases b <;> cases c <;> norm_num [tipAt,win] at *

theorem win_pivot {z : Zone} {b : Bool} {u : I} (h : win z b u) : win z b (pivot z b) := by
  cases z <;> cases b <;> norm_num [win,pivot,tipAt,half,fifth] at *

theorem win_flip {z : Zone} {b : Bool} {u : I} (s : Bool) (h : win z b u) :
    win z (flip z s b) (oriented s u) := by
  cases s
  · cases z <;> cases b <;> simp [flip,oriented,win] at * <;> (try constructor) <;> linarith
  · simpa [flip,oriented]

theorem flip_pivot (z : Zone) (s b : Bool) :
    oriented s (pivot z b) = pivot z (flip z s b) := by
  cases z <;> cases s <;> cases b <;> apply Subtype.ext <;>
    norm_num [pivot,flip,oriented,tipAt,half,fifth,show endcap ≠ middle by decide,show joint ≠ middle by decide]

theorem win_all (u : I) : (∃ b, win endcap b u) ∨ (∃ b, win middle b u) := by
  by_cases h : u.val < 1/3
  · exact .inl ⟨false,h⟩
  by_cases g : 2/3 < u.val
  · exact .inl ⟨true,g⟩
  exact .inr ⟨false,rfl,by linarith,by linarith⟩

theorem win_both (u : I) : (∃ b, win joint b u) ↔
    (∃ b, win endcap b u) ∧ (∃ b, win middle b u) := by
  simp only [Bool.exists_bool,win]
  constructor
  · rintro (h|h)
    · exact ⟨.inl h.2,.inl ⟨trivial,h.1,by linarith⟩⟩
    · exact ⟨.inr h.1,.inl ⟨trivial,by linarith,h.2⟩⟩
  · rintro ⟨h|h,⟨_,g⟩|⟨e,_⟩⟩
    · exact .inl ⟨g.1,h⟩
    · cases e
    · exact .inr ⟨h,g.2⟩
    · cases e

theorem win_open (z : Zone) (b : Bool) : IsOpen {u | win z b u} := by
  have l (a : ℝ) : IsOpen {u : I | a < u.val} := isOpen_lt continuous_const continuous_subtype_val
  have r (a : ℝ) : IsOpen {u : I | u.val < a} := isOpen_lt continuous_subtype_val continuous_const
  cases z <;> cases b
  · exact r _
  · exact l _
  · simpa [win,Set.ofPred_and] using (l (1/4)).inter (r (3/4))
  · simp [win]
  · exact (l _).inter (r _)
  · exact (l _).inter (r _)

abbrev mix (a b t : I) := Set.Icc.convexComb a b t

theorem between (a b t : I) :
    min a.val b.val ≤ (mix a b t).val ∧ (mix a b t).val ≤ max a.val b.val := by
  rw [mix,Set.Icc.coe_convexComb]
  rcases le_total a.val b.val with h|h
  · rw [min_eq_left h,max_eq_right h]
    constructor <;> nlinarith [t.property.1,t.property.2]
  · rw [min_eq_right h,max_eq_left h]
    constructor <;> nlinarith [t.property.1,t.property.2]

theorem win_mix {z : Zone} {b : Bool} {u : I} (h : win z b u) (t : I) :
    win z b (mix (pivot z b) u t) := by
  have hp := win_pivot h
  obtain ⟨l,r⟩ := between (pivot z b) u t
  cases z <;> cases b <;> simp only [win] at * <;> grind

theorem mix_orient (s : Bool) (a b t : I) :
    oriented s (mix a b t) = mix (oriented s a) (oriented s b) t := by
  cases s
  · apply Subtype.ext
    simp [mix,oriented,Set.Icc.coe_convexComb]
    ring
  · rfl

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ} {k : ℤ}
abbrev Page (i : ℕ) := Σ m, ArcIndex i m
abbrev EdgeId := T × Fin 3
abbrev Tile (i : ℕ) := T × Page i
abbrev Board (i : ℕ) := EdgeId ⊕ Tile i

def cyc (i : ℕ) (m : Fin 3) (l : ℕ) : ArcIndex i m :=
  ⟨l % _,Nat.mod_lt _ (rel_pos i m)⟩

theorem cyc_val (m : Fin 3) (j : ArcIndex i m) : cyc i m j.val = j :=
  Fin.ext (Nat.mod_eq_of_lt j.isLt)

theorem cyc_last (i : ℕ) (m : Fin 3) : cyc i m (relator i m).length = cyc i m 0 := by
  simp [cyc]

def side (p : Tile i) := (letter p.2.1 p.2.2).2
def rim (k : ℤ) (p : Tile i) : EdgeId :=
  (p.1 * prefixAt i k p.2.1 (if side p then p.2.2.val else p.2.2.val+1),
    (letter p.2.1 p.2.2).1)

def draw (k : ℤ) : Board i → I → I → E i k
  | .inl e,u,_ => Quot.mk _ ⟨e.1,.inl (e.2,u)⟩
  | .inr p,u,r => liftDisc i k p.1 p.2.1 (polar _ ⟨p.2.2,u,r⟩)

theorem draw_cont (k : ℤ) (p : Board i) :
    Continuous fun x : I × I => draw k p x.1 x.2 := by
  cases p with
  | inl e =>
    exact continuous_quot_mk.comp
      ((continuous_sigmaMk (σ := fun _ : T => Cells) (i := e.1)).comp
        (continuous_inl.comp (continuous_const.prodMk continuous_fst)))
  | inr p => exact (liftDisc i k p.1 p.2.1).continuous.comp (Squeeze.polar_cont _)

theorem draw_attach (k : ℤ) (p : Tile i) (u : I) :
    draw k (.inr p) u 1 = draw (i := i) k (.inl (rim k p)) (oriented (side p) u) 1 := by
  rcases p with ⟨g,m,j⟩
  simp only [draw,polar_one]
  exact Quot.sound (Ident.attach g m j.val j.isLt u _ (by
    change Complex.exp ((((2*Real.pi*((j.val : ℝ) + (u : ℝ)) / (relator i m).length : ℝ) : ℂ)
      * Complex.I)) = _
    congr 1
    push_cast
    ring))

theorem draw_next (k : ℤ) (g : T) (m : Fin 3) (j : ArcIndex i m) (r : I) :
    draw k (.inr (g,⟨m,j⟩)) 1 r = draw k (.inr (g,⟨m,cyc i m (j.val+1)⟩)) 0 r := by
  apply congrArg (liftDisc i k g m)
  have h : arc (relator i m).length j.val 1 =
      arc (relator i m).length (cyc i m (j.val+1)).val 0 := by
    rw [Path.target,Path.source]
    rcases (Nat.succ_le_of_lt j.isLt).eq_or_lt with e|e
    · change j.val + 1 = _ at e
      rw [e,cyc_last,point_last _ (rel_pos i m)]
      simp [cyc,point_zero]
    · simp [cyc,Nat.mod_eq_of_lt e]
  exact congrArg (fun z => Squeeze.radial z r) h

theorem draws (x : E i k) : ∃ p : Board i, ∃ u r, x = draw k p u r := by
  induction x using Quot.inductionOn with
  | h a =>
    rcases a with ⟨g,⟨a,u⟩|⟨m,z⟩⟩
    · exact ⟨.inl (g,a),u,1,rfl⟩
    · obtain ⟨⟨j,u,r⟩,rfl⟩ := polar_onto _ (rel_pos i m) z
      exact ⟨.inr (g,⟨m,j⟩),u,r,rfl⟩

theorem open_draw (S : Set (E i k))
    (h : ∀ p : Board i, IsOpen {x : I × I | draw k p x.1 x.2 ∈ S}) : IsOpen S := by
  apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
  apply isOpen_sigma_iff.mpr
  intro g
  apply isOpen_sum_iff.mpr
  constructor
  · apply isOpen_prod_iff.mpr
    intro a u hu
    let V := {w : I | draw (i := i) k (.inl (g,a)) w 1 ∈ S}
    refine ⟨{a},V,isOpen_discrete _,(h (.inl (g,a))).preimage
      (continuous_id.prodMk continuous_const),rfl,hu,?_⟩
    rintro ⟨b,w⟩ ⟨hb,hw⟩
    change b = a at hb
    subst b
    exact hw
  · apply isOpen_prod_iff.mpr
    intro m z hz
    let V := (liftDisc i k g m) ⁻¹' S
    have ho : IsOpen V := by
      apply (polar_quot _ (rel_pos i m)).isCoinducing.isOpen_preimage.mp
      exact isOpen_sigma_iff.mpr fun j => h (.inr (g,⟨m,j⟩))
    refine ⟨{m},V,isOpen_discrete _,ho,rfl,hz,?_⟩
    rintro ⟨b,w⟩ ⟨hb,hw⟩
    change b = m at hb
    subst b
    exact hw

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ} {k : ℤ}

theorem descend {Y : Type} (k : ℤ) (f : Board i → I → I → Y)
    (he : ∀ e u r, f (.inl e) u r = f (.inl e) u 1)
    (hb : ∀ g a b, f (.inl (g,a)) 0 1 = f (.inl (g,b)) 0 1)
    (hl : ∀ g a, f (.inl (g,a)) 1 1 = f (.inl (g*label k a,a)) 0 1)
    (hc : ∀ g m (j l : ArcIndex i m) u v,
      f (.inr (g,⟨m,j⟩)) u 0 = f (.inr (g,⟨m,l⟩)) v 0)
    (hn : ∀ g m (j : ArcIndex i m) r, f (.inr (g,⟨m,j⟩)) 1 r =
      f (.inr (g,⟨m,cyc i m (j.val+1)⟩)) 0 r)
    (ha : ∀ p u, f (.inr p) u 1 = f (.inl (rim k p)) (oriented (side p) u) 1) :
    ∃ F : E i k → Y, ∀ p u r, F (draw k p u r) = f p u r := by
  let d (g : T) (m : Fin 3) (z : Disc) :=
    let s := repSector (rel_pos i m) z
    f (.inr (g,⟨m,s.1⟩)) s.2.1 s.2.2
  have eq (g m) (s : Sector (relator i m).length) :
      d g m (polar _ s) = f (.inr (g,⟨m,s.1⟩)) s.2.1 s.2.2 := by
    let w := repSector (rel_pos i m) (polar _ s)
    have h : polar _ w = polar _ s := rep_eq _ _
    obtain ⟨hr,hw⟩ := polar_eq h
    change f (.inr (g,⟨m,w.1⟩)) w.2.1 w.2.2 = _
    rw [hr]
    rcases hw with h0|h0
    · rw [← hr,h0]
      exact hc _ _ _ _ _ _
    · exact arc_agree (fun j u => f (.inr (g,⟨m,j⟩)) u s.2.2)
        (fun l => f (.inr (g,⟨m,cyc i m l⟩)) 0 s.2.2)
        (fun j => by rw [cyc_val]) (fun j => hn g m j _)
        (by rw [cyc_last]) _ _ _ _ h0
  let a : Sheets → Y := fun x => Sum.elim (fun e => f (.inl (x.1,e.1)) e.2 1)
    (fun p => d x.1 p.1 p.2) x.2
  have h (x y : Sheets) (e : Ident i k x y) : a x = a y := by
    cases e with
    | base g b c => exact hb g b c
    | loop g b => exact hl g b
    | attach g m j hj u z hz =>
      rw [glue_arc_eq hz,← polar_one _ ⟨j,hj⟩ u]
      exact (eq g m ⟨⟨j,hj⟩,u,1⟩).trans (ha (g,⟨m,⟨j,hj⟩⟩) u)
  refine ⟨Quot.lift a h,?_⟩
  rintro (e|⟨g,m,j⟩) u r
  · exact (he e u r).symm
  · exact eq g m ⟨j,u,r⟩

open Zone

theorem descend_win (i : ℕ) (k : ℤ) (z : Zone) :
    ∃ S : Set (E i k), ∀ p u r, draw k p u r ∈ S ↔
      draw k p u r ∈ outer i k ∧ ∃ b, win z b u := by
  let f (p : Board i) (u r : I) := draw k p u r ∈ outer i k ∧ ∃ b, win z b u
  have h (c : Bool) : (∃ b, win z b (tipAt c)) ↔ z = endcap :=
    ⟨fun ⟨_,e⟩ => (only_end e).1,fun e => e.symm ▸ ⟨c,ends_win c⟩⟩
  have e : (∃ b, win z b 1) ↔ ∃ b, win z b 0 := (h true).trans (h false).symm
  suffices ∃ F : E i k → Prop, ∀ p u r, F (draw k p u r) = f p u r by
    obtain ⟨F,hF⟩ := this
    exact ⟨F,fun p u r => Iff.of_eq (hF p u r)⟩
  apply descend k f
  · intros; rfl
  · intros; rfl
  · intros; exact propext (and_congr_right fun _ => e)
  · intro g m j l u v
    have hz (a : ArcIndex i m) (w : I) : ¬ f (.inr (g,⟨m,a⟩)) w 0 := by
      intro h'
      have hp : 0 < ‖(polar _ ⟨a,w,0⟩ : ℂ)‖ := h'.1
      rw [polar_radius] at hp
      exact lt_irrefl _ hp
    exact propext (iff_of_false (hz _ _) (hz _ _))
  · intro g m j r
    unfold f
    rw [draw_next]
    exact propext (and_congr_right fun _ => e)
  · intro p u
    unfold f
    rw [draw_attach]
    apply propext
    refine and_congr_right fun _ => ⟨fun ⟨_,hw⟩ => ⟨_,win_flip _ hw⟩,?_⟩
    rintro ⟨b,hw⟩
    have hh := win_flip (side p) hw
    rw [Squeeze.orient_twice] at hh
    exact ⟨_,hh⟩

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ} {k : ℤ}
open Zone

def domain (i : ℕ) (k : ℤ) (a : Bool) : Set (E i k) :=
  if a then ann i k else outer i k

def depth (a : Bool) : I := if a then half else 1

theorem dom_open (i : ℕ) (k : ℤ) (a : Bool) : IsOpen (domain i k a) := by
  obtain ⟨h,g,_⟩ := open_pair i k
  cases a
  · exact g
  · exact h.inter g

theorem positive {a : Bool} {x : E i k} (h : x ∈ domain i k a) : x ∈ outer i k := by
  cases a
  · exact h
  · exact h.2

theorem dom_face (a : Bool) (k : ℤ) (p : Tile i) (u r : I) :
    draw k (.inr p) u r ∈ domain i k a ↔ 0 < r.val ∧ (a = true → r.val < 1) := by
  have e : radius i k (draw k (.inr p) u r) = r.val := polar_radius _ ⟨p.2.2,u,r⟩
  cases a
  · change 0 < radius i k _ ↔ _
    simp [e]
  · change (radius i k _ < 1 ∧ 0 < radius i k _) ↔ _
    simp [e,and_comm]

theorem dom_edge (i : ℕ) (k : ℤ) (a : Bool) (e : EdgeId) (u r : I) :
    draw (i := i) k (.inl e) u r ∈ domain i k a ↔ a = false := by
  cases a
  · exact iff_of_true (zero_lt_one : (0 : ℝ) < 1) rfl
  · exact iff_of_false (fun h => lt_irrefl (1 : ℝ) h.1) (by decide)

theorem dom_mix {a : Bool} {p : Board i} {u r : I}
    (h : draw k p u r ∈ domain i k a) (v t : I) :
    draw k p v (mix (depth a) r t) ∈ domain i k a := by
  cases p with
  | inl e => rwa [dom_edge,← dom_edge i k a e u r]
  | inr p =>
    rw [dom_face] at h ⊢
    have h₁ : 0 < (depth a).val := by cases a <;> norm_num [depth,half]
    obtain ⟨l,b⟩ := between (depth a) r t
    refine ⟨lt_of_lt_of_le (lt_min h₁ h.1) l,fun ha => lt_of_le_of_lt b
      (max_lt ?_ (h.2 ha))⟩
    norm_num [ha,depth,half]

def band (i : ℕ) (k : ℤ) (a : Bool) (z : Zone) : Set (domain i k a) :=
  {x | x.val ∈ (descend_win i k z).choose}

theorem band_draw {a : Bool} {p : Board i} {u r : I}
    (h : draw k p u r ∈ domain i k a) (z : Zone) :
    (⟨draw k p u r,h⟩ : domain i k a) ∈ band i k a z ↔ ∃ b, win z b u :=
  ((descend_win i k z).choose_spec p u r).trans (and_iff_right (positive h))

theorem band_cases {a : Bool} (x : domain i k a) :
    ∃ (p : Board i) (u r : I) (h : draw k p u r ∈ domain i k a),
      x = ⟨draw k p u r,h⟩ := by
  rcases x with ⟨x,h⟩
  obtain ⟨p,u,r,rfl⟩ := draws x
  exact ⟨p,u,r,h,rfl⟩

theorem band_all (i : ℕ) (k : ℤ) (a : Bool) :
    band i k a endcap ∪ band i k a middle = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨p,u,r,h,rfl⟩ := band_cases x
  rw [Set.mem_union,band_draw h,band_draw h]
  exact win_all u

theorem band_joint (i : ℕ) (k : ℤ) (a : Bool) :
    band i k a endcap ∩ band i k a middle = band i k a joint := by
  ext x
  obtain ⟨p,u,r,h,rfl⟩ := band_cases x
  rw [Set.mem_inter_iff,band_draw h,band_draw h,band_draw h,win_both]

theorem open_band_test {a : Bool} {z : Zone} (S : Set (band i k a z))
    (h : ∀ (p : Board i) (b : Bool), IsOpen {x : I × I |
      ∃ (hd : draw k p x.1 x.2 ∈ domain i k a) (hw : win z b x.1),
        (⟨⟨_,hd⟩,(band_draw hd z).mpr ⟨b,hw⟩⟩ : band i k a z) ∈ S}) :
    IsOpen (Subtype.val '' (Subtype.val '' S) : Set (E i k)) := by
  apply open_draw
  intro p
  convert isOpen_iUnion (h p) using 1
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨y,hd⟩,⟨⟨⟨w,he⟩,hw⟩,hs,eq⟩,eq'⟩
    change y = _ at eq'
    subst y
    have e : w = draw k p x.1 x.2 := congrArg Subtype.val eq
    subst w
    obtain ⟨b,hb⟩ := (band_draw hd z).mp hw
    exact ⟨b,hd,hb,hs⟩
  · rintro ⟨b,hd,hw,hs⟩
    exact ⟨_,⟨_,hs,rfl⟩,rfl⟩

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ} {k : ℤ} {a : Bool} {z : Zone} {J : Type}
open Zone

def track (k : ℤ) (a : Bool) (z : Zone) (p : Board i) (b : Bool) :
    C(I × I,C(I,E i k)) :=
  ContinuousMap.curry ⟨fun x => draw k p (mix (pivot z b) x.1.1 x.2)
    (mix (depth a) x.1.2 x.2), (draw_cont k p).comp
      ((Set.Icc.continuous_convexComb_prod.comp
        (continuous_const.prodMk (continuous_fst.fst.prodMk continuous_snd))).prodMk
       (Set.Icc.continuous_convexComb_prod.comp
        (continuous_const.prodMk (continuous_fst.snd.prodMk continuous_snd))))⟩

structure Code (i : ℕ) (k : ℤ) (a : Bool) (z : Zone) (J : Type) where
  mark : Board i → Bool → J
  pick : J → E i k
  hit : ∀ y, ∃ (p : Board i) (b : Bool), draw k p (pivot z b) (depth a) ∈ domain i k a ∧
    win z b (pivot z b) ∧ mark p b = y
  rep : ∀ p b u r, draw k p u r ∈ domain i k a → win z b u →
    draw k p (pivot z b) (depth a) = pick (mark p b)
  base : a = false → z = endcap → ∀ g l n, mark (.inl (g,l)) false = mark (.inl (g,n)) false
  loop : a = false → z = endcap → ∀ g l, mark (.inl (g,l)) true =
    mark (.inl (g*label k l,l)) false
  next : z = endcap → ∀ g m (j : ArcIndex i m), mark (.inr (g,⟨m,j⟩)) true =
    mark (.inr (g,⟨m,cyc i m (j.val+1)⟩)) false
  rimEq : a = false → ∀ p b, mark (.inr p) b = mark (.inl (rim k p)) (flip z (side p) b)

namespace Code
variable (C : Code i k a z J)

def good (k : ℤ) (a : Bool) (z : Zone) (p : Board i) (u r : I) :=
  draw k p u r ∈ domain i k a ∧ ∃ b, win z b u

open scoped Classical in
def pack (p : Board i) (u r : I) : Option (J × C(I,E i k)) :=
  if h : good k a z p u r then some (C.mark p h.2.choose,track k a z p h.2.choose (u,r))
  else none

theorem pack_eq {p : Board i} {u r : I} {b : Bool}
    (hd : draw k p u r ∈ domain i k a) (hw : win z b u) :
    C.pack p u r = some (C.mark p b,track k a z p b (u,r)) := by
  have h : good k a z p u r := ⟨hd,b,hw⟩
  rw [pack,dif_pos h,unique_win h.2.choose_spec hw]

theorem pack_out {p : Board i} {u r : I} (h : ¬good k a z p u r) :
    C.pack p u r = none := by rw [pack,dif_neg h]

theorem endpoint (p q : Board i) (b c : Bool) (r s : I)
    (he : ∀ t, draw k p (tipAt b) (mix (depth a) r t) =
      draw k q (tipAt c) (mix (depth a) s t))
    (hm : draw k p (tipAt b) r ∈ domain i k a → z = endcap → C.mark p b = C.mark q c) :
    C.pack p (tipAt b) r = C.pack q (tipAt c) s := by
  have eq := he 1
  simp only [mix,Set.Icc.convexComb_one] at eq
  by_cases h : draw k p (tipAt b) r ∈ domain i k a ∧ z = endcap
  · have hw (d) : win z d (tipAt d) := by rw [h.2]; exact ends_win _
    rw [C.pack_eq h.1 (hw b),C.pack_eq (eq ▸ h.1 : draw k q (tipAt c) s ∈ domain i k a)
      (hw c),hm h.1 h.2]
    congr 2
    ext t
    change draw k p (mix (pivot z b) (tipAt b) t) _ =
      draw k q (mix (pivot z c) (tipAt c) t) _
    simp only [h.2,pivot,mix,Set.Icc.convexComb_eq]
    exact he t
  · rw [C.pack_out (fun ⟨hd,_,hw⟩ => h ⟨hd,(only_end hw).1⟩),
      C.pack_out (fun ⟨hd,_,hw⟩ => h ⟨eq.symm ▸ hd,(only_end hw).1⟩)]

theorem at_rim (p : Tile i) (u : I) :
    C.pack (.inr p) u 1 = C.pack (.inl (rim k p)) (oriented (side p) u) 1 := by
  by_cases h : good k a z (.inr p) u 1
  · obtain ⟨hd,b,hw⟩ := h
    have hd' := hd
    rw [draw_attach] at hd'
    have ha := (dom_edge _ _ _ _ _ _).mp hd'
    rw [C.pack_eq hd hw,C.pack_eq hd' (win_flip _ hw),C.rimEq ha]
    congr 2
    ext t
    change draw k (.inr p) (mix (pivot z b) u t) (mix (depth a) 1 t) =
      draw k (.inl (rim k p)) (mix (pivot z _) _ t) (mix (depth a) 1 t)
    have e : depth a = 1 := by rw [ha]; rfl
    rw [e,show mix 1 1 t = 1 from Set.Icc.convexComb_eq _ _,draw_attach,mix_orient,flip_pivot]
  · rw [C.pack_out h,C.pack_out]
    rintro ⟨hd,b,hw⟩
    rw [← draw_attach] at hd
    have hw' := win_flip (side p) hw
    rw [Squeeze.orient_twice] at hw'
    exact h ⟨hd,_,hw'⟩

end Code

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ} {k : ℤ} {a : Bool} {z : Zone} {J : Type}
open Zone

theorem band_open (i : ℕ) (k : ℤ) (a : Bool) (z : Zone) : IsOpen (band i k a z) := by
  have h := open_band_test (i := i) (k := k) (a := a) (z := z) Set.univ (by
    intro p b
    convert ((dom_open i k a).preimage (draw_cont k p)).inter
      ((win_open z b).preimage continuous_fst) using 1
    ext x
    simp)
  rw [Set.image_univ,Subtype.range_val] at h
  simpa using h.preimage (continuous_subtype_val (p := fun x => x ∈ domain i k a))

def dots (J : Type) := @TopCat.of J ⊥
instance dots_discrete (J : Type) : DiscreteTopology (dots J) := ⟨rfl⟩

namespace Code
variable (C : Code i k a z J)

theorem exists_pack : ∃ F : E i k → Option (J × C(I,E i k)),
    ∀ p u r, F (draw k p u r) = C.pack p u r := by
  apply descend k C.pack
  · intro e u r
    by_cases h : good (i := i) k a z (.inl e) u r
    · obtain ⟨hd,b,hw⟩ := h
      rw [C.pack_eq hd hw,C.pack_eq (show draw (i := i) k (.inl e) u 1 ∈ domain i k a from hd) hw]
      congr 2
    · exact (C.pack_out h).trans (C.pack_out (p := .inl e) (u := u) (r := 1) h).symm
  · intro g l n
    exact C.endpoint _ _ false false _ _ (fun _ => Quot.sound (Ident.base g l n))
      (fun hd hz => C.base ((dom_edge _ _ _ _ _ _).mp hd) hz g l n)
  · intro g l
    exact C.endpoint _ _ true false _ _ (fun _ => Quot.sound (Ident.loop g l))
      (fun hd hz => C.loop ((dom_edge _ _ _ _ _ _).mp hd) hz g l)
  · intro g m j l u v
    have h (j : ArcIndex i m) (u : I) : ¬ good k a z (.inr (g,⟨m,j⟩)) u 0 :=
      fun h => lt_irrefl (0 : ℝ) (((dom_face _ _ _ _ _).mp h.1).1)
    rw [C.pack_out (h j u),C.pack_out (h l v)]
  · intro g m j r
    exact C.endpoint _ _ true false _ _ (fun _ => draw_next _ _ _ _ _)
      (fun _ hz => C.next hz g m j)
  · exact C.at_rim

def pointIn {p : Board i} {u r : I} {b : Bool} (h : draw k p u r ∈ domain i k a)
    (w : win z b u) : band i k a z :=
  ⟨⟨_,h⟩,(band_draw h z).mpr ⟨_,w⟩⟩

theorem points (x : band i k a z) : ∃ (p : Board i) (u r : I) (b : Bool)
    (h : draw k p u r ∈ domain i k a) (w : win z b u), x = pointIn h w := by
  rcases x with ⟨x,hx⟩
  obtain ⟨p,u,r,h,rfl⟩ := band_cases x
  obtain ⟨b,w⟩ := (band_draw h z).mp hx
  exact ⟨_,_,_,_,h,w,rfl⟩

theorem has_data (x : band i k a z) : ∃ d, C.exists_pack.choose x.val.val = some d := by
  obtain ⟨p,u,r,b,h,w,rfl⟩ := points x
  exact ⟨_,(C.exists_pack.choose_spec p u r).trans (C.pack_eq h w)⟩

def data (x : band i k a z) : dots J × C(I,E i k) := (C.has_data x).choose

theorem data_eq {p : Board i} {u r : I} {b : Bool} (h : draw k p u r ∈ domain i k a)
    (w : win z b u) :
    C.data (pointIn h w) = (C.mark p b,track k a z p b (u,r)) := by
  exact Option.some.inj (((C.has_data (pointIn h w)).choose_spec).symm.trans
    ((C.exists_pack.choose_spec p u r).trans (C.pack_eq h w)))

theorem data_cont : Continuous C.data := by
  apply continuous_def.mpr
  intro S hs
  have ho := open_band_test (C.data ⁻¹' S) (by
    intro p b
    let f : I × I → dots J × C(I,E i k) := fun x => (C.mark p b,track k a z p b x)
    have hc : Continuous f := continuous_const.prodMk (track k a z p b).continuous
    convert (((dom_open i k a).preimage (draw_cont k p)).inter
      ((win_open z b).preimage continuous_fst)).inter (hs.preimage hc) using 1
    ext x
    constructor
    · rintro ⟨hd,hw,hh⟩
      exact ⟨⟨hd,hw⟩,(congrArg (fun y => y ∈ S) (C.data_eq hd hw)).mp hh⟩
    · rintro ⟨⟨hd,hw⟩,hh⟩
      exact ⟨hd,hw,(congrArg (fun y => y ∈ S) (C.data_eq hd hw)).mpr hh⟩)
  simpa using (ho.preimage (continuous_subtype_val (p := fun x => x ∈ domain i k a))).preimage
    (continuous_subtype_val (p := fun x => x ∈ band i k a z))

theorem picked (y : J) : ∃ x : band i k a z, x.val.val = C.pick y ∧ (C.data x).1 = y := by
  obtain ⟨p,b,h,w,rfl⟩ := C.hit y
  exact ⟨pointIn h w,C.rep _ _ _ _ h w,congrArg Prod.fst (C.data_eq h w)⟩

theorem moves (x : band i k a z) (t : I) : ∃ y : band i k a z,
    y.val.val = (C.data x).2 t := by
  obtain ⟨p,u,r,b,h,w,rfl⟩ := points x
  rw [C.data_eq h w]
  exact ⟨pointIn (dom_mix h _ t) (win_mix w t),rfl⟩

def pieces : Pieces (X := TopCat.of (domain i k a)) (band i k a z) (dots J) where
  tag := TopCat.ofHom (Y := dots J) ⟨fun x => (C.data x).1,C.data_cont.fst⟩
  rep := TopCat.ofHom (X := dots J) ⟨fun y => (C.picked y).choose,continuous_of_discreteTopology⟩
  right := by ext y; exact (C.picked y).choose_spec.2
  left := by
    let F : I × band i k a z → band i k a z := fun x => (C.moves x.2 x.1).choose
    have hc : Continuous F := by
      apply continuous_induced_rng.mpr
      apply continuous_induced_rng.mpr
      change Continuous fun x => (F x).val.val
      simp only [F,fun x t => (C.moves x t).choose_spec]
      exact (C.data_cont.comp continuous_snd).snd.eval continuous_fst
    refine ⟨⟨F,hc⟩,?_,?_⟩
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      refine (C.moves x 0).choose_spec.trans (Eq.trans ?_ (C.picked (C.data x).1).choose_spec.1.symm)
      obtain ⟨p,u,r,b,h,w,rfl⟩ := points x
      rw [C.data_eq h w]
      change draw k p (mix (pivot z b) u 0) (mix (depth a) r 0) = _
      rw [mix,mix,Set.Icc.convexComb_zero,Set.Icc.convexComb_zero]
      exact C.rep _ _ _ _ h w
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      refine (C.moves x 1).choose_spec.trans ?_
      obtain ⟨p,u,r,b,h,w,rfl⟩ := points x
      rw [C.data_eq h w]
      change draw k p (mix (pivot z b) u 1) (mix (depth a) r 1) = draw k p u r
      rw [mix,mix,Set.Icc.convexComb_one,Set.Icc.convexComb_one]

end Code

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ} {k : ℤ}
open Zone

def asTile : Board i → Tile i
  | .inl e => (e.1,⟨e.2,cyc i e.2 0⟩)
  | .inr p => p

def step (p : Tile i) : Tile i :=
  (p.1,⟨p.2.1,cyc i p.2.1 (p.2.2.val+1)⟩)

def corner (p : Tile i) (b : Bool) := if b then step p else p

theorem at_half (k : ℤ) (p : Tile i) (u : I) :
    draw k (.inr p) u (depth true) ∈ domain i k true := by
  rw [dom_face]
  norm_num [depth,half]

theorem joint_win (b : Bool) : win joint b (pivot joint b) := by
  cases b <;> norm_num [win,pivot,fifth]

def annCode (i : ℕ) (k : ℤ) (z : Zone) {J : Type} (f : Tile i → Bool → J) (g : J → E i k)
    (hit : ∀ y, ∃ p b, win z b (pivot z b) ∧ f p b = y)
    (rep : ∀ p b, draw k (.inr p) (pivot z b) half = g (f p b))
    (next : z = endcap → ∀ p, f p true = f (step p) false) :
    Code i k true z J where
  mark p := f (asTile p)
  pick := g
  hit y := by
    obtain ⟨p,b,h,e⟩ := hit y
    exact ⟨.inr p,b,at_half _ _ _,h,e⟩
  rep := by
    rintro (e|p) b u r hd _
    · cases (dom_edge _ _ _ _ _ _).mp hd
    · exact rep p b
  base := by simp
  loop := by simp
  next h g m j := next h (g,⟨m,j⟩)
  rimEq := by simp

def annU (i : ℕ) (k : ℤ) : Code i k true endcap (Tile i) :=
  annCode i k endcap corner (fun p => draw k (.inr p) 0 half)
    (fun p => ⟨p,false,ends_win false,rfl⟩)
    (by
      rintro ⟨g,m,j⟩ (_|_)
      · rfl
      · exact draw_next _ _ _ _ _)
    (fun _ _ => rfl)

def annV (i : ℕ) (k : ℤ) : Code i k true middle (Tile i) :=
  annCode i k middle (fun p _ => p) (fun p => draw k (.inr p) half half)
    (fun p => ⟨p,false,by norm_num [win,pivot,half],rfl⟩)
    (fun _ _ => rfl) (by simp)

def annJ (i : ℕ) (k : ℤ) : Code i k true joint (Tile i × Bool) :=
  annCode i k joint Prod.mk (fun p => draw k (.inr p.1) (pivot joint p.2) half)
    (fun p => ⟨p.1,p.2,joint_win _,rfl⟩) (fun _ _ => rfl) (by simp)

def restrictPieces {X L : TopCat.{0}} {U V : Set X} (e : U = V)
    (P : Pieces V L) : Pieces U L := e.symm ▸ P

theorem restrict_tag {X L : TopCat.{0}} {U V : Set X} (e : U = V)
    (P : Pieces V L) (x : X) (h : x ∈ U) :
    (restrictPieces e P).tag ⟨x,h⟩ = P.tag ⟨x,e ▸ h⟩ := by subst V; rfl

theorem restrict_rep {X L : TopCat.{0}} {U V : Set X} (e : U = V)
    (P : Pieces V L) (y : L) : ((restrictPieces e P).rep y).val = (P.rep y).val := by
  subst V; rfl

def cuts {a : Bool} {L M N : Type} (U : Code i k a endcap L) (V : Code i k a middle M)
    (W : Code i k a joint N) : Cuts (TopCat.of (domain i k a)) where
  U := band i k a endcap
  V := band i k a middle
  ho := band_open _ _ _ _
  ho' := band_open _ _ _ _
  all := band_all _ _ _
  A := dots L
  B := dots M
  J := dots N
  a := U.pieces
  b := V.pieces
  j := restrictPieces (X := TopCat.of (domain i k a)) (band_joint _ _ _) W.pieces

def AC (i : ℕ) (k : ℤ) : Cuts (TopCat.of (ann i k)) :=
  cuts (annU i k) (annV i k) (annJ i k)

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ} {k : ℤ}
open Zone

def projected (k : ℤ) (z : Zone) (p : Board i) (b : Bool) : EdgeId × Bool :=
  match p with
  | .inl e => (e,b)
  | .inr f => (rim k f,flip z (side f) b)

def node (k : ℤ) (e : EdgeId) (b : Bool) := if b then e.1 * label k e.2 else e.1

def boundaryNode (k : ℤ) (p : Tile i) (b : Bool) :=
  node k (rim k p) (flip endcap (side p) b)

theorem ends_node (k : ℤ) (g : T) (m : Fin 3) (j : ArcIndex i m) (b : Bool) :
    boundaryNode k (g,⟨m,j⟩) b = g * prefixAt i k m (if b then j.val+1 else j.val) := by
  have h := prefix_step i k m _ j.isLt
  unfold boundaryNode node rim side
  dsimp only [letter]
  by_cases he : (relator i m)[j.val].2 = true
  · rw [if_pos he] at h
    cases b <;> simp [he,flip,h,mul_assoc]
  · rw [if_neg he] at h
    cases b <;> simp [he,flip,h,mul_assoc,show endcap ≠ middle by decide]

theorem node_next (k : ℤ) (g : T) (m : Fin 3) (j : ArcIndex i m) :
    boundaryNode k (g,⟨m,j⟩) true = boundaryNode k (g,⟨m,cyc i m (j.val+1)⟩) false := by
  rw [ends_node,ends_node]
  change g * prefixAt i k m (j.val+1) = g * prefixAt i k m (cyc i m (j.val+1)).val
  rcases (Nat.succ_le_of_lt j.isLt).eq_or_lt with h|h
  · change j.val + 1 = _ at h
    rw [h,cyc_last,prefix_last]
    simp [cyc,prefixAt,show FreeGroup.mk ([] : List Letter) = 1 from rfl]
  · simp [cyc,Nat.mod_eq_of_lt h]

def graphCode (i : ℕ) (k : ℤ) (z : Zone) {J : Type} (f : EdgeId → Bool → J)
    (g : J → E i k)
    (hit : ∀ y, ∃ e b, win z b (pivot z b) ∧ f e b = y)
    (rep : ∀ e b, draw k (.inl e) (pivot z b) 1 = g (f e b))
    (base : z = endcap → ∀ x l n, f (x,l) false = f (x,n) false)
    (loop : z = endcap → ∀ x l, f (x,l) true = f (x*label k l,l) false)
    (next : z = endcap → ∀ p q : EdgeId × Bool, node k p.1 p.2 = node k q.1 q.2 →
      f p.1 p.2 = f q.1 q.2) : Code i k false z J where
  mark p b := f (projected k z p b).1 (projected k z p b).2
  pick := g
  hit y := by
    obtain ⟨e,b,h,eq⟩ := hit y
    exact ⟨.inl e,b,(dom_edge _ _ _ _ _ _).mpr rfl,h,eq⟩
  rep := by
    rintro (e|p) b u r _ _
    · exact rep e b
    · change draw k (.inr p) (pivot z b) 1 = _
      rw [draw_attach,flip_pivot]
      exact rep _ _
  base _ := base
  loop _ := loop
  next h x m j := by
    apply next h
    rw [h]
    exact node_next k x m j
  rimEq _ _ _ := rfl

def graphU (i : ℕ) (k : ℤ) : Code i k false endcap T :=
  graphCode i k endcap (node k) (fun g => draw k (.inl (g,0)) 0 1)
    (fun g => ⟨(g,0),false,ends_win false,rfl⟩)
    (by
      rintro ⟨g,l⟩ (_|_)
      · exact Quot.sound (Ident.base g l 0)
      · exact (Quot.sound (Ident.loop g l)).trans (Quot.sound (Ident.base _ l 0)))
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ h => h)

def graphV (i : ℕ) (k : ℤ) : Code i k false middle EdgeId :=
  graphCode i k middle (fun e _ => e) (fun e => draw k (.inl e) half 1)
    (fun e => ⟨e,false,by norm_num [win,pivot,half],rfl⟩)
    (fun _ _ => rfl) (by simp) (by simp) (by simp)

def graphJ (i : ℕ) (k : ℤ) : Code i k false joint (EdgeId × Bool) :=
  graphCode i k joint Prod.mk (fun e => draw k (.inl e.1) (pivot joint e.2) 1)
    (fun e => ⟨e.1,e.2,joint_win _,rfl⟩) (fun _ _ => rfl) (by simp) (by simp) (by simp)

def GC (i : ℕ) (k : ℤ) : Cuts (TopCat.of (outer i k)) :=
  cuts (graphU i k) (graphV i k) (graphJ i k)

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {X Y : TopCat.{0}} {J : Type} {M : Type} [AddCommGroup M] [Module ℚ M]

abbrev Z (J : Type) := ↥(ChainsAt (dots J) 0)

def pt (x : X) : simplices X 0 := ULift.up (TopCat.ofHom (X := Δtop 0) (Y := X)
  (ContinuousMap.const _ x))

def atom (x : X) : ChainsAt X 0 := basis (pt x) 1

def dot {J : Type} (x : J) : Z J := atom (X := dots J) x

theorem push_atom (f : X ⟶ Y) (x : X) : push f 0 (atom x) = atom (f x) := by
  rw [atom,push_basis]
  rfl

theorem count_atom {U : Set X} (P : Pieces U Y) (x : X) (h : x ∈ U) :
    P.count (atom x) = atom (P.tag ⟨x,h⟩) := by
  have e : atom x = push (subtypeMap U) 0 (atom ⟨x,h⟩) := (push_atom (subtypeMap U) ⟨x,h⟩).symm
  rw [e,P.count_push,push_atom]

def initial : Δtop 0 := ULift.up (stdSimplex.vertex (0 : Fin 1))

theorem point_eq (s : simplices X 0) : s = pt (simplexMap s initial) := by
  apply ULift.ext
  change simplexMap s = _
  ext x
  have h : x = initial := by
    apply ULift.ext
    apply Subtype.ext
    have e (y : stdSimplex ℝ (Fin 1)) : y.val = fun _ => 1 := by
      rcases y with ⟨w,h⟩
      rw [stdSimplex_unique] at h
      exact h
    exact (e _).trans (e _).symm
  rw [h]
  rfl

def weigh (w : J → M) : Z J →+ M :=
  ((Finsupp.lift M ℚ (simplices (dots J) 0) (fun s => w (simplexMap s initial))).comp
    (coordinates (dots J) 0).hom.hom).toAddMonoidHom

theorem weigh_dot (w : J → M) (x : J) : weigh w (dot x) = w x := by
  change (Finsupp.lift M ℚ (simplices (dots J) 0) (fun s => w (simplexMap s initial)))
    ((coordinates (dots J) 0).hom (basis (pt (X := dots J) x) 1)) = _
  rw [coordinates_basis,Finsupp.lift_apply]
  simp only [Finsupp.sum_single_index,zero_smul,one_smul]
  rfl

theorem dot_ext {f g : Z J →+ M} (h : ∀ x, f (dot x) = g (dot x)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  rw [← expansion x,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e (r : ℚ) : basis s r = r • dot (J := J) (simplexMap s initial) := by
    unfold dot atom
    rw [← point_eq]
    change _ = r • ((TopCat.toSSet.obj (dots J)).ιChainComplex (R := Q) s).hom 1
    rw [← map_smul]
    exact congrArg (basis s) (show r = r • (1 : ℚ) by simp)
  rw [e,map_rat_smul,map_rat_smul]
  exact congrArg (fun y => coeff x s • y) (h _)

def extendT (w : T → M) : R →+ M :=
  AddMonoidHom.mk' (fun x : R => Finsupp.lift M ℚ T w x.coeff)
    (by intro x y; rw [MonoidAlgebra.coeff_add,map_add])

theorem extend_delta (w : T → M) (g : T) : extendT w (δ g) = w g := by
  change (Finsupp.lift M ℚ T w) (Finsupp.single g 1) = _
  rw [Finsupp.lift_apply]
  simp

theorem delta_ext {f g : R →+ M} (h : ∀ x, f (δ x) = g (δ x)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  rw [← MonoidAlgebra.sum_coeff_single x,Finsupp.sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show MonoidAlgebra.single u (x.coeff u) = x.coeff u • δ u by simp [δ],
    map_rat_smul,map_rat_smul,h]

def transport (C : Cuts X) (D : Cuts Y) (f : X ⟶ Y) :
    ChainsAt C.J 0 →+ ChainsAt D.J 0 :=
  D.j.count.comp (((push f 0).hom.toAddMonoidHom.comp
    (push (subtypeMap (C.U ∩ C.V)) 0).hom.toAddMonoidHom).comp
    (push C.j.rep 0).hom.toAddMonoidHom)

theorem transport_atom (C : Cuts X) (D : Cuts Y) (f : X ⟶ Y) (x : C.J)
    (h : f (C.j.rep x).val ∈ D.U ∩ D.V) :
    transport C D f (atom x) = atom (D.j.tag ⟨_,h⟩) := by
  change D.j.count (push f 0 (push (subtypeMap _) 0 (push C.j.rep 0 (atom x)))) = _
  rw [push_atom,push_atom,push_atom]
  exact count_atom _ _ h

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ} {k : ℤ}
open Zone

def shiftTile (g : T) (p : Tile i) : Tile i := (g*p.1,p.2)

theorem ann_cases (x : ann i k) :
    ∃ (p : Tile i) (u r : I) (h : draw k (.inr p) u r ∈ domain i k true),
      x = ⟨draw k (.inr p) u r,h⟩ := by
  obtain ⟨e|p,u,r,h,rfl⟩ := band_cases (a := true) (i := i) (k := k) x
  · cases (dom_edge _ _ _ _ _ _).mp h
  · exact ⟨p,u,r,h,rfl⟩

theorem inc (i : ℕ) (k : ℤ) : Compatible (AC i k) (GC i k) (𝟙 (space i k)) where
  into := Set.inter_subset_right
  left := by
    intro x hx
    obtain ⟨p,u,r,h,rfl⟩ := ann_cases x
    exact (band_draw (a := false) h.2 endcap).mpr ((band_draw h endcap).mp hx)
  right := by
    intro x hx
    obtain ⟨p,u,r,h,rfl⟩ := ann_cases x
    exact (band_draw (a := false) h.2 middle).mpr ((band_draw h middle).mp hx)

theorem shift_dom (g : T) : Set.MapsTo ((deckE i k).act g) (ann i k) (ann i k) :=
  fun _ h => ⟨shift_inner i k g h.1,shift_outer i k g h.2⟩

theorem shift_draw (g : T) {p : Tile i} {u r : I}
    (h : draw k (.inr p) u r ∈ domain i k true) :
    draw k (.inr (shiftTile g p)) u r ∈ domain i k true := shift_dom g h

theorem deck (i : ℕ) (k : ℤ) (g : T) : Compatible (AC i k) (AC i k) ((deckE i k).act g) where
  into := shift_dom g
  left := by
    intro x hx
    obtain ⟨p,u,r,h,rfl⟩ := ann_cases x
    exact (band_draw (shift_draw g h) endcap).mpr ((band_draw h endcap).mp hx)
  right := by
    intro x hx
    obtain ⟨p,u,r,h,rfl⟩ := ann_cases x
    exact (band_draw (shift_draw g h) middle).mpr ((band_draw h middle).mp hx)

theorem code_tag {a : Bool} {z : Zone} {L : Type} (C : Code i k a z L) {p : Board i}
    {u r : I} {b : Bool} (h : draw k p u r ∈ domain i k a) (hw : win z b u)
    (x : band i k a z) (he : x.val.val = draw k p u r) : C.pieces.tag x = C.mark p b := by
  have e : x = Code.pointIn h hw := Subtype.ext (Subtype.ext he)
  subst x
  exact congrArg Prod.fst (C.data_eq h hw)

theorem joint_tag {a : Bool} {L M N : Type} (U : Code i k a endcap L)
    (V : Code i k a middle M) (W : Code i k a joint N) {p : Board i} {u r : I} {b : Bool}
    (h : draw k p u r ∈ domain i k a) (hw : win joint b u)
    (x : ↥((cuts U V W).U ∩ (cuts U V W).V)) (he : x.val.val = draw k p u r) :
    (cuts U V W).j.tag x = W.mark p b := by
  rcases x with ⟨x,hx⟩
  exact (restrict_tag (X := TopCat.of (domain i k a)) (band_joint i k a) W.pieces x hx).trans
    (code_tag W h hw _ he)

theorem ann_rep (k : ℤ) (p : Tile i) (b : Bool) :
    ((AC i k).j.rep (p,b)).val.val = draw k (.inr p) (pivot joint b) half := by
  exact (congrArg Subtype.val (restrict_rep (X := TopCat.of (domain i k true))
    (band_joint i k true) (annJ i k).pieces (p,b))).trans ((annJ i k).picked (p,b)).choose_spec.1

abbrev Sides (i : ℕ) := Tile i × Bool
abbrev Ends := EdgeId × Bool
abbrev AZ (i : ℕ) := Z (Sides i)

def includeMap (i : ℕ) (k : ℤ) : AZ i →+ Z Ends :=
  transport (AC i k) (GC i k) (onSet (𝟙 (space i k)) (inc i k).into)

def moveMap (i : ℕ) (k : ℤ) (g : T) : AZ i →+ AZ i :=
  transport (AC i k) (AC i k) (onSet ((deckE i k).act g) (deck i k g).into)

theorem include_dot (k : ℤ) (p : Tile i) (b : Bool) :
    includeMap i k (dot (p,b)) = dot (rim k p,flip joint (side p) b) := by
  let H := inc i k
  have h := ((AC i k).j.rep (p,b)).property
  refine (transport_atom (AC i k) (GC i k) (onSet _ H.into) (p,b)
    ⟨H.left h.1,H.right h.2⟩).trans ?_
  exact congrArg (atom (X := (GC i k).J)) (joint_tag (graphU i k) (graphV i k)
    (graphJ i k) (a := false) (at_half k p (pivot joint b)).2 (joint_win b) _ (ann_rep k p b))

theorem move_dot (k : ℤ) (g : T) (p : Tile i) (b : Bool) :
    moveMap i k g (dot (p,b)) = dot (shiftTile g p,b) := by
  let H := deck i k g
  have h := ((AC i k).j.rep (p,b)).property
  refine (transport_atom (AC i k) (AC i k) (onSet _ H.into) (p,b)
    ⟨H.left h.1,H.right h.2⟩).trans ?_
  exact congrArg (atom (X := (AC i k).J)) (joint_tag (annU i k) (annV i k) (annJ i k)
    (at_half k (shiftTile g p) (pivot joint b)) (joint_win b) _
    (congrArg (shiftE i k g) (ann_rep k p b)))

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ} {k : ℤ}
open Zone

def vtx (i : ℕ) : AZ i →+ Z (Tile i) := weigh (fun x => dot (corner x.1 x.2))
def mid (i : ℕ) : AZ i →+ Z (Tile i) := weigh (fun x => dot x.1)

theorem vtx_dot (p : Tile i) (b : Bool) : vtx i (dot (p,b)) = dot (corner p b) :=
  weigh_dot _ _
theorem mid_dot (p : Tile i) (b : Bool) : mid i (dot (p,b)) = dot p :=
  weigh_dot _ _

def tally {X L N : TopCat.{0}} {U V : Set X} (P : Pieces U L) (Q : Pieces V N) :
    ChainsAt L 0 →+ ChainsAt N 0 :=
  Q.count.comp ((push (subtypeMap U) 0).hom.toAddMonoidHom.comp
    (push P.rep 0).hom.toAddMonoidHom)

theorem tally_atom {X L N : TopCat.{0}} {U V : Set X} (P : Pieces U L) (Q : Pieces V N)
    (x : L) (h : (P.rep x).val ∈ V) : tally P Q (atom x) = atom (Q.tag ⟨_,h⟩) := by
  change Q.count (push (subtypeMap U) 0 (push P.rep 0 (atom x))) = _
  rw [push_atom,push_atom]
  exact count_atom _ _ h

theorem balanced (k : ℤ) (x : AZ i) :
    (AC i k).Balanced x ↔ vtx i x = 0 ∧ mid i x = 0 := by
  let C := AC i k
  have e : tally C.j C.a = vtx i := by
    apply dot_ext (J := Sides i) (M := Z (Tile i))
    rintro ⟨p,b⟩
    have hw : win endcap b (pivot joint b) := by cases b <;> norm_num [win,pivot,fifth]
    rw [vtx_dot]
    refine (tally_atom C.j C.a (p,b) (C.j.rep (p,b)).property.1).trans ?_
    exact congrArg (atom (X := C.A)) (code_tag (annU i k) (at_half k p _) hw _ (ann_rep k p b))
  have f : tally C.j C.b = mid i := by
    apply dot_ext (J := Sides i) (M := Z (Tile i))
    rintro ⟨p,b⟩
    have hw : win middle false (pivot joint b) := by cases b <;> norm_num [win,pivot,fifth]
    rw [mid_dot]
    refine (tally_atom C.j C.b (p,b) (C.j.rep (p,b)).property.2).trans ?_
    exact congrArg (atom (X := C.B)) (code_tag (annV i k) (at_half k p _) hw _ (ann_rep k p b))
  rw [← e,← f]
  rfl

def diff (p : Tile i) : AZ i := dot (p,false) - dot (p,true)

def segment (i : ℕ) (g : T) (m : Fin 3) (n : ℕ) : AZ i :=
  ∑ j ∈ Finset.range n, diff (g,⟨m,cyc i m j⟩)

def circuit (i : ℕ) (m : Fin 3) (g : T) := segment i g m (relator i m).length

theorem seg_vtx (i : ℕ) (g : T) (m : Fin 3) (n : ℕ) (h : n ≤ (relator i m).length) :
    vtx i (segment i g m n) =
      dot (g,(⟨m,cyc i m 0⟩ : Page i)) - dot (g,(⟨m,cyc i m n⟩ : Page i)) := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    have hn : n < (relator i m).length := h
    rw [segment,Finset.sum_range_succ,map_add,← segment,ih hn.le,diff,map_sub,vtx_dot,vtx_dot]
    simp [corner,step,cyc,Nat.mod_eq_of_lt hn]

theorem circuit_vtx (i : ℕ) (m : Fin 3) (g : T) : vtx i (circuit i m g) = 0 := by
  rw [circuit,seg_vtx _ _ _ _ le_rfl,cyc_last,sub_self]

theorem circuit_mid (i : ℕ) (m : Fin 3) (g : T) : mid i (circuit i m g) = 0 := by
  simp only [circuit,segment,diff,map_sum,map_sub,mid_dot,sub_self,Finset.sum_const_zero]

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ}

def readAt (i : ℕ) (m : Fin 3) : AZ i →+ R :=
  weigh fun x => if x.2 = false ∧ x.1.2.1 = m ∧ x.1.2.2.val + 1 = (relator i m).length
    then δ x.1.1 else 0

theorem read_dot (m : Fin 3) (p : Tile i) (b : Bool) :
    readAt i m (dot (p,b)) =
      if b = false ∧ p.2.1 = m ∧ p.2.2.val + 1 = (relator i m).length then δ p.1 else 0 :=
  weigh_dot _ _

theorem read_circuit (i : ℕ) (m n : Fin 3) (g : T) :
    readAt i m (circuit i n g) = if n = m then δ g else 0 := by
  rw [circuit,segment,map_sum]
  by_cases e : n = m
  · subst n
    have h := rel_pos i m
    rw [Finset.sum_eq_single ((relator i m).length - 1)]
    · have hl : (relator i m).length - 1 < (relator i m).length := by omega
      simp [diff,read_dot,cyc,Nat.mod_eq_of_lt hl,Nat.sub_add_cancel h]
    · intro j hj hne
      have hl := Finset.mem_range.mp hj
      have hn : j + 1 ≠ (relator i m).length := by omega
      simp [diff,read_dot,cyc,Nat.mod_eq_of_lt hl,hn]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · simp [diff,read_dot,e]

def roll (i : ℕ) (m : Fin 3) : R →+ AZ i := extendT (circuit i m)

theorem roll_delta (i : ℕ) (m : Fin 3) (g : T) : roll i m (δ g) = circuit i m g :=
  extend_delta _ _

theorem read_roll (i : ℕ) (m n : Fin 3) (x : R) :
    readAt i m (roll i n x) = if n = m then x else 0 := by
  have h : (readAt i m).comp (roll i n) = if n = m then AddMonoidHom.id R else 0 := by
    apply delta_ext
    intro g
    rw [AddMonoidHom.comp_apply,roll_delta,read_circuit]
    split <;> rfl
  rw [← AddMonoidHom.comp_apply,h]
  split <;> rfl

def rows (i : ℕ) : AZ i →+ Rows :=
  (readAt i 0).prod ((readAt i 1).prod (readAt i 2))

def build (i : ℕ) : Rows →+ AZ i :=
  AddMonoidHom.mk' (fun x : Rows => roll i 0 x.1 + roll i 1 x.2.1 + roll i 2 x.2.2)
    (by intro x y; simp only [Prod.fst_add,Prod.snd_add,map_add]; abel)

theorem build_eq (i : ℕ) (x : Rows) : build i x =
    roll i 0 x.1 + roll i 1 x.2.1 + roll i 2 x.2.2 := rfl

theorem rows_build (i : ℕ) (x : Rows) : rows i (build i x) = x := by
  change (readAt i 0 _,readAt i 1 _,readAt i 2 _) = _
  simp [build_eq,read_roll]

theorem build_balanced (i : ℕ) (k : ℤ) (x : Rows) : (AC i k).Balanced (build i x) := by
  have h (n : Fin 3) : (vtx i).comp (roll i n) = 0 := by
    apply delta_ext
    intro g
    rw [AddMonoidHom.comp_apply,roll_delta,circuit_vtx]
    rfl
  have f (n : Fin 3) : (mid i).comp (roll i n) = 0 := by
    apply delta_ext
    intro g
    rw [AddMonoidHom.comp_apply,roll_delta,circuit_mid]
    rfl
  have hv (n : Fin 3) (y : R) : vtx i (roll i n y) = 0 := DFunLike.congr_fun (h n) y
  have hm (n : Fin 3) (y : R) : mid i (roll i n y) = 0 := DFunLike.congr_fun (f n) y
  simp only [balanced,build_eq,map_add,hv,hm,add_zero,and_self]

theorem read_move (k : ℤ) (g : T) (x : AZ i) (m : Fin 3) :
    readAt i m (moveMap i k g x) = δ g * readAt i m x := by
  have e : (readAt i m).comp (moveMap i k g) = (AddMonoidHom.mulLeft (δ g)).comp (readAt i m) := by
    apply dot_ext
    rintro ⟨p,b⟩
    simp only [AddMonoidHom.comp_apply,move_dot,read_dot,shiftTile,AddMonoidHom.coe_mulLeft]
    split <;> simp [δ_mul]
  exact DFunLike.congr_fun e x

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ}

def potential (p : Tile i) := -segment i p.1 p.2.1 p.2.2.val

def offset (p : Tile i) := dot (p,true) - potential (step p)

theorem potential_step (g : T) (m : Fin 3) (j : ArcIndex i m) :
    potential (step (g,⟨m,j⟩)) =
      potential (g,⟨m,j⟩) - diff (g,⟨m,j⟩) +
        if j.val+1 = (relator i m).length then circuit i m g else 0 := by
  have h : segment i g m (j.val+1) = segment i g m j.val + diff (g,⟨m,j⟩) := by
    rw [segment,Finset.sum_range_succ,cyc_val]
    rfl
  change -segment i g m (cyc i m (j.val+1)).val = -segment i g m j.val - _ + _
  rw [sub_eq_add_neg,← neg_add,← h]
  split
  · rename_i e
    rw [e,cyc_last]
    simp [cyc,segment,circuit]
  · rename_i e
    have hlt : j.val+1 < (relator i m).length := by omega
    simp [cyc,Nat.mod_eq_of_lt hlt]

theorem rebuilt_dot (p : Tile i) (b : Bool) :
    build i (rows i (dot (p,b))) =
      if b = false ∧ p.2.2.val+1 = (relator i p.2.1).length
      then circuit i p.2.1 p.1 else 0 := by
  rcases p with ⟨g,m,j⟩
  rw [build_eq]
  change roll i 0 (readAt i 0 _) + roll i 1 (readAt i 1 _) + roll i 2 (readAt i 2 _) = _
  fin_cases m <;> simp [read_dot,apply_ite (roll i _),roll_delta]

theorem reconstruct_atom (p : Tile i) (b : Bool) :
    dot (p,b) = build i (rows i (dot (p,b))) + potential (corner p b) + offset p := by
  rw [rebuilt_dot]
  rcases p with ⟨g,m,j⟩
  cases b
  · simp only [offset,potential_step,corner,Bool.false_eq_true,↓reduceIte,true_and,diff]
    abel
  · simp [corner,offset]

theorem reconstruct (k : ℤ) (x : AZ i) (hx : (AC i k).Balanced x) : build i (rows i x) = x := by
  have e : AddMonoidHom.id (AZ i) = (build i).comp (rows i) +
      (weigh potential).comp (vtx i) + (weigh offset).comp (mid i) := by
    apply dot_ext
    rintro ⟨p,b⟩
    simp only [AddMonoidHom.id_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
      vtx_dot,mid_dot,weigh_dot]
    exact reconstruct_atom p b
  obtain ⟨h,g⟩ := (balanced k x).mp hx
  have he := DFunLike.congr_fun e x
  simpa only [AddMonoidHom.id_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
    h,g,map_zero,add_zero] using he.symm

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ}

def pairing (a b c : R) : Z Ends →+ R :=
  weigh fun x => if x.2 then 0 else δ x.1.1 * edgeWeight a b c x.1.2

theorem pairing_dot (a b c : R) (e : EdgeId) (d : Bool) :
    pairing a b c (dot (e,d)) = if d then 0 else δ e.1 * edgeWeight a b c e.2 :=
  weigh_dot _ _

def expandEdge (l : Fin 3) : R →+ Z Ends :=
  extendT fun g => dot ((g,l),false) - dot ((g,l),true)

theorem expand_delta (l : Fin 3) (g : T) :
    expandEdge l (δ g) = dot ((g,l),false) - dot ((g,l),true) := extend_delta _ _

def projectEnds : Z Ends →+ Z Ends :=
  (expandEdge 0).comp (pairing 1 0 0) + (expandEdge 1).comp (pairing 0 1 0) +
    (expandEdge 2).comp (pairing 0 0 1)

theorem project_diff (e : EdgeId) (b : Bool) :
    projectEnds (dot (e,b) - dot (e,!b)) = dot (e,b) - dot (e,!b) := by
  rcases e with ⟨g,l⟩
  fin_cases l <;> cases b <;> simp [projectEnds,pairing_dot,edgeWeight,expand_delta]

theorem project_inc (k : ℤ) (p : Tile i) :
    projectEnds (includeMap i k (diff p)) = includeMap i k (diff p) := by
  rw [diff,map_sub,include_dot,include_dot]
  cases h : side p
  · exact project_diff _ true
  · exact project_diff _ false

theorem project_roll (i : ℕ) (k : ℤ) (m : Fin 3) (x : R) :
    projectEnds (includeMap i k (roll i m x)) = includeMap i k (roll i m x) := by
  have h : projectEnds.comp ((includeMap i k).comp (roll i m)) =
      (includeMap i k).comp (roll i m) := by
    apply delta_ext
    intro g
    simp only [AddMonoidHom.comp_apply,roll_delta,circuit,segment,map_sum,project_inc]
  exact DFunLike.congr_fun h x

theorem pairing_arc (k : ℤ) (a b c : R) (g : T) (m : Fin 3) (j : ArcIndex i m) :
    pairing a b c (includeMap i k (diff (g,⟨m,j⟩))) = δ g * arcWeight i k m a b c j.val := by
  rw [diff,map_sub,include_dot,include_dot,map_sub,pairing_dot,pairing_dot,arcWeight,dif_pos j.isLt]
  cases h : (relator i m)[j.val].2 <;>
    simp [rim,side,letter,h,flip,show Zone.joint ≠ Zone.middle by decide,δ_mul,mul_assoc]

theorem pairing_circuit (i : ℕ) (k : ℤ) (a b c : R) (g : T) (m : Fin 3) :
    pairing a b c (includeMap i k (circuit i m g)) = δ g * row i (s^k) (t^k) m a b c := by
  rw [circuit,segment,map_sum,map_sum,row_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range.mp hj
  simpa only [cyc,Nat.mod_eq_of_lt h] using pairing_arc k a b c g m (⟨j,h⟩ : ArcIndex i m)

theorem pairing_roll (i : ℕ) (k : ℤ) (a b c : R) (m : Fin 3) (x : R) :
    pairing a b c (includeMap i k (roll i m x)) = x * row i (s^k) (t^k) m a b c := by
  have e : (pairing a b c).comp ((includeMap i k).comp (roll i m)) =
      AddMonoidHom.mulRight (row i (s^k) (t^k) m a b c) := by
    apply delta_ext
    intro g
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,roll_delta,pairing_circuit]
    rfl
  exact DFunLike.congr_fun e x

end
end Presentation428302.NF.Chains.Ribbon

namespace Presentation428302.NF.Chains.Ribbon
noncomputable section
open OMA.S_mo_428302 Topology CategoryTheory

variable {i : ℕ}

def edges (x : Z Ends) (l : Fin 3) : R :=
  if l = 0 then pairing 1 0 0 x else if l = 1 then pairing 0 1 0 x else pairing 0 0 1 x

theorem read_edges (x : Z Ends) (a b c : R) :
    readGraph (edges x) a b c = pairing a b c x := by
  have e : (AddMonoidHom.mulRight a).comp (pairing 1 0 0) +
      (AddMonoidHom.mulRight b).comp (pairing 0 1 0) +
      (AddMonoidHom.mulRight c).comp (pairing 0 0 1) = pairing a b c := by
    apply dot_ext
    rintro ⟨⟨g,l⟩,d⟩
    fin_cases l <;> cases d <;> simp [pairing_dot,edgeWeight]
  exact DFunLike.congr_fun e x

theorem detect_graph (x : Z Ends) (h : projectEnds x = x) :
    (∀ a b c, pairing a b c x = 0) ↔ x = 0 := by
  simp_rw [← read_edges]
  rw [← graph_zero]
  constructor
  · intro he
    have e : pairing 1 0 0 x = 0 := congrFun he 0
    have f : pairing 0 1 0 x = 0 := congrFun he 1
    have g : pairing 0 0 1 x = 0 := congrFun he 2
    exact h.symm.trans (by simp [projectEnds,e,f,g])
  · rintro rfl
    funext l
    simp [edges]

theorem closed_build (i : ℕ) (k : ℤ) (x : Rows) :
    Closed i (s^k) (t^k) x ↔ includeMap i k (build i x) = 0 := by
  have h : projectEnds (includeMap i k (build i x)) = includeMap i k (build i x) := by
    simp only [build_eq,map_add,project_roll]
  rw [← detect_graph _ h]
  simp only [build_eq,map_add,pairing_roll,Closed]

def cutData (i : ℕ) (k : ℤ) : CutData i k where
  A := AC i k
  G := GC i k
  inc := inc i k
  deck := deck i k
  read := rows i
  onto p := ⟨build i p,build_balanced i k p,rows_build i p⟩
  detect x h e := by
    have he := reconstruct k x h
    exact he.symm.trans ((congrArg (build i) e).trans (map_zero _))
  equiv g x _ := Prod.ext (read_move k g x 0)
    (Prod.ext (read_move k g x 1) (read_move k g x 2))
  boundary x h := by
    change Closed i (s^k) (t^k) (rows i x) ↔ includeMap i k x = 0
    rw [closed_build,reconstruct k x h]

end
end Presentation428302.NF.Chains.Ribbon

open Presentation428302.NF.Chains in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428302.main) :=
  refute_of_cuts (Ribbon.cutData 2 1) (Ribbon.cutData 5 1) (Ribbon.cutData 5 (-1))
