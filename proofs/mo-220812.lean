import OMAStatements.S_mo_220812
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_220812

namespace OMA.P_mo_220812

instance (D : DworkExtData) : AddCommGroup D.M.G where
  add := D.M.mul
  zero := D.M.one
  neg := D.M.inv
  sub a b := D.M.mul a (D.M.inv b)
  sub_eq_add_neg _ _ := rfl
  nsmul := @nsmulRec D.M.G ⟨D.M.one⟩ ⟨D.M.mul⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec D.M.G ⟨D.M.one⟩ ⟨D.M.mul⟩ ⟨D.M.inv⟩ (@nsmulRec D.M.G ⟨D.M.one⟩ ⟨D.M.mul⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc := D.M.mul_assoc
  add_comm := D.M.mul_comm
  zero_add := D.M.one_mul
  add_zero a := (D.M.mul_comm a D.M.one).trans (D.M.one_mul a)
  neg_add_cancel a := (D.M.mul_comm (D.M.inv a) a).trans (D.M.mul_inv a)

variable {D : DworkExtData}

def f (D : DworkExtData) : D.M.G →+ D.M.G :=
  ⟨⟨D.F, D.F_one⟩, D.F_mul⟩

def s (σ : D.G) : D.M.G →+ D.M.G :=
  ⟨⟨D.act σ, D.act_one σ⟩, D.act_mul σ⟩

def n (D : DworkExtData) : D.M.G →+ D.M.G :=
  ⟨⟨D.norm, D.norm_one⟩, D.norm_mul⟩

def v (D : DworkExtData) : D.M.G →+ ℤ :=
  ⟨⟨D.val, D.val_one⟩, D.val_mul⟩

def d {A : Type*} [AddCommGroup A] (g : A →+ A) : A →+ A where
  toFun x := g x - x
  map_zero' := by rw [map_zero, sub_zero]
  map_add' x y := by change g (x + y) - (x + y) = (g x - x) + (g y - y); rw [map_add]; abel

theorem fixed {x : D.M.G} : d (f D) x = 0 ↔ inL D x :=
  sub_eq_zero

theorem surjUnit {u : D.M.G} (hu : v D u = 0) :
    ∃ c, v D c = 0 ∧ d (f D) c = u := D.frob_unit_surj u hu

theorem commute (σ : D.G) (x : D.M.G) : d (f D) (s σ x) = s σ (d (f D) x) := by
  change f D (s σ x) - s σ x = s σ (f D x - x)
  rw [map_sub, show f D (s σ x) = s σ (f D x) from D.act_comm_F σ x]

theorem commuteD (σ : D.G) (x : D.M.G) :
    d (f D) (d (s σ) x) = d (s σ) (d (f D) x) := by
  change d (f D) (s σ x - x) = s σ (d (f D) x) - d (f D) x
  rw [map_sub, commute]

theorem normD (σ : D.G) (x : D.M.G) : n D (d (s σ) x) = 0 := by
  change n D (s σ x - x) = 0
  rw [map_sub, show n D (s σ x) = n D x from D.norm_act σ x, sub_self]

theorem valD (σ : D.G) (x : D.M.G) : v D (d (s σ) x) = 0 := by
  change v D (s σ x - x) = 0
  rw [map_sub, show v D (s σ x) = v D x from D.act_val σ x, sub_self]

theorem modOfDelta (σ : D.G) (p t u : D.M.G) (hu : v D u = 0)
    (h : d (f D) (p - t) = d (s σ) u) : ModNorm D (n D p) (n D t) := by
  obtain ⟨c, _, hc⟩ := surjUnit hu
  refine ⟨p - t - d (s σ) c, fixed.mp ?_, ?_⟩
  · rw [map_sub, h, commuteD, hc, sub_self]
  · change n D p = n D t + n D (p - t - d (s σ) c)
    rw [map_sub, map_sub, normD, sub_zero]
    abel

end OMA.P_mo_220812

open OMA.P_mo_220812

theorem OMA.solution : type_of% @OMA.S_mo_220812.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D σ p y _ hp hy
    change v D p = 1 at hp
    have hy' : d (f D) y = d (s σ) p := hy.2
    constructor
    · intro q hq h
      change v D q = 1 at hq
      change f D q = s σ q at h
      apply modOfDelta σ q y (q - p)
      · rw [map_sub, hq, hp, sub_self]
      · rw [map_sub, map_sub, hy']
        change (f D q - q) - d (s σ) p = d (s σ) q - d (s σ) p
        rw [h]
        rfl
    · intro q hq h
      change v D q = 1 at hq
      change s σ (f D q) = q at h
      change ModNorm D (n D q) (-n D y)
      rw [← map_neg]
      apply modOfDelta σ q (-y) (p - f D q)
      · rw [map_sub, show v D (f D q) = v D q from D.F_val q, hp, hq, sub_self]
      · rw [map_sub, map_neg, map_sub, hy']
        change (f D q - q) - -d (s σ) p = d (s σ) p - (s σ (f D q) - f D q)
        rw [h]
        abel
  · intro D σ p y _ hp hy
    change v D p = 1 at hp
    have hy' : d (f D) y = d (s σ) p := hy.2
    have hn : n D (d (f D) y) = 0 := by rw [hy', normD]
    refine ⟨⟨?_, fun τ => D.act_norm τ y⟩, ?_, ?_⟩
    · change f D (n D y) = n D y
      change n D (f D y - y) = 0 at hn
      rw [map_sub, ← show f D (n D y) = n D (f D y) from D.norm_comm_F y] at hn
      exact sub_eq_zero.mp hn
    · intro z hz
      have hz' : d (f D) z = d (s σ) p := hz.2
      refine ⟨y - z, fixed.mp ?_, ?_⟩
      · rw [map_sub, hy', hz', sub_self]
      · change n D y = n D z + n D (y - z)
        rw [map_sub]
        abel
    · intro q _ hq
      change v D q = 1 at hq
      obtain ⟨c, _, hc⟩ := surjUnit (show v D (q - p) = 0 by rw [map_sub, hq, hp, sub_self])
      refine ⟨y + d (s σ) c, ⟨?_, ?_⟩, ?_⟩
      · change v D (y + d (s σ) c) = 0
        rw [map_add, valD, add_zero]
        exact hy.1
      · have he : d (f D) (y + d (s σ) c) = d (s σ) q := by
          rw [map_add, hy', commuteD, hc, map_sub]
          abel
        exact he
      · change n D (y + d (s σ) c) = n D y
        rw [map_add, normD, add_zero]
  · intro D σ τ p y z hy hz
    have hy' : d (f D) y = d (s σ) p := hy.2
    have hz' : d (f D) z = d (s τ) p := hz.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change v D (s σ z + y) = 0
      rw [map_add, show v D (s σ z) = v D z from D.act_val σ z]
      rw [show v D z = 0 from hz.1, show v D y = 0 from hy.1, add_zero]
    · have he : d (f D) (s σ z + y) = d (s (D.gmul σ τ)) p := by
        rw [map_add, commute, hz', hy']
        change s σ (s τ p - p) + (s σ p - p) = s (D.gmul σ τ) p - p
        rw [map_sub, show s (D.gmul σ τ) p = s σ (s τ p) from D.act_comp σ τ p]
        abel
      exact he
    · change n D (s σ z + y) = n D y + n D z
      rw [map_add, show n D (s σ z) = n D z from D.norm_act σ z, add_comm]
  · intro D
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      refine ⟨0, map_zero (f D), ?_⟩
      change a = a + n D 0
      rw [map_zero, add_zero]
    · intro a b
      rintro ⟨l, hl, h⟩
      change a = b + n D l at h
      refine ⟨-l, ?_, ?_⟩
      · change f D (-l) = -l
        rw [map_neg, show f D l = l from hl]
      · change b = a + n D (-l)
        rw [map_neg, h]
        abel
    · intro a b c
      rintro ⟨l, hl, h⟩ ⟨k, hk, j⟩
      change a = b + n D l at h
      change b = c + n D k at j
      refine ⟨l + k, ?_, ?_⟩
      · change f D (l + k) = l + k
        rw [map_add, show f D l = l from hl, show f D k = k from hk]
      · change a = c + n D (l + k)
        rw [map_add, h, j]
        abel
    · intro a b c e
      rintro ⟨l, hl, h⟩ ⟨k, hk, j⟩
      change a = b + n D l at h
      change c = e + n D k at j
      refine ⟨l + k, ?_, ?_⟩
      · change f D (l + k) = l + k
        rw [map_add, show f D l = l from hl, show f D k = k from hk]
      · change a + c = (b + e) + n D (l + k)
        rw [map_add, h, j]
        abel
