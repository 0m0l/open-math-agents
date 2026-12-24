import OMAStatements.S_mo_271301
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_271301.Pf
open OMA.S_mo_271301

variable {K : Type*} [CommRing K]

theorem fs_eq : ∀ {n : Nat} (f : Fin n → K), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by rw [finSum, fs_eq, Fin.sum_univ_castSucc]

theorem fsI_eq : ∀ {n : Nat} (f : Fin n → Int), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by rw [finSum, fsI_eq, Fin.sum_univ_castSucc]

theorem consWord_eq {d n : Nat} (a : Fin d) (w : Fin n → Fin d) :
    consWord a w = Fin.cons a w := by
  funext k
  rcases k with ⟨_ | j, hj⟩ <;> rfl

theorem ws_eq (d : Nat) : ∀ (n : Nat) (F : (Fin n → Fin d) → K), wordSum d n F = ∑ w, F w
  | 0, F => by
    simp only [wordSum]
    rw [Fintype.sum_unique]
    congr 1
  | n + 1, F => by
    simp only [wordSum, fs_eq, ws_eq d n, consWord_eq]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin d)) _ _ (fun _ => rfl)

def sg (z : Int) : K := if z % 2 = 0 then 1 else -1

theorem ks_eq (p q : Int) : (koszulSign p q : K) = sg (p * q) := rfl

theorem sg_add (a b : Int) : (sg (a + b) : K) = sg a * sg b := by
  unfold sg
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
  simp [Int.add_emod, ha, hb]

theorem sg_congr {a b : Int} (h : (a : ZMod 2) = b) : (sg a : K) = sg b := by
  unfold sg
  have := (ZMod.intCast_eq_intCast_iff' a b 2).1 h
  simp only [Nat.cast_ofNat] at this
  rw [this]

theorem sg_mul_self (a : Int) : (sg a : K) * sg a = 1 := by
  unfold sg; split_ifs <;> simp

theorem wd_eq {d n : Nat} (deg : Fin d → Int) (w : Fin n → Fin d) :
    wordDeg deg w = ∑ k, deg (w k) := fsI_eq _

theorem pd_eq {d n : Nat} (deg : Fin d → Int) (w : Fin n → Fin d) (r : Nat) (hr : r ≤ n) :
    prefixDeg deg w r hr = ∑ k : Fin r, deg (w ⟨k.val, by omega⟩) := fsI_eq _


def uW {d : Nat} (l n r : Nat) (w : Fin (l + n + r) → Fin d) (c : Fin d) : Fin (l + 1 + r) → Fin d :=
  fun k => if h1 : k.val < l then w ⟨k.val, by omega⟩
      else if h2 : k.val = l then c
      else w ⟨k.val - 1 + n, by omega⟩

def vW {d : Nat} (l n r : Nat) (w : Fin (l + n + r) → Fin d) : Fin n → Fin d :=
  fun k => w ⟨l + k.val, by omega⟩

theorem comp_eq {d : Nat} (deg : Fin d → Int) (l n r : Nat) (f : CoEnd d (l + 1 + r) K)
    (g : CoEnd d n K) (b : Fin d) (w : Fin (l + n + r) → Fin d) :
    coEndComp deg l n r f g b w = ∑ c, sg ((coEndDeg deg b (uW l n r w c) +
      prefixDeg deg w l (by omega)) * coEndDeg deg c (vW l n r w)) *
      f b (uW l n r w c) * g c (vW l n r w) := by
  simp only [coEndComp, fs_eq, ks_eq]; rfl

def ext {d N : Nat} (deg : Fin d → Int) (w : Fin N → Fin d) (j : Int) : Int :=
  if h : 0 ≤ j ∧ j < N then deg (w ⟨j.toNat, by omega⟩) else 0

def bs {d N : Nat} (deg : Fin d → Int) (w : Fin N → Fin d) (a : Int) (m : Nat) : Int :=
  ∑ i ∈ Finset.range m, ext deg w (a + i)

theorem bs_add {d N : Nat} (deg : Fin d → Int) (w : Fin N → Fin d) (a : Int) (m1 m2 : Nat) :
    bs deg w a (m1 + m2) = bs deg w a m1 + bs deg w (a + m1) m2 := by
  unfold bs; rw [Finset.sum_range_add]; push_cast; simp only [add_assoc]

theorem bs_congr {d N M : Nat} (deg : Fin d → Int) (u : Fin N → Fin d) (w : Fin M → Fin d)
    (a a' : Int) (m : Nat) (h : ∀ i : Nat, i < m → ext deg u (a + i) = ext deg w (a' + i)) :
    bs deg u a m = bs deg w a' m :=
  Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.1 hi))

theorem bs_one {d N : Nat} (deg : Fin d → Int) (w : Fin N → Fin d) (a : Nat) (h : a < N) :
    bs deg w a 1 = deg (w ⟨a, h⟩) := by
  simp [bs, ext, h]

theorem wd_bs {d N : Nat} (deg : Fin d → Int) (w : Fin N → Fin d) :
    wordDeg deg w = bs deg w 0 N := by
  rw [wd_eq, bs, Finset.sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [ext, i.isLt]

theorem pd_bs {d N : Nat} (deg : Fin d → Int) (w : Fin N → Fin d) (r : Nat) (hr : r ≤ N) :
    prefixDeg deg w r hr = bs deg w 0 r := by
  rw [pd_eq, bs, Finset.sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : (i : Nat) < N := by omega
  simp [ext, this]

theorem ext_uW {d : Nat} (deg : Fin d → Int) (l n r : Nat) (w : Fin (l + n + r) → Fin d)
    (c : Fin d) (j : Int) : ext deg (uW l n r w c) j =
      if j < l then ext deg w j else if j = l then (if 0 ≤ j then deg c else 0)
      else ext deg w (j - 1 + n) := by
  by_cases h0 : 0 ≤ j
  · lift j to ℕ using h0
    simp only [ext, uW, Int.toNat_natCast, Nat.cast_nonneg, true_and, Nat.cast_lt, Nat.cast_inj]
    split_ifs <;> first | rfl | omega | (congr 2; ext; simp; omega)
  · simp only [ext]
    split_ifs <;> first | rfl | omega

theorem bs_uW_lo {d : Nat} (deg : Fin d → Int) (l n r : Nat) (w : Fin (l + n + r) → Fin d)
    (c : Fin d) (a : Int) (m : Nat) (h : a + m ≤ l) : bs deg (uW l n r w c) a m = bs deg w a m := by
  apply bs_congr; intro i hi
  rw [ext_uW, if_pos (by omega)]

theorem bs_uW_hi {d : Nat} (deg : Fin d → Int) (l n r : Nat) (w : Fin (l + n + r) → Fin d)
    (c : Fin d) (a : Int) (m : Nat) (h : l + 1 ≤ a) :
    bs deg (uW l n r w c) a m = bs deg w (a - 1 + n) m := by
  apply bs_congr; intro i hi
  rw [ext_uW, if_neg (by omega), if_neg (by omega)]; congr 1; ring

theorem bs_uW_mid {d : Nat} (deg : Fin d → Int) (l n r : Nat) (w : Fin (l + n + r) → Fin d)
    (c : Fin d) (a : Int) (h : a = l) : bs deg (uW l n r w c) a 1 = deg c := by
  simp only [bs, Finset.sum_range_one, Nat.cast_zero, add_zero]
  rw [ext_uW, if_neg (by omega), if_pos h, if_pos (by omega)]

theorem bs_vW {d : Nat} (deg : Fin d → Int) (l n r : Nat) (w : Fin (l + n + r) → Fin d)
    (a : Int) (m : Nat) (h : 0 ≤ a ∧ a + m ≤ n) : bs deg (vW l n r w) a m = bs deg w (l + a) m := by
  apply bs_congr; intro i hi
  unfold ext vW
  rw [dif_pos (by omega), dif_pos (by omega)]
  congr 2; ext; simp; omega

theorem bs_cast {d M N : Nat} (deg : Fin d → Int) (h : M = N) (w : Fin M → Fin d) (a : Int) (m : Nat) :
    bs deg (castWord h w) a m = bs deg w a m := by
  subst h; rfl

theorem wd_uW {d : Nat} (deg : Fin d → Int) (l n r : Nat) (w : Fin (l + n + r) → Fin d)
    (c : Fin d) : wordDeg deg (uW l n r w c) = bs deg w 0 l + deg c + bs deg w (l + n) r := by
  rw [wd_bs, bs_add, bs_add, bs_uW_lo _ _ _ _ _ _ 0 l (by omega),
    bs_uW_mid _ _ _ _ _ _ _ (by push_cast; ring), bs_uW_hi _ _ _ _ _ _ _ _ (by push_cast; omega)]
  congr 2; push_cast; ring

theorem wd_vW {d : Nat} (deg : Fin d → Int) (l n r : Nat) (w : Fin (l + n + r) → Fin d) :
    wordDeg deg (vW l n r w) = bs deg w l n := by
  rw [wd_bs, bs_vW _ _ _ _ _ 0 n (by omega)]; simp

theorem sg_eq_of {a b : Int} (h : (a : ZMod 2) = b) : (sg a : K) = sg b := sg_congr h

theorem w1 {d : Nat} (l1 l2 k r2 r1 : Nat) (w : Fin (l1 + (l2 + k + r2) + r1) → Fin d)
    (c c' : Fin d) (h1 : l1 + l2 + 1 + (r2 + r1) = l1 + (l2 + 1 + r2) + r1)
    (h2 : l1 + (l2 + k + r2) + r1 = l1 + l2 + k + (r2 + r1)) :
    uW l1 (l2 + 1 + r2) r1 (castWord h1 (uW (l1 + l2) k (r2 + r1) (castWord h2 w) c')) c =
      uW l1 (l2 + k + r2) r1 w c := by
  funext i
  simp only [uW, castWord, Fin.val_cast]
  split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)

theorem w2 {d : Nat} (l1 l2 k r2 r1 : Nat) (w : Fin (l1 + (l2 + k + r2) + r1) → Fin d)
    (c' : Fin d) (h1 : l1 + l2 + 1 + (r2 + r1) = l1 + (l2 + 1 + r2) + r1)
    (h2 : l1 + (l2 + k + r2) + r1 = l1 + l2 + k + (r2 + r1)) :
    vW l1 (l2 + 1 + r2) r1 (castWord h1 (uW (l1 + l2) k (r2 + r1) (castWord h2 w) c')) =
      uW l2 k r2 (vW l1 (l2 + k + r2) r1 w) c' := by
  funext i
  simp only [uW, vW, castWord, Fin.val_cast]
  split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)

theorem w3 {d : Nat} (l1 l2 k r2 r1 : Nat) (w : Fin (l1 + (l2 + k + r2) + r1) → Fin d)
    (h2 : l1 + (l2 + k + r2) + r1 = l1 + l2 + k + (r2 + r1)) :
    vW (l1 + l2) k (r2 + r1) (castWord h2 w) = vW l2 k r2 (vW l1 (l2 + k + r2) r1 w) := by
  funext i
  simp only [vW, castWord]
  congr 1; ext; simp; omega

theorem conj1 {d : Nat} (deg : Fin d → Int) (l₁ l₂ k r₂ r₁ : Nat) (f : CoEnd d (l₁ + 1 + r₁) K)
    (g : CoEnd d (l₂ + 1 + r₂) K) (h : CoEnd d k K) :
    castCoEnd (by omega)
      (coEndComp deg (l₁ + l₂) k (r₂ + r₁)
        (castCoEnd (by omega) (coEndComp deg l₁ (l₂ + 1 + r₂) r₁ f g)) h) =
    coEndComp deg l₁ (l₂ + k + r₂) r₁ f (coEndComp deg l₂ k r₂ g h) := by
  funext b w
  simp only [castCoEnd, comp_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun c' _ => ?_))
  rw [w1, w2, w3]
  have hs : ∀ (X1 X2 Y1 Y2 : Int), (X1 : ZMod 2) + X2 = Y1 + Y2 → ∀ F G H : K,
      sg X1 * (sg X2 * F * G) * H = sg Y1 * F * (sg Y2 * G * H) := by
    intro X1 X2 Y1 Y2 hX F G H
    have := sg_eq_of (K := K) (a := X1 + X2) (b := Y1 + Y2) (by push_cast; exact hX)
    rw [sg_add, sg_add] at this
    linear_combination (F * G * H) * this
  apply hs
  simp only [coEndDeg, wd_uW, wd_vW, pd_bs, bs_cast]
  simp (disch := first | omega | (push_cast; omega) | (simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]; omega)) only [bs_uW_lo, bs_vW, bs_cast, bs_add, bs_uW_mid, bs_uW_hi]
  push_cast
  ring_nf
  try reduce_mod_char


theorem sg_hs (X1 X2 Y1 Y2 : Int) (hX : (X1 : ZMod 2) + X2 = Y1 + Y2) :
    (sg X1 : K) * sg X2 = sg Y1 * sg Y2 := by
  have := sg_eq_of (K := K) (a := X1 + X2) (b := Y1 + Y2) (by push_cast; exact hX)
  rwa [sg_add, sg_add] at this

theorem close3 {X1 X2 Z Y1 Y2 : Int} (F G H : K) (hX : (X1 : ZMod 2) + X2 = Z + Y1 + Y2) :
    sg X1 * (sg X2 * F * G) * H = sg Z * (sg Y1 * (sg Y2 * F * H) * G) := by
  have := sg_eq_of (K := K) (a := X1 + X2) (b := Z + Y1 + Y2) (by push_cast; exact hX)
  rw [sg_add, sg_add, sg_add] at this
  linear_combination (F * G * H) * this

theorem conj2 {d : Nat} (deg : Fin d → Int) (l n mid k r : Nat) (dg dh : Int)
    (f : CoEnd d (l + 1 + mid + 1 + r) K) (g : CoEnd d n K) (h : CoEnd d k K)
    (hg : IsHomCoEnd deg dg g) (hh : IsHomCoEnd deg dh h) (b : Fin d) (w) :
    coEndComp deg (l + n + mid) k r
      (castCoEnd (by omega) (coEndComp deg l n (mid + 1 + r)
        (castCoEnd (by omega) f) g)) h b w =
    koszulSign dg dh *
      castCoEnd (by omega)
        (coEndComp deg l n (mid + k + r)
          (castCoEnd (by omega) (coEndComp deg (l + 1 + mid) k r f h)) g) b w := by
  simp only [castCoEnd, comp_eq, Finset.mul_sum, Finset.sum_mul, ks_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun c' _ => ?_))
  have e1 : castWord (by omega) (uW l n (mid + 1 + r)
      (castWord (show l + n + mid + 1 + r = l + n + (mid + 1 + r) by omega)
        (uW (l + n + mid) k r w c')) c) =
      uW (l + 1 + mid) k r (castWord (show l + 1 + (mid + k + r) = l + 1 + mid + k + r by omega)
        (uW l n (mid + k + r) (castWord (show l + n + mid + k + r = l + n + (mid + k + r) by omega) w) c)) c' := by
    funext i
    simp only [uW, castWord, Fin.val_cast]
    split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)
  have e2 : vW l n (mid + 1 + r)
      (castWord (show l + n + mid + 1 + r = l + n + (mid + 1 + r) by omega)
        (uW (l + n + mid) k r w c')) =
      vW l n (mid + k + r) (castWord (show l + n + mid + k + r = l + n + (mid + k + r) by omega) w) := by
    funext i
    simp only [uW, vW, castWord, Fin.val_cast]
    split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)
  have e3 : vW (l + n + mid) k r w =
      vW (l + 1 + mid) k r (castWord (show l + 1 + (mid + k + r) = l + 1 + mid + k + r by omega)
        (uW l n (mid + k + r) (castWord (show l + n + mid + k + r = l + n + (mid + k + r) by omega) w) c)) := by
    funext i
    simp only [uW, vW, castWord, Fin.val_cast]
    split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)
  rw [e1, e2, e3]
  set G := g c (vW l n (mid + k + r) (castWord (show l + n + mid + k + r = l + n + (mid + k + r) by omega) w)) with hG
  set H := h c' (vW (l + 1 + mid) k r (castWord (show l + 1 + (mid + k + r) = l + 1 + mid + k + r by omega)
        (uW l n (mid + k + r) (castWord (show l + n + mid + k + r = l + n + (mid + k + r) by omega) w) c))) with hH
  by_cases hG0 : G = 0
  · rw [hG0]; ring
  by_cases hH0 : H = 0
  · rw [hH0]; ring
  have dgE := by_contra (fun hne => hG0 (hg _ _ hne))
  have dhE := by_contra (fun hne => hH0 (hh _ _ hne))
  rw [← dgE, ← dhE]
  apply close3
  simp only [coEndDeg, wd_uW, wd_vW, pd_bs, bs_cast]
  simp (disch := first | omega | (push_cast; omega) | (simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]; omega)) only [bs_uW_lo, bs_vW, bs_cast, bs_add, bs_uW_mid, bs_uW_hi]
  push_cast
  ring_nf
  try reduce_mod_char


theorem uW_at {d : Nat} (l n r : Nat) (w : Fin (l + n + r) → Fin d) (c : Fin d) :
    uW l n r w c ⟨l, by omega⟩ = c := by simp [uW]

theorem sg_zero : (sg 0 : K) = 1 := by simp [sg]

theorem conj3 {d : Nat} (deg : Fin d → Int) (n : Nat) (f : CoEnd d n K) :
    castCoEnd (by omega) (coEndComp deg 0 n 0 (coEndUnit d K) f) = f := by
  funext b w
  simp only [castCoEnd, comp_eq, coEndUnit]
  have hu : ∀ c, uW 0 n 0 (castWord (show n = 0 + n + 0 by omega) w) c 0 = c := fun c => uW_at 0 n 0 _ c
  simp only [hu]
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
  have hv : vW 0 n 0 (castWord (show n = 0 + n + 0 by omega) w) = w := by
    funext i; simp only [vW, castWord]; congr 1; ext; simp
  rw [hv]
  have h0 : coEndDeg deg b (uW 0 n 0 (castWord (show n = 0 + n + 0 by omega) w) b) = 0 := by
    rw [coEndDeg, wd_uW]; simp [bs]
  rw [h0, pd_bs]; simp [bs, sg_zero]

theorem conj4 {d : Nat} (deg : Fin d → Int) (l r : Nat) (f : CoEnd d (l + 1 + r) K) :
    coEndComp deg l 1 r f (coEndUnit d K) = f := by
  funext b w
  simp only [comp_eq, coEndUnit]
  have hv : ∀ c, (vW l 1 r w 0 = c) ↔ c = w ⟨l, by omega⟩ := by
    intro c; simp only [vW, Fin.val_zero, Nat.add_zero]; exact eq_comm
  simp only [hv]
  rw [Finset.sum_eq_single (w ⟨l, by omega⟩) (fun c _ hc => by simp [hc]) (by simp)]
  have hu : uW l 1 r w (w ⟨l, by omega⟩) = w := by
    funext i; simp only [uW]
    split_ifs <;> first | rfl | (congr 1; ext; simp; omega) | (congr 1; ext; simp; omega)
  have h0 : coEndDeg deg (w ⟨l, by omega⟩) (vW l 1 r w) = 0 := by
    rw [coEndDeg, wd_eq]; simp [vW]
  rw [hu, h0]; simp [sg_zero]


def insW {d : Nat} (l n r : Nat) (u : Fin (l + 1 + r) → Fin d) (v : Fin n → Fin d) :
    Fin (l + n + r) → Fin d := fun k =>
  if h : k.val < l then u ⟨k.val, by omega⟩
  else if h2 : k.val < l + n then v ⟨k.val - l, by omega⟩
  else u ⟨k.val - n + 1, by omega⟩

def cocompF {d : Nat} (deg : Fin d → Int) (l n r : Nat) (phi : EndC d (l + n + r) K) :
    EndCTensor d (l + 1 + r) n K := fun u b v c =>
  if u ⟨l, by omega⟩ = c then
    sg (deg c) * sg (bs deg u 0 l * coEndDeg deg c v) * phi (insW l n r u v) b
  else 0

theorem insW_uW {d : Nat} (l n r : Nat) (w : Fin (l + n + r) → Fin d) (c : Fin d) :
    insW l n r (uW l n r w c) (vW l n r w) = w := by
  funext i; simp only [insW, uW, vW]
  split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)

theorem uW_insW {d : Nat} (l n r : Nat) (u : Fin (l + 1 + r) → Fin d) (v : Fin n → Fin d) :
    uW l n r (insW l n r u v) (u ⟨l, by omega⟩) = u := by
  funext i; simp only [insW, uW]
  split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)

theorem vW_insW {d : Nat} (l n r : Nat) (u : Fin (l + 1 + r) → Fin d) (v : Fin n → Fin d) :
    vW l n r (insW l n r u v) = v := by
  funext i; simp only [insW, vW]
  rw [dif_neg (by omega), dif_pos (by omega)]; congr 1; ext; simp

def wcEquiv {d : Nat} (l n r : Nat) :
    (Fin (l + n + r) → Fin d) × Fin d ≃ (Fin (l + 1 + r) → Fin d) × (Fin n → Fin d) where
  toFun p := (uW l n r p.1 p.2, vW l n r p.1)
  invFun q := (insW l n r q.1 q.2, q.1 ⟨l, by omega⟩)
  left_inv p := by
    simp only [insW_uW, uW_at]
  right_inv q := by
    simp only [uW_insW, vW_insW]

theorem ksE (p q : Int) : (koszulSign p q : K) = sg (p * q) := rfl

theorem close_pair {A X B C D E : Int} (P F G : K) (h : (X : ZMod 2) = B + C + D + E) :
    sg A * P * (sg X * F * G) = sg B * sg A * sg C * (sg D * sg E * P) * F * G := by
  have := sg_eq_of (K := K) (a := X) (b := B + C + D + E) (by push_cast; exact h)
  rw [sg_add, sg_add, sg_add] at this
  rw [this]; ring

theorem pairing {d : Nat} (deg : Fin d → Int) (l n r : Nat) (phi : EndC d (l + n + r) K)
    (f : CoEnd d (l + 1 + r) K) (g : CoEnd d n K) :
    tensorStrPairing deg (cocompF deg l n r phi) f g = strPairing deg phi (coEndComp deg l n r f g) := by
  simp only [tensorStrPairing, strPairing, ws_eq, fs_eq, comp_eq, cocompF, ksE]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  conv_lhs => enter [2, u]; rw [Finset.sum_comm]
  conv_lhs => rw [← Fintype.sum_prod_type']
  conv_rhs => enter [2, w]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  conv_rhs => rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (wcEquiv l n r) _ _ (fun p => ?_)).symm
  simp only [wcEquiv, Equiv.coe_fn_mk, uW_at, insW_uW]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  apply close_pair
  simp only [coEndDeg, endCDeg, wd_uW, wd_vW, pd_bs]
  simp (disch := first | omega | (push_cast; omega)) only [bs_uW_lo]
  push_cast
  ring_nf
  try reduce_mod_char


theorem tsp_delta {d m n : Nat} (deg : Fin d → Int) (T : EndCTensor d m n K) (u : Fin m → Fin d)
    (b : Fin d) (v : Fin n → Fin d) (c : Fin d) :
    tensorStrPairing deg T (fun b' u' => if u' = u then (if b' = b then 1 else 0) else 0)
      (fun c' v' => if v' = v then (if c' = c then 1 else 0) else 0) =
    sg (endCDeg deg v c * coEndDeg deg b u) * sg (deg b * 1) * sg (deg c * 1) * T u b v c := by
  simp only [tensorStrPairing, ws_eq, fs_eq, ksE]
  simp [mul_ite, Finset.sum_ite_irrel, Finset.sum_ite_eq']

theorem uniq {d m n : Nat} (deg : Fin d → Int) (T T' : EndCTensor d m n K)
    (h : ∀ f g, tensorStrPairing deg T f g = tensorStrPairing deg T' f g) : T = T' := by
  funext u b v c
  have := h (fun b' u' => if u' = u then (if b' = b then 1 else 0) else 0)
      (fun c' v' => if v' = v then (if c' = c then 1 else 0) else 0)
  rw [tsp_delta, tsp_delta] at this
  have s1 := sg_mul_self (K := K) (deg c * 1)
  have s2 := sg_mul_self (K := K) (deg b * 1)
  have s3 := sg_mul_self (K := K) (endCDeg deg v c * coEndDeg deg b u)
  set A := (sg (endCDeg deg v c * coEndDeg deg b u) : K)
  set B := (sg (deg b * 1) : K)
  set C := (sg (deg c * 1) : K)
  linear_combination (A * B * C) * this - (T u b v c - T' u b v c) * (s3 + A * A * s2 + A * A * B * B * s1)


theorem cocomp_uniq {d : Nat} (deg : Fin d → Int)
    (cocomp' : ∀ l n r, EndC d (l + n + r) K → EndCTensor d (l + 1 + r) n K)
    (h : ∀ l n r phi f g, tensorStrPairing deg (cocomp' l n r phi) f g =
      strPairing deg phi (coEndComp deg l n r f g)) :
    cocomp' = fun l n r phi => cocompF deg l n r phi := by
  funext l n r phi
  apply uniq deg
  intro f g
  rw [h, pairing]

theorem bs_one_deg {N : Nat} (w : Fin N → Fin 1) (a : Int) (m : Nat) (h0 : 0 ≤ a) (h : a + m ≤ N) :
    bs (suspensionComplex K).deg w a m = m := by
  unfold bs
  rw [Finset.sum_congr rfl (g := fun _ => (1 : Int))]
  · simp
  intro i hi
  have := Finset.mem_range.1 hi
  simp only [ext]
  rw [dif_pos (by omega)]; rfl

theorem susp_part :
      (∀ (cocomp : ∀ l n r, EndC 1 (l + n + r) K → EndCTensor 1 (l + 1 + r) n K)
         (counit : EndC 1 1 K → K),
        (∀ l n r phi f g,
          tensorStrPairing (suspensionComplex K).deg (cocomp l n r phi) f g =
          strPairing (suspensionComplex K).deg phi
            (coEndComp (suspensionComplex K).deg l n r f g)) →
        (∀ phi, counit phi = strPairing (suspensionComplex K).deg phi (coEndUnit 1 K)) →
        (∀ l n r u b v c,
          cocomp l n r (suspensionBasis (l + n + r)) u b v c =
          koszulSign (1 + ((n : Int) - 1) * (l : Int)) 1) ∧
        counit (suspensionBasis 1) = -1 ∧
        ((2 : K) ≠ 0 →
          cocomp 0 2 1 (suspensionBasis 3) (fun _ => 0) 0 (fun _ => 0) 0 ≠
          cocomp 1 2 0 (suspensionBasis 3) (fun _ => 0) 0 (fun _ => 0) 0)) := by
  intro cocomp counit hc hu
  have hcc := cocomp_uniq _ cocomp hc
  subst hcc
  have val : ∀ l n r u b v c, cocompF (suspensionComplex K).deg l n r
      (suspensionBasis (l + n + r)) u b v c = (koszulSign (1 + ((n : Int) - 1) * (l : Int)) 1 : K) := by
    intro l n r u b v c
    have hc1 : u ⟨l, by omega⟩ = c := Subsingleton.elim _ _
    simp only [cocompF, hc1, if_true, suspensionBasis, mul_one, ksE, coEndDeg, wd_bs]
    rw [bs_one_deg u 0 l le_rfl (by omega), bs_one_deg v 0 n le_rfl (by omega)]
    rw [← sg_add]
    apply sg_eq_of
    simp only [suspensionComplex]
    push_cast; ring
  refine ⟨fun l n r u b v c => val l n r u b v c, ?_, ?_⟩
  · rw [hu]
    simp [strPairing, ws_eq, fs_eq, coEndUnit, suspensionComplex, suspensionBasis, ksE, sg]
  · intro h2 he
    beta_reduce at he
    rw [val, val] at he
    simp only [ksE, sg] at he
    norm_num at he
    apply h2
    linear_combination -he


theorem ext_insW {d : Nat} (deg : Fin d → Int) (l n r : Nat) (u : Fin (l + 1 + r) → Fin d)
    (v : Fin n → Fin d) (j : Int) : ext deg (insW l n r u v) j =
      if j < l then ext deg u j else if j < l + n then ext deg v (j - l)
      else ext deg u (j - n + 1) := by
  by_cases h0 : 0 ≤ j
  · lift j to ℕ using h0
    simp only [ext, insW, Int.toNat_natCast, Nat.cast_nonneg, true_and, Nat.cast_lt]
    split_ifs <;> first | rfl | omega | (congr 2; ext; simp <;> omega)
  · simp only [ext]
    split_ifs <;> first | rfl | omega

theorem bs_insW_lo {d : Nat} (deg : Fin d → Int) (l n r : Nat) (u : Fin (l + 1 + r) → Fin d)
    (v : Fin n → Fin d) (a : Int) (m : Nat) (h : a + m ≤ l) :
    bs deg (insW l n r u v) a m = bs deg u a m := by
  apply bs_congr; intro i hi
  rw [ext_insW, if_pos (by omega)]

theorem bs_insW_mid {d : Nat} (deg : Fin d → Int) (l n r : Nat) (u : Fin (l + 1 + r) → Fin d)
    (v : Fin n → Fin d) (a : Int) (m : Nat) (h : l ≤ a ∧ a + m ≤ l + n) :
    bs deg (insW l n r u v) a m = bs deg v (a - l) m := by
  apply bs_congr; intro i hi
  rw [ext_insW, if_neg (by omega), if_pos (by omega)]; congr 1; ring

theorem bs_insW_hi {d : Nat} (deg : Fin d → Int) (l n r : Nat) (u : Fin (l + 1 + r) → Fin d)
    (v : Fin n → Fin d) (a : Int) (m : Nat) (h : l + n ≤ a) :
    bs deg (insW l n r u v) a m = bs deg u (a - n + 1) m := by
  apply bs_congr; intro i hi
  rw [ext_insW, if_neg (by omega), if_neg (by omega)]; congr 1; ring

theorem bs_pt {d N : Nat} (deg : Fin d → Int) (w : Fin N → Fin d) (a : Nat) (h : a < N) :
    bs deg w (a : Int) 1 = deg (w ⟨a, h⟩) := by
  simp [bs, ext, h]

theorem castWord_apply {d M N : Nat} (h : M = N) (w : Fin M → Fin d) (i : Fin N) :
    castWord h w i = w ⟨i.val, by omega⟩ := rfl


theorem close_co {A B C D E F : Int} (P : K) (h : (B : ZMod 2) + D = E + F) :
    sg A * sg B * (sg C * sg D * P) = sg C * sg E * (sg A * sg F * P) := by
  have := sg_eq_of (K := K) (a := B + D) (b := E + F) (by push_cast; exact h)
  rw [sg_add, sg_add] at this
  linear_combination (sg A * sg C * P) * this

theorem coassoc {d : Nat} (deg : Fin d → Int) (l₁ l₂ k r₂ r₁ : Nat)
    (phi : EndC d (l₁ + (l₂ + k + r₂) + r₁) K) (u : Fin (l₁ + 1 + r₁) → Fin d) (b : Fin d)
    (v : Fin (l₂ + 1 + r₂) → Fin d) (c : Fin d) (w : Fin k → Fin d) (e : Fin d) :
    (let step1 := cocompF deg (l₁ + l₂) k (r₂ + r₁) (castEndC (by omega) phi)
     cocompF deg l₁ (l₂ + 1 + r₂) r₁ (castEndC (by omega) (fun x y => step1 x y w e)) u b v c) =
    (let step1 := cocompF deg l₁ (l₂ + k + r₂) r₁ phi
     cocompF deg l₂ k r₂ (fun x y => step1 u b x y) v c w e) := by
  simp only [cocompF, castEndC]
  have hx : castWord (show l₁ + (l₂ + 1 + r₂) + r₁ = l₁ + l₂ + 1 + (r₂ + r₁) by omega)
      (insW l₁ (l₂ + 1 + r₂) r₁ u v) ⟨l₁ + l₂, by omega⟩ = v ⟨l₂, by omega⟩ := by
    simp only [castWord, insW]
    rw [dif_neg (by first | omega | (simp; omega) | simp),
      dif_pos (by first | omega | (simp; omega) | simp)]
    congr 1; ext; simp
  have hw : castWord (show l₁ + (l₂ + k + r₂) + r₁ = l₁ + l₂ + k + (r₂ + r₁) by omega).symm
      (insW (l₁ + l₂) k (r₂ + r₁) (castWord (show l₁ + (l₂ + 1 + r₂) + r₁ = l₁ + l₂ + 1 + (r₂ + r₁) by omega)
        (insW l₁ (l₂ + 1 + r₂) r₁ u v)) w) = insW l₁ (l₂ + k + r₂) r₁ u (insW l₂ k r₂ v w) := by
    funext i
    simp only [castWord, insW, Fin.val_cast]
    split_ifs <;> first | rfl | omega | (congr 1; ext; simp <;> omega)
  rw [hx]
  by_cases hc : u ⟨l₁, by omega⟩ = c
  · by_cases he : v ⟨l₂, by omega⟩ = e
    · simp only [hc, he, if_true]
      rw [hw]
      apply close_co
      simp only [coEndDeg, wd_bs, bs_cast]
      simp (disch := first | omega | (push_cast; omega)) only [bs_add, bs_insW_lo, bs_insW_mid,
        bs_insW_hi]
      simp only [zero_add]
      rw [bs_pt _ v l₂ (by omega), he]
      push_cast
      ring_nf
      try reduce_mod_char
    · simp [he]
  · simp [hc]


theorem close_cpar {A B C D E F G : Int} {X Y : Fin N → Fin d} (P : EndC d N K) (b : Fin d)
    (hXY : X = Y) (h : (B : ZMod 2) + D = E + F + G) :
    sg A * sg B * (sg C * sg D * P X b) = sg E * (sg C * sg F * (sg A * sg G * P Y b)) := by
  subst hXY
  have := sg_eq_of (K := K) (a := B + D) (b := E + F + G) (by push_cast; exact h)
  rw [sg_add, sg_add, sg_add] at this
  linear_combination (sg A * sg C * P X b) * this

theorem cpar {d : Nat} (deg : Fin d → Int) (l n mid k r : Nat)
    (phi : EndC d (l + n + mid + k + r) K) (u : Fin (l + 1 + mid + 1 + r) → Fin d) (b : Fin d)
    (v : Fin n → Fin d) (c : Fin d) (w : Fin k → Fin d) (e : Fin d) :
    (let step1 := cocompF deg (l + n + mid) k r phi
     cocompF deg l n (mid + 1 + r)
       (castEndC (by omega) (fun x y => step1 x y w e)) (castWord (by omega) u) b v c) =
    koszulSign (endCDeg deg v c) (endCDeg deg w e) *
      (let step1 := cocompF deg l n (mid + k + r) (castEndC (by omega) phi)
       cocompF deg (l + 1 + mid) k r
         (castEndC (by omega) (fun x y => step1 x y v c)) u b w e) := by
  simp only [cocompF, castEndC, ksE]
  have h1 : ∀ (h : l + 1 + mid + 1 + r = l + 1 + (mid + 1 + r)),
      castWord h u ⟨l, by omega⟩ = u ⟨l, by omega⟩ := fun _ => rfl
  have h2 : ∀ (h : l + n + (mid + 1 + r) = l + n + mid + 1 + r)
      (h' : l + 1 + mid + 1 + r = l + 1 + (mid + 1 + r)),
      castWord h (insW l n (mid + 1 + r) (castWord h' u) v) ⟨l + n + mid, by omega⟩ =
        u ⟨l + 1 + mid, by omega⟩ := by
    intro h h'
    simp only [castWord, insW]
    rw [dif_neg (by first | omega | (simp; omega) | simp),
      dif_neg (by first | omega | (simp; omega) | simp)]
    congr 1; ext; simp; omega
  have h3 : ∀ (h : l + 1 + mid + k + r = l + 1 + (mid + k + r)),
      castWord h (insW (l + 1 + mid) k r u w) ⟨l, by omega⟩ = u ⟨l, by omega⟩ := by
    intro h
    simp only [castWord, insW]
    rw [dif_pos (by first | omega | (simp; omega) | simp)]
    rfl
  have hw : ∀ (h : l + n + (mid + 1 + r) = l + n + mid + 1 + r)
      (h' : l + 1 + mid + 1 + r = l + 1 + (mid + 1 + r))
      (h'' : l + n + (mid + k + r) = l + n + mid + k + r)
      (h''' : l + 1 + mid + k + r = l + 1 + (mid + k + r)),
      insW (l + n + mid) k r (castWord h (insW l n (mid + 1 + r) (castWord h' u) v)) w =
        castWord h'' (insW l n (mid + k + r) (castWord h''' (insW (l + 1 + mid) k r u w)) v) := by
    intro h h' h'' h'''
    funext i
    simp only [castWord, insW, Fin.val_cast]
    split_ifs <;> first | rfl | omega | (congr 1; ext; simp <;> omega)
  simp only [h1, h2, h3]
  by_cases hc : u ⟨l, by omega⟩ = c
  · by_cases he : u ⟨l + 1 + mid, by omega⟩ = e
    · simp only [hc, he, if_true]
      apply close_cpar
      · funext i
        simp only [castWord, insW, Fin.val_cast]
        split_ifs <;> first | rfl | omega | (congr 1; ext; simp <;> omega)
      simp only [coEndDeg, endCDeg, wd_bs, bs_cast]
      simp (disch := first | omega | (push_cast; omega)) only [bs_add, bs_insW_lo, bs_insW_mid,
        bs_insW_hi, bs_cast]
      simp only [zero_add]
      rw [bs_pt _ u l (by omega), hc]
      push_cast
      ring_nf
      try reduce_mod_char
    · simp [he]
  · simp [hc]


theorem sum_word1 {d : Nat} (F : (Fin 1 → Fin d) → K) : ∑ x, F x = ∑ a, F (fun _ => a) :=
  (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ (fun x => by
    congr 1; funext i; rw [Subsingleton.elim i default]; rfl))

theorem counit1 {d : Nat} (deg : Fin d → Int) (n : Nat) (phi : EndC d n K) (w : Fin n → Fin d)
    (b : Fin d) :
    strPairing deg (fun u a => cocompF deg 0 n 0 (castEndC (by omega) phi) u a w b)
      (coEndUnit d K) = phi w b := by
  simp only [strPairing, ws_eq, fs_eq, coEndUnit, cocompF, castEndC, ksE]
  rw [sum_word1]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single b (fun a _ ha => by simp [ha]) (by simp)]
  simp only [if_true]
  have hw : castWord (show 0 + n + 0 = n by omega).symm.symm (insW 0 n 0 (fun _ => b) w) = w := by
    funext i; simp only [castWord, insW]
    split_ifs <;> first | rfl | omega | simp_all | (congr 1; ext; simp <;> omega)
  rw [hw]
  have h0 : bs deg (fun _ : Fin 1 => b) 0 0 = 0 := by simp [bs]
  rw [h0, zero_mul, sg_zero, mul_one, ← mul_assoc, sg_mul_self, one_mul]

theorem counit2 {d : Nat} (deg : Fin d → Int) (l r : Nat) (phi : EndC d (l + 1 + r) K)
    (u : Fin (l + 1 + r) → Fin d) (b : Fin d) :
    strPairing deg (fun v c => cocompF deg l 1 r phi u b v c) (coEndUnit d K) = phi u b := by
  simp only [strPairing, ws_eq, fs_eq, coEndUnit, cocompF, ksE]
  rw [sum_word1]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hw : insW l 1 r u (fun _ => u ⟨l, by omega⟩) = u := by
    funext i; simp only [insW]
    split_ifs <;> first | rfl | omega | (congr 1; ext; simp <;> omega)
  have h0 : coEndDeg deg (u ⟨l, by omega⟩) (fun _ : Fin 1 => u ⟨l, by omega⟩) = 0 := by
    simp [coEndDeg, wd_eq]
  rw [hw, h0, mul_zero, sg_zero, mul_one, ← mul_assoc, sg_mul_self, one_mul]


theorem pd_upd {d n : Nat} (deg : Fin d → Int) (w : Fin n → Fin d) (r : Fin n) (x : Fin d) (h) :
    prefixDeg deg (updateWord w r x) r.val h = prefixDeg deg w r.val h := by
  rw [pd_eq, pd_eq]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [updateWord]
  rw [if_neg]; intro he; have := congrArg Fin.val he; simp at this; omega

theorem upd_upd {d n : Nat} (w : Fin n → Fin d) (r : Fin n) (x : Fin d) :
    updateWord (updateWord w r x) r (w r) = w := by
  funext k; simp only [updateWord]; split_ifs with h <;> simp [h]

theorem upd_at {d n : Nat} (w : Fin n → Fin d) (r : Fin n) (x : Fin d) :
    updateWord w r x r = x := by simp [updateWord]

def updEquiv {d n : Nat} (r : Fin n) : (Fin n → Fin d) × Fin d ≃ (Fin n → Fin d) × Fin d where
  toFun p := (updateWord p.1 r p.2, p.1 r)
  invFun p := (updateWord p.1 r p.2, p.1 r)
  left_inv p := by simp [upd_upd, upd_at]
  right_inv p := by simp [upd_upd, upd_at]

theorem conj6 {d : Nat} (V : FinChainComplex d K) (n : Nat) (dp : Int) (phi : EndC d n K)
    (f : CoEnd d n K) (hphi : IsHomEndC V.deg dp phi) :
    strPairing V.deg (diffEndC V n phi) f =
      -(koszulSign dp 1) * strPairing V.deg phi (diffCoEnd V n f) := by
  simp only [strPairing, diffEndC, diffCoEnd, ws_eq, fs_eq, ksE]
  have TA : ∑ w, ∑ b, sg (V.deg b * 1) * (∑ x, V.diff b x * phi w x) * f b w =
      sg (dp * 1) * ∑ w, ∑ b, sg (V.deg b * 1) * phi w b *
        (∑ x, sg (coEndDeg V.deg x w * 1) * V.diff x b * f x w) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [mul_one]
    by_cases hD : V.diff b x = 0
    · simp [hD]
    by_cases hP : phi w x = 0
    · simp [hP]
    have e1 := V.diff_deg x b hD
    have e2 : endCDeg V.deg w x = dp := by_contra (fun hne => hP (hphi w x hne))
    have key : (sg (V.deg b) : K) = sg dp * (sg (V.deg x) * sg (coEndDeg V.deg b w)) := by
      rw [← sg_add, ← sg_add]; apply sg_eq_of
      simp only [coEndDeg, endCDeg] at e2 ⊢
      rw [← e2, e1]; push_cast; ring_nf; try reduce_mod_char
    rw [key]; ring
  have TB : ∑ w, ∑ b, sg (V.deg b * 1) * (∑ r : Fin n, sg (prefixDeg V.deg w r.val (by omega) * 1) *
      ∑ x, sg (endCDeg V.deg (updateWord w r x) b * 1) * V.diff x (w r) * phi (updateWord w r x) b) *
        f b w =
      sg (dp * 1) * ∑ w, ∑ b, sg (V.deg b * 1) * phi w b *
        (∑ r : Fin n, sg (prefixDeg V.deg w r.val (by omega) * 1) *
          ∑ x, V.diff (w r) x * f b (updateWord w r x)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]; enter [2, b]; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]; enter [2, b]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun r _ => ?_))
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (updEquiv r) _ _ (fun p => ?_)
    simp only [updEquiv, Equiv.coe_fn_mk, upd_upd, upd_at, pd_upd]
    simp only [mul_one]
    by_cases hP : phi (updateWord p.1 r p.2) b = 0
    · simp [hP]
    have e2 : endCDeg V.deg (updateWord p.1 r p.2) b = dp := by_contra (fun hne => hP (hphi _ b hne))
    rw [e2]; ring
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [TA, TB]; ring


theorem ext_upd {d N : Nat} (deg : Fin d → Int) (w : Fin N → Fin d) (q : Fin N) (x : Fin d)
    (j : Int) : ext deg (updateWord w q x) j = if j = q.val then deg x else ext deg w j := by
  by_cases h0 : 0 ≤ j
  · lift j to ℕ using h0
    by_cases h1 : j < N
    · by_cases h2 : j = q.val
      · have : (⟨j, h1⟩ : Fin N) = q := Fin.ext h2
        simp [ext, updateWord, h1, this, h2]
      · have : (⟨j, h1⟩ : Fin N) ≠ q := fun h => h2 (congrArg Fin.val h)
        simp [ext, updateWord, h1, this, h2]
    · have h2 : j ≠ q.val := by omega
      simp [ext, h1, h2]
  · rw [if_neg (by omega)]
    simp [ext, h0]

theorem bs_upd_in {d N : Nat} (deg : Fin d → Int) (w : Fin N → Fin d) (q : Fin N) (x : Fin d)
    (a : Int) (m : Nat) (h : a ≤ q.val ∧ (q.val : Int) < a + m) :
    bs deg (updateWord w q x) a m = bs deg w a m + deg x - deg (w q) := by
  unfold bs
  have hq : ((q.val : Int) - a).toNat < m := by omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hq),
    ← Finset.add_sum_erase (Finset.range m) (fun i => ext deg w (a + i)) (Finset.mem_range.2 hq)]
  have e1 : a + (((q.val : Int) - a).toNat : Nat) = q.val := by omega
  rw [e1, ext_upd, if_pos rfl]
  have : ext deg w q.val = deg (w q) := by simp [ext]
  rw [this]
  have hs : ∑ i ∈ (Finset.range m).erase ((q.val : Int) - a).toNat, ext deg (updateWord w q x) (a + i) =
      ∑ i ∈ (Finset.range m).erase ((q.val : Int) - a).toNat, ext deg w (a + i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [ext_upd, if_neg]
    have := Finset.ne_of_mem_erase hi
    omega
  rw [hs]; ring

theorem bs_upd_out {d N : Nat} (deg : Fin d → Int) (w : Fin N → Fin d) (q : Fin N) (x : Fin d)
    (a : Int) (m : Nat) (h : (q.val : Int) < a ∨ a + m ≤ q.val) :
    bs deg (updateWord w q x) a m = bs deg w a m := by
  apply bs_congr; intro i hi
  rw [ext_upd, if_neg (by omega)]

theorem sum_split3 {l n r : Nat} (F : Fin (l + n + r) → K) :
    ∑ q, F q = ∑ i : Fin l, F ⟨i.val, by omega⟩ + ∑ i : Fin n, F ⟨l + i.val, by omega⟩ +
      ∑ i : Fin r, F ⟨l + n + i.val, by omega⟩ := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  rfl

theorem sum_split1 {l r : Nat} (F : Fin (l + 1 + r) → K) :
    ∑ q, F q = ∑ i : Fin l, F ⟨i.val, by omega⟩ + F ⟨l, by omega⟩ +
      ∑ i : Fin r, F ⟨l + 1 + i.val, by omega⟩ := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.sum_univ_one]
  rfl

theorem combL {s g f lo lm hi last mid last2 : Fin d → K} {sdf Llo Lmid Lhi Llast : K}
    (h1 : Llo = ∑ c, s c * lo c * g c) (h2 : Lhi = ∑ c, s c * hi c * g c)
    (h3 : Lmid = sdf * ∑ c, s c * f c * mid c) (h4 : Llast = ∑ c, s c * last c * g c)
    (h5 : ∑ c, s c * lm c * g c = sdf * ∑ c, s c * f c * last2 c) :
    Llo + Lmid + Lhi - Llast = ∑ c, s c * ((lo c + lm c + hi c) - last c) * g c +
      sdf * ∑ c, s c * f c * (mid c - last2 c) := by
  rw [h1, h2, h3, h4]
  have e1 : ∑ c, s c * ((lo c + lm c + hi c) - last c) * g c =
      ∑ c, s c * lo c * g c + ∑ c, s c * lm c * g c + ∑ c, s c * hi c * g c -
        ∑ c, s c * last c * g c := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_); ring
  have e2 : ∑ c, s c * f c * (mid c - last2 c) =
      ∑ c, s c * f c * mid c - ∑ c, s c * f c * last2 c := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_); ring
  rw [e1, e2, h5]; ring

theorem closeL1 {a1 a2 b1 b2 : Int} (D F G : K) (h : (a1 : ZMod 2) + a2 = b1 + b2) :
    sg a1 * (D * (sg a2 * F * G)) = sg b1 * (sg b2 * (D * F)) * G := by
  have := sg_eq_of (K := K) (a := a1 + a2) (b := b1 + b2) (by push_cast; exact h)
  rw [sg_add, sg_add] at this
  linear_combination (D * F * G) * this

theorem closeL3 {a1 a2 b0 b1 b2 : Int} (D F G : K) (h : (a1 : ZMod 2) + a2 = b0 + b1 + b2) :
    sg a1 * (D * (sg a2 * F * G)) = sg b0 * (sg b1 * F * (sg b2 * (D * G))) := by
  have := sg_eq_of (K := K) (a := a1 + a2) (b := b0 + b1 + b2) (by push_cast; exact h)
  rw [sg_add, sg_add, sg_add] at this
  linear_combination (D * F * G) * this

theorem closeL4 {a1 a2 b1 b2 : Int} (D F G : K) (h : (a1 : ZMod 2) + a2 = b1 + b2) :
    sg a1 * D * (sg a2 * F * G) = sg b1 * (sg b2 * D * F) * G := by
  have := sg_eq_of (K := K) (a := a1 + a2) (b := b1 + b2) (by push_cast; exact h)
  rw [sg_add, sg_add] at this
  linear_combination (D * F * G) * this

theorem closeL5 {a1 a2 b0 b1 b2 : Int} (D F G : K) (h : (a1 : ZMod 2) + a2 = b0 + b1 + b2) :
    sg a1 * (sg a2 * (D * F)) * G = sg b0 * (sg b1 * F * (sg b2 * D * G)) := by
  have := sg_eq_of (K := K) (a := a1 + a2) (b := b0 + b1 + b2) (by push_cast; exact h)
  rw [sg_add, sg_add, sg_add] at this
  linear_combination (D * F * G) * this

theorem conj5 {d : Nat} (V : FinChainComplex d K) (l n r : Nat) (df : Int)
    (f : CoEnd d (l + 1 + r) K) (g : CoEnd d n K) (hf : IsHomCoEnd V.deg df f) (b w) :
    diffCoEnd V (l + n + r) (coEndComp V.deg l n r f g) b w =
      coEndComp V.deg l n r (diffCoEnd V (l + 1 + r) f) g b w +
      koszulSign df 1 * coEndComp V.deg l n r f (diffCoEnd V n g) b w := by
  simp only [diffCoEnd, comp_eq, fs_eq, ksE, mul_one]
  simp only [sum_split3 (l := l) (n := n) (r := r), sum_split1 (l := l) (r := r)]
  have hP : ∀ (i : Nat) (h : i ≤ l) (h' : i ≤ l + n + r) (h'' : i ≤ l + 1 + r) (c : Fin d),
      prefixDeg V.deg (uW l n r w c) i h'' = prefixDeg V.deg w i h' := by
    intro i h h' h'' c
    rw [pd_bs, pd_bs, bs_uW_lo _ _ _ _ _ _ _ _ (by push_cast; omega)]
  apply combL
  · -- lo
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ =>
      Finset.sum_congr rfl (fun c _ => ?_)))
    have hi := i.isLt
    have hu : uW l n r (updateWord w ⟨i.val, by omega⟩ x) c =
        updateWord (uW l n r w c) ⟨i.val, by omega⟩ x := by
      funext k; simp only [uW, updateWord, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | (congr 1; ext; simp <;> omega)
    have hv : vW l n r (updateWord w ⟨i.val, by omega⟩ x) = vW l n r w := by
      funext k; simp only [vW, updateWord, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    have hat : uW l n r w c ⟨i.val, by omega⟩ = w ⟨i.val, by omega⟩ := by
      simp only [uW]; rw [dif_pos (by simp)]
    rw [hu, hv, hat, hP i.val (by omega) (by omega)]
    by_cases hD : V.diff (w ⟨i.val, by omega⟩) x = 0
    · simp [hD]
    have e1 := V.diff_deg _ _ hD
    apply closeL1
    simp only [endCDeg, coEndDeg, wd_bs, pd_bs]
    simp (disch := first | omega | (push_cast; omega) | (simp; omega)) only [bs_add, bs_upd_in,
      bs_upd_out, bs_uW_lo, bs_uW_mid, bs_uW_hi, bs_vW]
    simp only [zero_add, hat]
    rw [e1]
    push_cast
    ring_nf
    try reduce_mod_char
  · -- hi
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun x _ =>
      Finset.sum_congr rfl (fun c _ => ?_)))
    have hk := k.isLt
    have hu : uW l n r (updateWord w ⟨l + n + k.val, by omega⟩ x) c =
        updateWord (uW l n r w c) ⟨l + 1 + k.val, by omega⟩ x := by
      funext j; simp only [uW, updateWord, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | (congr 1; ext; simp <;> omega)
    have hv : vW l n r (updateWord w ⟨l + n + k.val, by omega⟩ x) = vW l n r w := by
      funext j; simp only [vW, updateWord, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    have hat : uW l n r w c ⟨l + 1 + k.val, by omega⟩ = w ⟨l + n + k.val, by omega⟩ := by
      simp only [uW]
      rw [dif_neg (by first | omega | (simp; omega) | simp),
        dif_neg (by first | omega | (simp; omega) | simp)]
      congr 1; ext; simp; omega
    rw [hu, hv, hat]
    by_cases hD : V.diff (w ⟨l + n + k.val, by omega⟩) x = 0
    · simp [hD]
    have e1 := V.diff_deg _ _ hD
    apply closeL1
    simp only [endCDeg, coEndDeg, wd_bs, pd_bs]
    simp (disch := first | omega | (push_cast; omega) | (simp; omega)) only [bs_add, bs_upd_in,
      bs_upd_out, bs_uW_lo, bs_uW_mid, bs_uW_hi, bs_vW]
    simp only [zero_add, hat]
    rw [e1]
    push_cast
    ring_nf
    try reduce_mod_char
  · -- mid
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ =>
      Finset.sum_congr rfl (fun c _ => ?_)))
    have hj := j.isLt
    have hu : uW l n r (updateWord w ⟨l + j.val, by omega⟩ x) c = uW l n r w c := by
      funext k; simp only [uW, updateWord, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | (congr 1; ext; simp <;> omega)
    have hv : vW l n r (updateWord w ⟨l + j.val, by omega⟩ x) = updateWord (vW l n r w) j x := by
      funext k; simp only [vW, updateWord, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | (congr 1; ext; simp <;> omega)
    have hat : vW l n r w j = w ⟨l + j.val, by omega⟩ := rfl
    rw [hu, hv, hat]
    by_cases hD : V.diff (w ⟨l + j.val, by omega⟩) x = 0
    · simp [hD]
    by_cases hF : f b (uW l n r w c) = 0
    · simp [hF]
    have e1 := V.diff_deg _ _ hD
    have e2 : coEndDeg V.deg b (uW l n r w c) = df := by_contra (fun hne => hF (hf _ _ hne))
    apply closeL3
    rw [e2]
    simp only [endCDeg, coEndDeg, wd_bs, pd_bs]
    simp (disch := first | omega | (push_cast; omega) | (simp; omega)) only [bs_add, bs_upd_in,
      bs_upd_out, bs_uW_lo, bs_uW_mid, bs_uW_hi, bs_vW]
    simp only [zero_add, hat]
    rw [e1]
    push_cast
    ring_nf
    try reduce_mod_char
  · -- last
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun c _ => ?_))
    by_cases hD : V.diff x b = 0
    · simp [hD]
    have e1 := V.diff_deg _ _ hD
    apply closeL4
    simp only [coEndDeg, wd_bs, pd_bs]
    simp (disch := first | omega | (push_cast; omega) | (simp; omega)) only [bs_add, bs_uW_lo,
      bs_uW_mid, bs_uW_hi, bs_vW]
    simp only [zero_add]
    rw [e1]
    push_cast
    ring_nf
    try reduce_mod_char
  · -- pair
    have hl : ∀ c, uW l n r w c ⟨l, by omega⟩ = c := fun c => uW_at l n r w c
    have hux : ∀ c x, updateWord (uW l n r w c) ⟨l, by omega⟩ x = uW l n r w x := by
      intro c x
      funext k; simp only [uW, updateWord, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    simp only [hl, hux, hP l le_rfl (by omega) (by omega)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun x _ => ?_))
    by_cases hD : V.diff c x = 0
    · simp [hD]
    by_cases hF : f b (uW l n r w x) = 0
    · simp [hF]
    have e1 := V.diff_deg _ _ hD
    have e2 : coEndDeg V.deg b (uW l n r w x) = df := by_contra (fun hne => hF (hf _ _ hne))
    apply closeL5
    have e3 : coEndDeg V.deg b (uW l n r w c) = df + V.deg c - V.deg x := by
      rw [← e2]; simp only [coEndDeg, wd_uW]; ring
    rw [e2, e3]
    simp only [coEndDeg, wd_bs, pd_bs]
    simp (disch := first | omega | (push_cast; omega) | (simp; omega)) only [bs_add, bs_uW_lo,
      bs_uW_mid, bs_uW_hi, bs_vW]
    try simp only [zero_add]
    rw [e1]
    push_cast
    ring_nf
    try reduce_mod_char

theorem close_pair2 {a1 a2 a3 a4 b1 b2 b3 : Int} (D P : K)
    (h : (a1 : ZMod 2) + a2 + a3 + a4 = b1 + b2 + b3) :
    sg a1 * (sg a2 * D * (sg a3 * sg a4 * P)) = sg b1 * (D * (sg b2 * sg b3 * P)) := by
  have := sg_eq_of (K := K) (a := a1 + a2 + a3 + a4) (b := b1 + b2 + b3) (by push_cast; exact h)
  rw [sg_add, sg_add, sg_add, sg_add, sg_add] at this
  linear_combination (D * P) * this

theorem cancelR {a b c d e R : K} (h : a = b - c - d - e) : a = b - (c + R + d) + (R - e) := by
  rw [h]; ring

theorem combine4 {S A Qlo Qmid Qhi A' Rlo Rhi sE Rmid : K} (hA : A' = S * A) (hlo : Rlo = S * Qlo)
    (hhi : Rhi = S * Qhi) (hmid : sE * Rmid = S * Qmid) :
    S * (A - (Qlo + Qmid + Qhi)) = A' - Rlo - Rhi - sE * Rmid := by
  rw [hA, hlo, hhi, hmid]; ring

theorem close4 {a1 a2 a3 a4 b1 b2 b3 b4 : Int} (D P : K)
    (h : (a1 : ZMod 2) + a2 + a3 + a4 = b1 + b2 + b3 + b4) :
    sg a1 * (sg a2 * D * (sg a3 * sg a4 * P)) = sg b1 * sg b2 * (sg b3 * (sg b4 * D * P)) := by
  have := sg_eq_of (K := K) (a := a1 + a2 + a3 + a4) (b := b1 + b2 + b3 + b4) (by push_cast; exact h)
  rw [sg_add, sg_add, sg_add, sg_add, sg_add, sg_add] at this
  linear_combination (D * P) * this

theorem close5 {a0 a1 a2 a3 a4 b1 b2 b3 b4 : Int} (D P : K)
    (h : (a0 : ZMod 2) + a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4) :
    sg a0 * (sg a1 * (sg a2 * D * (sg a3 * sg a4 * P))) =
      sg b1 * sg b2 * (sg b3 * (sg b4 * D * P)) := by
  have := sg_eq_of (K := K) (a := a0 + a1 + a2 + a3 + a4) (b := b1 + b2 + b3 + b4)
    (by push_cast; exact h)
  rw [sg_add, sg_add, sg_add, sg_add, sg_add, sg_add, sg_add] at this
  linear_combination (D * P) * this

theorem cdiff {d : Nat} (V : FinChainComplex d K) (l n r : Nat) (phi : EndC d (l + n + r) K) :
    cocompF V.deg l n r (diffEndC V (l + n + r) phi) =
      diffEndCTensor V (cocompF V.deg l n r phi) := by
  funext u b v c
  simp only [cocompF, diffEndC, diffEndCTensor, fs_eq, ksE, mul_one]
  rw [sum_split3, sum_split1]
  have hul : ∀ (i : Nat) (hi : i ≠ l) (h : i < l + 1 + r) (x : Fin d),
      updateWord u ⟨i, h⟩ x ⟨l, by omega⟩ = u ⟨l, by omega⟩ := by
    intro i hi h x; simp only [updateWord]; rw [if_neg]; intro he; simp at he; omega
  have hul' : ∀ (h : l < l + 1 + r) (x : Fin d), updateWord u ⟨l, h⟩ x ⟨l, by omega⟩ = x := by
    intro h x; simp [updateWord]
  simp only [hul', hul _ (Nat.ne_of_lt (Fin.isLt _))]
  have hul_hi : ∀ (j : Nat) (h : l + 1 + j < l + 1 + r) (x : Fin d),
      updateWord u ⟨l + 1 + j, h⟩ x ⟨l, by omega⟩ = u ⟨l, by omega⟩ :=
    fun j h x => hul _ (by omega) h x
  simp only [hul_hi]
  have hpair : sg (prefixDeg V.deg u l (by omega)) *
      ∑ x, sg (endCDeg V.deg (updateWord u ⟨l, by omega⟩ x) b) * V.diff x (u ⟨l, by omega⟩) *
        (if x = c then sg (V.deg c) * sg (bs V.deg (updateWord u ⟨l, by omega⟩ x) 0 l *
          coEndDeg V.deg c v) * phi (insW l n r (updateWord u ⟨l, by omega⟩ x) v) b else 0) =
      sg (endCDeg V.deg u b) * ∑ x, V.diff c x * (if u ⟨l, by omega⟩ = x then sg (V.deg x) *
        sg (bs V.deg u 0 l * coEndDeg V.deg x v) * phi (insW l n r u v) b else 0) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hD : V.diff c (u ⟨l, by omega⟩) = 0
    · simp [hD]
    have e1 := V.diff_deg _ _ hD
    have hW : insW l n r (updateWord u ⟨l, by omega⟩ c) v = insW l n r u v := by
      funext i; simp only [insW, updateWord]
      split_ifs <;> first | rfl | omega | (simp at *; omega)
    rw [hW]
    apply close_pair2
    simp only [endCDeg, coEndDeg, wd_bs, pd_bs]
    simp (disch := first | omega | (push_cast; omega) | (simp; omega)) only [bs_add, bs_upd_in, bs_upd_out]
    rw [e1]
    push_cast
    ring_nf
    try reduce_mod_char
  rw [mul_sub (sg (endCDeg V.deg u b)), ← hpair]
  apply cancelR
  by_cases hy : u ⟨l, by omega⟩ = c
  · simp only [hy, if_true]
    apply combine4
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_); ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hi := i.isLt
      have hWi : insW l n r u v ⟨i.val, by omega⟩ = u ⟨i.val, by omega⟩ := by
        simp only [insW]; rw [dif_pos (by simp)]
      have hWu : insW l n r (updateWord u ⟨i.val, by omega⟩ x) v =
          updateWord (insW l n r u v) ⟨i.val, by omega⟩ x := by
        funext k; simp only [insW, updateWord, Fin.ext_iff]
        split_ifs <;> first | rfl | omega | (congr 1; ext; simp <;> omega)
      rw [hWi, hWu]
      by_cases hD : V.diff x (u ⟨i.val, by omega⟩) = 0
      · simp [hD]
      have e1 := V.diff_deg _ _ hD
      apply close4
      simp only [endCDeg, coEndDeg, wd_bs, pd_bs]
      simp (disch := first | omega | (push_cast; omega) | (simp; omega)) only [bs_add, bs_upd_in,
        bs_upd_out, bs_insW_lo, bs_insW_mid, bs_insW_hi]
      simp only [zero_add, hWi]
      rw [e1, bs_pt _ u l (by omega), hy]
      push_cast
      ring_nf
      try reduce_mod_char
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hj := j.isLt
      have hWi : insW l n r u v ⟨l + n + j.val, by omega⟩ = u ⟨l + 1 + j.val, by omega⟩ := by
        simp only [insW]
        rw [dif_neg (by first | omega | (simp; omega) | simp),
          dif_neg (by first | omega | (simp; omega) | simp)]
        congr 1; ext; simp; omega
      have hWu : insW l n r (updateWord u ⟨l + 1 + j.val, by omega⟩ x) v =
          updateWord (insW l n r u v) ⟨l + n + j.val, by omega⟩ x := by
        funext k; simp only [insW, updateWord, Fin.ext_iff]
        split_ifs <;> first | rfl | omega | (congr 1; ext; simp <;> omega)
      rw [hWi, hWu]
      by_cases hD : V.diff x (u ⟨l + 1 + j.val, by omega⟩) = 0
      · simp [hD]
      have e1 := V.diff_deg _ _ hD
      apply close4
      simp only [endCDeg, coEndDeg, wd_bs, pd_bs]
      simp (disch := first | omega | (push_cast; omega) | (simp; omega)) only [bs_add, bs_upd_in,
        bs_upd_out, bs_insW_lo, bs_insW_mid, bs_insW_hi]
      simp only [zero_add, hWi]
      rw [e1, bs_pt _ u l (by omega), hy]
      push_cast
      ring_nf
      try reduce_mod_char
    · simp only [Finset.mul_sum]; refine Finset.sum_congr rfl (fun q _ => ?_)
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hq := q.isLt
      have hWi : insW l n r u v ⟨l + q.val, by omega⟩ = v q := by
        simp only [insW]
        rw [dif_neg (by first | omega | (simp; omega) | simp),
          dif_pos (by first | omega | (simp; omega) | simp)]
        congr 1; ext; simp
      have hWu : insW l n r u (updateWord v q x) =
          updateWord (insW l n r u v) ⟨l + q.val, by omega⟩ x := by
        funext k; simp only [insW, updateWord, Fin.ext_iff]
        split_ifs <;> first | rfl | omega | (congr 1; ext; simp <;> omega)
      rw [hWi, hWu]
      by_cases hD : V.diff x (v q) = 0
      · simp [hD]
      have e1 := V.diff_deg _ _ hD
      apply close5
      simp only [endCDeg, coEndDeg, wd_bs, pd_bs]
      simp (disch := first | omega | (push_cast; omega) | (simp; omega)) only [bs_add, bs_upd_in,
        bs_upd_out, bs_insW_lo, bs_insW_mid, bs_insW_hi]
      simp only [zero_add, hWi]
      rw [e1, bs_pt _ u l (by omega), hy]
      push_cast
      ring_nf
      try reduce_mod_char
  · simp [hy]

end OMA.S_mo_271301.Pf

theorem OMA.solution : type_of% @OMA.S_mo_271301.main := by
  intro K _
  refine ⟨fun d V => ⟨fun l₁ l₂ k r₂ r₁ f g h => OMA.S_mo_271301.Pf.conj1 V.deg l₁ l₂ k r₂ r₁ f g h,
    fun l n mid k r dg dh f g h hg hh b w =>
      OMA.S_mo_271301.Pf.conj2 V.deg l n mid k r dg dh f g h hg hh b w,
    fun n f => OMA.S_mo_271301.Pf.conj3 V.deg n f,
    fun l r f => OMA.S_mo_271301.Pf.conj4 V.deg l r f,
    fun l n r df f g hf b w => OMA.S_mo_271301.Pf.conj5 V l n r df f g hf b w,
    fun n dp phi f hphi _ => OMA.S_mo_271301.Pf.conj6 V n dp phi f hphi,
    ⟨fun l n r phi => OMA.S_mo_271301.Pf.cocompF V.deg l n r phi,
      fun phi => OMA.S_mo_271301.strPairing V.deg phi (OMA.S_mo_271301.coEndUnit d K),
      fun l n r phi f g => OMA.S_mo_271301.Pf.pairing V.deg l n r phi f g,
      fun _ => rfl,
      fun cocomp' h => OMA.S_mo_271301.Pf.cocomp_uniq V.deg cocomp' h,
      fun l₁ l₂ k r₂ r₁ phi u b v c w e => OMA.S_mo_271301.Pf.coassoc V.deg l₁ l₂ k r₂ r₁ phi u b v c w e,
      fun l n mid k r phi u b v c w e => OMA.S_mo_271301.Pf.cpar V.deg l n mid k r phi u b v c w e,
      fun n phi w b => OMA.S_mo_271301.Pf.counit1 V.deg n phi w b,
      fun l r phi u b => OMA.S_mo_271301.Pf.counit2 V.deg l r phi u b,
      fun l n r phi => OMA.S_mo_271301.Pf.cdiff V l n r phi⟩⟩,
    OMA.S_mo_271301.Pf.susp_part⟩
