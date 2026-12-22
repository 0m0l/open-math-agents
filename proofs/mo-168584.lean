import OMAStatements.S_mo_168584
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_168584

instance grpInst (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

@[simp] theorem gm (G : Grp) (a b : G.Carrier) : G.mul a b = a * b := rfl
@[simp] theorem g1 (G : Grp) : G.one = 1 := rfl
@[simp] theorem gi (G : Grp) (a : G.Carrier) : G.inv a = a⁻¹ := rfl

theorem sp_le (G : Grp) {n : Nat} (g : Fin n → G.Carrier) (a b : Nat) (h : b ≤ a) :
    segProd G g a b = 1 := by
  rw [segProd, dif_neg (by omega)]; rfl

theorem sp_succ (G : Grp) {n : Nat} (g : Fin n → G.Carrier) (a b : Nat) (h : a ≤ b) :
    segProd G g a (b + 1) =
      if hb : b < n then segProd G g a b * g ⟨b, hb⟩ else segProd G g a b := by
  rw [segProd, dif_pos (by omega)]; rfl

theorem sp_one (G : Grp) {n : Nat} (g : Fin n → G.Carrier) (j : Nat) (hj : j < n) :
    segProd G g j (j + 1) = g ⟨j, hj⟩ := by
  rw [sp_succ G g j j le_rfl, dif_pos hj, sp_le G g j j le_rfl, one_mul]

theorem sp_assoc (G : Grp) {n : Nat} (g : Fin n → G.Carrier) (a b c : Nat) (hab : a ≤ b)
    (hbc : b ≤ c) : segProd G g a c = segProd G g a b * segProd G g b c := by
  induction c, hbc using Nat.le_induction with
  | base => rw [sp_le G g b b le_rfl, mul_one]
  | succ c hbc ih =>
    rw [sp_succ G g a c (by omega), sp_succ G g b c hbc]
    split_ifs
    · rw [ih, mul_assoc]
    · exact ih

theorem sp_empty (G : Grp) (g : Fin 0 → G.Carrier) (a b : Nat) : segProd G g a b = 1 := by
  induction b with
  | zero => exact sp_le G g a 0 (Nat.zero_le _)
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [sp_succ G g a b h, dif_neg (by omega), ih]
    · exact sp_le G g a (b + 1) (by omega)

theorem sh_ext {m n : Nat} (f g : SimplexHom m n) (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f; cases g
  simp only [SimplexHom.mk.injEq]
  funext i; exact h i

theorem coface_val {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ((coface i).toFun j).val = if j.val < i.val then j.val else j.val + 1 := by
  unfold coface; dsimp only; split <;> rfl

theorem codeg_val {n : Nat} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    ((codeg i).toFun j).val = if j.val ≤ i.val then j.val else j.val - 1 := by
  unfold codeg; dsimp only; split <;> rfl

/-! classifying space -/

def bgMap (G : Grp) {m n : Nat} (f : SimplexHom m n) (g : Fin n → G.Carrier) : Fin m → G.Carrier :=
  fun j => segProd G g (f.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val
    (f.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val

theorem sp_bgMap (G : Grp) {m n : Nat} (f : SimplexHom m n) (g : Fin n → G.Carrier) (a : Nat)
    (ha : a ≤ m) : ∀ b (hb : b ≤ m), a ≤ b →
    segProd G (bgMap G f g) a b =
      segProd G g (f.toFun ⟨a, by omega⟩).val (f.toFun ⟨b, by omega⟩).val := by
  intro b hb hab
  induction b, hab using Nat.le_induction with
  | base => rw [sp_le G _ a a le_rfl, sp_le G _ _ _ le_rfl]
  | succ b hab ih =>
    rw [sp_succ G _ a b hab, dif_pos (by omega), ih (by omega)]
    unfold bgMap
    dsimp only
    rw [← sp_assoc]
    · exact f.mono _ _ hab
    · exact f.mono _ _ (by dsimp only; omega)

def bgS (G : Grp) : SSetOn (fun n => Fin n → G.Carrier) where
  map := fun f g => bgMap G f g
  map_id := fun {n} x => by
    funext j
    unfold bgMap
    exact sp_one G x j.val j.isLt
  map_comp := fun {k m n} f g x => by
    funext j
    show segProd G x _ _ = segProd G (bgMap G g x) _ _
    rw [sp_bgMap G g x _ (by have := (f.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).isLt; omega) _
      (by have := (f.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).isLt; omega)
      (f.mono _ _ (by simp))]
    rfl

/-! adjoint quotient -/

def cj (G : Grp) (x p : G.Carrier) : G.Carrier := G.mul (G.mul (G.inv p) x) p

def adjMap (G : Grp) {m n : Nat} (f : SimplexHom m n) (xh : G.Carrier × (Fin n → G.Carrier)) :
    G.Carrier × (Fin m → G.Carrier) :=
  (cj G xh.1 (segProd G xh.2 0 (f.toFun ⟨0, Nat.zero_lt_succ m⟩).val), bgMap G f xh.2)

def adjS (G : Grp) : SSetOn (fun n => G.Carrier × (Fin n → G.Carrier)) where
  map := fun f xh => adjMap G f xh
  map_id := fun {n} xh => by
    unfold adjMap
    have e : bgMap G (SimplexHom.id n) xh.2 = xh.2 := (bgS G).map_id xh.2
    rw [e]
    show (cj G xh.1 (segProd G xh.2 0 0), xh.2) = xh
    rw [sp_le G _ 0 0 le_rfl]
    simp [cj]
  map_comp := fun {k m n} f g xh => by
    unfold adjMap
    have e2 : bgMap G (SimplexHom.comp g f) xh.2 = bgMap G f (bgMap G g xh.2) :=
      (bgS G).map_comp f g xh.2
    rw [e2]
    congr 1
    show cj G xh.1 (segProd G xh.2 0 (g.toFun (f.toFun ⟨0, _⟩)).val) =
      cj G (cj G xh.1 (segProd G xh.2 0 (g.toFun ⟨0, _⟩).val))
        (segProd G (bgMap G g xh.2) 0 (f.toFun ⟨0, _⟩).val)
    rw [sp_bgMap G g xh.2 0 (Nat.zero_le _) _ (by have := (f.toFun ⟨0, Nat.zero_lt_succ k⟩).isLt; omega)
      (Nat.zero_le _)]
    rw [sp_assoc G xh.2 0 (g.toFun ⟨0, Nat.zero_lt_succ m⟩).val _ (Nat.zero_le _)
      (g.mono _ _ (Nat.zero_le _))]
    simp [cj, mul_assoc]

end OMA.S_mo_168584

namespace OMA.S_mo_168584

theorem cb_go_spec {m n : Nat} (f : SimplexHom m n) (k : Nat) : ∀ r, ∀ (_ : r ≤ m + 1),
    countBelow.go f k r ≤ r ∧
      ∀ j (hj : j < r), ((f.toFun ⟨j, by omega⟩).val < k ↔ j < countBelow.go f k r) := by
  intro r
  induction r with
  | zero => intro _; exact ⟨le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hr
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hgo : countBelow.go f k (r + 1) =
        countBelow.go f k r + (if (f.toFun ⟨r, by omega⟩).val < k then 1 else 0) := by
      rw [countBelow.go, dif_pos (by omega)]
    rw [hgo]
    by_cases hfr : (f.toFun ⟨r, by omega⟩).val < k
    · rw [if_pos hfr]
      have hall : countBelow.go f k r = r := by
        apply le_antisymm h1
        by_contra hlt
        push Not at hlt
        have hj := h2 (countBelow.go f k r) hlt
        have hm := f.mono ⟨countBelow.go f k r, by omega⟩ ⟨r, by omega⟩ (by dsimp only; omega)
        have : ¬ (countBelow.go f k r < countBelow.go f k r) := lt_irrefl _
        rw [← hj] at this
        omega
      rw [hall]
      refine ⟨le_rfl, fun j hj => ?_⟩
      have hm := f.mono ⟨j, by omega⟩ ⟨r, by omega⟩ (by dsimp only; omega)
      constructor
      · intro _; omega
      · intro _; omega
    · rw [if_neg hfr, Nat.add_zero]
      refine ⟨by omega, fun j hj => ?_⟩
      by_cases hjr : j < r
      · exact h2 j hjr
      · have : j = r := by omega
        subst this
        constructor
        · intro h; exact absurd h hfr
        · intro h; omega

theorem cb_spec {m n : Nat} (f : SimplexHom m n) (k : Nat) :
    countBelow f k ≤ m + 1 ∧
      ∀ j : Fin (m + 1), ((f.toFun j).val < k ↔ j.val < countBelow f k) := by
  obtain ⟨h1, h2⟩ := cb_go_spec f k (m + 1) le_rfl
  exact ⟨h1, fun j => h2 j.val j.isLt⟩

theorem cb_unique {m n : Nat} (f : SimplexHom m n) (k c : Nat) (hc : c ≤ m + 1)
    (h : ∀ j : Fin (m + 1), ((f.toFun j).val < k ↔ j.val < c)) : countBelow f k = c := by
  obtain ⟨h1, h2⟩ := cb_spec f k
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have a := h2 ⟨countBelow f k, by omega⟩
    have b := h ⟨countBelow f k, by omega⟩
    simp only at a b
    rw [b] at a
    exact absurd (a.mp hlt) (lt_irrefl _)
  · have a := h2 ⟨c, by omega⟩
    have b := h ⟨c, by omega⟩
    simp only at a b
    rw [b] at a
    exact absurd (a.mpr hlt) (lt_irrefl _)

theorem cm_val {m n : Nat} (f : SimplexHom m n) (k : Fin (n + 1)) :
    (circleMap f k).val =
      if k.val = 0 ∨ countBelow f k.val = m + 1 then 0 else countBelow f k.val := by
  have := (cb_spec f k.val).1
  unfold circleMap
  by_cases h0 : k.val = 0
  · simp [h0]
  · rw [if_neg h0]
    dsimp only
    by_cases hc : countBelow f k.val < m + 1
    · rw [dif_pos hc, if_neg (by omega)]
    · rw [dif_neg hc, if_pos (Or.inr (by omega))]

/-- crossing characterization -/
theorem cm_cross {m n : Nat} (f : SimplexHom m n) (k : Fin (n + 1)) (j : Nat) (hj : j + 1 ≤ m) :
    (circleMap f k).val = j + 1 ↔
      ((f.toFun ⟨j, by omega⟩).val < k.val ∧ k.val ≤ (f.toFun ⟨j + 1, by omega⟩).val) := by
  rw [cm_val]
  obtain ⟨h1, h2⟩ := cb_spec f k.val
  have a := h2 ⟨j, by omega⟩
  have b := h2 ⟨j + 1, by omega⟩
  simp only at a b
  by_cases h0 : k.val = 0
  · rw [if_pos (Or.inl h0)]; omega
  · by_cases hc : countBelow f k.val = m + 1
    · rw [if_pos (Or.inr hc)]
      constructor
      · intro h; omega
      · rintro ⟨_, h⟩; have := b.mpr (by omega); omega
    · rw [if_neg (by omega)]
      constructor
      · intro h; constructor
        · exact a.mpr (by omega)
        · by_contra hh; push Not at hh; have := b.mp hh; omega
      · rintro ⟨h3, h4⟩
        have := a.mp h3
        have : ¬ (j + 1 < countBelow f k.val) := fun hh => by have := b.mpr hh; omega
        omega

theorem fin_eq_of_cross {m : Nat} (c c' : Fin (m + 1))
    (h : ∀ j, j + 1 ≤ m → (c.val = j + 1 ↔ c'.val = j + 1)) : c = c' := by
  apply Fin.ext
  have hc := c.isLt
  have hc' := c'.isLt
  by_cases h0 : c.val = 0
  · by_contra hne
    have := (h (c'.val - 1) (by omega)).mpr (by omega)
    omega
  · have := (h (c.val - 1) (by omega)).mp (by omega)
    omega

theorem cm_zero {m n : Nat} (f : SimplexHom m n) : circleMap f ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ m⟩ := by
  unfold circleMap; simp

def circS : SSetOn (fun n => Fin (n + 1)) where
  map := fun f k => circleMap f k
  map_id := fun {n} k => by
    apply fin_eq_of_cross
    intro j hj
    rw [cm_cross _ _ j hj]
    show (j < k.val ∧ k.val ≤ j + 1) ↔ _
    omega
  map_comp := fun {k m n} f g x => by
    apply fin_eq_of_cross
    intro j hj
    rw [cm_cross _ _ j hj, cm_cross _ _ j hj]
    show ((g.toFun (f.toFun _)).val < x.val ∧ x.val ≤ (g.toFun (f.toFun _)).val) ↔ _
    rw [cm_val]
    obtain ⟨h1, h2⟩ := cb_spec g x.val
    have a := h2 (f.toFun ⟨j, by omega⟩)
    have b := h2 (f.toFun ⟨j + 1, by omega⟩)
    have hfj := (f.toFun ⟨j, by omega⟩).isLt
    have hfj1 := (f.toFun ⟨j + 1, by omega⟩).isLt
    by_cases h0 : x.val = 0
    · rw [if_pos (Or.inl h0)]; omega
    · by_cases hc : countBelow g x.val = m + 1
      · rw [if_pos (Or.inr hc)]
        constructor
        · rintro ⟨_, h⟩; have := b.mpr (by omega); omega
        · intro h; omega
      · rw [if_neg (by omega)]
        constructor
        · rintro ⟨h3, h4⟩
          refine ⟨a.mp h3, ?_⟩
          by_contra hh; push Not at hh; have := b.mpr hh; omega
        · rintro ⟨h3, h4⟩
          refine ⟨a.mpr h3, ?_⟩
          by_contra hh; push Not at hh; have := b.mp hh; omega

end OMA.S_mo_168584

namespace OMA.S_mo_168584

abbrev PX (n : Nat) : SSet := prodSSet (deltaSimplex n) circS.toSSet
abbrev BGs (G : Grp) : SSet := (bgS G).toSSet

def edge {k : Nat} (j : Nat) (hj : j < k) : SimplexHom 1 k where
  toFun := fun i => ⟨j + i.val, by have := i.isLt; omega⟩
  mono := fun a b h => by dsimp only; omega

def cst {n : Nat} (b : Fin (n + 1)) : SimplexHom 1 n where
  toFun := fun _ => b
  mono := fun _ _ _ => le_rfl

def mk2 {n : Nat} (a b : Fin (n + 1)) (hab : a.val ≤ b.val) : SimplexHom 1 n where
  toFun := fun i => if i.val = 0 then a else b
  mono := fun i j h => by
    show (if i.val = 0 then a else b).val ≤ (if j.val = 0 then a else b).val
    split_ifs <;> omega

def mk3 {n : Nat} (a b c : Fin (n + 1)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) : SimplexHom 2 n where
  toFun := fun i => if i.val = 0 then a else if i.val = 1 then b else c
  mono := fun i j h => by
    have := i.isLt; have := j.isLt
    show (if i.val = 0 then a else if i.val = 1 then b else c).val ≤
      (if j.val = 0 then a else if j.val = 1 then b else c).val
    split_ifs <;> omega

theorem edge_eval (G : Grp) (X : SSet) (F : SSetHom X (BGs G)) (k : Nat) (y : X.obj k)
    (j : Fin k) : F.toFun k y j = F.toFun 1 (X.map (edge j.val j.isLt) y) ⟨0, by omega⟩ := by
  rw [F.naturality]
  show _ = segProd G (F.toFun k y) (j.val + 0) (j.val + 1)
  rw [Nat.add_zero]
  exact (sp_one G _ j.val j.isLt).symm

theorem tri (G : Grp) (X : SSet) (F : SSetHom X (BGs G)) (y : X.obj 2) :
    F.toFun 1 (X.map (coface ⟨1, by omega⟩) y) ⟨0, by omega⟩ =
      F.toFun 1 (X.map (coface ⟨2, by omega⟩) y) ⟨0, by omega⟩ *
        F.toFun 1 (X.map (coface ⟨0, by omega⟩) y) ⟨0, by omega⟩ := by
  rw [F.naturality, F.naturality, F.naturality]
  show segProd G (F.toFun 2 y) 0 2 = segProd G (F.toFun 2 y) 0 1 * segProd G (F.toFun 2 y) 1 2
  exact sp_assoc G _ 0 1 2 (by omega) (by omega)

/-! the inverse construction -/

def Xc (G : Grp) {n : Nat} (x : G.Carrier) (h : Fin n → G.Carrier) (c : Nat) : G.Carrier :=
  cj G x (segProd G h 0 c)

def phiVal (G : Grp) {n : Nat} (x : G.Carrier) (h : Fin n → G.Carrier) {k : Nat}
    (σ : SimplexHom k n) (s : Fin (k + 1)) : Fin k → G.Carrier :=
  fun j => segProd G h (σ.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val
      (σ.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val *
    (if s.val = j.val + 1 then Xc G x h (σ.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val else 1)

theorem xc_comm (G : Grp) {n : Nat} (x : G.Carrier) (h : Fin n → G.Carrier) (c d : Nat)
    (hcd : c ≤ d) : Xc G x h c * segProd G h c d = segProd G h c d * Xc G x h d := by
  unfold Xc cj
  rw [sp_assoc G h 0 c d (Nat.zero_le _) hcd]
  simp only [gm, gi, mul_inv_rev]
  group

theorem sp_phi (G : Grp) {n : Nat} (x : G.Carrier) (h : Fin n → G.Carrier) {k : Nat}
    (σ : SimplexHom k n) (s : Fin (k + 1)) (a : Nat) (ha : a ≤ k) : ∀ b, ∀ (hb : b ≤ k), a ≤ b →
    segProd G (phiVal G x h σ s) a b =
      segProd G h (σ.toFun ⟨a, by omega⟩).val (σ.toFun ⟨b, by omega⟩).val *
        (if a < s.val ∧ s.val ≤ b then Xc G x h (σ.toFun ⟨b, by omega⟩).val else 1) := by
  intro b hb hab
  induction b, hab using Nat.le_induction with
  | base =>
    rw [sp_le G _ a a le_rfl, sp_le G _ _ _ le_rfl, if_neg (by omega), mul_one]
  | succ b hab ih =>
    rw [sp_succ G _ a b hab, dif_pos (by omega), ih (by omega)]
    unfold phiVal
    dsimp only
    have hm1 := σ.mono ⟨a, by omega⟩ ⟨b, by omega⟩ hab
    have hm2 := σ.mono ⟨b, by omega⟩ ⟨b + 1, by omega⟩ (by dsimp only; omega)
    have hcomm := xc_comm G x h _ _ hm2
    have hass := sp_assoc G h _ _ _ hm1 hm2
    by_cases h1 : a < s.val ∧ s.val ≤ b
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega), mul_one, hass, mul_assoc, hcomm,
        ← mul_assoc]
    · rw [if_neg h1, mul_one]
      by_cases h2 : s.val = b + 1
      · rw [if_pos h2, if_pos (by omega), hass, mul_assoc]
      · rw [if_neg h2, if_neg (by omega), mul_one, mul_one, hass]

def phiHom (G : Grp) {n : Nat} (x : G.Carrier) (h : Fin n → G.Carrier) :
    SSetHom (PX n) (BGs G) where
  toFun := fun k p => phiVal G x h p.1 p.2
  naturality := fun {m k} f p => by
    funext j
    show phiVal G x h (SimplexHom.comp p.1 f) (circleMap f p.2) j =
      segProd G (phiVal G x h p.1 p.2) (f.toFun ⟨j.val, _⟩).val (f.toFun ⟨j.val + 1, _⟩).val
    have hj := j.isLt
    have hf1 := (f.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).isLt
    have hf2 := (f.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).isLt
    rw [sp_phi G x h p.1 p.2 _ (by omega) _ (by omega) (f.mono _ _ (by simp))]
    unfold phiVal
    have hc := cm_cross f p.2 j.val (by omega)
    by_cases hcr : (circleMap f p.2).val = j.val + 1
    · rw [if_pos hcr, if_pos (hc.mp hcr)]; rfl
    · rw [if_neg hcr, if_neg (fun hh => hcr (hc.mpr hh))]; rfl

end OMA.S_mo_168584

namespace OMA.S_mo_168584

def x0 (G : Grp) {n : Nat} (F : SSetHom (PX n) (BGs G)) : G.Carrier :=
  F.toFun 1 (cst ⟨0, Nat.zero_lt_succ n⟩, ⟨1, by omega⟩) ⟨0, by omega⟩

def h0 (G : Grp) {n : Nat} (F : SSetHom (PX n) (BGs G)) : Fin n → G.Carrier :=
  F.toFun n (SimplexHom.id n, ⟨0, Nat.zero_lt_succ n⟩)

theorem W_lem (G : Grp) {n : Nat} (F : SSetHom (PX n) (BGs G)) (σ : SimplexHom 1 n) :
    F.toFun 1 (σ, ⟨0, by omega⟩) ⟨0, by omega⟩ =
      segProd G (h0 G F) (σ.toFun ⟨0, by omega⟩).val (σ.toFun ⟨1, by omega⟩).val := by
  have e : ((σ, ⟨0, by omega⟩) : (PX n).obj 1) =
      (PX n).map σ (SimplexHom.id n, ⟨0, Nat.zero_lt_succ n⟩) := by
    show _ = (SimplexHom.comp (SimplexHom.id n) σ, circleMap σ ⟨0, Nat.zero_lt_succ n⟩)
    rw [cm_zero]
    rfl
  exact (congrArg (fun z => F.toFun 1 z ⟨0, by omega⟩) e).trans
    (congrArg (fun z => (z : Fin 1 → G.Carrier) ⟨0, by omega⟩) (F.naturality σ _))

theorem conj_solve (G : Grp) (S C x : G.Carrier) (h : S * C = x * S) : C = S⁻¹ * x * S := by
  rw [mul_assoc, ← h]; group

theorem V_lem (G : Grp) {n : Nat} (F : SSetHom (PX n) (BGs G)) (σ : SimplexHom 1 n) :
    F.toFun 1 (σ, ⟨1, by omega⟩) ⟨0, by omega⟩ =
      segProd G (h0 G F) (σ.toFun ⟨0, by omega⟩).val (σ.toFun ⟨1, by omega⟩).val *
        F.toFun 1 (cst (σ.toFun ⟨1, by omega⟩), ⟨1, by omega⟩) ⟨0, by omega⟩ := by
  let y : (PX n).obj 2 := (mk3 (σ.toFun ⟨0, by omega⟩) (σ.toFun ⟨1, by omega⟩)
    (σ.toFun ⟨1, by omega⟩) (σ.mono _ _ (by simp)) le_rfl, ⟨2, by omega⟩)
  have t := tri G (PX n) F y
  have e1 : (PX n).map (coface ⟨1, by omega⟩) y = (σ, ⟨1, by omega⟩) := by
    refine Prod.ext (sh_ext _ _ (fun i => ?_)) rfl
    fin_cases i <;> rfl
  have e2 : (PX n).map (coface ⟨2, by omega⟩) y = (σ, ⟨0, by omega⟩) := by
    refine Prod.ext (sh_ext _ _ (fun i => ?_)) rfl
    fin_cases i <;> rfl
  have e0 : (PX n).map (coface ⟨0, by omega⟩) y = (cst (σ.toFun ⟨1, by omega⟩), ⟨1, by omega⟩) := by
    refine Prod.ext (sh_ext _ _ (fun i => ?_)) rfl
    fin_cases i <;> rfl
  rw [e1, e2, e0] at t
  exact t.trans (congrArg (fun z => z * F.toFun 1 (cst (σ.toFun ⟨1, by omega⟩), ⟨1, by omega⟩)
    ⟨0, by omega⟩) (W_lem G F σ))

theorem C_lem (G : Grp) {n : Nat} (F : SSetHom (PX n) (BGs G)) (b : Fin (n + 1)) :
    F.toFun 1 (cst b, ⟨1, by omega⟩) ⟨0, by omega⟩ = Xc G (x0 G F) (h0 G F) b.val := by
  let y : (PX n).obj 2 := (mk3 ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ b le_rfl
    (Nat.zero_le _), ⟨1, by omega⟩)
  have t := tri G (PX n) F y
  have e1 : (PX n).map (coface ⟨1, by omega⟩) y =
      (mk2 ⟨0, Nat.zero_lt_succ n⟩ b (Nat.zero_le _), ⟨1, by omega⟩) := by
    refine Prod.ext (sh_ext _ _ (fun i => ?_)) rfl
    fin_cases i <;> rfl
  have e2 : (PX n).map (coface ⟨2, by omega⟩) y = (cst ⟨0, Nat.zero_lt_succ n⟩, ⟨1, by omega⟩) := by
    refine Prod.ext (sh_ext _ _ (fun i => ?_)) rfl
    fin_cases i <;> rfl
  have e0 : (PX n).map (coface ⟨0, by omega⟩) y =
      (mk2 ⟨0, Nat.zero_lt_succ n⟩ b (Nat.zero_le _), ⟨0, by omega⟩) := by
    refine Prod.ext (sh_ext _ _ (fun i => ?_)) rfl
    fin_cases i <;> rfl
  rw [e1, e2, e0] at t
  have hv := V_lem G F (mk2 ⟨0, Nat.zero_lt_succ n⟩ b (Nat.zero_le _))
  have hw := W_lem G F (mk2 ⟨0, Nat.zero_lt_succ n⟩ b (Nat.zero_le _))
  have key : segProd G (h0 G F) 0 b.val * F.toFun 1 (cst b, ⟨1, by omega⟩) ⟨0, by omega⟩ =
      x0 G F * segProd G (h0 G F) 0 b.val :=
    hv.symm.trans (t.trans (congrArg (fun z => x0 G F * z) hw))
  exact conj_solve G _ _ _ key

theorem rigid (G : Grp) {n : Nat} (F : SSetHom (PX n) (BGs G)) (k : Nat) (σ : SimplexHom k n)
    (s : Fin (k + 1)) (j : Fin k) :
    F.toFun k (σ, s) j = phiVal G (x0 G F) (h0 G F) σ s j := by
  have hj := j.isLt
  have E := edge_eval G (PX n) F k (σ, s) j
  have hc := cm_cross (edge j.val j.isLt) s 0 le_rfl
  have a1 : ((edge j.val j.isLt).toFun ⟨0, by omega⟩).val = j.val := rfl
  have a2 : ((edge j.val j.isLt).toFun ⟨0 + 1, by omega⟩).val = j.val + 1 := rfl
  rw [a1, a2] at hc
  by_cases hs : s.val = j.val + 1
  · have hcm : circleMap (edge j.val j.isLt) s = ⟨1, by omega⟩ :=
      Fin.ext (hc.mpr ⟨by omega, by omega⟩)
    have he : (PX n).map (edge j.val j.isLt) (σ, s) =
        (SimplexHom.comp σ (edge j.val j.isLt), ⟨1, by omega⟩) := Prod.ext rfl hcm
    have R : phiVal G (x0 G F) (h0 G F) σ s j =
        segProd G (h0 G F) (σ.toFun ⟨j.val, by omega⟩).val (σ.toFun ⟨j.val + 1, by omega⟩).val *
          Xc G (x0 G F) (h0 G F) (σ.toFun ⟨j.val + 1, by omega⟩).val := by
      unfold phiVal; rw [if_pos hs]
    refine E.trans ((congrArg (fun z => F.toFun 1 z ⟨0, by omega⟩) he).trans
      ((V_lem G F _).trans (Eq.trans ?_ R.symm)))
    exact congrArg (fun z => segProd G (h0 G F) (σ.toFun ⟨j.val, by omega⟩).val
      (σ.toFun ⟨j.val + 1, by omega⟩).val * z) (C_lem G F _)
  · have hcm : circleMap (edge j.val j.isLt) s = ⟨0, by omega⟩ := by
      apply Fin.ext
      have h1 := (circleMap (edge j.val j.isLt) s).isLt
      have h2 : (circleMap (edge j.val j.isLt) s).val ≠ 0 + 1 := fun hh => by
        have := hc.mp hh
        omega
      show _ = 0
      omega
    have he : (PX n).map (edge j.val j.isLt) (σ, s) =
        (SimplexHom.comp σ (edge j.val j.isLt), ⟨0, by omega⟩) := Prod.ext rfl hcm
    have R : phiVal G (x0 G F) (h0 G F) σ s j =
        segProd G (h0 G F) (σ.toFun ⟨j.val, by omega⟩).val (σ.toFun ⟨j.val + 1, by omega⟩).val := by
      unfold phiVal; rw [if_neg hs, mul_one]
    exact E.trans ((congrArg (fun z => F.toFun 1 z ⟨0, by omega⟩) he).trans
      ((W_lem G F _).trans R.symm))

end OMA.S_mo_168584

namespace OMA.S_mo_168584

theorem hom_ext_bg (G : Grp) {X : SSet} (F F' : SSetHom X (BGs G))
    (h : ∀ k (y : X.obj k) (j : Fin k), F.toFun k y j = F'.toFun k y j) : F = F' := by
  cases F; cases F'
  simp only [SSetHom.mk.injEq]
  funext k y
  exact funext (h k y)

abbrev LBG (G : Grp) : SSet := mapSSet circS.toSSet (BGs G)

def isoHom (G : Grp) : SSetHom (LBG G) (adjS G).toSSet where
  toFun := fun n F => (x0 G F, h0 G F)
  naturality := fun {m n} f F => by
    show (x0 G ((LBG G).map f F), h0 G ((LBG G).map f F)) = adjMap G f (x0 G F, h0 G F)
    unfold adjMap
    apply Prod.ext
    · show F.toFun 1 (SimplexHom.comp f (cst ⟨0, Nat.zero_lt_succ m⟩), ⟨1, by omega⟩) ⟨0, by omega⟩ =
        cj G (x0 G F) (segProd G (h0 G F) 0 (f.toFun ⟨0, Nat.zero_lt_succ m⟩).val)
      refine (rigid G F 1 _ _ ⟨0, by omega⟩).trans ?_
      unfold phiVal
      rw [if_pos rfl]
      show segProd G (h0 G F) (f.toFun ⟨0, _⟩).val (f.toFun ⟨0, _⟩).val *
        Xc G (x0 G F) (h0 G F) (f.toFun ⟨0, _⟩).val = _
      rw [sp_le G _ _ _ le_rfl, one_mul]
      rfl
    · funext j
      show F.toFun m (SimplexHom.comp f (SimplexHom.id m), ⟨0, Nat.zero_lt_succ m⟩) j =
        bgMap G f (h0 G F) j
      refine (rigid G F m _ _ j).trans ?_
      unfold phiVal
      rw [if_neg (by simp), mul_one]
      rfl

theorem inv_nat_val (G : Grp) {m n : Nat} (f : SimplexHom m n) (xh : G.Carrier × (Fin n → G.Carrier))
    {k : Nat} (τ : SimplexHom k m) (s : Fin (k + 1)) (j : Fin k) :
    phiVal G (adjMap G f xh).1 (adjMap G f xh).2 τ s j =
      phiVal G xh.1 xh.2 (SimplexHom.comp f τ) s j := by
  obtain ⟨x, h⟩ := xh
  have hj := j.isLt
  have t1 := (τ.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).isLt
  have t2 := (τ.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).isLt
  have hmono := τ.mono ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    (by simp)
  have L1 := sp_bgMap G f h (τ.toFun ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val (by omega)
    (τ.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val (by omega) hmono
  have L2 := sp_bgMap G f h 0 (Nat.zero_le _) (τ.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val
    (by omega) (Nat.zero_le _)
  have L3 := sp_assoc G h 0 (f.toFun ⟨0, Nat.zero_lt_succ m⟩).val
    (f.toFun ⟨(τ.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val, by omega⟩).val (Nat.zero_le _)
    (f.mono _ _ (Nat.zero_le _))
  unfold phiVal adjMap
  dsimp only
  rw [L1]
  by_cases hs : s.val = j.val + 1
  · rw [if_pos hs, if_pos hs]
    unfold Xc cj
    rw [L2]
    simp only [gm, gi]
    show _ = _ * ((segProd G h 0 (f.toFun ⟨(τ.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val, by omega⟩).val)⁻¹ * x *
      segProd G h 0 (f.toFun ⟨(τ.toFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val, by omega⟩).val)
    rw [L3]
    group
    rfl
  · rw [if_neg hs, if_neg hs]
    rfl

def isoInv (G : Grp) : SSetHom (adjS G).toSSet (LBG G) where
  toFun := fun n xh => phiHom G xh.1 xh.2
  naturality := fun {m n} f xh => by
    apply hom_ext_bg
    intro k p j
    exact inv_nat_val G f xh p.1 p.2 j

theorem iso_left (G : Grp) (n : Nat) (F : (LBG G).obj n) :
    (isoInv G).toFun n ((isoHom G).toFun n F) = F := by
  apply hom_ext_bg
  intro k p j
  exact (rigid G F k p.1 p.2 j).symm

theorem iso_right (G : Grp) (n : Nat) (xh : (adjS G).toSSet.obj n) :
    (isoHom G).toFun n ((isoInv G).toFun n xh) = xh := by
  obtain ⟨x, h⟩ := xh
  apply Prod.ext
  · show phiVal G x h (cst ⟨0, Nat.zero_lt_succ n⟩) ⟨1, by omega⟩ ⟨0, by omega⟩ = x
    unfold phiVal
    rw [if_pos rfl]
    show segProd G h 0 0 * cj G x (segProd G h 0 0) = x
    rw [sp_le G h 0 0 le_rfl]
    simp [cj]
  · funext j
    show phiVal G x h (SimplexHom.id n) ⟨0, Nat.zero_lt_succ n⟩ j = h j
    unfold phiVal
    rw [if_neg (by simp), mul_one]
    exact sp_one G h j.val j.isLt

def theIso (G : Grp) : SSetIso (LBG G) (adjS G).toSSet where
  toHom := isoHom G
  invHom := isoInv G
  left_inv := iso_left G
  right_inv := iso_right G

/-! the circle itself -/

def constK (k : Nat) : SimplexHom k 0 where
  toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
  mono := fun _ _ _ => le_rfl

def compHom {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  toFun := fun k x => g.toFun k (f.toFun k x)
  naturality := fun φ x => by rw [f.naturality, g.naturality]

def projC : SSetHom (PX 0) circS.toSSet where
  toFun := fun _ p => p.2
  naturality := fun _ _ => rfl

def inclC : SSetHom circS.toSSet (PX 0) where
  toFun := fun k s => (constK k, s)
  naturality := fun f s => by
    show (constK _, circleMap f s) = (SimplexHom.comp (constK _) f, circleMap f s)
    rfl

theorem fin0_eq {α : Type} (a b : Fin 0 → α) : a = b := funext (fun i => i.elim0)

def circBij (G : Grp) : Bij (SSetHom circS.toSSet (BGs G)) G.Carrier where
  toFun := fun F => F.toFun 1 ⟨1, by omega⟩ ⟨0, by omega⟩
  invFun := fun g => compHom (phiHom G g Fin.elim0) inclC
  left_inv := fun F => by
    apply hom_ext_bg
    intro k s j
    have r := rigid G (compHom F projC) k (constK k) s j
    have e : h0 G (compHom F projC) = Fin.elim0 := fin0_eq _ _
    rw [e] at r
    exact r.symm
  right_inv := fun g => congrArg Prod.fst (iso_right G 0 (g, Fin.elim0))

end OMA.S_mo_168584

namespace OMA.S_mo_168584

theorem bg_face_formulas (G : Grp) (n : Nat) (g : Fin (n + 1) → G.Carrier) :
          (∀ j : Fin n,
            (bgS G).toSSet.face ⟨0, Nat.zero_lt_succ (n + 1)⟩ g j =
              g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ∧
          (∀ j : Fin n,
            (bgS G).toSSet.face ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ g j =
              g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ∧
          (∀ (i : Fin (n + 2)) (_ : 0 < i.val) (_ : i.val < n + 1) (j : Fin n),
            (bgS G).toSSet.face i g j =
              if j.val + 1 = i.val then
                G.mul (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                      (g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              else if j.val < i.val then
                g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
              else
                g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
  refine ⟨fun j => ?_, fun j => ?_, fun i hi0 hin j => ?_⟩
  · show segProd G g ((coface _).toFun _).val ((coface _).toFun _).val = _
    rw [coface_val, coface_val]
    simp only [Nat.not_lt_zero, if_false]
    exact sp_one G g _ _
  · show segProd G g ((coface _).toFun _).val ((coface _).toFun _).val = _
    have hj := j.isLt
    rw [coface_val, coface_val]
    simp only
    rw [if_pos (by omega), if_pos (by omega)]
    exact sp_one G g _ _
  · show segProd G g ((coface _).toFun _).val ((coface _).toFun _).val = _
    have hj := j.isLt
    rw [coface_val, coface_val]
    simp only
    by_cases h1 : j.val + 1 = i.val
    · rw [if_pos (by omega), if_neg (by omega), if_pos h1]
      rw [sp_assoc G g j.val (j.val + 1) (j.val + 1 + 1) (by omega) (by omega),
        sp_one G g j.val (by omega), sp_one G g (j.val + 1) (by omega)]
      rfl
    · rw [if_neg h1]
      by_cases h2 : j.val < i.val
      · rw [if_pos h2, if_pos h2, if_pos (by omega)]
        exact sp_one G g _ _
      · rw [if_neg h2, if_neg h2, if_neg (by omega)]
        exact sp_one G g _ _

theorem bg_deg_formula (G : Grp) (n : Nat) (i : Fin (n + 1)) (g : Fin n → G.Carrier) (j : Fin (n + 1)) :
          (bgS G).toSSet.deg i g j =
            if hlt : j.val < i.val then
              g ⟨j.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt)⟩
            else if heq : j.val = i.val then
              G.one
            else
              g ⟨j.val - 1, by omega⟩ := by
  show segProd G g ((codeg _).toFun _).val ((codeg _).toFun _).val = _
  have hj := j.isLt
  have hi := i.isLt
  rw [codeg_val, codeg_val]
  simp only
  by_cases h1 : j.val < i.val
  · rw [dif_pos h1, if_pos (by omega), if_pos (by omega)]
    exact sp_one G g _ _
  · rw [dif_neg h1]
    by_cases h2 : j.val = i.val
    · rw [dif_pos h2, if_pos (by omega), if_neg (by omega)]
      exact sp_le G g _ _ (by omega)
    · rw [dif_neg h2, if_neg (by omega), if_neg (by omega)]
      have : j.val + 1 - 1 = j.val - 1 + 1 := by omega
      rw [this]
      exact sp_one G g _ _

theorem adj_formulas (G : Grp) :
        (∀ (n : Nat) (x : G.Carrier) (h : Fin (n + 1) → G.Carrier),
          (adjS G).toSSet.face ⟨0, Nat.zero_lt_succ (n + 1)⟩ (x, h) =
            (G.mul (G.mul (G.inv (h ⟨0, Nat.zero_lt_succ n⟩)) x) (h ⟨0, Nat.zero_lt_succ n⟩),
             (bgS G).toSSet.face ⟨0, Nat.zero_lt_succ (n + 1)⟩ h)) ∧
        (∀ (n : Nat) (i : Fin (n + 2)) (_ : 0 < i.val) (x : G.Carrier) (h : Fin (n + 1) → G.Carrier),
          (adjS G).toSSet.face i (x, h) =
            (x, (bgS G).toSSet.face i h)) ∧
        (∀ (n : Nat) (i : Fin (n + 1)) (x : G.Carrier) (h : Fin n → G.Carrier),
          (adjS G).toSSet.deg i (x, h) =
            (x, (bgS G).toSSet.deg i h)) := by
  refine ⟨fun n x h => ?_, fun n i hi x h => ?_, fun n i x h => ?_⟩
  · apply Prod.ext
    · show cj G x (segProd G h 0 ((coface _).toFun _).val) = _
      rw [coface_val]
      simp only [Nat.not_lt_zero, if_false]
      rw [sp_one G h 0 (by omega)]
      rfl
    · rfl
  · apply Prod.ext
    · show cj G x (segProd G h 0 ((coface _).toFun _).val) = _
      rw [coface_val]
      simp only
      rw [if_pos hi, sp_le G h 0 0 le_rfl]
      simp [cj]
    · rfl
  · apply Prod.ext
    · show cj G x (segProd G h 0 ((codeg _).toFun _).val) = _
      rw [codeg_val]
      simp only
      rw [if_pos (Nat.zero_le _), sp_le G h 0 0 le_rfl]
      simp [cj]
    · rfl

end OMA.S_mo_168584

namespace OMA.S_mo_168584

theorem x0_inv (G : Grp) (n : Nat) (x : G.Carrier) (h : Fin n → G.Carrier) :
    x0 G ((isoInv G).toFun n (x, h)) = x :=
  congrArg Prod.fst (iso_right G n (x, h))

theorem h0_inv (G : Grp) (n : Nat) (x : G.Carrier) (h : Fin n → G.Carrier) :
    h0 G ((isoInv G).toFun n (x, h)) = h :=
  congrArg Prod.snd (iso_right G n (x, h))

theorem eq_of_x0 (G : Grp) (F F' : (LBG G).obj 0) (h : x0 G F = x0 G F') : F = F' := by
  rw [← iso_left G 0 F, ← iso_left G 0 F']
  show (isoInv G).toFun 0 (x0 G F, h0 G F) = (isoInv G).toFun 0 (x0 G F', h0 G F')
  rw [h, fin0_eq (h0 G F) (h0 G F')]

theorem face1_x0 (G : Grp) (E : (LBG G).obj 1) :
    x0 G ((LBG G).face ⟨1, Nat.lt_succ_self 1⟩ E) = x0 G E := by
  have := congrArg Prod.fst ((isoHom G).naturality (coface ⟨1, Nat.lt_succ_self 1⟩) E)
  refine this.trans ?_
  show cj G (x0 G E) (segProd G (h0 G E) 0 0) = x0 G E
  rw [sp_le G _ 0 0 le_rfl]
  simp [cj]

theorem face0_x0 (G : Grp) (E : (LBG G).obj 1) :
    x0 G ((LBG G).face ⟨0, Nat.zero_lt_succ 1⟩ E) = cj G (x0 G E) (h0 G E ⟨0, by omega⟩) := by
  have := congrArg Prod.fst ((isoHom G).naturality (coface ⟨0, Nat.zero_lt_succ 1⟩) E)
  refine this.trans ?_
  show cj G (x0 G E) (segProd G (h0 G E) 0 1) = _
  rw [sp_one G _ 0 (by omega)]

theorem homot_iff (G : Grp) (F1 F2 : (LBG G).obj 0) :
    SimplicialHomotopic (LBG G) F1 F2 ↔ ConjRel G (x0 G F1) (x0 G F2) := by
  constructor
  · rintro ⟨e, he1, he0⟩
    refine ⟨h0 G e ⟨0, by omega⟩, ?_⟩
    have a1 := face1_x0 G e
    have a0 := face0_x0 G e
    rw [he1] at a1
    rw [he0] at a0
    rw [a1, a0]
    rfl
  · rintro ⟨c, hc⟩
    let E := (isoInv G).toFun 1 (x0 G F1, fun _ => c)
    refine ⟨E, ?_, ?_⟩
    · apply eq_of_x0
      rw [face1_x0, x0_inv]
    · apply eq_of_x0
      rw [face0_x0, x0_inv, h0_inv]
      exact hc

def quotBij (G : Grp) : Bij (Quot (SimplicialHomotopic (LBG G))) (Quot (ConjRel G)) where
  toFun := Quot.lift (fun F => Quot.mk _ (x0 G F))
    (fun a b hab => Quot.sound ((homot_iff G a b).mp hab))
  invFun := Quot.lift (fun x => Quot.mk _ ((isoInv G).toFun 0 (x, Fin.elim0)))
    (fun a b hab => Quot.sound ((homot_iff G _ _).mpr (by rw [x0_inv, x0_inv]; exact hab)))
  left_inv := fun q => by
    induction q using Quot.ind with
    | mk F =>
      show Quot.mk _ ((isoInv G).toFun 0 (x0 G F, Fin.elim0)) = Quot.mk _ F
      congr 1
      apply eq_of_x0
      rw [x0_inv]
  right_inv := fun q => by
    induction q using Quot.ind with
    | mk x =>
      show Quot.mk _ (x0 G ((isoInv G).toFun 0 (x, Fin.elim0))) = Quot.mk _ x
      rw [x0_inv]

def centBij (G : Grp) (F : (LBG G).obj 0) :
    Bij { H : (LBG G).obj 1 //
              (LBG G).face ⟨1, Nat.lt_succ_self 1⟩ H = F ∧
              (LBG G).face ⟨0, Nat.zero_lt_succ 1⟩ H = F }
        { h : G.Carrier // G.mul (G.mul (G.inv h) (x0 G F)) h = x0 G F } where
  toFun := fun H => ⟨h0 G H.1 ⟨0, by omega⟩, by
    have a1 := face1_x0 G H.1
    have a0 := face0_x0 G H.1
    rw [H.2.1] at a1
    rw [H.2.2] at a0
    exact (congrArg (fun z => cj G z (h0 G H.1 ⟨0, by omega⟩)) a1).trans a0.symm⟩
  invFun := fun c => ⟨(isoInv G).toFun 1 (x0 G F, fun _ => c.1), by
    constructor
    · apply eq_of_x0
      rw [face1_x0, x0_inv]
    · apply eq_of_x0
      rw [face0_x0, x0_inv, h0_inv]
      exact c.2⟩
  left_inv := fun H => by
    apply Subtype.ext
    show (isoInv G).toFun 1 (x0 G F, fun _ => h0 G H.1 ⟨0, by omega⟩) = H.1
    have a1 := face1_x0 G H.1
    rw [H.2.1] at a1
    have hh : (fun _ : Fin 1 => h0 G H.1 ⟨0, by omega⟩) = h0 G H.1 := by
      funext i
      exact congrArg (h0 G H.1) (Subsingleton.elim _ _)
    rw [hh, a1]
    exact iso_left G 1 H.1
  right_inv := fun c => by
    apply Subtype.ext
    show h0 G ((isoInv G).toFun 1 (x0 G F, fun _ => c.1)) ⟨0, by omega⟩ = c.1
    rw [h0_inv]

/-! S3 -/

def S3 : Grp where
  Carrier := Equiv.Perm (Fin 3)
  one := 1
  mul := fun a b => a * b
  inv := fun a => a⁻¹
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul := inv_mul_cancel
  mul_inv := mul_inv_cancel

noncomputable def perm3Equiv : Equiv.Perm (Fin 3) ≃ Fin 6 :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin]; rfl)

def clsP (σ : Equiv.Perm (Fin 3)) : Fin 3 :=
  if σ = 1 then 0 else if σ * σ = 1 then 1 else 2

def repP : Fin 3 → Equiv.Perm (Fin 3)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Equiv.swap 0 1
  | _ => Equiv.swap 0 1 * Equiv.swap 1 2

theorem clsP_conj (σ c : Equiv.Perm (Fin 3)) : clsP (c⁻¹ * σ * c) = clsP σ := by
  unfold clsP
  have e1 : c⁻¹ * σ * c = 1 ↔ σ = 1 := by
    constructor
    · intro h
      have : σ = c * (c⁻¹ * σ * c) * c⁻¹ := by group
      rw [this, h]; group
    · intro h; rw [h]; group
  have e2 : (c⁻¹ * σ * c) * (c⁻¹ * σ * c) = 1 ↔ σ * σ = 1 := by
    have : (c⁻¹ * σ * c) * (c⁻¹ * σ * c) = c⁻¹ * (σ * σ) * c := by group
    rw [this]
    constructor
    · intro h
      have : σ * σ = c * (c⁻¹ * (σ * σ) * c) * c⁻¹ := by group
      rw [this, h]; group
    · intro h; rw [h]; group
  by_cases h1 : σ = 1
  · rw [if_pos (e1.mpr h1), if_pos h1]
  · rw [if_neg (fun h => h1 (e1.mp h)), if_neg h1]
    by_cases h2 : σ * σ = 1
    · rw [if_pos (e2.mpr h2), if_pos h2]
    · rw [if_neg (fun h => h2 (e2.mp h)), if_neg h2]

theorem clsP_rep : ∀ i : Fin 3, clsP (repP i) = i := by decide

theorem rep_conj : ∀ σ : Equiv.Perm (Fin 3), ∃ c : Equiv.Perm (Fin 3), c⁻¹ * repP (clsP σ) * c = σ := by
  decide

def s3QuotBij : Bij (Quot (ConjRel S3)) (Fin 3) where
  toFun := Quot.lift clsP (fun a b ⟨c, hc⟩ => by
    rw [← hc]; exact (clsP_conj a c).symm)
  invFun := fun i => Quot.mk _ (repP i)
  left_inv := fun q => by
    induction q using Quot.ind with
    | mk σ =>
      show Quot.mk _ (repP (clsP σ)) = Quot.mk _ σ
      exact Quot.sound (rep_conj σ)
  right_inv := fun i => clsP_rep i

def bijComp {α β γ : Type} (e1 : Bij α β) (e2 : Bij β γ) : Bij α γ where
  toFun := fun a => e2.toFun (e1.toFun a)
  invFun := fun c => e1.invFun (e2.invFun c)
  left_inv := fun a => by rw [e2.left_inv, e1.left_inv]
  right_inv := fun c => by rw [e1.right_inv, e2.right_inv]

noncomputable def lbs3Bij : Bij ((LBG S3).obj 0) (Fin 6) where
  toFun := fun F => perm3Equiv (x0 S3 F)
  invFun := fun i => (isoInv S3).toFun 0 (perm3Equiv.symm i, Fin.elim0)
  left_inv := fun F => by
    apply eq_of_x0
    exact (x0_inv S3 0 _ _).trans (perm3Equiv.symm_apply_apply _)
  right_inv := fun i => by
    show perm3Equiv (x0 S3 ((isoInv S3).toFun 0 (perm3Equiv.symm i, Fin.elim0))) = i
    exact (congrArg perm3Equiv (x0_inv S3 0 (perm3Equiv.symm i) Fin.elim0)).trans
      (perm3Equiv.apply_symm_apply _)

theorem s3_witness : ∃ F1 F2 : (LBG S3).obj 0, F1 ≠ F2 ∧ SimplicialHomotopic (LBG S3) F1 F2 := by
  refine ⟨(isoInv S3).toFun 0 (Equiv.swap 0 1, Fin.elim0),
    (isoInv S3).toFun 0 (Equiv.swap 1 2, Fin.elim0), ?_, ?_⟩
  · intro h
    have := (x0_inv S3 0 (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) Fin.elim0).symm.trans
      ((congrArg (x0 S3) h).trans (x0_inv S3 0 (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) Fin.elim0))
    have hne : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by decide
    exact hne this
  · have hc : (Equiv.swap 0 2 : Equiv.Perm (Fin 3))⁻¹ * Equiv.swap 0 1 * Equiv.swap 0 2 =
        Equiv.swap 1 2 := by decide
    refine (homot_iff S3 _ _).mpr ⟨Equiv.swap 0 2, ?_⟩
    exact (congrArg (fun z => S3.mul (S3.mul (S3.inv (Equiv.swap 0 2)) z) (Equiv.swap 0 2))
      (x0_inv S3 0 (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) Fin.elim0)).trans
      (hc.trans (x0_inv S3 0 (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) Fin.elim0).symm)

end OMA.S_mo_168584

theorem OMA.solution : type_of% @OMA.S_mo_168584.main := by
  refine ⟨S_mo_168584.circS, fun G => S_mo_168584.bgS G, fun G => S_mo_168584.adjS G,
    ⟨by intros; rfl, ?_, ?_, by intros; rfl, fun G n g => S_mo_168584.bg_face_formulas G n g,
      fun G n i g j => S_mo_168584.bg_deg_formula G n i g j,
      fun G => ⟨S_mo_168584.circBij G, fun F => rfl⟩⟩,
    fun G => ⟨(S_mo_168584.adj_formulas G).1, (S_mo_168584.adj_formulas G).2.1,
      (S_mo_168584.adj_formulas G).2.2, ⟨S_mo_168584.theIso G⟩⟩, ?_, ?_⟩
  · exact @Subsingleton.elim (Fin 1) _ _ _
  · exact @Subsingleton.elim (Fin 1) _ _ _
  · intro G LBG ev0
    exact ⟨fun F1 F2 => S_mo_168584.homot_iff G F1 F2, ⟨S_mo_168584.quotBij G⟩,
      fun F => ⟨S_mo_168584.centBij G F⟩⟩
  · refine ⟨S_mo_168584.S3, ?_⟩
    intro LBS3
    exact ⟨⟨⟨S_mo_168584.perm3Equiv, S_mo_168584.perm3Equiv.symm,
        S_mo_168584.perm3Equiv.symm_apply_apply, S_mo_168584.perm3Equiv.apply_symm_apply⟩⟩,
      ⟨S_mo_168584.lbs3Bij⟩, S_mo_168584.s3_witness,
      ⟨S_mo_168584.bijComp (S_mo_168584.quotBij S_mo_168584.S3) S_mo_168584.s3QuotBij⟩⟩
