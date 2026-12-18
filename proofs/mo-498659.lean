/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 85eb1d35151ff876a446d6303b8fd6cb9adb51cc).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/bufoproover/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-498659.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_498659

namespace Laser
open Set

def zz (x : ZMod 3) : ℤ := x.val
def rr (x : ZMod 3) : ℝ := (zz x : ℝ)
@[simp] lemma zz_cast (x : ZMod 3) : (zz x : ZMod 3) = x := by simp [zz]
lemma rr_cases (x : ZMod 3) : rr x = 0 ∨ rr x = 1 ∨ rr x = 2 := by
  fin_cases x <;> norm_num [rr, zz, ZMod.val]
lemma rr_zero : rr 0 = 0 := by change ((0 : ℤ) : ℝ) = 0; norm_num
lemma rr_one : rr 1 = 1 := by change ((1 : ℤ) : ℝ) = 1; norm_num
lemma rr_two : rr 2 = 2 := by change ((2 : ℤ) : ℝ) = 2; norm_num
lemma rr_inj : Function.Injective rr := by
  intro x y h
  unfold rr at h
  have h' : zz x = zz y := by exact_mod_cast h
  simpa only [zz_cast] using congrArg (fun i : ℤ => (i : ZMod 3)) h'

def dz (a b : ZMod 3) : ℤ := zz b - zz a
@[simp] lemma dz_mod (a b : ZMod 3) : (dz a b : ZMod 3) = b-a := by simp [dz]
lemma dz_real (a b : ZMod 3) : (dz a b : ℝ) = rr b - rr a := by simp [dz, rr]

set_option maxHeartbeats 3000000 in
lemma rowTypes (a b x y : ZMod 3) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : 0 < s+t) (hd : dz a b ≠ 0) (he : dz x y ≠ 0)
    (h : rr a - s * (dz a b : ℝ) = rr x - t * (dz x y : ℝ)) :
    dz a b = dz x y ∨ (dz a b = 2 * dz x y ∧ 2*s ≤ t) ∨
      (dz x y = 2 * dz a b ∧ 2*t ≤ s) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    norm_num [dz, rr, zz, ZMod.val] at hd <;>
    norm_num [dz, rr, zz, ZMod.val] at he <;>
    norm_num [dz, rr, zz, ZMod.val] at h <;>
    norm_num [dz, rr, zz, ZMod.val] <;> linarith

lemma mod2 (a b : ℤ) (h : a = 2*b) : (a : ZMod 3) = -(b : ZMod 3) := by
  rw [h, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 3) = -1 by decide, neg_one_mul]

lemma zeroDet (a b x y : Fin 2 → ZMod 3) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : 0 < s+t)
    (hdm : ∀ i, (dz (a i) (b i) : ZMod 3) ≠ 0)
    (hem : ∀ i, (dz (x i) (y i) : ZMod 3) ≠ 0)
    (h : ∀ i, rr (a i) - s * (dz (a i) (b i) : ℝ) = rr (x i) - t * (dz (x i) (y i) : ℝ))
    (hm : ((dz (a 0) (b 0) * dz (x 1) (y 1) - dz (a 1) (b 1) * dz (x 0) (y 0) : ℤ) : ZMod 3) = 0) :
    dz (a 0) (b 0) * dz (x 1) (y 1) - dz (a 1) (b 1) * dz (x 0) (y 0) = 0 := by
  have hd i : dz (a i) (b i) ≠ 0 := fun h0 => hdm i (by rw [h0, Int.cast_zero])
  have he i : dz (x i) (y i) ≠ 0 := fun h0 => hem i (by rw [h0, Int.cast_zero])
  let d := dz (a 0) (b 0)
  let e := dz (x 0) (y 0)
  let f := dz (a 1) (b 1)
  let g := dz (x 1) (y 1)
  change d*g-f*e = 0
  change ((d*g-f*e : ℤ) : ZMod 3) = 0 at hm
  push_cast at hm
  have hn : (d : ZMod 3) * (f : ZMod 3) ≠ 0 := mul_ne_zero (hdm 0) (hdm 1)
  have aux (D E : ℤ) (hh : D = E) : (E : ZMod 3) = (D : ZMod 3) := by rw [hh]
  have aux' (D E : ℤ) (hh : D = 2*E) : (E : ZMod 3) = -(D : ZMod 3) := by rw [mod2 D E hh, neg_neg]
  have hh₀ : d = e ∨ (d = 2*e ∧ 2*s ≤ t) ∨ (e = 2*d ∧ 2*t ≤ s) := rowTypes _ _ _ _ s t hs ht hst (hd 0) (he 0) (h 0)
  have hh₁ : f = g ∨ (f = 2*g ∧ 2*s ≤ t) ∨ (g = 2*f ∧ 2*t ≤ s) := rowTypes _ _ _ _ s t hs ht hst (hd 1) (he 1) (h 1)
  have contra (h' : (d : ZMod 3) * (f : ZMod 3) = -((d : ZMod 3) * (f : ZMod 3))) : False := by
    have hz : (2 : ZMod 3) * ((d : ZMod 3) * (f : ZMod 3)) = 0 := by linear_combination h'
    exact hn ((mul_eq_zero.mp hz).resolve_left (by decide))
  rcases hh₀ with H | ⟨H,hst'⟩ | ⟨H,hts'⟩ <;>
    rcases hh₁ with K | ⟨K,hst''⟩ | ⟨K,hts''⟩
  · rw [H, K]; ring
  · rw [aux _ _ H, aux' _ _ K] at hm
    exact (contra (by linear_combination -hm)).elim
  · rw [aux _ _ H, mod2 _ _ K] at hm
    exact (contra (by linear_combination -hm)).elim
  · rw [aux' _ _ H, aux _ _ K] at hm
    exact (contra (by linear_combination hm)).elim
  · rw [H,K]; ring
  · exfalso; linarith
  · rw [mod2 _ _ H, aux _ _ K] at hm
    exact (contra (by linear_combination hm)).elim
  · exfalso; linarith
  · rw [H,K]; ring

abbrev G (k : ℕ) := Fin k → ZMod 3
abbrev P (k : ℕ) := Fin k → ℝ
variable {k : ℕ}

def full (a b : G k) : Finset (G k) := {a,b,fun i => -a i-b i}

lemma full_cases {a b z : G k} : z ∈ full a b ↔ z = a ∨ z = b ∨ z = (fun i => -a i-b i) := by
  simp [full]

lemma full_symm (a b : G k) : full a b = full b a := by
  ext z
  have he : (fun i => -a i-b i) = (fun i => -b i-a i) := by funext i; ring
  simp only [full_cases, ← he]
  tauto

lemma full_card (a b : G k) : (full a b).card ≤ 3 := by
  unfold full
  calc
    _ ≤ ({b, fun i => -a i-b i} : Finset (G k)).card + 1 := Finset.card_insert_le _ _
    _ ≤ 3 := by have h := Finset.card_insert_le b ({fun i => -a i-b i} : Finset (G k)); simpa using Nat.add_le_add_right h 1

lemma full_param {a b z : G k} (t : ZMod 3) (h : ∀ i, z i = a i + t*(b i-a i)) : z ∈ full a b := by
  have ht : t = 0 ∨ t = 1 ∨ t = -1 := by
    fin_cases t
    · exact Or.inl (Eq.refl (0 : ZMod 3))
    · exact Or.inr (Or.inl (Eq.refl (1 : ZMod 3)))
    · exact Or.inr (Or.inr (show (2 : ZMod 3) = -1 by decide))
  rcases ht with rfl | rfl | rfl
  · exact full_cases.mpr (Or.inl (funext fun i => by simpa using h i))
  · exact full_cases.mpr (Or.inr (Or.inl (funext fun i => by simpa using h i)))
  · apply full_cases.mpr; right; right
    funext i
    rw [h]
    have h2 : (2 : ZMod 3) = -1 := by decide
    linear_combination (a i) * h2

lemma exists_diff {a b : G k} (hne : a ≠ b) : ∃ i, (dz (a i) (b i) : ZMod 3) ≠ 0 := by
  by_contra! h
  apply hne
  funext i
  exact (sub_eq_zero.mp (by simpa using h i : b i-a i = 0)).symm

lemma full_minors {a b z : G k} (i : Fin k) (hi : (dz (a i) (b i) : ZMod 3) ≠ 0)
    (h : ∀ j, dz (a j) (z j) * dz (a i) (b i) = dz (a i) (z i) * dz (a j) (b j)) : z ∈ full a b := by
  apply full_param ((z i-a i)/(b i-a i))
  intro j
  have hh := congrArg (fun x : ℤ => (x : ZMod 3)) (h j)
  push_cast at hh
  simp only [dz_mod] at hh hi
  field_simp [hi]
  linear_combination hh

lemma full_inter {a b x y : G k} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hab : a ≠ b) (hxy : x ≠ y)
    (h : ∀ i, rr (a i) - s * (dz (a i) (b i) : ℝ) = rr (x i) - t * (dz (x i) (y i) : ℝ)) :
    ∃ z, z ∈ full a b ∧ z ∈ full x y := by
  let D (i : Fin k) := dz (a i) (b i)
  let E (i : Fin k) := dz (x i) (y i)
  let F (i : Fin k) := dz (x i) (a i)
  have hR (i : Fin k) : (F i : ℝ) = s*(D i : ℝ)-t*(E i : ℝ) := by
    dsimp [F,D,E]; rw [dz_real]; linarith [h i]
  by_cases H : ∃ i j, ((D i * E j - D j * E i : ℤ) : ZMod 3) ≠ 0
  · obtain ⟨i,j,hD⟩ := H
    let Δ := D i*E j-D j*E i
    let U := F i*E j-F j*E i
    let V := D i*F j-D j*F i
    change (Δ : ZMod 3) ≠ 0 at hD
    have hu : (U : ℝ) = s * (Δ : ℝ) := by
      dsimp [U, Δ]; push_cast
      linear_combination (E j : ℝ) * hR i - (E i : ℝ) * hR j
    have hv : (V : ℝ) = -t * (Δ : ℝ) := by
      dsimp [V, Δ]; push_cast
      linear_combination (D i : ℝ) * hR j - (D j : ℝ) * hR i
    let u := (U : ZMod 3) / (Δ : ZMod 3)
    let w := (V : ZMod 3) / (Δ : ZMod 3)
    refine ⟨fun l => a l - u*(b l-a l), full_param (-u) (by intro l; ring), full_param w ?_⟩
    intro l
    have heR : (Δ : ℝ) * (F l : ℝ) = (U : ℝ) * (D l : ℝ) + (V : ℝ) * (E l : ℝ) := by rw [hR, hu, hv]; ring
    have heI : Δ * F l = U * D l + V * E l := by exact_mod_cast heR
    have heM := congrArg (fun m : ℤ => (m : ZMod 3)) heI
    push_cast at heM
    simp only [D,E,F,dz_mod] at heM
    dsimp [u,w]
    field_simp [hD]
    linear_combination heM
  · push Not at H
    by_cases hs0 : s+t = 0
    · have hax : a = x := by
        have hsz : s = 0 := by linarith
        have htz : t = 0 := by linarith
        funext i
        apply sub_eq_zero.mp
        have hh : F i = 0 := by exact_mod_cast (show (F i : ℝ) = 0 by simp [hR, hsz, htz])
        have hm := congrArg (fun I : ℤ => (I : ZMod 3)) hh
        simpa [F] using hm
      subst x
      exact ⟨a, full_cases.mpr (Or.inl rfl), full_cases.mpr (Or.inl rfl)⟩
    · have hp : 0 < s+t := lt_of_le_of_ne (add_nonneg hs ht) (Ne.symm hs0)
      obtain ⟨i,hi⟩ := exists_diff hab
      obtain ⟨j,hj⟩ := exists_diff hxy
      have hM (l m : Fin k) : (D l : ZMod 3) * (E m : ZMod 3) = (D m : ZMod 3) * (E l : ZMod 3) := by
        apply sub_eq_zero.mp
        exact_mod_cast H l m
      have hzero (l : Fin k) : (D l : ZMod 3) = 0 ↔ (E l : ZMod 3) = 0 := by
        constructor
        · intro hl
          have hh := hM l i
          rw [hl, zero_mul] at hh
          exact (mul_eq_zero.mp hh.symm).resolve_left hi
        · intro hl
          have hh := hM l j
          rw [hl, mul_zero] at hh
          exact (mul_eq_zero.mp hh).resolve_right hj
      have zzero (u v : ZMod 3) (h0 : (dz u v : ZMod 3) = 0) : dz u v = 0 := by
        simp only [dz_mod, sub_eq_zero] at h0
        simp [h0, dz]
      refine ⟨x, full_minors i hi ?_, full_cases.mpr (Or.inl rfl)⟩
      intro l
      have hdet : D i * E l - D l * E i = 0 := by
        by_cases h0 : (D l : ZMod 3) = 0
        · have hd0 := zzero _ _ h0
          have he0 := zzero _ _ ((hzero l).mp h0)
          change D l = 0 at hd0
          change E l = 0 at he0
          simp [hd0, he0]
        · have ei : (E i : ZMod 3) ≠ 0 := mt (hzero i).mpr hi
          have el : (E l : ZMod 3) ≠ 0 := mt (hzero l).mpr h0
          exact zeroDet ![a i,a l] ![b i,b l] ![x i,x l] ![y i,y l] s t hs ht hp
            (fun u => by fin_cases u; exact hi; exact h0)
            (fun u => by fin_cases u; exact ei; exact el)
            (fun u => by fin_cases u; exact h i; exact h l) (H i l)
      have heR : (D i : ℝ) * (E l : ℝ) - (D l : ℝ) * (E i : ℝ) = 0 := by exact_mod_cast hdet
      have haux : F l * D i = F i * D l := by
        have hh : (F l : ℝ) * (D i : ℝ) = (F i : ℝ) * (D l : ℝ) := by
          linear_combination (D i : ℝ) * hR l - (D l : ℝ) * hR i - t * heR
        exact_mod_cast hh
      dsimp [F,D] at haux
      unfold dz at haux ⊢
      linear_combination -haux

def Vis (p q : P k) (x : G k) : Prop := (fun i => rr (x i)) ∈ segment ℝ p q

def Ray (p : P k) (x y : G k) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ ∀ i, p i = rr (x i) - t*(dz (x i) (y i) : ℝ)

lemma segparam {p q : P k} {x : G k} : Vis p q x ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i, rr (x i) = p i + t * (q i - p i) := by
  unfold Vis
  constructor
  · rintro ⟨a,b,ha,hb,hab,h⟩
    refine ⟨b,hb,by linarith,?_⟩
    intro i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have he : a = 1-b := by linarith
    rw [he] at hi
    rw [← hi]
    ring
  · rintro ⟨t,ht,ht',h⟩
    refine ⟨1-t,t,by linarith,ht,by ring,?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h i]
    ring

lemma vis_rays {p q : P k} {a b : G k} (ha : Vis p q a) (hb : Vis p q b) (hab : a ≠ b) :
    (Ray p a b ∧ Ray q b a) ∨ (Ray p b a ∧ Ray q a b) := by
  obtain ⟨s,hs,hs',hsa⟩ := segparam.mp ha
  obtain ⟨t,ht,ht',htb⟩ := segparam.mp hb
  have hne : s ≠ t := by
    intro he
    apply hab
    funext i
    apply rr_inj
    rw [hsa,htb,he]
  have gen (x y : G k) (u w : ℝ) (hu : 0 ≤ u) (hw : w ≤ 1) (huw : u < w)
      (hx : ∀ i, rr (x i) = p i + u*(q i-p i))
      (hy : ∀ i, rr (y i) = p i + w*(q i-p i)) : Ray p x y ∧ Ray q y x := by
    have hpos := sub_pos.mpr huw
    refine ⟨⟨u/(w-u),div_nonneg hu hpos.le,?_⟩,⟨(1-w)/(w-u),div_nonneg (sub_nonneg.mpr hw) hpos.le,?_⟩⟩
    · intro i
      rw [dz_real,hx,hy]
      field_simp [hpos.ne']
      ring
    · intro i
      rw [dz_real,hx,hy]
      field_simp [hpos.ne']
      ring
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (gen a b s t hs ht' h hsa htb)
  · exact Or.inr (gen b a t s ht hs' h htb hsa)

lemma vis_complete {p q : P k} {a b z : G k} (hab : a ≠ b) (ha : Vis p q a) (hb : Vis p q b) (hz : Vis p q z) : z ∈ full a b := by
  obtain ⟨i,hi⟩ := exists_diff hab
  apply full_minors i hi
  intro j
  obtain ⟨s,_,_,hs⟩ := segparam.mp ha
  obtain ⟨t,_,_,ht⟩ := segparam.mp hb
  obtain ⟨u,_,_,hu⟩ := segparam.mp hz
  have H : (dz (a j) (z j) : ℝ) * (dz (a i) (b i) : ℝ) =
      (dz (a i) (z i) : ℝ) * (dz (a j) (b j) : ℝ) := by
    simp only [dz_real, hs, ht, hu]
    ring
  exact_mod_cast H

lemma adjacent {p q r : P k} {a b x y : G k} (hab : a ≠ b) (hxy : x ≠ y)
    (ha : Vis p q a) (hb : Vis p q b) (hx : Vis q r x) (hy : Vis q r y) :
    ∃ z, z ∈ full a b ∧ z ∈ full x y := by
  have gen {a b x y : G k} (hab : a ≠ b) (hxy : x ≠ y) (h1 : Ray q a b) (h2 : Ray q x y) :
      ∃ z, z ∈ full a b ∧ z ∈ full x y := by
    obtain ⟨s,hs,hsa⟩ := h1
    obtain ⟨t,ht,htx⟩ := h2
    exact full_inter hs ht hab hxy (fun i => (hsa i).symm.trans (htx i))
  rcases vis_rays ha hb hab with H | H <;> rcases vis_rays hx hy hxy with K | K
  · rw [full_symm a b]; exact gen hab.symm hxy H.2 K.1
  · rw [full_symm a b, full_symm x y]; exact gen hab.symm hxy.symm H.2 K.1
  · exact gen hab hxy H.2 K.1
  · rw [full_symm x y]; exact gen hab hxy.symm H.2 K.1

def Inner (p : P k) : Prop := ∀ i, 0 < p i ∧ p i < 2

def center : G k := fun _ => 1

lemma ray_center {p : P k} {a b : G k} (hp : Inner p) (h : Ray p a b) : a = center := by
  obtain ⟨s,hs,he⟩ := h
  funext i
  apply rr_inj
  change rr (a i) = rr 1
  rw [rr_one]
  have hi := he i
  rw [dz_real] at hi
  obtain ⟨h0,h2⟩ := hp i
  rcases rr_cases (a i) with h | h | h
  · rw [h] at hi
    exfalso
    have hb : 0 ≤ rr (b i) := by rcases rr_cases (b i) with h' | h' | h' <;> linarith
    nlinarith [mul_nonneg hs hb]
  · exact h
  · rw [h] at hi
    exfalso
    have hb : 0 ≤ 2-rr (b i) := by rcases rr_cases (b i) with h' | h' | h' <;> linarith
    nlinarith [mul_nonneg hs hb]

set_option maxHeartbeats 3000000 in
lemma reverse_coord (b x y : ZMod 3) (s t : ℝ) (hs : 1 ≤ s) (ht : 0 ≤ t)
    (hm : -(1 : ZMod 3)-b = -x-y)
    (he : 1+s*(rr b-1) = rr x-t*(rr y-rr x)) : x = b ∧ y = 1 := by
  fin_cases b <;> fin_cases x <;> fin_cases y <;>
    first | exact ⟨rfl,rfl⟩ | (exfalso; exact (show ¬ _ by decide) hm) |
      (norm_num [rr,zz,ZMod.val] at he; linarith)

lemma rr_opposite (b : ZMod 3) : rr (-1-b) = 2-rr b := by
  fin_cases b
  · change rr 2 = 2-rr 0
    rw [rr_two, rr_zero, sub_zero]
  · change rr 1 = 2-rr 1
    rw [rr_one]; norm_num
  · change rr 0 = 2-rr 2
    rw [rr_zero, rr_two, sub_self]

lemma firstOverlap {p q r : P k} {a b x y : G k} (hp : Inner p)
    (hab : a ≠ b) (hxy : x ≠ y) (ha : Vis p q a) (hb : Vis p q b) (hx : Vis q r x) (hy : Vis q r y) :
    ∃ z, Vis p q z ∧ z ∈ full x y := by
  have gen {a b x y : G k} (hpa : Ray p a b) (hqb : Ray q b a) (hqx : Ray q x y)
      (ha : Vis p q a) (hb : Vis p q b) (hx : Vis q r x) (hy : Vis q r y) (hxy : x ≠ y)
      (meet : ∃ z, z ∈ full a b ∧ z ∈ full x y) : ∃ z, Vis p q z ∧ z ∈ full x y := by
    have hcent := ray_center hp hpa
    subst a
    obtain ⟨z,hz,hz'⟩ := meet
    rcases full_cases.mp hz with rfl | rfl | rfl
    · exact ⟨_,ha,hz'⟩
    · exact ⟨_,hb,hz'⟩
    · obtain ⟨s,hs,hsq⟩ := hqb
      have hq (i : Fin k) : q i = 1 + (1+s)*(rr (b i)-1) := by
        rw [hsq, dz_real]
        simp only [center, rr_one]
        ring
      have bridge (hh : Vis q r (fun i => -center i-b i)) : Vis q r b := by
        let o : G k := fun i => -center i-b i
        have hbo : Vis q (fun i => rr (o i)) b := by
          refine segparam.mpr ⟨s/(2+s), div_nonneg hs (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith), ?_⟩
          intro i
          rw [hq]
          change rr (b i) = _ + _ * (rr (-1-b i) - _)
          rw [rr_opposite]
          field_simp [show 2+s ≠ 0 by linarith]
          ring
        have cv : Convex ℝ (segment ℝ q r) := convex_segment q r
        exact cv.segment_subset (left_mem_segment ℝ q r) hh hbo
      rcases full_cases.mp hz' with H | H | H
      · exact ⟨_,hb,vis_complete hxy hx hy (bridge (H.symm ▸ hx))⟩
      · exact ⟨_,hb,vis_complete hxy hx hy (bridge (H.symm ▸ hy))⟩
      · obtain ⟨t,ht,htq⟩ := hqx
        have hxb : x = b := by
          funext i
          refine (reverse_coord (b i) (x i) (y i) (1+s) t (by linarith) ht (congrFun H i) ?_).1
          rw [← hq, htq, dz_real]
        exact ⟨b,hb,full_cases.mpr (Or.inl hxb.symm)⟩
  have meet := adjacent hab hxy ha hb hx hy
  rcases vis_rays ha hb hab with H | H <;> rcases vis_rays hx hy hxy with K | K
  · exact gen H.1 H.2 K.1 ha hb hx hy hxy meet
  · rw [full_symm x y] at meet ⊢
    exact gen H.1 H.2 K.1 ha hb hy hx hxy.symm meet
  · rw [full_symm a b] at meet
    exact gen H.1 H.2 K.1 hb ha hx hy hxy meet
  · rw [full_symm a b, full_symm x y] at meet
    rw [full_symm x y]
    exact gen H.1 H.2 K.1 hb ha hy hx hxy.symm meet

def hits (p q : P k) [DecidablePred (Vis p q)] : Finset (G k) := Finset.univ.filter (Vis p q)

open scoped Classical

@[simp] lemma mem_hits {p q : P k} {x : G k} : x ∈ hits p q ↔ Vis p q x := by
  simp [hits]

lemma union_capacity {α : Type} [DecidableEq α] (W : ℕ → Finset α) (S : ℕ → Prop) [DecidablePred S]
    (h0 : (W 0).card ≤ 1 + (if S 0 then 1 else 0))
    (hW : ∀ j, (W (j+1)).card ≤ if S (j+1) then 3 else 1)
    (hI : ∀ j, S j → S (j+1) → ∃ z, z ∈ W j ∧ z ∈ W (j+1)) (n : ℕ) :
    ((Finset.range (n+1)).biUnion W).card ≤ 2*n+1+(if S n then 1 else 0) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert]
    let U := (Finset.range (n+1)).biUnion W
    change U.card ≤ _ at ih
    change (W (n+1) ∪ U).card ≤ _
    have h := Finset.card_union_add_card_inter (W (n+1)) U
    have hn := hW n
    by_cases hs : S (n+1) <;> by_cases ht : S n <;> simp only [hs, ht, if_true, if_false] at hn ih ⊢
    · obtain ⟨z,hz,hz'⟩ := hI n ht hs
      have hh : 0 < (W (n+1) ∩ U).card := by
        apply Finset.card_pos.mpr
        exact ⟨z, Finset.mem_inter.mpr ⟨hz',Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (by omega),hz⟩⟩⟩
      omega
    all_goals omega

lemma first_card {p q : P k} (hp : Inner p) : (hits p q).card ≤ 2 := by
  have earlier {a b : G k} (ha : Vis p q a) (hb : Vis p q b) (hab : a ≠ b) : a = center ∨ b = center := by
    rcases vis_rays ha hb hab with h | h
    · exact Or.inl (ray_center hp h.1)
    · exact Or.inr (ray_center hp h.1)
  by_cases h : 1 < (hits p q).card
  · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
    have sub : hits p q ⊆ ({a,b} : Finset (G k)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra! hn
      rcases earlier (mem_hits.mp ha) (mem_hits.mp hb) hab with he | he
      · rcases earlier (mem_hits.mp hb) (mem_hits.mp hx) (Ne.symm hn.2) with h' | h'
        · exact hab (he.trans h'.symm)
        · exact hn.1 (h'.trans he.symm)
      · rcases earlier (mem_hits.mp ha) (mem_hits.mp hx) (Ne.symm hn.1) with h' | h'
        · exact hab (h'.trans he.symm)
        · exact hn.2 (h'.trans he.symm)
    have hc := Finset.card_le_card sub
    have hd := Finset.card_insert_le a ({b} : Finset (G k))
    rw [Finset.card_singleton] at hd
    omega
  · omega

lemma pathBound (v : ℕ → P k) (n : ℕ) (hstart : Inner (v 0)) :
    ((Finset.range (n+1)).biUnion (fun j => hits (v j) (v (j+1)))).card ≤ 2*(n+1) := by
  let A (j : ℕ) := hits (v j) (v (j+1))
  let S (j : ℕ) := 1 < (A j).card
  have ex (j : ℕ) : ∃ T : Finset (G k), A j ⊆ T ∧
      (¬S j → T = A j) ∧ (S j → ∃ a ∈ A j, ∃ b ∈ A j, a ≠ b ∧ T = full a b) := by
    by_cases hj : S j
    · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hj
      exact ⟨full a b,fun x hx => vis_complete hab (mem_hits.mp ha) (mem_hits.mp hb) (mem_hits.mp hx),
        fun h => (h hj).elim,fun _ => ⟨a,ha,b,hb,hab,rfl⟩⟩
    · exact ⟨A j,le_rfl,fun _ => rfl,fun h => (hj h).elim⟩
  choose T hT using ex
  let W (j : ℕ) := if j = 0 then A 0 else T j
  have hw0 : (W 0).card ≤ 1 + (if S 0 then 1 else 0) := by
    by_cases he : S 0
    · simpa [W,he] using first_card hstart
    · simpa [W,he] using (Nat.le_of_not_gt he : (A 0).card ≤ 1)
  have hw (j : ℕ) : (W (j+1)).card ≤ if S (j+1) then 3 else 1 := by
    by_cases he : S (j+1)
    · obtain ⟨a,ha,b,hb,hab,hfull⟩ := (hT _).2.2 he
      simpa [W, he, hfull] using full_card a b
    · simpa [W,he,(hT _).2.1 he] using (Nat.le_of_not_gt he : (A (j+1)).card ≤ 1)
  have hi (j : ℕ) (hj : S j) (hj' : S (j+1)) : ∃ z, z ∈ W j ∧ z ∈ W (j+1) := by
    obtain ⟨a,ha,b,hb,hab,hfull⟩ := (hT j).2.2 hj
    obtain ⟨x,hx,y,hy,hxy,hfull'⟩ := (hT (j+1)).2.2 hj'
    have ha' := mem_hits.mp ha
    have hb' := mem_hits.mp hb
    have hx' := mem_hits.mp hx
    have hy' := mem_hits.mp hy
    by_cases he : j = 0
    · subst j
      obtain ⟨z,hz,hz'⟩ := firstOverlap hstart hab hxy ha' hb' hx' hy'
      exact ⟨z,by simpa [W,A] using hz,by simpa [W,hfull'] using hz'⟩
    · simpa [W,he,hfull,hfull'] using adjacent hab hxy ha' hb' hx' hy'
  have hs := union_capacity W S hw0 hw hi n
  have hh : ((Finset.range (n+1)).biUnion A).card ≤ ((Finset.range (n+1)).biUnion W).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨j,hj,hz'⟩ := Finset.mem_biUnion.mp hz
    refine Finset.mem_biUnion.mpr ⟨j,hj,?_⟩
    by_cases he : j = 0
    · simpa [W,he] using hz'
    · simpa [W,he] using (hT j).1 hz'
  change ((Finset.range (n+1)).biUnion A).card ≤ _
  by_cases h : S n <;> simp only [h,if_true,if_false] at hs <;> omega

end Laser

open Laser
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_498659.main := by
  intro k hk v _ h hp
  let m : ℕ := (3 ^ k - 1) / 2
  change Fin (m+1) → (Fin k → ℝ) at v
  have hcover (x : Fin k → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = 2) :
      ∃ j : Fin m, x ∈ segment ℝ (v j.castSucc) (v j.succ) := h x hx
  have ho : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have hpow : 3 ≤ 3 ^ k := by
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ]
      have hh : 0 < (3:ℕ)^k := by positivity
      omega
  have hm : 2*m+1 = 3^k := by dsimp only [m]; omega
  have hn : m-1+1 = m := by omega
  let w (j : ℕ) := if hj : j < m+1 then v ⟨j,hj⟩ else 0
  have hstart : Inner (w 0) := by
    have hz : 0 < m+1 := Nat.zero_lt_succ _
    rw [show w 0 = v 0 by exact dif_pos hz]
    exact hp
  have hcap := pathBound w (m-1) hstart
  rw [hn] at hcap
  have hall : (Finset.univ : Finset (G k)) ⊆ (Finset.range m).biUnion (fun j => hits (w j) (w (j+1))) := by
    intro x hx
    obtain ⟨j,hj⟩ := hcover (fun i => rr (x i)) (fun i => rr_cases (x i))
    refine Finset.mem_biUnion.mpr ⟨j.val,Finset.mem_range.mpr j.isLt,mem_hits.mpr ?_⟩
    have hl : j.val < m+1 := by have := j.isLt; omega
    have hr : j.val+1 < m+1 := by have := j.isLt; omega
    have hcast : (⟨j.val, hl⟩ : Fin (m+1)) = j.castSucc := by apply Fin.ext; rfl
    have hsucc : (⟨j.val+1, hr⟩ : Fin (m+1)) = j.succ := by apply Fin.ext; rfl
    simpa only [w,dif_pos hl,dif_pos hr,Vis,hcast,hsucc] using hj
  have hc := Finset.card_le_card hall
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc
  omega