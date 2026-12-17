/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @AkiRA-COM-FP (upstream commit aa5f8e834d7f1d00626e7e8e76a0d62c620f7a2a).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/bufoproover/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-373829.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_373829
import Mathlib

namespace RigidCounter

abbrev V := Fin 21

def anchor : Fin 3 → V := ![18, 19, 20]
def near : Fin 3 → V := ![14, 16, 4]
def w (i : V) : ℕ := if i = 18 then 360 else if i = 19 then 120 else if i = 20 then 40 else 1

structure P where
  fst : V
  snd : Fin (w fst)

def encode (x : P) : Sigma fun i : V => Fin (w i) := ⟨x.1, x.2⟩

lemma encode_inj : Function.Injective encode := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change (@Sigma.mk V (fun k : V => Fin (w k)) i a) = ⟨j, b⟩ at h
  cases h
  rfl

instance : DecidableEq P := fun x y => decidable_of_iff (encode x = encode y)
  ⟨fun h => encode_inj h, congrArg encode⟩

instance : Finite P := Finite.of_injective encode encode_inj

def base (i : V) : P := ⟨i, ⟨0, by unfold w; split_ifs <;> decide⟩⟩

@[simp] lemma base_idx (i : V) : (base i).1 = i := rfl

def edge (i j : V) : Prop := (i.val, j.val) ∈
  ([(0,1),(2,1),(2,3),(4,3),(4,5),(6,5),(6,7),(8,7),(8,9),(10,9),(10,11),(0,11),
    (0,12),(6,13),(14,12),(15,13),(14,18),(15,18),(2,16),(8,17),(19,16),(19,17),(4,20),(10,20)] : List (ℕ × ℕ))

instance (i j : V) : Decidable (edge i j) := by unfold edge; infer_instance

def low (i : V) : Prop := i.val ∈ ([0,2,4,6,8,10,14,15,19] : List ℕ)

instance (i : V) : Decidable (low i) := by unfold low; infer_instance

lemma roles : ∀ i j : V, edge i j → low i ∧ ¬ low j := by decide

instance : PartialOrder P where
  le x y := x = y ∨ edge x.1 y.1
  lt x y := (x = y ∨ edge x.1 y.1) ∧ ¬(y = x ∨ edge y.1 x.1)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := Or.inl rfl
  le_trans x y z h h' := by
    rcases h with rfl | h
    · exact h'
    rcases h' with rfl | h'
    · exact Or.inr h
    exact ((roles _ _ h).2 (roles _ _ h').1).elim
  le_antisymm x y h h' := by
    rcases h with h | h
    · exact h
    rcases h' with h' | h'
    · exact h'.symm
    exact ((roles _ _ h).2 (roles _ _ h').1).elim

lemma leP (x y : P) : x ≤ y ↔ x = y ∨ edge x.1 y.1 := Iff.rfl

def step (i j : V) : Prop := i = j ∨ edge i j ∨ edge j i

instance (i j : V) : Decidable (step i j) := by unfold step; infer_instance

lemma step_symm {i j : V} (h : step i j) : step j i := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

lemma map_le_step (f : P →o P) {x y : P} (h : x ≤ y) : step (f x).1 (f y).1 :=
  ((leP _ _).mp (f.monotone h)).imp (congrArg P.fst) Or.inl

lemma map_step (f : P →o P) {x y : P} (h : step x.1 y.1) (hne : x.1 ≠ y.1) :
    step (f x).1 (f y).1 := by
  rcases h with h | h | h
  · exact (hne h).elim
  · exact map_le_step f (Or.inr h)
  · exact step_symm (map_le_step f (Or.inr h))

def dist (k : Fin 3) (i : V) : ℕ :=
  (![![3,4,5,6,5,4,3,4,5,6,5,4,2,2,1,1,6,6,0,7,6],
     ![4,3,2,3,4,5,4,3,2,3,4,5,5,5,6,6,1,1,7,0,5],
     ![3,4,3,2,1,2,3,4,3,2,1,2,4,4,5,5,4,4,6,5,0]] : Fin 3 → V → ℕ) k i

set_option maxHeartbeats 3000000 in
lemma lip : ∀ (k : Fin 3) (i j : V), step i j → dist k i ≤ dist k j + 1 := by decide

set_option maxHeartbeats 3000000 in
lemma prev : ∀ (k : Fin 3) (i : V), i ≠ anchor k →
    ∃ j : V, step i j ∧ j ≠ i ∧ dist k j + 1 = dist k i := by decide

lemma dist_zero : ∀ k : Fin 3, dist k (anchor k) = 0 := by decide

def flipV : V → V := ![6,7,8,9,10,11,0,1,2,3,4,5,13,12,15,14,17,16,18,19,20]

set_option maxHeartbeats 3000000 in
lemma dom : ∀ i j : V, (∀ k : Fin 3, dist k j ≤ dist k i) → j = i ∨ j = flipV i := by decide

lemma shortSlot : ∀ i : V, i.val < 18 → w i = 1 := by decide

lemma small_eq {x y : P} (hx : x.1.val < 18) (h : x.1 = y.1) : x = y := by
  cases x with
  | mk i a =>
    cases y with
    | mk j b =>
      dsimp at hx h
      subst j
      have hw : w i = 1 := shortSlot i hx
      have hab : a = b := Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
      cases hab
      rfl

lemma dist_map (f : P →o P) (k : Fin 3) {a : P} (ha : a.1 = anchor k)
    (hfa : (f a).1 = anchor k) (x : P) (hx : x.1 ≠ anchor k) :
    dist k (f x).1 ≤ dist k x.1 := by
  suffices goal : ∀ n (y : P), dist k y.1 = n → (y = a ∨ y.1 ≠ anchor k) →
      dist k (f y).1 ≤ n by
    exact goal _ x rfl (Or.inr hx)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy he
    rcases he with rfl | he
    · rw [hfa, dist_zero]
      exact Nat.zero_le _
    obtain ⟨j, hj, hjne, hd⟩ := prev k y.1 he
    have hex : ∃ z : P, z.1 = j ∧ (z = a ∨ z.1 ≠ anchor k) := by
      by_cases hja : j = anchor k
      · exact ⟨a, ha.trans hja.symm, Or.inl rfl⟩
      · exact ⟨base j, rfl, Or.inr hja⟩
    obtain ⟨z, hz, hz'⟩ := hex
    have hs : step (f y).1 (f z).1 := map_step f (hz ▸ hj) (by rw [hz]; exact Ne.symm hjne)
    have hb := lip k _ _ hs
    have hc := ih (dist k z.1) (by rw [hz]; omega) z rfl hz'
    rw [hz] at hc
    omega

lemma near_ok : ∀ k : Fin 3, step (anchor k) (near k) ∧ anchor k ≠ near k := by decide

lemma same_dist (f : P →o P) (k : Fin 3) {a x : P} (ha : a.1 = anchor k)
    (hfa : (f a).1 = anchor k) (hx : x.1 = anchor k) : dist k (f x).1 ≤ 2 := by
  have hn := near_ok k
  have h₁ : step (f x).1 (f (base (near k))).1 :=
    map_step f (by simpa only [hx, base_idx] using hn.1) (by simpa only [hx, base_idx] using hn.2)
  have h₂ : step (f a).1 (f (base (near k))).1 :=
    map_step f (by simpa only [ha, base_idx] using hn.1) (by simpa only [ha, base_idx] using hn.2)
  have h₃ := lip k _ _ h₁
  have h₄ := lip k _ _ (step_symm h₂)
  rw [hfa, dist_zero] at h₄
  omega

def Rigid (f : P →o P) : Prop := ∀ e : P ≃o P,
  Function.Commute (f : P → P) (e : P → P) → e = OrderIso.refl P

lemma unhit_inj (f : P →o P) (hr : Rigid f) {x y : P} (hxy : x.1 = y.1)
    (hx : x ∉ Set.range f) (hy : y ∉ Set.range f) (hf : f x = f y) : x = y := by
  classical
  by_contra hn
  let s := Equiv.swap x y
  have hp (z : P) : (s z).1 = z.1 := by
    by_cases hzx : z = x
    · subst z
      simpa [s] using hxy.symm
    by_cases hzy : z = y
    · subst z
      simpa [s] using hxy
    rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  let e : P ≃o P := ⟨s, by intro a b; simp [leP, hp]⟩
  have hc : Function.Commute (f : P → P) (e : P → P) := by
    intro z
    change f (s z) = s (f z)
    have hfx : f z ≠ x := fun h => hx ⟨z, h⟩
    have hfy : f z ≠ y := fun h => hy ⟨z, h⟩
    rw [Equiv.swap_apply_of_ne_of_ne hfx hfy]
    by_cases hzx : z = x
    · subst z
      simpa [s] using hf.symm
    by_cases hzy : z = y
    · subst z
      simpa [s] using hf
    rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have he := congrArg (fun g : P ≃o P => g x) (hr e hc)
  exact hn (by simpa [e, s] using he.symm)

def block (i : V) : Finset P :=
  Finset.univ.map ⟨fun a : Fin (w i) => ⟨i, a⟩, by intro a b h; cases h; rfl⟩

@[simp] lemma mem_block {i : V} {x : P} : x ∈ block i ↔ x.1 = i := by
  cases x with
  | mk j a =>
    constructor
    · intro h
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h
      exact (congrArg P.fst hb).symm
    · intro h
      change j = i at h
      subst j
      exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩

@[simp] lemma card_block (i : V) : (block i).card = w i := by simp [block]

def cut (k : Fin 3) : Finset V := Finset.univ.filter (fun i : V => i.val < 18 ∨ 18 + k.val < i.val)

def region (k : Fin 3) : Finset P := (cut k).biUnion block

@[simp] lemma mem_region {k : Fin 3} {x : P} : x ∈ region k ↔ x.1 ∈ cut k := by
  simp [region, Finset.mem_biUnion, eq_comm]

lemma region_bound : ∀ k : Fin 3, (∑ i ∈ cut k, w i) = (![178,58,18] : Fin 3 → ℕ) k := by decide

lemma card_region (k : Fin 3) : (region k).card ≤ (![178,58,18] : Fin 3 → ℕ) k := by
  rw [← region_bound k]
  simpa only [region, card_block] using (Finset.card_biUnion_le (s := cut k) (t := block))

lemma count (f : P →o P) (hr : Rigid f) (i : V) (out src : Finset P)
    (ho : ∀ x ∈ block i, f x ∈ out) (hi : ∀ x, f x ∈ block i → x ∈ src) :
    w i ≤ out.card + src.card := by
  let hit := src.image f
  have hsub : block i ⊆ (block i \ hit) ∪ hit := by
    intro x hx
    by_cases hh : x ∈ hit
    · exact Finset.mem_union_right _ hh
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hh⟩)
  have hu : Set.InjOn (f : P → P) (↑(block i \ hit) : Set P) := by
    intro x hx y hy he
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_sdiff.mp hy
    have aux {z : P} (hz₁ : z ∈ block i) (hz₂ : z ∉ hit) : z ∉ Set.range f := by
      rintro ⟨t, rfl⟩
      exact hz₂ (Finset.mem_image.mpr ⟨t, hi t hz₁, rfl⟩)
    exact unhit_inj f hr ((mem_block.mp hx₁).trans (mem_block.mp hy₁).symm)
      (aux hx₁ hx₂) (aux hy₁ hy₂) he
  have hout : ((block i \ hit).image f).card ≤ out.card := Finset.card_le_card (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ho y (Finset.mem_sdiff.mp hy).1)
  rw [Finset.card_image_of_injOn hu] at hout
  calc
    w i = (block i).card := (card_block i).symm
    _ ≤ ((block i \ hit) ∪ hit).card := Finset.card_le_card hsub
    _ ≤ (block i \ hit).card + hit.card := Finset.card_union_le _ _
    _ ≤ out.card + src.card := Nat.add_le_add hout Finset.card_image_le

def Touch (f : P →o P) (k : Fin 3) : Prop := ∃ a : P, a.1 = anchor k ∧ (f a).1 = anchor k

lemma cut_cases : ∀ (k : Fin 3) (i : V), i ∈ cut k ∨ i = anchor k ∨ ∃ l : Fin 3, l < k ∧ i = anchor l := by decide

lemma far : ∀ k l : Fin 3, k ≠ l → 2 < dist k (anchor l) := by decide

lemma pre_region (f : P →o P) (k : Fin 3) (hprev : ∀ l, l < k → Touch f l)
    (hno : ¬ Touch f k) (x : P) (hfx : f x ∈ block (anchor k)) : x ∈ region k := by
  have hf := mem_block.mp hfx
  rcases cut_cases k x.1 with hc | he | ⟨l, hl, hx⟩
  · exact mem_region.mpr hc
  · exact (hno ⟨x, he, hf⟩).elim
  · obtain ⟨a, ha, hfa⟩ := hprev l hl
    have hm := same_dist f l ha hfa hx
    rw [hf] at hm
    exact ((not_lt_of_ge hm) (far l k (ne_of_lt hl))).elim

lemma prev_zero : ∀ l : Fin 3, ¬ l < 0 := by decide
lemma prev_one : ∀ l : Fin 3, l < 1 → l = 0 := by decide
lemma prev_two : ∀ l : Fin 3, l < 2 → l = 0 ∨ l = 1 := by decide

lemma touch_zero (f : P →o P) (hr : Rigid f) : Touch f 0 := by
  by_contra hn
  have ho (x : P) (hx : x ∈ block (anchor 0)) : f x ∈ region 0 := by
    rcases cut_cases 0 (f x).1 with hc | he | ⟨l, hl, _⟩
    · exact mem_region.mpr hc
    · exact (hn ⟨x, mem_block.mp hx, he⟩).elim
    · exact (prev_zero l hl).elim
  have h := count f hr _ _ _ ho (pre_region f 0 (fun l hl => (prev_zero l hl).elim) hn)
  have hc := card_region 0
  change 360 ≤ (region 0).card + (region 0).card at h
  change (region 0).card ≤ 178 at hc
  omega

lemma out_one (f : P →o P) (hno : ¬ Touch f 1) (x : P) (hx : x ∈ block (anchor 1)) :
    f x ∈ region 1 ∪ {f (base 16)} := by
  rcases cut_cases 1 (f x).1 with hc | he | ⟨l, hl, hh⟩
  · exact Finset.mem_union_left _ (mem_region.mpr hc)
  · exact (hno ⟨x, mem_block.mp hx, he⟩).elim
  · obtain rfl := prev_one l hl
    have hx' := mem_block.mp hx
    have hl' : x ≤ base 16 := Or.inr (by rw [hx']; decide)
    have he : f x = f (base 16) := by
      rcases (leP _ _).mp (f.monotone hl') with he | he
      · exact he
      · have hh' := (roles _ _ he).1
        rw [hh] at hh'
        exact ((by decide : ¬ low (anchor 0)) hh').elim
    exact Finset.mem_union_right _ (Finset.mem_singleton.mpr he)

lemma touch_one (f : P →o P) (hr : Rigid f) (h₀ : Touch f 0) : Touch f 1 := by
  by_contra hn
  have hprev (l : Fin 3) (hl : l < 1) : Touch f l := prev_one l hl ▸ h₀
  have h := count f hr _ _ _ (out_one f hn) (pre_region f 1 hprev hn)
  have hc := card_region 1
  have hu := Finset.card_union_le (region 1) {f (base 16)}
  rw [Finset.card_singleton] at hu
  change 120 ≤ _ at h
  change (region 1).card ≤ 58 at hc
  omega

lemma out_two (f : P →o P) (h₁ : Touch f 1) (hno : ¬ Touch f 2) (x : P)
    (hx : x ∈ block (anchor 2)) : f x ∈ region 2 ∪ {f (base 4)} := by
  have hx' := mem_block.mp hx
  rcases cut_cases 2 (f x).1 with hc | he | ⟨l, hl, hh⟩
  · exact Finset.mem_union_left _ (mem_region.mpr hc)
  · exact (hno ⟨x, hx', he⟩).elim
  · rcases prev_two l hl with rfl | rfl
    · obtain ⟨a, ha, hfa⟩ := h₁
      have hm := dist_map f 1 ha hfa x (by rw [hx']; decide)
      rw [hx', hh] at hm
      exact ((by decide : ¬ dist 1 (anchor 0) ≤ dist 1 (anchor 2)) hm).elim
    · have hl' : base 4 ≤ x := Or.inr (by rw [hx']; decide)
      have he : f (base 4) = f x := by
        rcases (leP _ _).mp (f.monotone hl') with he | he
        · exact he
        · have hh' := (roles _ _ he).2
          rw [hh] at hh'
          exact (hh' (by decide)).elim
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr he.symm)

lemma touch_two (f : P →o P) (hr : Rigid f) (h₀ : Touch f 0) (h₁ : Touch f 1) : Touch f 2 := by
  by_contra hn
  have hprev (l : Fin 3) (hl : l < 2) : Touch f l := by
    rcases prev_two l hl with rfl | rfl
    · exact h₀
    · exact h₁
  have h := count f hr _ _ _ (out_two f h₁ hn) (pre_region f 2 hprev hn)
  have hc := card_region 2
  have hu := Finset.card_union_le (region 2) {f (base 4)}
  rw [Finset.card_singleton] at hu
  change 40 ≤ _ at h
  change (region 2).card ≤ 18 at hc
  omega

lemma anchor_cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

lemma all_touch (f : P →o P) (hr : Rigid f) (k : Fin 3) : Touch f k := by
  have h₀ := touch_zero f hr
  have h₁ := touch_one f hr h₀
  rcases anchor_cases k with rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact touch_two f hr h₀ h₁

lemma small_ne : ∀ (i : V) (k : Fin 3), i.val < 18 → i ≠ anchor k := by decide

def parent : V → V := ![0,0,1,2,3,4,5,6,7,8,9,10,0,6,12,13,2,8,0,0,0]

lemma parent_ok : ∀ i : V, i.val < 18 → i ≠ 0 → (parent i).val < i.val ∧ step i (parent i) ∧
    ¬ step i (flipV (parent i)) ∧ ¬ step (flipV i) (parent i) := by decide

lemma consistent (g : V → V)
    (hg : ∀ i : V, i.val < 18 → g i = i ∨ g i = flipV i)
    (hs : ∀ i : V, i.val < 18 → i ≠ 0 → step (g i) (g (parent i)))
    (i : V) (hi : i.val < 18) : (g i = i ↔ g 0 = 0) := by
  suffices h : ∀ n (j : V), j.val = n → j.val < 18 → (g j = j ↔ g 0 = 0) by
    exact h _ i rfl hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj hsmall
    by_cases hz : j = 0
    · subst j
      rfl
    obtain ⟨hp, _, hn₁, hn₂⟩ := parent_ok j hsmall hz
    have hps : (parent j).val < 18 := hp.trans hsmall
    have hsmall_step := hs j hsmall hz
    have hchoice : g j = j ↔ g (parent j) = parent j := by
      constructor
      · intro hj'
        rcases hg (parent j) hps with he | he
        · exact he
        · rw [hj', he] at hsmall_step
          exact (hn₁ hsmall_step).elim
      · intro hp'
        rcases hg j hsmall with he | he
        · exact he
        · rw [hp', he] at hsmall_step
          exact (hn₂ hsmall_step).elim
    exact hchoice.trans (ih _ (hp.trans_le hj.le) _ rfl hps)

lemma flipV_involutive : Function.Involutive flipV := by
  change ∀ i : V, flipV (flipV i) = i
  decide

lemma flipV_small : ∀ i : V, i.val < 18 → (flipV i).val < 18 := by decide
lemma flipV_big : ∀ i : V, ¬ i.val < 18 → flipV i = i := by decide
lemma flipV_edge : ∀ i j : V, edge (flipV i) (flipV j) ↔ edge i j := by decide

def flip (x : P) : P := if x.1.val < 18 then base (flipV x.1) else x

@[simp] lemma flip_idx (x : P) : (flip x).1 = flipV x.1 := by
  by_cases hx : x.1.val < 18
  · simp [flip, hx]
  · simpa [flip, hx] using (flipV_big x.1 hx).symm

lemma flip_involutive : Function.Involutive flip := by
  intro x
  by_cases hx : x.1.val < 18
  · apply (small_eq hx _).symm
    rw [flip_idx, flip_idx, flipV_involutive]
  · rw [show flip x = x from if_neg hx, show flip x = x from if_neg hx]

def flipIso : P ≃o P :=
  ⟨⟨flip, flip, flip_involutive, flip_involutive⟩, by
    intro x y
    change flip x ≤ flip y ↔ x ≤ y
    simp only [leP, flip_idx, flipV_edge, flip_involutive.injective.eq_iff]⟩

lemma small_mode (f : P →o P) (ht : ∀ k, Touch f k) :
    (∀ x : P, x.1.val < 18 → (f x).1 = x.1) ∨
    (∀ x : P, x.1.val < 18 → (f x).1 = flipV x.1) := by
  have hp (x : P) (hx : x.1.val < 18) : (f x).1 = x.1 ∨ (f x).1 = flipV x.1 := by
    apply dom
    intro k
    obtain ⟨a, ha, hfa⟩ := ht k
    exact dist_map f k ha hfa x (small_ne x.1 k hx)
  let g (i : V) := (f (base i)).1
  have hg (i : V) (hi : i.val < 18) : g i = i ∨ g i = flipV i := hp (base i) hi
  have hs (i : V) (hi : i.val < 18) (hn : i ≠ 0) : step (g i) (g (parent i)) := by
    have h := parent_ok i hi hn
    exact map_step f h.2.1 (fun he => h.1.ne (congrArg Fin.val he).symm)
  have hc (x : P) (hx : x.1.val < 18) : ((f x).1 = x.1 ↔ g 0 = 0) := by
    have h := consistent g hg hs x.1 hx
    have he : base x.1 = x := (small_eq (x := x) (y := base x.1) hx rfl).symm
    dsimp only [g] at h ⊢
    rwa [he] at h
  by_cases h0 : g 0 = 0
  · exact Or.inl (fun x hx => (hc x hx).mpr h0)
  · exact Or.inr (fun x hx => (hp x hx).resolve_left (fun h => h0 ((hc x hx).mp h)))

lemma near_pair : ∀ k : Fin 3, (near k).val < 18 ∧ step (anchor k) (flipV (near k)) ∧
    anchor k ≠ flipV (near k) := by decide

lemma pin : ∀ (k : Fin 3) (i : V), step i (near k) → step i (flipV (near k)) → i = anchor k := by decide

lemma map_big (f : P →o P) (ht : ∀ k, Touch f k) (k : Fin 3) {x : P} (hx : x.1 = anchor k) :
    (f x).1 = anchor k := by
  have hn := near_ok k
  have hp := near_pair k
  have h₁ : step (f x).1 (f (base (near k))).1 :=
    map_step f (by simpa only [hx, base_idx] using hn.1) (by simpa only [hx, base_idx] using hn.2)
  have h₂ : step (f x).1 (f (base (flipV (near k)))).1 :=
    map_step f (by simpa only [hx, base_idx] using hp.2.1) (by simpa only [hx, base_idx] using hp.2.2)
  rcases small_mode f ht with hm | hm
  · rw [hm (base (near k)) hp.1, base_idx] at h₁
    rw [hm (base (flipV (near k))) (flipV_small _ hp.1), base_idx] at h₂
    exact pin k _ h₁ h₂
  · rw [hm (base (near k)) hp.1, base_idx] at h₁
    rw [hm (base (flipV (near k))) (flipV_small _ hp.1), base_idx, flipV_involutive] at h₂
    exact pin k _ h₂ h₁

lemma big_anchor : ∀ i : V, ¬ i.val < 18 → ∃ k : Fin 3, i = anchor k := by decide

lemma no_rigid (f : P →o P) (hr : Rigid f) : False := by
  have ht := all_touch f hr
  have hc : Function.Commute (f : P → P) (flipIso : P → P) := by
    intro x
    change f (flip x) = flip (f x)
    by_cases hx : x.1.val < 18
    · have hs : (flip x).1.val < 18 := by rw [flip_idx]; exact flipV_small _ hx
      rcases small_mode f ht with hm | hm
      · have h₁ : f x = x := (small_eq hx (hm x hx).symm).symm
        have h₂ : f (flip x) = flip x := (small_eq hs (hm _ hs).symm).symm
        rw [h₁, h₂]
      · have h₁ : f x = flip x := (small_eq hs (by rw [flip_idx, hm x hx])).symm
        have h₂ : f (flip x) = flip (flip x) := by
          rw [flip_involutive]
          apply (small_eq hx _).symm
          rw [hm _ hs, flip_idx, flipV_involutive]
        rw [h₁, h₂]
    · obtain ⟨k, hk⟩ := big_anchor x.1 hx
      have hfx := (map_big f ht k hk).trans hk.symm
      have h₁ : flip x = x := if_neg hx
      have h₂ : flip (f x) = f x := if_neg (by rw [hfx]; exact hx)
      rw [h₁, h₂]
  have he := congrArg (fun e : P ≃o P => (e (base 0)).1) (hr flipIso hc)
  exact (by decide : (6 : V) ≠ 0) he

end RigidCounter

open RigidCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373829.main) := by
  intro H
  obtain ⟨f, hf⟩ := H (ULift RigidCounter.P)
  let g : P →o P := ⟨fun x => (f (ULift.up x)).down, fun _ _ h => f.monotone h⟩
  apply no_rigid g
  intro e he
  let E : ULift P ≃o ULift P :=
    ⟨⟨fun x => ULift.up (e x.down), fun x => ULift.up (e.symm x.down),
      fun x => congrArg ULift.up (e.symm_apply_apply x.down),
      fun x => congrArg ULift.up (e.apply_symm_apply x.down)⟩,
      fun {x y} => e.map_rel_iff⟩
  have hE := hf E (fun x => congrArg ULift.up (he x.down))
  ext x
  exact congrArg (fun a : ULift P ≃o ULift P => (a (ULift.up x)).down) hE
