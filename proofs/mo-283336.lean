/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @petepp2 (upstream commit fcaa5d38bcd96f53115e6f183634240d7883a7fd).
Proof from @bufoproover (PR #195952, commit 6c16acebeb9a62d8b94169a709e0e9276dd9f0ac).
Source: https://github.com/bufoproover/open-math-agents/blob/6c16acebeb9a62d8b94169a709e0e9276dd9f0ac/proofs/mo-283336.lean
Changes: added source attribution, normalized line endings, and removed an unused simp argument.
-/

import OMAStatements.S_mo_283336

namespace OMA.Retract

abbrev I := Fin 5
abbrev W := List (Fin 3)

theorem fresh (a b c d : I) : ∃ i : I, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  let s : Finset I := {a,b,c,d}
  have h : s.card ≤ 4 := by
    dsimp [s]
    calc
      _ ≤ ({b,c,d} : Finset I).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({c,d} : Finset I).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ 4 := by have h := Finset.card_insert_le c ({d} : Finset I); simp at h; omega
  have hs : s.card < (Finset.univ : Finset I).card := by simpa using Nat.lt_of_le_of_lt h (by decide : 4 < 5)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  exact ⟨i, by simpa [s] using hi⟩

def mid (i j : I) : I := if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

theorem mid_ne (i j : I) : mid i j ≠ i ∧ mid i j ≠ j := by
  revert i j
  decide

def cb {G : Type*} [Group G] (x y : G) : G := x*y*x⁻¹*y⁻¹

theorem cb_one {G : Type*} [Group G] {x y : G} : cb x y = 1 ↔ Commute x y := by
  change x*y*x⁻¹*y⁻¹ = 1 ↔ x*y = y*x
  constructor
  · intro h
    calc
      x*y = (x*y*x⁻¹*y⁻¹)*(y*x) := by group
      _ = _ := by rw [h, one_mul]
  · intro h
    rw [h]
    group

theorem ccb {G : Type*} [Group G] {x y z : G} (hx : Commute x z) (hy : Commute y z) : Commute (cb x y) z :=
  ((hx.mul_left hy).mul_left hx.inv_left).mul_left hy.inv_left

theorem cb_assoc {G : Type*} [Group G] {x y z a b : G}
    (ha : cb x y = a) (hb : cb y z = b)
    (haz : Commute b z) (hab : Commute a b) (hxz : Commute x z) :
    cb a z = cb x b := by
  have hx : y*x*y⁻¹ = a⁻¹*x := by rw [← ha]; unfold cb; group
  have hz : y*z*y⁻¹ = b*z := by rw [← hb]; unfold cb; group
  have hc : (a⁻¹*x)*(b*z) = (b*z)*(a⁻¹*x) := by
    rw [← hx, ← hz]
    calc
      _ = y*(x*z)*y⁻¹ := by group
      _ = y*(z*x)*y⁻¹ := by rw [hxz.eq]
      _ = _ := by group
  have hs : (a⁻¹*z)*(x*b) = (z*a⁻¹)*(b*x) := calc
    _ = (a⁻¹*x)*(b*z) := by
      simp only [mul_assoc]
      rw [← mul_assoc z x b, hxz.symm.eq, mul_assoc x z b, haz.symm.eq]
    _ = (b*z)*(a⁻¹*x) := hc
    _ = _ := by
      rw [haz.eq]; simp only [mul_assoc]
      rw [← mul_assoc b a⁻¹ x, hab.inv_left.symm.eq, mul_assoc a⁻¹ b x]
  have ht : Commute (cb x b) z := ccb hxz haz
  calc
    cb a z = a*((z*a⁻¹)*(b*x))*(b*x)⁻¹*z⁻¹ := by unfold cb; group
    _ = a*((a⁻¹*z)*(x*b))*(b*x)⁻¹*z⁻¹ := by rw [hs]
    _ = z * cb x b * z⁻¹ := by unfold cb; group
    _ = cb x b := by rw [ht.eq.symm]; group

section Roots
variable {G : Type*} [Group G] (X : I → I → W → G)

def C (n : ℕ) : Prop := ∀ i j k l u v, i ≠ j → k ≠ l → j ≠ k → i ≠ l →
  u.length ≤ n → v.length ≤ n → Commute (X i j u) (X k l v)

def M (n : ℕ) : Prop := ∀ i j k u v, i ≠ j → j ≠ k → i ≠ k →
  u.length + v.length ≤ n → cb (X i j u) (X j k v) = X i k (u ++ v)

def Grow : Prop := ∀ i j (a b c : Fin 3) v, i ≠ j →
  X i j (a::b::c::v) = cb (X i (mid i j) [a]) (X (mid i j) j (b::c::v))

theorem split_switch {n : ℕ} (hc : C X n) (hm : M X n)
    {i j k l : I} {u v w : W} (hik : i ≠ k) (hkl : k ≠ l) (hij : i ≠ j)
    (hil : i ≠ l) (hkj : k ≠ j) (hlj : l ≠ j)
    (huv : u.length + v.length ≤ n) (hvw : v.length + w.length ≤ n) :
    cb (X i l (u ++ v)) (X l j w) = cb (X i k u) (X k j (v ++ w)) := by
  have hu : u.length ≤ n := by omega
  have hw : w.length ≤ n := by omega
  have huv' : (u ++ v).length ≤ n := by simpa using huv
  have hvw' : (v ++ w).length ≤ n := by simpa using hvw
  exact cb_assoc (hm i k l u v hik hkl hil huv) (hm k l j v w hkl hlj hkj hvw)
    (hc k j l j _ _ hkj hlj hlj.symm hkj hvw' hw)
    (hc i l k j _ _ hil hkj hkl.symm hij huv' hvw')
    (hc i k l j _ _ hik hlj hkl hij hu hw)

theorem positive {n : ℕ} (hn : 2 ≤ n) (hc : C X n) (hm : M X n) (hg : Grow X)
    {i h j : I} (hih : i ≠ h) (hhj : h ≠ j) (hij : i ≠ j) (u v : W)
    (hu : 0 < u.length) (hv : 0 < v.length) (huv : u.length + v.length ≤ n+1) :
    cb (X i h u) (X h j v) = X i j (u ++ v) := by
  by_cases he : u.length + v.length ≤ n
  · exact hm i h j u v hih hhj hij he
  have hex : ∀ (a b : Fin 3) (w : W) (p q : I), i ≠ p → p ≠ j → i ≠ q → q ≠ j →
      0 < w.length → (a::b::w).length ≤ n+1 →
      cb (X i p [a]) (X p j (b::w)) = cb (X i q [a]) (X q j (b::w)) := by
    intro a b w p q hip hpj hiq hqj hw ht
    obtain ⟨r,hri,hrj,hrp,hrq⟩ := fresh i j p q
    have h1 : ([a] : W).length + ([b] : W).length ≤ n := hn
    have h2 : ([b] : W).length + w.length ≤ n := by simp at ht ⊢; omega
    exact (split_switch X hc hm hip hrp.symm hij hri.symm hpj hrj h1 h2).symm.trans
      (split_switch X hc hm hiq hrq.symm hij hri.symm hqj hrj h1 h2)
  obtain ⟨a,u,rfl⟩ : ∃ a u', u = a::u' := by cases u <;> simp_all
  cases u with
  | nil =>
    obtain ⟨b,c,w,rfl⟩ : ∃ b c w, v = b::c::w := by
      cases v with
      | nil => simp at hv
      | cons b v => cases v <;> simp_all
    have ht : (a::b::c::w).length ≤ n+1 := by simp only [List.length_cons, List.length_nil] at huv ⊢; omega
    exact (hex a b (c::w) h (mid i j) hih hhj (mid_ne i j).1.symm (mid_ne i j).2 (by simp) ht).trans
      (hg i j a b c _ hij).symm
  | cons b u =>
    obtain ⟨r,hri,hrj,hrh,_⟩ := fresh i j h h
    have heq : cb (X i h (a::b::u)) (X h j v) = cb (X i r [a]) (X r j (b::(u ++ v))) :=
      split_switch X hc hm hri.symm hrh hij hih hrj hhj
        (u:=[a]) (v:=b::u) (w:=v) (by simp at huv; simp; omega) (by simp at huv; simp; omega)
    have hw : 0 < (u ++ v).length := by simp; omega
    obtain ⟨c,w,hcw⟩ : ∃ c w, u ++ v = c::w := by
      generalize h : u ++ v = s at hw ⊢
      cases s <;> simp_all
    have ht : (a::b::(u ++ v)).length ≤ n+1 := by simp only [List.length_cons, List.length_append] at huv ⊢; omega
    change cb (X i h (a::b::u)) (X h j v) = X i j (a::b::(u ++ v))
    rw [heq]
    exact (hex a b (u ++ v) r (mid i j) hri.symm hrj (mid_ne i j).1.symm (mid_ne i j).2 hw ht).trans
      (by rw [hcw]; exact (hg i j a b c w hij).symm)

theorem commute_step {n : ℕ} (hn : 2 ≤ n) (hc : C X n) (hm : M X n) (hg : Grow X) :
    C X (n+1) := by
  have hp := fun {i h j} => @positive G _ X n hn hc hm hg i h j
  have H : ∀ t : ℕ, ∀ i j k l u v, i ≠ j → k ≠ l → j ≠ k → i ≠ l →
      u.length ≤ n+1 → v.length ≤ n+1 → u.length+v.length = t →
      Commute (X i j u) (X k l v) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro i j k l u v hij hkl hjk hil hu hv ht
      by_cases hU : u.length ≤ n
      · by_cases hV : v.length ≤ n
        · exact hc i j k l u v hij hkl hjk hil hU hV
        · obtain ⟨h,hhi,hhj,hhk,hhl⟩ := fresh i j k l
          cases v with
          | nil => simp at hV
          | cons b v =>
            have hv' : 0 < v.length := by simp at hV; omega
            have he : X k l (b::v) = cb (X k h [b]) (X h l v) := (hp hhk.symm hhl hkl [b] v (by simp) hv' (by simp only [List.length_cons,List.length_nil] at hv ⊢; omega)).symm
            rw [he]
            exact (ccb (ih (1+u.length) (by simp at ht; omega) k h i j [b] u hhk.symm hij hhi hjk.symm (by simp) hu (by simp))
              (ih (v.length+u.length) (by simp at ht; omega) h l i j v u hhl hij hil.symm hhj (by simp at hv; omega) hu rfl)).symm
      · obtain ⟨h,hhi,hhj,hhk,hhl⟩ := fresh i j k l
        cases u with
        | nil => simp at hU
        | cons a u =>
          have hu' : 0 < u.length := by simp at hU; omega
          have he : X i j (a::u) = cb (X i h [a]) (X h j u) := (hp hhi.symm hhj hij [a] u (by simp) hu' (by simp only [List.length_cons,List.length_nil] at hu ⊢; omega)).symm
          rw [he]
          exact ccb (ih (1+v.length) (by simp at ht; omega) i h k l [a] v hhi.symm hkl hhk hil (by simp) hv (by simp))
            (ih (u.length+v.length) (by simp at ht; omega) h j k l u v hhj hkl hjk hhl (by simp at hu; omega) hv rfl)
  intro i j k l u v hij hkl hjk hil hu hv
  exact H _ i j k l u v hij hkl hjk hil hu hv rfl

theorem mul_step {n : ℕ} (hn : 2 ≤ n) (hc : C X n) (hm : M X n) (hg : Grow X) :
    M X (n+1) := by
  have hc' := commute_step X hn hc hm hg
  have hp := fun {i h j} => @positive G _ X n hn hc hm hg i h j
  intro i j k u v hij hjk hik huv
  by_cases hs : u.length + v.length ≤ n
  · exact hm i j k u v hij hjk hik hs
  obtain ⟨h,hhi,hhj,hhk,_⟩ := fresh i j k k
  cases u with
  | nil =>
    cases v with
    | nil => simp at hs
    | cons b v =>
      have hv : 0 < v.length := by simp at hs; omega
      have hvn : ([b] : W).length + v.length ≤ n+1 := by simp only [List.length_cons,List.length_nil] at huv ⊢; omega
      have hvn' : ([b] ++ v).length ≤ n+1 := by simpa only [List.length_append] using hvn
      have he := cb_assoc (hm i j h [] [b] hij hhj.symm hhi.symm (by simp; omega))
        (hp hhj.symm hhk hjk [b] v (by simp) hv hvn)
        (hc' j k h k ([b] ++ v) v hjk hhk hhk.symm hjk hvn' (by simp at huv; omega))
        (hc' i h j k ([] ++ [b]) ([b] ++ v) hhi.symm hjk hhj hik (by simp) hvn')
        (hc' i j h k [] v hij hhk hhj.symm hik (by simp) (by simp at huv; omega))
      exact he.symm.trans (hp hhi.symm hhk hik [b] v (by simp) hv hvn)
  | cons a u =>
    cases v with
    | nil =>
      have hu : 0 < u.length := by simp at hs; omega
      have hun : ([a] : W).length + u.length ≤ n+1 := by simp only [List.length_cons,List.length_nil] at huv ⊢; omega
      have hun' : ([a] ++ u).length ≤ n+1 := by simpa only [List.length_append] using hun
      have hU : u.length ≤ n := by simp at huv; omega
      have he := cb_assoc (hp hhi.symm hhj hij [a] u (by simp) hu hun)
        (hm h j k u [] hhj hjk hhk (by simpa using hU))
        (hc' h k j k (u ++ []) [] hhk hjk hjk.symm hhk (by simpa using Nat.le_succ_of_le hU) (by simp))
        (hc' i j h k ([a] ++ u) (u ++ []) hij hhk hhj.symm hik hun' (by simpa using Nat.le_succ_of_le hU))
        (hc' i h j k [a] [] hhi.symm hjk hhj hik (by simp) (by simp))
      exact he.trans (hp hhi.symm hhk hik [a] (u ++ []) (by simp) (by simpa using hu) (by simpa only [List.append_nil] using hun))
    | cons b v => exact hp hij hjk hik (a::u) (b::v) (by simp) (by simp) huv

theorem extend_bounds (hc : C X 2) (hm : M X 2) (hg : Grow X) (d : ℕ) :
    C X (2 + d) ∧ M X (2 + d) := by
  induction d with
  | zero => exact ⟨hc,hm⟩
  | succ d ih =>
    have h : 2 ≤ 2+d := Nat.le_add_right 2 d
    exact ⟨commute_step X h ih.1 ih.2 hg, mul_step X h ih.1 ih.2 hg⟩

end Roots

abbrev S := {w : W // w.length ≤ 2}
abbrev B := I × I × S
instance : Finite S := (List.finite_length_le (Fin 3) 2).to_subtype

def rc (p q : B) : FreeGroup B :=
  if p.1 ≠ p.2.1 ∧ q.1 ≠ q.2.1 ∧ p.2.1 ≠ q.1 ∧ p.1 ≠ q.2.1 then
    cb (FreeGroup.of p) (FreeGroup.of q) else 1

def rm (i j k : I) (u v : S) : FreeGroup B :=
  if h : i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ u.1.length + v.1.length ≤ 2 then
    cb (FreeGroup.of (i,j,u)) (FreeGroup.of (j,k,v)) *
      (FreeGroup.of (i,k,⟨u.1 ++ v.1, by simpa only [List.length_append] using h.2.2.2⟩))⁻¹
  else 1

def rd (i j : I) : FreeGroup B :=
  if i ≠ j then FreeGroup.of (i,j,⟨[1,0],by decide⟩) * (FreeGroup.of (i,j,⟨[],by decide⟩))⁻¹ else 1

def rels : Set (FreeGroup B) :=
  Set.range (fun p : B × B => rc p.1 p.2) ∪
  Set.range (fun p : I × I × I × S × S => rm p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∪
  Set.range (fun p : I × I => rd p.1 p.2)

abbrev P := PresentedGroup rels
instance : Finite rels := ((Set.finite_range _).union (Set.finite_range _) |>.union (Set.finite_range _) : rels.Finite).to_subtype

def roots (i j : I) : W → P
  | [] => PresentedGroup.of (i,j,⟨[],by decide⟩)
  | [a] => PresentedGroup.of (i,j,⟨[a],by simp⟩)
  | [a,b] => PresentedGroup.of (i,j,⟨[a,b],by simp⟩)
  | a::b::c::w => cb (PresentedGroup.of (i,mid i j,⟨[a],by simp⟩)) (roots (mid i j) j (b::c::w))

theorem root_short (i j : I) (w : S) : roots i j w = PresentedGroup.of (i,j,w) := by
  obtain ⟨w,hw⟩ := w
  cases w with
  | nil => rfl
  | cons a w =>
    cases w with
    | nil => rfl
    | cons b w =>
      cases w with
      | nil => rfl
      | cons c w => simp at hw

theorem root_grow : Grow roots := by
  intro i j a b c v hij
  change roots i j (a::b::c::v) = cb (PresentedGroup.of (i,mid i j,⟨[a],by simp⟩)) (roots (mid i j) j (b::c::v))
  rw [roots]

theorem rel_one (r : FreeGroup B) (hr : r ∈ rels) : PresentedGroup.mk rels r = 1 :=
  PresentedGroup.one_of_mem hr

theorem root_C : C roots 2 := by
  intro i j k l u v hij hkl hjk hil hu hv
  have h := rel_one (rc (i,j,⟨u,hu⟩) (k,l,⟨v,hv⟩)) (Or.inl (Or.inl ⟨((i,j,⟨u,hu⟩),(k,l,⟨v,hv⟩)),rfl⟩))
  have H : i ≠ j ∧ k ≠ l ∧ j ≠ k ∧ i ≠ l := ⟨hij,hkl,hjk,hil⟩
  rw [root_short i j ⟨u,hu⟩, root_short k l ⟨v,hv⟩]
  apply cb_one.mp
  simpa only [rc, if_pos H, cb, map_mul, map_inv, PresentedGroup.of] using h

theorem root_M : M roots 2 := by
  intro i j k u v hij hjk hik huv
  have hu : u.length ≤ 2 := by omega
  have hv : v.length ≤ 2 := by omega
  have huv' : (u ++ v).length ≤ 2 := by simpa only [List.length_append] using huv
  have h := rel_one (rm i j k ⟨u,hu⟩ ⟨v,hv⟩) (Or.inl (Or.inr ⟨(i,j,k,⟨u,hu⟩,⟨v,hv⟩),rfl⟩))
  have H : i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ u.length+v.length ≤ 2 := ⟨hij,hjk,hik,huv⟩
  rw [root_short i j ⟨u,hu⟩, root_short j k ⟨v,hv⟩, root_short i k ⟨u ++ v,huv'⟩]
  apply mul_inv_eq_one.mp
  simpa only [rm, dif_pos H, cb, map_mul, map_inv, PresentedGroup.of] using h

theorem root_D (i j : I) (hij : i ≠ j) : roots i j [1,0] = roots i j [] := by
  have h := rel_one (rd i j) (Or.inr ⟨(i,j),rfl⟩)
  apply mul_inv_eq_one.mp
  simpa only [rd, if_pos hij, map_mul, map_inv, roots, PresentedGroup.of] using h

def liftRoots {G : Type*} [Group G] (Y : I → I → W → G) (hc : C Y 2) (hm : M Y 2)
    (hd : ∀ i j, i ≠ j → Y i j [1,0] = Y i j []) : P →* G :=
  PresentedGroup.toGroup (f := fun p : B => Y p.1 p.2.1 p.2.2.1) (by
    intro r hr
    rcases hr with (⟨⟨p,q⟩,rfl⟩ | ⟨⟨i,j,k,u,v⟩,rfl⟩) | ⟨⟨i,j⟩,rfl⟩
    · simp only [rc]
      split
      · rename_i h
        simpa [cb] using
          cb_one.mpr (hc _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2 p.2.2.2 q.2.2.2)
      · simp
    · simp only [rm]
      split
      · rename_i h
        simpa [cb, mul_inv_eq_one] using hm i j k u.1 v.1 h.1 h.2.1 h.2.2.1 h.2.2.2
      · simp
    · simp only [rd]
      split
      · rename_i h
        simpa [mul_inv_eq_one] using hd i j h
      · simp)

theorem lift_short {G : Type*} [Group G] (Y : I → I → W → G) (hc : C Y 2) (hm : M Y 2)
    (hd : ∀ i j, i ≠ j → Y i j [1,0] = Y i j []) (i j : I) (w : S) :
    liftRoots Y hc hm hd (roots i j w) = Y i j w := by
  rw [root_short]
  exact PresentedGroup.toGroup.of _

theorem lift_all {G : Type*} [Group G] (Y : I → I → W → G) (hc : C Y 2) (hm : M Y 2)
    (hd : ∀ i j, i ≠ j → Y i j [1,0] = Y i j []) (hg : Grow Y) (i j : I) (w : W)
    (hij : i ≠ j) : liftRoots Y hc hm hd (roots i j w) = Y i j w := by
  induction w generalizing i j with
  | nil => exact lift_short Y hc hm hd i j ⟨[],by decide⟩
  | cons a w ih =>
    cases w with
    | nil => exact lift_short Y hc hm hd i j ⟨[a],by simp⟩
    | cons b w =>
      cases w with
      | nil => exact lift_short Y hc hm hd i j ⟨[a,b],by simp⟩
      | cons c w =>
        have he := ih (mid i j) j (mid_ne i j).2
        have he' : liftRoots Y hc hm hd (roots i (mid i j) [a]) = Y i (mid i j) [a] := lift_short Y hc hm hd i (mid i j) ⟨[a],by simp⟩
        rw [hg i j a b c w hij, root_grow i j a b c w hij]
        simp only [cb, map_mul, map_inv, he, he']

theorem fullM {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (u v : W) :
    cb (roots i j u) (roots j k v) = roots i k (u ++ v) :=
  (extend_bounds roots root_C root_M root_grow (u.length+v.length)).2 i j k u v hij hjk hik (by omega)

theorem fullC {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (u v : W) :
    Commute (roots i j u) (roots k l v) :=
  (extend_bounds roots root_C root_M root_grow (u.length+v.length)).1 i j k l u v hij hkl hjk hil (by omega) (by omega)

theorem del {i j : I} (hij : i ≠ j) (u v : W) : roots i j (u ++ ([1,0] ++ v)) = roots i j (u ++ v) := by
  obtain ⟨k,hki,hkj,_,_⟩ := fresh i j i j
  obtain ⟨l,hlk,hlj,_,_⟩ := fresh k j i j
  have hh : roots k j ([1,0] ++ v) = roots k j v := by
    rw [← fullM hlk.symm hlj hkj [1,0] v, root_D k l hlk.symm, fullM hlk.symm hlj hkj [] v]
    rfl
  rw [← fullM hki.symm hkj hij u ([1,0] ++ v), hh, fullM hki.symm hkj hij u v]

def replace (b : Bool) (a : Fin 3) : W := if a = 2 then if b then [0,2,1] else [1,2,0] else [a]

def subroot (b : Bool) (i j : I) (w : W) : P := if i = j then roots i j w else roots i j (w.flatMap (replace b))

theorem sub_C (b : Bool) : C (subroot b) 2 := by
  intro i j k l u v hij hkl hjk hil _ _
  simpa only [subroot, if_neg hij, if_neg hkl] using fullC hij hkl hjk hil (u.flatMap (replace b)) (v.flatMap (replace b))

theorem sub_M (b : Bool) : M (subroot b) 2 := by
  intro i j k u v hij hjk hik _
  simpa only [subroot, if_neg hij, if_neg hjk, if_neg hik, List.flatMap_append] using
    fullM hij hjk hik (u.flatMap (replace b)) (v.flatMap (replace b))

theorem sub_D (b : Bool) (i j : I) (hij : i ≠ j) : subroot b i j [1,0] = subroot b i j [] := by
  simp only [subroot, if_neg hij]
  exact root_D i j hij

theorem sub_grow (b : Bool) : Grow (subroot b) := by
  intro i j a d e w hij
  have hik := (mid_ne i j).1.symm
  have hkj := (mid_ne i j).2
  simpa only [subroot, if_neg hij, if_neg hik, if_neg hkj, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    (fullM hik hkj hij (replace b a) ((d::e::w).flatMap (replace b))).symm

def subhom (b : Bool) : P →* P := liftRoots (subroot b) (sub_C b) (sub_M b) (sub_D b)

theorem sub_apply (b : Bool) {i j : I} (hij : i ≠ j) (w : W) :
    subhom b (roots i j w) = roots i j (w.flatMap (replace b)) := by
  simpa only [subhom, subroot, if_neg hij] using lift_all (subroot b) (sub_C b) (sub_M b) (sub_D b) (sub_grow b) i j w hij

theorem local_sub {i j : I} (hij : i ≠ j) (a : Fin 3) (v : W) :
    roots i j (((replace false a).flatMap (replace true)) ++ v) = roots i j (a::v) := by
  fin_cases a
  · rfl
  · rfl
  · change roots i j ([] ++ ([1,0] ++ ([2,1,0] ++ v))) = _
    rw [del hij [] ([2,1,0] ++ v)]
    exact del hij [2] v

theorem sub_twice {i j : I} (hij : i ≠ j) (w : W) :
    roots i j ((w.flatMap (replace false)).flatMap (replace true)) = roots i j w := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    simp only [List.flatMap_cons (f := replace false), List.flatMap_append]
    rw [local_sub hij a]
    have hik := (mid_ne i j).1.symm
    have hkj := (mid_ne i j).2
    change roots i j ([a] ++ ((w.flatMap (replace false)).flatMap (replace true))) = roots i j ([a] ++ w)
    rw [← fullM hik hkj hij, ← fullM hik hkj hij, ih hkj]

theorem split_sub : (subhom true).comp (subhom false) = MonoidHom.id P := by
  apply PresentedGroup.ext
  rintro ⟨i,j,w⟩
  change subhom true (subhom false (PresentedGroup.of (i,j,w))) = _
  rw [← root_short i j w]
  change subhom true (subhom false (roots i j w)) = roots i j w
  by_cases hij : i = j
  · have hf (b : Bool) : subhom b (roots i j w) = roots i j w := by
      simpa only [subhom, subroot, if_pos hij] using lift_short (subroot b) (sub_C b) (sub_M b) (sub_D b) i j w
    rw [hf false, hf true]
  · rw [sub_apply false hij, sub_apply true hij, sub_twice hij]

abbrev V := ℕ → ℤ

def up : AddMonoid.End V where
  toFun v n := match n with | 0 => 0 | n+1 => v n
  map_zero' := by funext n; cases n <;> rfl
  map_add' v w := by funext n; cases n <;> rfl

def dn : AddMonoid.End V where
  toFun v n := v (n+1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem du : dn * up = 1 := by
  apply AddMonoidHom.ext
  intro v
  funext n
  rfl

def valLetter (a : Fin 3) : AddMonoid.End V := if a = 0 then up else if a = 1 then dn else 1

def valWord (w : W) : AddMonoid.End V := (w.map valLetter).prod

theorem val_append (u v : W) : valWord (u ++ v) = valWord u * valWord v := by
  simp [valWord]

theorem val_del : valWord [1,0] = valWord [] := by
  change dn * (up * 1) = 1
  rw [mul_one, du]

theorem val_ne : valWord [2] ≠ valWord [0,1,2,0,1] := by
  intro h
  have he := congrArg (fun t : AddMonoid.End V => t (fun _ => 1) 0) h
  change (1 : ℤ) = 0 at he
  omega

abbrev A := AddMonoid.End (I → V)

def entry (i j : I) (a : AddMonoid.End V) : A where
  toFun v k := if k = i then a (v j) else 0
  map_zero' := by funext k; by_cases h : k = i <;> simp [h]
  map_add' _ _ := by funext k; by_cases h : k = i <;> simp [h]

theorem entry_mul (i j k l : I) (a b : AddMonoid.End V) :
    entry i j a * entry k l b = if j = k then entry i l (a*b) else 0 := by
  apply AddMonoidHom.ext
  intro v
  funext m
  by_cases h : j = k
  · rw [if_pos h]
    change (if m = i then a (if j = k then b (v l) else 0) else 0) = _
    simp only [entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos h]
    rfl
  · rw [if_neg h]
    change (if m = i then a (if j = k then b (v l) else 0) else 0) = 0
    simp [h]

def unitOf (a : A) (h : a*a = 0) : Aˣ where
  val := 1+a
  inv := 1-a
  val_inv := by rw [mul_sub, mul_one, add_mul, one_mul,h,add_zero]; abel
  inv_val := by rw [sub_mul, one_mul, mul_add, mul_one,h,add_zero]; abel

def ur (i j : I) (a : AddMonoid.End V) : Aˣ :=
  if h : i ≠ j then unitOf (entry i j a) (by rw [entry_mul, if_neg h.symm]) else 1

theorem ur_val {i j : I} (h : i ≠ j) (a : AddMonoid.End V) :
    (ur i j a : A) = 1 + entry i j a := by rw [ur, dif_pos h]; rfl

theorem ur_comm (i j k l : I) (a b : AddMonoid.End V) (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hil : i ≠ l) : Commute (ur i j a) (ur k l b) := by
  apply Units.ext
  simp only [Units.val_mul, ur_val hij, ur_val hkl, add_mul, mul_add, mul_one, one_mul,
    entry_mul, if_neg hjk, if_neg hil.symm, add_zero]
  abel

theorem ur_cb (i j k : I) (a b : AddMonoid.End V) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    cb (ur i j a) (ur j k b) = ur i k (a*b) := by
  have h : ur i j a * ur j k b = ur i k (a*b) * (ur j k b * ur i j a) := by
    apply Units.ext
    simp only [Units.val_mul, ur_val hij, ur_val hjk, ur_val hik, add_mul, mul_add, mul_one, one_mul,
      entry_mul, if_neg hik.symm, if_neg hjk.symm, add_zero]
    abel
  unfold cb
  rw [h]
  group

theorem ur_inj {i j : I} (h : i ≠ j) : Function.Injective (ur i j) := by
  intro a b he
  have H := congrArg (fun u : Aˣ => (u : A)) he
  rw [ur_val h, ur_val h] at H
  have H' := add_left_cancel H
  apply AddMonoidHom.ext
  intro v
  have E := congrArg (fun q : A => q (fun _ => v) i) H'
  change (if i = i then a v else 0) = (if i = i then b v else 0) at E
  simp only at E
  exact E

def evalRoot (i j : I) (w : W) : Aˣ := ur i j (valWord w)

theorem eval_C : C evalRoot 2 := by
  intro i j k l u v hij hkl hjk hil _ _
  exact ur_comm i j k l _ _ hij hkl hjk hil

theorem eval_M : M evalRoot 2 := by
  intro i j k u v hij hjk hik _
  simpa only [evalRoot, val_append] using ur_cb i j k (valWord u) (valWord v) hij hjk hik

theorem eval_D (i j : I) (_ : i ≠ j) : evalRoot i j [1,0] = evalRoot i j [] := by
  rw [evalRoot, evalRoot, val_del]

theorem eval_grow : Grow evalRoot := by
  intro i j a b c v hij
  have h := ur_cb i (mid i j) j (valWord [a]) (valWord (b::c::v)) (mid_ne i j).1.symm (mid_ne i j).2 hij
  change evalRoot i j ([a] ++ (b::c::v)) = _
  simpa only [evalRoot, val_append] using h.symm

theorem proper_sub : ¬ Function.Injective (subhom true) := by
  intro hI
  have hN : (0 : I) ≠ 1 := by decide
  have hback (p : P) : subhom false (subhom true p) = p := by
    apply hI
    exact DFunLike.congr_fun split_sub (subhom true p)
  have he : roots 0 1 [0,1,2,0,1] = roots 0 1 [2] := by
    have h := hback (roots 0 1 [2])
    rw [sub_apply true hN, sub_apply false hN] at h
    exact h
  have HE := congrArg (liftRoots evalRoot eval_C eval_M eval_D) he
  rw [lift_all evalRoot eval_C eval_M eval_D eval_grow _ _ _ hN,
    lift_all evalRoot eval_C eval_M eval_D eval_grow _ _ _ hN] at HE
  exact val_ne ((ur_inj hN HE).symm)

end OMA.Retract

theorem OMA.solution : type_of% @OMA.S_mo_283336.main := by
  use (fun _ : ℕ => OMA.Retract.P), (fun _ => inferInstance)
  exact ⟨inferInstance, fun _ => ⟨OMA.Retract.subhom true, OMA.Retract.subhom false, OMA.Retract.split_sub, OMA.Retract.proper_sub⟩⟩
