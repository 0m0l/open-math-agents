import OMAStatements.S_mo_316102

open OMA.S_mo_316102
open scoped BigOperators

namespace OMA.P_mo_316102

variable {m n : ℕ}

abbrev Sym (m n : ℕ) := Fin m ⊕ Fin n
abbrev Weyl (m n : ℕ) := Equiv.Perm (Fin m) × Equiv.Perm (Fin n)

abbrev perm (w : Weyl m n) := Equiv.sumCongr w.1 w.2

def good (r : Sym m n → ℕ) : Prop :=
  (∀ i j, r (Sum.inl i) < r (Sum.inr j)) ∨
  (∀ i j, r (Sum.inr j) < r (Sum.inl i))

lemma parity (w : Weyl m n) (a : Sym m n) :
    (perm w a).isLeft = a.isLeft := by cases a <;> rfl

lemma parity_inv (w : Weyl m n) (a : Sym m n) :
    ((perm w).symm a).isLeft = a.isLeft := by cases a <;> rfl

lemma eval_e (a b : Sym m n) : e a b = if a = b then 1 else 0 := by
  by_cases h : a = b
  · simp [e, h]
  · simp [e, h, Ne.symm h]

lemma act_root (w : Weyl m n) (a b : Sym m n) :
    act w (e a - e b) = e (perm w a) - e (perm w b) := by
  funext c
  simp only [act, Function.comp_apply, Pi.sub_apply, eval_e]
  have h (x : Sym m n) : (x = (perm w).symm c) ↔ (perm w x = c) := by
    constructor
    · intro h; rw [h, Equiv.apply_symm_apply]
    · intro h; rw [← h, Equiv.symm_apply_apply]
  simp only [h]

lemma root_mem {r : Sym m n → ℕ} {a b : Sym m n} (hab : a.isLeft ≠ b.isLeft) :
    e a - e b ∈ oddPos r ↔ r a < r b := by
  have hn : a ≠ b := fun h => hab (congrArg Sum.isLeft h)
  constructor
  · rintro ⟨c,d,hcd,_,he⟩
    have ha := congrFun he a
    have hb := congrFun he b
    simp only [Pi.sub_apply, eval_e, if_pos rfl, if_neg hn, if_neg (Ne.symm hn)] at ha hb
    have hc : c = a := by
      by_contra h
      simp only [if_neg h] at ha
      split_ifs at ha <;> omega
    have hd : d = b := by
      by_contra h
      simp only [if_neg h] at hb
      split_ifs at hb <;> omega
    simpa [hc, hd] using hcd
  · intro h; exact ⟨a,b,h,hab,rfl⟩

lemma cmp (r : Sym m n → ℕ) (g : good r)
    {a b c d : Sym m n} (ha : a.isLeft = c.isLeft) (hb : b.isLeft = d.isLeft)
    (hab : a.isLeft ≠ b.isLeft) : r a < r b ↔ r c < r d := by
  rcases g with g | g <;>
    cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all <;>
    constructor <;> intro h <;> first | exact g _ _ | exact (False.elim (Nat.lt_asymm h (g _ _)))

lemma coord (r : Sym m n → ℕ) (hr : Function.Injective r) (c : Sym m n) :
    oddSum r c = ∑ b, if c.isLeft ≠ b.isLeft then (if r c < r b then (1 : ℤ) else -1) else 0 := by
  classical
  let f (a b : Sym m n) : ℤ := if r a < r b ∧ a.isLeft ≠ b.isLeft then 1 else 0
  calc
    oddSum r c = ∑ a, ∑ b, ((if a = c then f a b else 0) - (if b = c then f a b else 0)) := by
      simp only [oddSum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : r a < r b ∧ a.isLeft ≠ b.isLeft <;>
        simp [h, f, Pi.sub_apply, eval_e] <;> split_ifs <;> simp_all
    _ = (∑ b, f c b) - ∑ b, f b c := by
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Finset.sum_comm (f := fun a b => if a = c then f a b else 0)]
      simp
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : c.isLeft = b.isLeft
      · simp [f, h]
      · have hne : r c ≠ r b := fun he => h (congrArg Sum.isLeft (hr he))
        have h' := Ne.symm h
        by_cases hlt : r c < r b
        · simp [f, h, h', hlt, Nat.not_lt_of_ge (Nat.le_of_lt hlt)]
        · have hgt : r b < r c := by omega
          simp [f, h, h', hlt, hgt]

lemma row (r : Sym m n → ℕ) (hr : Function.Injective r) {a c b : Sym m n}
    (hp : a.isLeft = c.isLeft) (he : oddSum r a = oddSum r c) (hb : a.isLeft ≠ b.isLeft) :
    r a < r b ↔ r c < r b := by
  classical
  suffices aux : ∀ x y : Sym m n, x.isLeft = y.isLeft →
      oddSum r x = oddSum r y → r x ≤ r y → x.isLeft ≠ b.isLeft →
      (r x < r b ↔ r y < r b) by
    rcases le_total (r a) (r c) with h | h
    · exact aux a c hp he h hb
    · exact (aux c a hp.symm he.symm h (hp.symm.trans_ne hb)).symm
  intro x y hxy he hle hb
  constructor
  · intro hx
    by_contra hy
    rw [coord r hr, coord r hr] at he
    apply (ne_of_lt (Finset.sum_lt_sum (s := Finset.univ) (f := fun t => if y.isLeft ≠ t.isLeft then (if r y < r t then (1 : ℤ) else -1) else 0)
      (g := fun t => if x.isLeft ≠ t.isLeft then (if r x < r t then (1 : ℤ) else -1) else 0) (by
        intro t _
        rw [← hxy]
        split_ifs <;> omega) ⟨b, Finset.mem_univ _, by simp [← hxy, hb, hx, hy]⟩)) he.symm
  · intro h; omega

end OMA.P_mo_316102

open OMA.P_mo_316102

theorem OMA.solution : type_of% @OMA.S_mo_316102.main := by
  classical
  intro m n r hr
  change ((_ ↔ good r) ∧ (_ ↔ good r))
  constructor
  · constructor
    · intro h
      by_cases hx : ∃ i j, r (Sum.inl i) < r (Sum.inr j)
      · obtain ⟨i,j,hij⟩ := hx
        left
        intro k l
        let w : Weyl m n := (Equiv.swap i k, Equiv.swap j l)
        have hm : act w (e (Sum.inl i) - e (Sum.inr j)) ∈ oddPos r := by
          rw [← h w]
          exact ⟨_, (root_mem (by simp)).2 hij, rfl⟩
        rw [act_root] at hm
        change e (Sum.inl (Equiv.swap i k i)) - e (Sum.inr (Equiv.swap j l j)) ∈ oddPos r at hm
        simpa using (root_mem (by simp)).1 hm
      · right
        intro i j
        have hne : r (Sum.inr j) ≠ r (Sum.inl i) := fun he => by simpa using hr he
        exact lt_of_le_of_ne (le_of_not_gt (fun h => hx ⟨i,j,h⟩)) hne
    · intro g w
      ext v
      constructor
      · rintro ⟨_,⟨a,b,hab,hp,rfl⟩,rfl⟩
        rw [act_root]
        exact ⟨_,_,(cmp r g (parity w a) (parity w b) (by simpa only [parity] using hp)).2 hab,
          by simpa only [parity] using hp,rfl⟩
      · rintro ⟨a,b,hab,hp,rfl⟩
        refine ⟨e ((perm w).symm a) - e ((perm w).symm b), ⟨_,_, ?_, ?_, rfl⟩, ?_⟩
        · exact (cmp r g (parity_inv w a) (parity_inv w b) (by simpa only [parity_inv] using hp)).2 hab
        · simpa only [parity_inv] using hp
        · simp [act_root]
  · constructor
    · intro h
      have hl (i k : Fin m) : oddSum r (Sum.inl i) = oddSum r (Sum.inl k) := by
        have hh := congrFun (h (Equiv.swap i k, Equiv.refl _)) (Sum.inl k)
        simpa [act, Equiv.sumCongr, Equiv.symm_swap] using hh
      have hd (j l : Fin n) : oddSum r (Sum.inr j) = oddSum r (Sum.inr l) := by
        have hh := congrFun (h (Equiv.refl _, Equiv.swap j l)) (Sum.inr l)
        simpa [act, Equiv.sumCongr, Equiv.symm_swap] using hh
      by_cases hx : ∃ i j, r (Sum.inl i) < r (Sum.inr j)
      · obtain ⟨i,j,hij⟩ := hx
        left
        intro k l
        have hk := (row r hr (by rfl) (hl i k) (b := Sum.inr j) (by simp)).1 hij
        by_contra hn
        have hn' : r (Sum.inr l) < r (Sum.inl k) := lt_of_le_of_ne (le_of_not_gt hn) (fun he => by simpa using hr he)
        exact (Nat.lt_asymm hk ((row r hr (by rfl) (hd l j) (b := Sum.inl k) (by simp)).1 hn'))
      · right
        intro i j
        exact lt_of_le_of_ne (le_of_not_gt (fun h => hx ⟨i,j,h⟩)) (fun he => by simpa using hr he)
    · intro g w
      funext a
      change oddSum r ((perm w).symm a) = oddSum r a
      rw [coord r hr, coord r hr]
      apply Finset.sum_congr rfl
      intro b _
      simp only [parity_inv]
      by_cases hb : a.isLeft ≠ b.isLeft
      · simp only [if_pos hb]
        simp only [cmp r g (parity_inv w a) rfl (by simpa only [parity_inv] using hb)]
      · simp [hb]
