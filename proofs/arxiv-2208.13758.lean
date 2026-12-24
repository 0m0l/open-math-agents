import OMAStatements.S_arxiv_2208_13758
import Mathlib

namespace OMA_H_S

structure Co {C : Type} (e m : ℕ) (f : ℕ → C) (n : ℕ) (h : ℕ → C) (p : ℕ → ℕ) : Prop where
  mono : Monotone p
  zero : p 0 = 0
  last : p (2*m) = 2*n
  step : ∀ j, p (j+1) ≤ p j + 1
  lab : ∀ j, j ≤ 2*m → h (p j) = f j
  par : ∀ j, j ≤ 2*m → j % 2 ≠ e → p j % 2 ≠ e

def Red {C : Type} (m : ℕ) (f : ℕ → C) (j : ℕ) : Prop :=
  0 < j ∧ j < 2*m ∧ f (j-1) = f j ∧ f j = f (j+1)

def Nor {C : Type} (e m : ℕ) (f : ℕ → C) : Prop := ∀ j, j % 2 = e → ¬ Red m f j

lemma red_of {C : Type} {e m n : ℕ} {f h : ℕ → C} {p} (he : e < 2) (c : Co e m f n h p)
    (j : ℕ) (h0 : 0 < j) (h1 : j < 2*m) (hj : j % 2 = e) (hp : p j % 2 ≠ e) : Red m f j := by
  have a := c.par (j-1) (by omega) (by omega)
  have b := c.par (j+1) (by omega) (by omega)
  have s1 := c.step (j-1)
  rw [show j-1+1 = j by omega] at s1
  have s2 := c.step j
  have m1 := c.mono (show j-1 ≤ j by omega)
  have m2 := c.mono (show j ≤ j+1 by omega)
  have e1 : p (j-1) = p j := by omega
  have e2 : p (j+1) = p j := by omega
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [← c.lab (j-1) (by omega), ← c.lab j (by omega), e1]
  · rw [← c.lab (j+1) (by omega), ← c.lab j (by omega), e2]

noncomputable def P {C : Type} (e m : ℕ) (f : ℕ → C) (j : ℕ) : ℕ := by
  classical
  exact if j % 2 = e ∧ ¬ Red m f j then e else 1 - e

lemma par_eq {C : Type} {e m n : ℕ} {f h : ℕ → C} {p} (he : e < 2) (c : Co e m f n h p)
    (hn : Nor e n h) (j : ℕ) (hj : j ≤ 2*m) : p j % 2 = P e m f j := by
  classical
  unfold P
  split_ifs with H
  · by_cases h0 : 0 < j ∧ j < 2*m
    · by_contra hc
      exact H.2 (red_of he c j h0.1 h0.2 H.1 hc)
    · have : j = 0 ∨ j = 2*m := by omega
      rcases this with rfl | rfl
      · rw [c.zero]; omega
      · rw [c.last]; omega
  · by_cases h1 : j % 2 = e
    · have hr : Red m f j := by
        by_contra hc
        exact H ⟨h1, hc⟩
      obtain ⟨h0, h2, l1, l2⟩ := hr
      suffices p j % 2 ≠ e by omega
      intro hp
      have a := c.par (j-1) (by omega) (by omega)
      have b := c.par (j+1) (by omega) (by omega)
      have s1 := c.step (j-1)
      rw [show j-1+1 = j by omega] at s1
      have s2 := c.step j
      have m1 := c.mono (show j-1 ≤ j by omega)
      have m2 := c.mono (show j ≤ j+1 by omega)
      have m3 := c.mono (show j+1 ≤ 2*m by omega)
      rw [c.last] at m3
      have e1 : p (j-1) = p j - 1 := by omega
      have e2 : p (j+1) = p j + 1 := by omega
      refine hn (p j) hp ⟨by omega, by omega, ?_, ?_⟩
      · rw [← e1, c.lab (j-1) (by omega), c.lab j (by omega)]; exact l1
      · rw [← e2, c.lab (j+1) (by omega), c.lab j (by omega)]; exact l2
    · have := c.par j hj h1
      omega

noncomputable def g {C : Type} (e m : ℕ) (f : ℕ → C) (j : ℕ) : ℕ :=
  ∑ l ∈ Finset.range (min j (2*m)), if P e m f l = P e m f (l+1) then 0 else 1

lemma g_succ {C : Type} (e m : ℕ) (f : ℕ → C) (j : ℕ) (hj : j < 2*m) :
    g e m f (j+1) = g e m f j + if P e m f j = P e m f (j+1) then 0 else 1 := by
  unfold g
  rw [show min (j+1) (2*m) = j+1 by omega, show min j (2*m) = j by omega, Finset.sum_range_succ]

lemma uniq {C : Type} {e m n : ℕ} {f h : ℕ → C} {p} (c : Co e m f n h p)
    (hp : ∀ j, j ≤ 2*m → p j % 2 = P e m f j) : ∀ j, j ≤ 2*m → p j = g e m f j := by
  intro j
  induction j with
  | zero => intro _; simp [g, c.zero]
  | succ j ih =>
    intro hj
    have i := ih (by omega)
    rw [g_succ _ _ _ _ (by omega), ← i, ← hp j (by omega), ← hp (j+1) hj]
    have s := c.step j
    have mm := c.mono (show j ≤ j+1 by omega)
    split_ifs <;> omega

lemma P0 {C : Type} {e m : ℕ} {f : ℕ → C} (he : e < 2) (j : ℕ) (hj : j = 0 ∨ j = 2*m) :
    P e m f j = 0 := by
  classical
  unfold P
  have : ¬ Red m f j := by
    unfold Red; omega
  simp only [this, not_false_eq_true, and_true]
  split_ifs <;> omega

lemma exist {C : Type} (e m : ℕ) (f : ℕ → C) (he : e < 2) :
    ∃ n h p, Co e m f n h p ∧ Nor e n h ∧ (∀ j, j ≤ 2*m → p j % 2 = P e m f j) := by
  classical
  have Plt : ∀ j, P e m f j < 2 := by
    intro j; unfold P; split_ifs <;> omega
  have hpar : ∀ j, j ≤ 2*m → g e m f j % 2 = P e m f j := by
    intro j
    induction j with
    | zero => intro _; rw [P0 he 0 (Or.inl rfl)]; simp [g]
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      rw [g_succ _ _ _ _ (by omega)]
      have := Plt j
      have := Plt (j+1)
      split_ifs <;> omega
  have mono : Monotone (g e m f) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have step : ∀ j, g e m f (j+1) ≤ g e m f j + 1 := by
    intro j
    by_cases hj : j < 2*m
    · rw [g_succ _ _ _ _ hj]; split_ifs <;> omega
    · unfold g
      rw [show min (j+1) (2*m) = min j (2*m) by omega]; omega
  have fib : ∀ a b, a ≤ b → b ≤ 2*m → g e m f a = g e m f b → f a = f b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intros; rfl
    | succ b hab ih =>
      intro hb heq
      have m1 := mono hab
      have m2 := mono (Nat.le_succ b)
      simp only [Nat.succ_eq_add_one] at m2
      have e1 : g e m f a = g e m f b := by omega
      rw [ih (by omega) e1]
      have e2 : P e m f b = P e m f (b+1) := by
        rw [← hpar b (by omega), ← hpar (b+1) hb, ← e1, heq]
      unfold P at e2
      by_cases h1 : b % 2 = e
      · have h2 : ¬ ((b+1) % 2 = e ∧ ¬ Red m f (b+1)) := by omega
        rw [if_neg h2] at e2
        have : Red m f b := by
          by_contra hc
          rw [if_pos ⟨h1, hc⟩] at e2; omega
        exact this.2.2.2
      · have h2 : ¬ (b % 2 = e ∧ ¬ Red m f b) := by tauto
        rw [if_neg h2] at e2
        have h3 : (b+1) % 2 = e := by omega
        have : Red m f (b+1) := by
          by_contra hc
          rw [if_pos ⟨h3, hc⟩] at e2; omega
        have := this.2.2.1
        simpa using this
  have last : g e m f (2*m) = 2 * (g e m f (2*m) / 2) := by
    have := hpar (2*m) le_rfl
    rw [P0 he _ (Or.inr rfl)] at this
    omega
  let h : ℕ → C := fun k => if H : ∃ j, j ≤ 2*m ∧ g e m f j = k then f H.choose else f 0
  have lab : ∀ j, j ≤ 2*m → h (g e m f j) = f j := by
    intro j hj
    have H : ∃ i, i ≤ 2*m ∧ g e m f i = g e m f j := ⟨j, hj, rfl⟩
    simp only [h, dif_pos H]
    obtain ⟨a, b⟩ := H.choose_spec
    rcases le_total H.choose j with l | l
    · exact fib _ _ l hj b
    · exact (fib _ _ l a b.symm).symm
  have c : Co e m f (g e m f (2*m) / 2) h (g e m f) := by
    refine ⟨mono, by simp [g], last, step, lab, ?_⟩
    intro j hj hje
    rw [hpar j hj]
    unfold P
    rw [if_neg (by tauto)]
    omega
  refine ⟨_, h, _, c, ?_, hpar⟩
  intro k hk ⟨k0, k1, l1, l2⟩
  have ivt : ∀ t, k ≤ g e m f t → ∃ j, j ≤ t ∧ g e m f j = k := by
    intro t
    induction t with
    | zero => intro ht; simp [g] at ht; omega
    | succ t ih =>
      intro ht
      by_cases hh : k ≤ g e m f t
      · obtain ⟨j, a, b⟩ := ih hh
        exact ⟨j, by omega, b⟩
      · have := step t
        exact ⟨t+1, le_rfl, by omega⟩
  obtain ⟨j, hj, hjk⟩ := ivt (2*m) (by omega)
  have pj : P e m f j = e := by rw [← hpar j hj, hjk, hk]
  have q : j % 2 = e ∧ ¬ Red m f j := by
    by_contra hc
    unfold P at pj
    rw [if_neg hc] at pj; omega
  have j0 : j ≠ 0 := by
    rintro rfl; simp [g] at hjk; omega
  have j1 : j ≠ 2*m := by
    rintro rfl; omega
  have other : ∀ i, i % 2 ≠ e → P e m f i = 1 - e := by
    intro i hi; unfold P; rw [if_neg (by tauto)]
  have s1 := g_succ e m f (j-1) (by omega)
  rw [show j-1+1 = j by omega, other (j-1) (by omega), pj, if_neg (by omega)] at s1
  have s2 := g_succ e m f j (by omega)
  rw [other (j+1) (by omega), pj, if_neg (by omega)] at s2
  apply q.2
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [← lab (j-1) (by omega), ← lab j hj, hjk, show g e m f (j-1) = k-1 by omega]; exact l1
  · rw [← lab (j+1) (by omega), ← lab j hj, hjk, show g e m f (j+1) = k+1 by omega]; exact l2

lemma ident {C : Type} {e m : ℕ} {f h : ℕ → C} {p} (c : Co e m f m h p) :
    ∀ j, j ≤ 2*m → p j = j := by
  have up : ∀ a d, p (a+d) ≤ p a + d := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      have := c.step (a+d)
      rw [← Nat.add_assoc]; omega
  intro j hj
  have a := up 0 j
  have b := up j (2*m-j)
  rw [show j + (2*m-j) = 2*m by omega, c.last] at b
  simp [c.zero] at a
  omega

lemma nor_iff {C : Type} (e m : ℕ) (f : ℕ → C) (he : e < 2) :
    (∀ n h p, Co e m f n h p → n = m) ↔ Nor e m f := by
  classical
  constructor
  · intro H j hj hr
    obtain ⟨n, h, p, c, _, hp⟩ := exist e m f he
    obtain rfl := H n h p c
    have := ident c j (le_of_lt hr.2.1)
    have q := hp j (le_of_lt hr.2.1)
    unfold P at q
    rw [if_neg (by tauto), this] at q
    omega
  · intro H n h p c
    have key : ∀ j, j ≤ 2*m → p j % 2 = j % 2 := by
      intro j hj
      by_cases h1 : j % 2 = e
      · by_cases h0 : 0 < j ∧ j < 2*m
        · by_contra hc
          exact H j h1 (red_of he c j h0.1 h0.2 h1 (by omega))
        · have : j = 0 ∨ j = 2*m := by omega
          rcases this with rfl | rfl
          · rw [c.zero]
          · rw [c.last]; omega
      · have := c.par j hj h1
        omega
    have : ∀ j, j ≤ 2*m → p j = j := by
      intro j
      induction j with
      | zero => intro _; exact c.zero
      | succ j ih =>
        intro hj
        have i := ih (by omega)
        have s := c.step j
        have mm := c.mono (show j ≤ j+1 by omega)
        have := key (j+1) hj
        omega
    have := this (2*m) le_rfl
    rw [c.last] at this
    omega

def ext {C : Type} (m : ℕ) (f : Fin (2*m+1) → C) (j : ℕ) : C := f ⟨min j (2*m), by omega⟩

lemma ext_val {C : Type} (m : ℕ) (f : Fin (2*m+1) → C) (j : ℕ) (hj : j < 2*m+1) :
    ext m f j = f ⟨j, hj⟩ := by
  unfold ext; congr 1; ext; simp; omega

def pf (m n : ℕ) (φ : Fin (2*m+1) → Fin (2*n+1)) (j : ℕ) : ℕ := (φ ⟨min j (2*m), by omega⟩).1

lemma pf_val (m n : ℕ) (φ : Fin (2*m+1) → Fin (2*n+1)) (j : Fin (2*m+1)) : pf m n φ j.1 = (φ j).1 := by
  unfold pf; congr 2; ext; simp; omega

lemma toCo {C : Type} (e m n : ℕ) (f : Fin (2*m+1) → C) (f' : Fin (2*n+1) → C)
    (φ : Fin (2*m+1) → Fin (2*n+1)) (hm : Monotone φ) (hs : Function.Surjective φ)
    (hl : ∀ j, f' (φ j) = f j) (hp : ∀ j : Fin (2*m+1), j.1 % 2 ≠ e → (φ j).1 % 2 ≠ e) :
    Co e m (ext m f) n (ext n f') (pf m n φ) := by
  have mono : Monotone (pf m n φ) := by
    intro a b hab
    apply hm
    show min a (2*m) ≤ min b (2*m)
    omega
  have sur : ∀ k, k ≤ 2*n → ∃ j, j ≤ 2*m ∧ pf m n φ j = k := by
    intro k hk
    obtain ⟨j, hj⟩ := hs ⟨k, by omega⟩
    exact ⟨j.1, by omega, by rw [pf_val, hj]⟩
  have bd : ∀ j, pf m n φ j ≤ 2*n := by
    intro j; unfold pf; exact Nat.le_of_lt_succ (Fin.is_lt _)
  have z : pf m n φ 0 = 0 := by
    obtain ⟨j, _, hj⟩ := sur 0 (by omega)
    have := mono (Nat.zero_le j)
    omega
  refine ⟨mono, z, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, hj, hk⟩ := sur (2*n) le_rfl
    have := mono hj
    have := bd (2*m)
    omega
  · intro j
    by_contra hc
    have := bd (j+1)
    obtain ⟨i, _, hi⟩ := sur (pf m n φ j + 1) (by omega)
    rcases le_or_gt i j with l | l
    · have := mono l; omega
    · have := mono (show j+1 ≤ i by omega); omega
  · intro j hj
    have a := pf_val m n φ ⟨j, by omega⟩
    simp only at a
    rw [ext_val m f j (by omega), ext_val n f' _ (by have := bd j; omega)]
    rw [← hl]; congr 1; ext; exact a
  · intro j hj hje
    have a := pf_val m n φ ⟨j, by omega⟩
    simp only at a
    rw [a]; exact hp _ hje

lemma ofCo {C : Type} {e m n : ℕ} {f : Fin (2*m+1) → C} {h p} (c : Co e m (ext m f) n h p) :
    ∃ φ : Fin (2*m+1) → Fin (2*n+1), (∀ j, (φ j).1 = p j.1) ∧ Monotone φ ∧ Function.Surjective φ ∧
      (∀ j, h (φ j).1 = f j) := by
  have bd : ∀ j : Fin (2*m+1), p j.1 < 2*n+1 := by
    intro j
    have := c.mono (show j.1 ≤ 2*m by omega)
    rw [c.last] at this; omega
  refine ⟨fun j => ⟨p j.1, bd j⟩, fun _ => rfl, fun a b hab => c.mono hab, ?_, ?_⟩
  · intro k
    have ivt : ∀ t, k.1 ≤ p t → ∃ j, j ≤ t ∧ p j = k.1 := by
      intro t
      induction t with
      | zero => intro ht; rw [c.zero] at ht; exact ⟨0, le_rfl, by rw [c.zero]; omega⟩
      | succ t ih =>
        intro ht
        by_cases hh : k.1 ≤ p t
        · obtain ⟨j, a, b⟩ := ih hh
          exact ⟨j, by omega, b⟩
        · have := c.step t
          exact ⟨t+1, le_rfl, by omega⟩
    obtain ⟨j, hj, hk⟩ := ivt (2*m) (by rw [c.last]; omega)
    exact ⟨⟨j, by omega⟩, Fin.ext hk⟩
  · intro j
    show h (p j.1) = f j
    rw [c.lab j.1 (by omega), ext_val m f _ j.2]

end OMA_H_S

open OMA_H_S OMA.S_arxiv_2208_13758 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_13758.main := by
  have cl : ∀ {C : Type} (m n : ℕ) (f : Fin (2*m+1) → C) (f' : Fin (2*n+1) → C) φ,
      IsClosedCoarsening m f n f' φ → Co 0 m (ext m f) n (ext n f') (pf m n φ) := by
    intro C m n f f' φ ⟨a, b, c, _, _, d⟩
    apply toCo 0 m n f f' φ a b c
    intro j hj
    have := d j (by omega)
    omega
  have op : ∀ {C : Type} (m n : ℕ) (f : Fin (2*m+1) → C) (f' : Fin (2*n+1) → C) φ,
      IsOpenCoarsening m f n f' φ → Co 1 m (ext m f) n (ext n f') (pf m n φ) := by
    intro C m n f f' φ ⟨a, b, c, d⟩
    apply toCo 1 m n f f' φ a b c
    intro j hj
    have := d j (by omega)
    omega
  have bcl : ∀ {C : Type} (m n : ℕ) (f : Fin (2*m+1) → C) h p, Co 0 m (ext m f) n h p →
      ∃ φ : Fin (2*m+1) → Fin (2*n+1), (∀ j, (φ j).1 = p j.1) ∧
        IsClosedCoarsening m f n (fun k => h k.1) φ := by
    intro C m n f h p c
    obtain ⟨φ, v, a, b, d⟩ := ofCo c
    refine ⟨φ, v, a, b, d, ?_, ?_, ?_⟩
    · rw [v]; exact c.zero
    · rw [v]; exact c.last
    · intro j hj
      have := c.par j.1 (by omega) (by omega)
      rw [v]; omega
  have bop : ∀ {C : Type} (m n : ℕ) (f : Fin (2*m+1) → C) h p, Co 1 m (ext m f) n h p →
      ∃ φ : Fin (2*m+1) → Fin (2*n+1), (∀ j, (φ j).1 = p j.1) ∧
        IsOpenCoarsening m f n (fun k => h k.1) φ := by
    intro C m n f h p c
    obtain ⟨φ, v, a, b, d⟩ := ofCo c
    refine ⟨φ, v, a, b, d, ?_⟩
    intro j hj
    have := c.par j.1 (by omega) (by omega)
    rw [v]; omega
  have ncl : ∀ {C : Type} (m : ℕ) (f : Fin (2*m+1) → C),
      IsClosedNormalized m f ↔ Nor 0 m (ext m f) := by
    intro C m f
    rw [← nor_iff 0 m _ (by omega)]
    constructor
    · intro H n h p c
      obtain ⟨φ, _, d⟩ := bcl m n f h p c
      exact H _ _ _ d
    · intro H n f' φ d
      exact H _ _ _ (cl _ _ _ _ _ d)
  have nop : ∀ {C : Type} (m : ℕ) (f : Fin (2*m+1) → C),
      IsOpenNormalized m f ↔ Nor 1 m (ext m f) := by
    intro C m f
    rw [← nor_iff 1 m _ (by omega)]
    constructor
    · intro H n h p c
      obtain ⟨φ, _, d⟩ := bop m n f h p c
      exact H _ _ _ d
    · intro H n f' φ d
      exact H _ _ _ (op _ _ _ _ _ d)
  refine ⟨fun C m f => ⟨?_, ?_, ?_⟩, fun C m f => ⟨?_, ?_, ?_⟩⟩
  · intro m' f' φ d
    have c := cl _ _ _ _ _ d
    refine ⟨fun k => ?_, fun hm j => ?_⟩
    · obtain ⟨j, hj⟩ := d.2.1 ⟨2*k.1, by omega⟩
      have hj' : (φ j).1 = 2*k.1 := by rw [hj]
      have jev : j.1 % 2 = 0 := by
        by_contra hc
        have := d.2.2.2.2.2 j (by omega)
        omega
      have e1 : (⟨2 * (j.1/2), by omega⟩ : Fin (2*m+1)) = j := Fin.ext (by simp; omega)
      refine ⟨⟨j.1/2, by omega⟩, by simp only [e1]; exact hj', ?_⟩
      intro i hi
      have a : pf m m' φ (2*i.1) = 2*k.1 := by
        rw [← hi]; exact pf_val m m' φ ⟨2*i.1, by omega⟩
      have b : pf m m' φ j.1 = 2*k.1 := by rw [pf_val]; exact hj'
      apply Fin.ext
      show i.1 = j.1/2
      by_contra hc
      rcases lt_or_gt_of_ne (show 2*i.1 ≠ j.1 by omega) with l | l
      · have m1 := c.mono (show 2*i.1 ≤ 2*i.1+1 by omega)
        have m2 := c.mono (show 2*i.1+1 ≤ j.1 by omega)
        have := c.par (2*i.1+1) (by omega) (by omega)
        omega
      · have m1 := c.mono (show j.1 ≤ j.1+1 by omega)
        have m2 := c.mono (show j.1+1 ≤ 2*i.1 by omega)
        have := c.par (j.1+1) (by omega) (by omega)
        omega
    · subst hm
      rw [← pf_val]; exact ident c j.1 (by omega)
  · rw [ncl]
    constructor
    · intro H i h0 hi ⟨a, b⟩
      refine H (2*i) (by omega) ⟨by omega, by omega, ?_, ?_⟩
      · rw [ext_val m f _ (by omega), ext_val m f _ (by omega)]; exact a
      · rw [ext_val m f _ (by omega), ext_val m f _ (by omega)]; exact b
    · intro H j hj ⟨a, b, c, d⟩
      rw [ext_val m f _ (by omega), ext_val m f _ (by omega)] at c d
      refine H (j/2) (by omega) (by omega) ?_
      simp only [show 2*(j/2) = j by omega]
      exact ⟨c, d⟩
  · obtain ⟨n, h, p, c, hn, hp⟩ := exist 0 m (ext m f) (by omega)
    obtain ⟨φ, v, d⟩ := bcl m n f h p c
    refine ⟨n, _, φ, d, ?_, ?_⟩
    · rw [ncl]
      intro j hj ⟨a, b, x, y⟩
      refine hn j hj ⟨a, b, ?_, ?_⟩
      · simpa [ext, show min (j-1) (2*n) = j-1 by omega, show min j (2*n) = j by omega] using x
      · simpa [ext, show min (j+1) (2*n) = j+1 by omega, show min j (2*n) = j by omega] using y
    · intro n'' f'' ψ d'' hn''
      have c'' := cl _ _ _ _ _ d''
      rw [ncl] at hn''
      have u := uniq c'' (fun j hj => par_eq (by omega) c'' hn'' j hj)
      have u' := uniq c hp
      have hnn : n'' = n := by
        have a := u (2*m) le_rfl
        have b := u' (2*m) le_rfl
        have x := c''.last
        have y := c.last
        omega
      subst hnn
      have val : ∀ j : Fin (2*m+1), (ψ j).1 = (φ j).1 := by
        intro j
        rw [v, ← pf_val, u j.1 (by omega), u' j.1 (by omega)]
      refine ⟨rfl, val, fun k => ?_⟩
      obtain ⟨j, hj⟩ := d.2.1 k
      have e1 : ψ j = k := Fin.ext (by rw [val, hj])
      show f'' k = h k.1
      rw [← e1, d''.2.2.1, e1, ← hj]
      exact (d.2.2.1 j).symm
  · intro m' f' φ d
    have c := op _ _ _ _ _ d
    refine ⟨?_, ?_, fun hm j => ?_⟩
    · rw [← pf_val]; exact c.zero
    · rw [← pf_val]; exact c.last
    · subst hm
      rw [← pf_val]; exact ident c j.1 (by omega)
  · rw [nop]
    constructor
    · intro H i hi ⟨a, b⟩
      refine H (2*i+1) (by omega) ⟨by omega, by omega, ?_, ?_⟩
      · rw [ext_val m f _ (by omega), ext_val m f _ (by omega)]; exact a
      · rw [ext_val m f _ (by omega), ext_val m f _ (by omega)]; exact b
    · intro H j hj ⟨a, b, c, d⟩
      rw [ext_val m f _ (by omega), ext_val m f _ (by omega)] at c d
      refine H (j/2) (by omega) ?_
      simp only [show 2*(j/2) = j-1 by omega, show j-1+1 = j by omega, show j-1+2 = j+1 by omega]
      exact ⟨c, d⟩
  · obtain ⟨n, h, p, c, hn, hp⟩ := exist 1 m (ext m f) (by omega)
    obtain ⟨φ, v, d⟩ := bop m n f h p c
    refine ⟨n, _, φ, d, ?_, ?_⟩
    · rw [nop]
      intro j hj ⟨a, b, x, y⟩
      refine hn j hj ⟨a, b, ?_, ?_⟩
      · simpa [ext, show min (j-1) (2*n) = j-1 by omega, show min j (2*n) = j by omega] using x
      · simpa [ext, show min (j+1) (2*n) = j+1 by omega, show min j (2*n) = j by omega] using y
    · intro n'' f'' ψ d'' hn''
      have c'' := op _ _ _ _ _ d''
      rw [nop] at hn''
      have u := uniq c'' (fun j hj => par_eq (by omega) c'' hn'' j hj)
      have u' := uniq c hp
      have hnn : n'' = n := by
        have a := u (2*m) le_rfl
        have b := u' (2*m) le_rfl
        have x := c''.last
        have y := c.last
        omega
      subst hnn
      have val : ∀ j : Fin (2*m+1), (ψ j).1 = (φ j).1 := by
        intro j
        rw [v, ← pf_val, u j.1 (by omega), u' j.1 (by omega)]
      refine ⟨rfl, val, fun k => ?_⟩
      obtain ⟨j, hj⟩ := d.2.1 k
      have e1 : ψ j = k := Fin.ext (by rw [val, hj])
      show f'' k = h k.1
      rw [← e1, d''.2.2.1, e1, ← hj]
      exact (d.2.2.1 j).symm
