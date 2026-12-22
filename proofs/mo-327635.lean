import OMAStatements.S_mo_327635

open OMA.S_mo_327635

namespace BraidedLobsters

variable {X : Type} {m : X → X → X → X}

abbrev Between (m : X → X → X → X) (a b c : X) : Prop := m a b c = b
-- At the root, two points share a direction if their rooted meet is above the root.
abbrev Dir (m : X → X → X → X) (o a b : X) : Prop := m o a b ≠ o

theorem dir_of_between {o a b : X} (H : Between m o a b) (E : a ≠ o) : Dir m o a b :=
  H.trans_ne E

-- The axis consists of points between their immediate backward and forward images.
abbrev Axis (m : X → X → X → X) (f : Equiv.Perm X) : Set X :=
  {x | Between m (f.symm x) x (f x)}

abbrev Respects (m : X → X → X → X) (f : Equiv.Perm X) : Prop :=
  ∀ x y z, f (m x y z) = m (f x) (f y) (f z)

theorem map_between {f : Equiv.Perm X} (F : Respects m f) {a b c : X}
    (H : Between m a b c) : Between m (f a) (f b) (f c) :=
  (F a b c).symm.trans (congrArg f H)

theorem symm_respects {f : Equiv.Perm X} (F : Respects m f) : Respects m f.symm := by
  intro a b c
  apply f.injective
  simp only [Equiv.apply_symm_apply, F]

theorem axis_image {f g : Equiv.Perm X} (F : Respects m f)
    (C : ∀ x, f (g x) = g (f x)) {x : X} (H : x ∈ Axis m g) : f x ∈ Axis m g := by
  have C' : f (g.symm x) = g.symm (f x) := by
    apply g.injective
    rw [← C, g.apply_symm_apply, g.apply_symm_apply]
  have K := map_between F H
  rw [C, C'] at K
  exact K

theorem symm_comm {f g : Equiv.Perm X} (C : ∀ x, f (g x) = g (f x)) (x : X) :
    f.symm (g x) = g (f.symm x) := by
  apply f.injective
  rw [C, f.apply_symm_apply, f.apply_symm_apply]

theorem swap₁₂ (h : IsLobster m) (a b c : X) : m a b c = m b a c :=
  (h.1.2.2.1 a b c).trans (h.1.2.1 a c b)

theorem swap₁₃ (h : IsLobster m) (a b c : X) : m a b c = m c b a :=
  (h.1.2.1 a b c).trans (h.1.2.2.1 c a b)

theorem self₁₂ (h : IsLobster m) (a b : X) : m a a b = a :=
  (h.1.2.1 a a b).trans (h.1.1 b a)

theorem self₁₃ (h : IsLobster m) (a b : X) : m a b a = a :=
  (h.1.2.2.1 a b a).trans (self₁₂ h a b)

theorem assoc (h : IsLobster m) (o a b c : X) : m o (m o a b) c = m o a (m o b c) := by
  rw [swap₁₂ h o (m o a b) c, swap₁₂ h o a b, h.1.2.2.2,
    swap₁₂ h b o c, swap₁₂ h a o]

theorem between_symm (h : IsLobster m) {a b c : X} (H : Between m a b c) : Between m c b a :=
  (swap₁₃ h c b a).trans H

theorem between_trans (h : IsLobster m) {o a b c : X} (H : Between m o a b) (K : Between m o b c) :
    Between m o a c := by
  calc
    m o a c = m o (m o a b) c := congrArg (fun t => m o t c) H.symm
    _ = a := by rw [assoc h, K, H]

theorem median_between (h : IsLobster m) (o a b : X) : Between m o (m o a b) b := by
  change m o (m o a b) b = _
  rw [assoc h, h.1.1]

theorem median_between' (h : IsLobster m) (o a b : X) : Between m o (m o a b) a := by
  rw [h.1.2.2.1 o a b]
  exact median_between h o b a

theorem between_compare (h : IsLobster m) {o a b c : X} (H : Between m o a c) (K : Between m o b c) :
    Between m o a b ∨ Between m o b a := by
  exact (h.2 o c a b ((h.1.2.2.1 o c a).trans H) ((h.1.2.2.1 o c b).trans K)).imp
    Eq.symm Eq.symm

theorem between_antisymm (h : IsLobster m) {o a b : X} (H : Between m o a b) (K : Between m o b a) :
    a = b :=
  H.symm.trans ((h.1.2.2.1 o a b).trans K)

theorem dir_symm (h : IsLobster m) {o a b : X} (H : Dir m o a b) : Dir m o b a :=
  fun E => H ((h.1.2.2.1 o a b).trans E)

theorem dir_trans (h : IsLobster m) {o a b c : X} (H : Dir m o a b) (K : Dir m o b c) : Dir m o a c := by
  have lower : ∀ {u : X}, Between m o u a → Between m o u c → Dir m o u u → Dir m o a c := by
    intro u U V W E
    have e : m o u (m o a c) = u := by
      rw [← assoc h, U, V]
    rw [E, self₁₃ h] at e
    exact W ((h.1.1 o u).trans e.symm)
  rcases between_compare h (median_between h o a b) (median_between' h o b c) with L | L
  · exact lower (median_between' h o a b) (between_trans h L (median_between h o b c))
      (fun E => H ((h.1.1 o _).symm.trans E))
  · exact lower (between_trans h L (median_between' h o a b)) (median_between h o b c)
      (fun E => K ((h.1.1 o _).symm.trans E))

theorem between_iff_not_dir (h : IsLobster m) {a o b : X} : Between m a o b ↔ ¬ Dir m o a b := by
  classical
  change m a o b = o ↔ ¬ m o a b ≠ o
  rw [swap₁₂ h a o b, not_not]

theorem between_extend (h : IsLobster m) {a b c d : X} (H : Between m a b c) (K : Between m b c d)
    (E : b ≠ c) : Between m a c d := by
  apply (between_iff_not_dir h).2
  intro D
  have D' := dir_of_between (between_symm h H) E
  exact (between_iff_not_dir h).1 K (dir_trans h D' D)

theorem between_chain (h : IsLobster m) {o a b c : X} (H : Between m o a b) (K : Between m o b c) :
    Between m a b c := by
  by_cases E : a = b
  · subst a
    exact self₁₂ h b c
  apply (between_iff_not_dir h).2
  intro D
  exact (between_iff_not_dir h).1 K
    (dir_trans h (dir_symm h (dir_of_between (between_symm h H) E)) D)

theorem dir_segment (h : IsLobster m) {o a b t : X} (H : Between m a t b) (E : t ≠ o) :
    Dir m o t a ∨ Dir m o t b := by
  classical
  apply Classical.byContradiction
  intro C
  have P : Between m t o a :=
    (between_iff_not_dir h).2 (fun D => C (Or.inl D))
  have Q : Between m t o b :=
    (between_iff_not_dir h).2 (fun D => C (Or.inr D))
  exact (between_iff_not_dir h).1 H
    (dir_trans h (dir_symm h (dir_of_between P (Ne.symm E))) (dir_of_between Q (Ne.symm E)))

theorem all_median_pairs (h : IsLobster m) (a b c : X) :
    Between m a (m a b c) b ∧ Between m a (m a b c) c ∧ Between m b (m a b c) c := by
  refine ⟨median_between' h a b c, median_between h a b c, ?_⟩
  rw [swap₁₂ h a b c]
  exact median_between h b a c

-- Viewed from any other point, an axis point lies toward one of the two images.
theorem axis_directions (h : IsLobster m) {f : Equiv.Perm X} (F : Respects m f)
    (N : ∀ x, f x ≠ x) {o x : X} (H : x ∈ Axis m f) (E : x ≠ o) :
    Dir m o x (f.symm o) ∨ Dir m o x (f o) := by
  classical
  apply Classical.byContradiction
  intro C
  have A : ¬ Dir m o x (f.symm o) := fun D => C (Or.inl D)
  have B : ¬ Dir m o x (f o) := fun D => C (Or.inr D)
  have P := map_between F ((between_iff_not_dir h).2 A)
  have Q := map_between (symm_respects F) ((between_iff_not_dir h).2 B)
  rw [f.apply_symm_apply] at P
  rw [f.symm_apply_apply] at Q
  have U := dir_of_between (between_symm h P) (N o)
  have V := dir_of_between (between_symm h Q)
    (fun e => N o (by simpa only [f.apply_symm_apply] using (congrArg f e).symm))
  have U' : Between m x o (f x) := (between_iff_not_dir h).2
    (fun D => B (dir_trans h D (dir_symm h U)))
  have V' : Between m x o (f.symm x) := (between_iff_not_dir h).2
    (fun D => A (dir_trans h D (dir_symm h V)))
  exact (between_iff_not_dir h).1 H
    (dir_trans h (dir_symm h (dir_of_between U' E.symm)) (dir_of_between V' E.symm)
      |> dir_symm h)

theorem axis_linear (h : IsLobster m) {f : Equiv.Perm X} (F : Respects m f) (N : ∀ x, f x ≠ x)
    {a b c : X} (A : a ∈ Axis m f) (B : b ∈ Axis m f) (C : c ∈ Axis m f) :
    m a b c = a ∨ m a b c = b ∨ m a b c = c := by
  classical
  by_contra K
  push Not at K
  obtain ⟨P, Q, R⟩ := all_median_pairs h a b c
  have no_ab := (between_iff_not_dir h).1 P
  have no_ac := (between_iff_not_dir h).1 Q
  have no_bc := (between_iff_not_dir h).1 R
  rcases axis_directions h F N A K.1.symm with U | U <;>
    rcases axis_directions h F N B K.2.1.symm with V | V <;>
    rcases axis_directions h F N C K.2.2.symm with W | W
  all_goals first
    | exact no_ab (dir_trans h U (dir_symm h V))
    | exact no_ac (dir_trans h U (dir_symm h W))
    | exact no_bc (dir_trans h V (dir_symm h W))

theorem axis_overlap (h : IsLobster m) {x a b p q r : X} (PA : Between m x p a) (AB : Between m a p b)
    (QA : Between m x q a) (RB : Between m x r b) (E : q ≠ p) (E' : r ≠ p)
    (D : Dir m p q r) : Between m x q p := by
  rcases between_compare h QA PA with H | H
  · exact H
  have V := dir_of_between (between_chain h H QA) E
  have P := (between_iff_not_dir h).1 (between_symm h PA)
  have Q := (between_iff_not_dir h).1 AB
  have W := dir_trans h (dir_symm h D) V
  rcases dir_segment h RB E' with I | I
  · exact False.elim (P (dir_trans h (dir_symm h W) I))
  · exact False.elim (Q (dir_trans h (dir_symm h W) I))

-- The median of three consecutive orbit points lies on the axis of the square.
theorem axis_square_nonempty (h : IsLobster m) {f : Equiv.Perm X} (F : Respects m f)
    (N : ∀ x, f x ≠ x) (N₂ : ∀ x, f (f x) ≠ x) (x : X) :
    (Axis m (f.trans f)).Nonempty := by
  let p := m x (f.symm x) (f x)
  let q := f.symm p
  let r := f p
  have inv := symm_respects F
  have eq_q : f q = p := f.apply_symm_apply p
  have eq_r : f.symm r = p := f.symm_apply_apply p
  have nq : q ≠ p := fun e => N p ((congrArg f e).symm.trans eq_q)
  have nr : r ≠ p := N p
  obtain ⟨PA, PB, AB⟩ := all_median_pairs h x (f.symm x) (f x)
  have QA := map_between inv (between_symm h PB)
  have RB := map_between F (between_symm h PA)
  rw [f.symm_apply_apply] at QA
  rw [f.apply_symm_apply] at RB
  refine ⟨p, (between_iff_not_dir h).2 ?_⟩
  intro D
  change Dir m p (f.symm q) (f r) at D
  by_cases H : Dir m p q r
  · have L := axis_overlap h PA AB QA RB nq nr H
    have R := axis_overlap h PB (between_symm h AB) RB QA nr nq (dir_symm h H)
    rcases between_compare h L R with K | K
    · have J := between_symm h (between_chain h K R)
      have V := map_between inv J
      have W := map_between F J
      change Between m q (f.symm r) (f.symm q) at V
      change Between m r (f r) (f q) at W
      rw [eq_r] at V
      rw [eq_q] at W
      exact (between_iff_not_dir h).1 V
        (dir_trans h H (dir_trans h (dir_symm h (dir_of_between (between_symm h W) (N₂ p)))
          (dir_symm h D)))
    · have J := between_symm h (between_chain h K L)
      have V := map_between inv J
      have W := map_between F J
      change Between m q (f.symm q) (f.symm r) at V
      change Between m r (f q) (f r) at W
      rw [eq_r] at V
      rw [eq_q] at W
      have N' : f.symm q ≠ p := by
        intro e
        have e' := congrArg f (congrArg f e)
        simp only [q, f.apply_symm_apply] at e'
        exact N₂ p e'.symm
      exact (between_iff_not_dir h).1 W
        (dir_trans h (dir_symm h H) (dir_trans h (dir_symm h (dir_of_between (between_symm h V) N')) D))
  · have J := (between_iff_not_dir h).2 H
    have V := map_between inv J
    have W := map_between F J
    change Between m (f.symm q) q (f.symm r) at V
    change Between m (f q) r (f r) at W
    rw [eq_r] at V
    rw [eq_q] at W
    exact H (dir_trans h (dir_of_between (between_symm h V) nq)
      (dir_trans h D (dir_symm h (dir_of_between W nr))))

theorem no_three_directions (h : IsLobster m) {o a b c : X}
    (T : m a b c = a ∨ m a b c = b ∨ m a b c = c)
    (A : a ≠ o) (B : b ≠ o) (C : c ≠ o)
    (P : ¬ Dir m o a b) (Q : ¬ Dir m o a c) (R : ¬ Dir m o b c) : False := by
  have exclude : ∀ {u v w : X}, u ≠ o → ¬ Dir m o u v → ¬ Dir m o u w →
      ¬ Between m v u w := by
    intro u v w U V W H
    exact (between_iff_not_dir h).1 H
      (dir_trans h
        (dir_symm h (dir_of_between ((between_iff_not_dir h).2 V) U.symm))
        (dir_of_between ((between_iff_not_dir h).2 W) U.symm))
  rcases T with T | T | T
  · exact exclude A P Q ((swap₁₂ h b a c).trans T)
  · exact exclude B (fun D => P (dir_symm h D)) R T
  · exact exclude C (fun D => Q (dir_symm h D)) (fun D => R (dir_symm h D))
      ((h.1.2.2.1 a c b).trans T)

-- Orient the line using a root and a direction. The rooted order reverses on that side.
theorem order_of_median_hits (h : IsLobster m) {Y : Type} [Nonempty Y] (i : Y → X)
    (inj : Function.Injective i)
    (T : ∀ a b c, m (i a) (i b) (i c) = i a ∨ m (i a) (i b) (i c) = i b ∨
      m (i a) (i b) (i c) = i c) :
    ∃ L : LinearOrder Y, letI := L
      ∀ a b c : Y, a ≤ b → b ≤ c → Between m (i a) (i b) (i c) := by
  classical
  obtain ⟨o⟩ := ‹Nonempty Y›
  obtain ⟨p, hp⟩ : ∃ p : Y, p = o → ∀ a : Y, a = o := by
    by_cases E : ∃ p : Y, p ≠ o
    · obtain ⟨p, hp⟩ := E
      exact ⟨p, fun e => (hp e).elim⟩
    · refine ⟨o, fun _ a => ?_⟩
      by_contra e
      exact E ⟨a, e⟩
  let neg (a : Y) := Dir m (i o) (i a) (i p)
  let rootLE (a b : Y) := Between m (i o) (i a) (i b)
  let le (a b : Y) :=
    (neg a ∧ ¬ neg b) ∨ (neg a ∧ neg b ∧ rootLE b a) ∨
      (¬ neg a ∧ ¬ neg b ∧ rootLE a b)
  have same_dir_comparable (a b : Y) (D : Dir m (i o) (i a) (i b)) :
      rootLE a b ∨ rootLE b a := by
    rcases T o a b with K | K | K
    · exact (D K).elim
    · exact Or.inl K
    · exact Or.inr ((h.1.2.2.1 (i o) (i b) (i a)).trans K)
  have refl (a : Y) : le a a := by
    have H : rootLE a a := h.1.1 _ _
    by_cases A : neg a <;> simp [le, A, H]
  have trans (a b c : Y) (H : le a b) (K : le b c) : le a c := by
    by_cases A : neg a <;> by_cases B : neg b <;> by_cases C : neg c <;>
      simp [le, A, B, C] at H K ⊢
    · exact between_trans h K H
    · exact between_trans h H K
  have antisymm (a b : Y) (H : le a b) (K : le b a) : a = b := by
    by_cases A : neg a <;> by_cases B : neg b <;> simp [le, A, B] at H K
    · exact inj (between_antisymm h K H)
    · exact inj (between_antisymm h H K)
  have total (a b : Y) : le a b ∨ le b a := by
    by_cases A : neg a <;> by_cases B : neg b <;> simp [le, A, B]
    · exact (same_dir_comparable a b (dir_trans h A (dir_symm h B))).symm
    · by_cases E : a = o
      · exact Or.inl (E ▸ self₁₂ h (i o) (i b))
      by_cases F : b = o
      · exact Or.inr (F ▸ self₁₂ h (i o) (i a))
      by_cases D : Dir m (i o) (i a) (i b)
      · exact same_dir_comparable a b D
      · by_cases P : p = o
        · exact (E (hp P a)).elim
        · exact (no_three_directions h (T a b p) (fun e => E (inj e))
            (fun e => F (inj e)) (fun e => P (inj e)) D A B).elim
  have opposite (a b : Y) (A : neg a) (B : ¬ neg b) : Between m (i a) (i o) (i b) :=
    (between_iff_not_dir h).2 (fun D => B (dir_trans h (dir_symm h D) A))
  let L : LinearOrder Y :=
    { le := le
      le_refl := refl
      le_trans := trans
      le_antisymm := antisymm
      le_total := total
      toDecidableLE := Classical.decRel _ }
  refine ⟨L, ?_⟩
  intro a b c H K
  change le a b at H
  change le b c at K
  by_cases A : neg a <;> by_cases B : neg b <;> by_cases C : neg c <;>
    simp [le, A, B, C] at H K
  · exact between_symm h (between_chain h K H)
  · exact between_symm h (between_extend h (between_symm h (opposite b c B C)) H
      (fun e => B (e ▸ self₁₂ h (i o) (i p))))
  · by_cases E : b = o
    · subst b
      exact opposite a c A C
    · exact between_extend h (opposite a b A B) K (fun e => E (inj e.symm))
  · exact between_chain h H K

theorem six_orders {Y : Type} [LinearOrder Y] (a b c : Y) :
    (a ≤ b ∧ b ≤ c) ∨ (a ≤ c ∧ c ≤ b) ∨ (b ≤ a ∧ a ≤ c) ∨
    (b ≤ c ∧ c ≤ a) ∨ (c ≤ a ∧ a ≤ b) ∨ (c ≤ b ∧ b ≤ a) := by
  rcases le_total a b with A | A <;> rcases le_total a c with B | B <;>
    rcases le_total b c with C | C
  all_goals tauto

theorem ordered_median (h : IsLobster m) {Y : Type} [LinearOrder Y] (i : Y → X)
    (O : ∀ a b c : Y, a ≤ b → b ≤ c → Between m (i a) (i b) (i c)) (a b c : Y) :
    m (i a) (i b) (i c) = i (max (max (min a b) (min a c)) (min b c)) := by
  have S (x y z : Y) (P : x ≤ y) (Q : y ≤ z) :
      max (max (min x y) (min x z)) (min y z) = y := by
    rw [min_eq_left P, min_eq_left (le_trans P Q), min_eq_left Q, max_self, max_eq_right P]
  have swap (x y z : Y) :
      max (max (min x y) (min x z)) (min y z) =
        max (max (min y x) (min y z)) (min x z) := by ac_rfl
  have rev (x y z : Y) :
      max (max (min x y) (min x z)) (min y z) =
        max (max (min z y) (min z x)) (min y x) := by ac_rfl
  obtain ⟨P, Q⟩ | ⟨P, Q⟩ | ⟨P, Q⟩ | ⟨P, Q⟩ | ⟨P, Q⟩ | ⟨P, Q⟩ :=
    six_orders a b c
  · rw [S a b c P Q]
    exact O a b c P Q
  · have E : max (max (min a b) (min a c)) (min b c) =
        max (max (min a c) (min a b)) (min c b) := by ac_rfl
    rw [E, S a c b P Q]
    exact (h.1.2.2.1 _ _ _).trans (O a c b P Q)
  · rw [swap, S b a c P Q]
    exact (swap₁₂ h _ _ _).trans (O b a c P Q)
  · have E : max (max (min a b) (min a c)) (min b c) =
        max (max (min b c) (min b a)) (min c a) := by ac_rfl
    rw [E, S b c a P Q]
    exact (h.1.2.1 _ _ _).symm.trans (O b c a P Q)
  · have E : max (max (min a b) (min a c)) (min b c) =
        max (max (min c a) (min c b)) (min a b) := by ac_rfl
    rw [E, S c a b P Q]
    exact (h.1.2.1 _ _ _).trans (O c a b P Q)
  · rw [rev, S c b a P Q]
    exact (swap₁₃ h _ _ _).trans (O c b a P Q)

abbrev OrdBetween {Y : Type} [LE Y] (a b c : Y) : Prop :=
  (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)

theorem ordered_between_iff (h : IsLobster m) {Y : Type} [LinearOrder Y] (i : Y → X)
    (inj : Function.Injective i)
    (O : ∀ a b c : Y, a ≤ b → b ≤ c → Between m (i a) (i b) (i c)) (a b c : Y) :
    Between m (i a) (i b) (i c) ↔ OrdBetween a b c := by
  constructor
  · intro H
    obtain ⟨P, Q⟩ | ⟨P, Q⟩ | ⟨P, Q⟩ | ⟨P, Q⟩ | ⟨P, Q⟩ | ⟨P, Q⟩ :=
      six_orders a b c
    · exact Or.inl ⟨P, Q⟩
    · have E := inj (H.symm.trans ((h.1.2.2.1 _ _ _).trans (O a c b P Q)))
      exact Or.inl ⟨by simpa only [E] using P, E.le⟩
    · have E := inj (H.symm.trans ((swap₁₂ h _ _ _).trans (O b a c P Q)))
      exact Or.inl ⟨E.ge, by simpa only [E] using Q⟩
    · have E := inj (H.symm.trans ((h.1.2.1 (i b) (i c) (i a)).symm.trans (O b c a P Q)))
      exact Or.inr ⟨E.ge, by simpa only [E] using Q⟩
    · have E := inj (H.symm.trans ((h.1.2.1 _ _ _).trans (O c a b P Q)))
      exact Or.inr ⟨by simpa only [E] using P, E.le⟩
    · exact Or.inr ⟨P, Q⟩
  · rintro (⟨P, Q⟩ | ⟨P, Q⟩)
    · exact O a b c P Q
    · exact between_symm h (O c b a P Q)

-- Follow the middle point of each of the three overlapping triples in five orbit points.
set_option maxHeartbeats 1500000 in
theorem square_preserves_order_direction {Y : Type} [LinearOrder Y] (q : Equiv.Perm Y)
    (F : ∀ {a b c : Y}, OrdBetween a b c → OrdBetween (q a) (q b) (q c))
    (N : ∀ y, q y ≠ y) (x : Y) :
    OrdBetween (q.symm (q.symm x)) x (q (q x)) := by
  let a := q.symm (q.symm x)
  let b := q.symm x
  let d := q x
  let e := q (q x)
  change OrdBetween a x e
  have ab : q a = b := q.apply_symm_apply _
  have bx : q b = x := q.apply_symm_apply _
  have na : a ≠ b := fun H => N a (ab.trans H.symm)
  have nb : b ≠ x := fun H => N b (bx.trans H.symm)
  have nx : x ≠ d := (N x).symm
  have nd : d ≠ e := (N d).symm
  have cases : OrdBetween a b x ∨ OrdBetween b a x ∨ OrdBetween a x b := by
    have H := six_orders a b x
    unfold OrdBetween
    tauto
  rcases cases with A | A | A
  · have B : OrdBetween b x d := by simpa only [ab, bx] using F A
    have C : OrdBetween x d e := by simpa only [bx] using F B
    rcases A with ⟨A₁, A₂⟩ | ⟨A₁, A₂⟩ <;>
      rcases B with ⟨B₁, B₂⟩ | ⟨B₁, B₂⟩ <;>
      rcases C with ⟨C₁, C₂⟩ | ⟨C₁, C₂⟩
    all_goals first
      | apply Or.inl
        constructor <;> order
      | apply Or.inr
        constructor <;> order
      | exfalso
        order
  · have B : OrdBetween x b d := by simpa only [ab, bx] using F A
    have C : OrdBetween d x e := by simpa only [bx] using F B
    rcases A with ⟨A₁, A₂⟩ | ⟨A₁, A₂⟩ <;>
      rcases B with ⟨B₁, B₂⟩ | ⟨B₁, B₂⟩ <;>
      rcases C with ⟨C₁, C₂⟩ | ⟨C₁, C₂⟩
    all_goals first
      | apply Or.inl
        constructor <;> order
      | apply Or.inr
        constructor <;> order
      | exfalso
        order
  · have B : OrdBetween b d x := by simpa only [ab, bx] using F A
    have C : OrdBetween x e d := by simpa only [bx] using F B
    rcases A with ⟨A₁, A₂⟩ | ⟨A₁, A₂⟩ <;>
      rcases B with ⟨B₁, B₂⟩ | ⟨B₁, B₂⟩ <;>
      rcases C with ⟨C₁, C₂⟩ | ⟨C₁, C₂⟩
    all_goals first
      | apply Or.inl
        constructor <;> order
      | apply Or.inr
        constructor <;> order
      | exfalso
        order

theorem subset_axis_square (h : IsLobster m) {S : Set X} {f : Equiv.Perm X}
    (T : ∀ a b c : S, m a b c = (a : X) ∨ m a b c = (b : X) ∨ m a b c = (c : X))
    (F : Respects m f) (N : ∀ x, f x ≠ x)
    (C : ∀ {x}, x ∈ S → f x ∈ S) (D : ∀ {x}, x ∈ S → f.symm x ∈ S) :
    S ⊆ Axis m (f.trans f) := by
  intro x H
  letI : Nonempty S := ⟨⟨x, H⟩⟩
  obtain ⟨L, O⟩ := order_of_median_hits h Subtype.val Subtype.val_injective T
  letI := L
  let q : Equiv.Perm S :=
    { toFun := fun y => ⟨f y, C y.property⟩
      invFun := fun y => ⟨f.symm y, D y.property⟩
      left_inv := fun y => Subtype.ext (f.symm_apply_apply y)
      right_inv := fun y => Subtype.ext (f.apply_symm_apply y) }
  have equiv := ordered_between_iff h Subtype.val Subtype.val_injective O
  have H' := square_preserves_order_direction q (fun {a b c} K =>
    (equiv (q a) (q b) (q c)).1 (map_between F ((equiv a b c).2 K)))
    (fun y e => N y (congrArg Subtype.val e)) ⟨x, H⟩
  exact (equiv _ _ _).2 H'

theorem square_respects {f : Equiv.Perm X} (F : Respects m f) : Respects m (f.trans f) := by
  intro a b c
  change f (f (m a b c)) = _
  rw [F, F]
  rfl

-- Each automorphism preserves the axis of the other square, so the two axes contain each other.
theorem square_axes_equal (h : IsLobster m) {f g : Equiv.Perm X} (F : Respects m f) (G : Respects m g)
    (N : ∀ x, f x ≠ x) (M : ∀ x, g x ≠ x)
    (N₂ : ∀ x, f (f x) ≠ x) (M₂ : ∀ x, g (g x) ≠ x)
    (C : ∀ x, f (g x) = g (f x)) :
    Axis m (f.trans f) = Axis m (g.trans g) := by
  have subset : ∀ {u v : Equiv.Perm X}, Respects m u → Respects m v →
      (∀ x, v x ≠ x) → (∀ x, u (u x) ≠ x) →
      (∀ x, v (u x) = u (v x)) → Axis m (u.trans u) ⊆ Axis m (v.trans v) := by
    intro u v U V NV NU K
    have K₂ (x : X) : v ((u.trans u) x) = (u.trans u) (v x) := by
      change v (u (u x)) = u (u (v x))
      rw [K, K]
    exact subset_axis_square h
      (fun a b c => axis_linear h (square_respects U) NU a.property b.property c.property)
      V NV (fun H => axis_image V K₂ H)
      (fun H => axis_image (symm_respects V) (symm_comm K₂) H)
  exact Set.Subset.antisymm (subset F G M N₂ (fun x => (C x).symm)) (subset G F N M₂ C)

abbrev Braids := BraidGroup ⊤
abbrev Index := Gen ⊤

def braidIndex (n : ℕ) : Index :=
  ⟨n, by simpa only [ENat.natCast_add, Nat.cast_one] using ENat.natCast_lt_top (n + 1)⟩

abbrev braidGen (i : Index) : Braids := PresentedGroup.of (rels := braidRels ⊤) i

theorem braidGen_comm {i j : Index} (D : i.val + 2 ≤ j.val) :
    braidGen i * braidGen j = braidGen j * braidGen i := by
  let w := FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹
  have H := PresentedGroup.one_of_mem (rels := braidRels ⊤) (x := w)
    ⟨i, j, Or.inr ⟨D, rfl⟩⟩
  dsimp only [w] at H
  simp only [map_mul, map_inv] at H
  exact mul_inv_eq_one.mp H

theorem braidGen_nontrivial (i : Index) :
    braidGen i ≠ 1 ∧ braidGen i * braidGen i ≠ 1 := by
  let f : Index → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
  let charge : Braids →* Multiplicative ℤ := PresentedGroup.toGroup (f := f) (by
    intro w W
    obtain ⟨j, k, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := W <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, f, mul_inv_cancel])
  have H : charge (braidGen i) = Multiplicative.ofAdd 1 :=
    FreeGroup.lift_apply_of
  constructor
  · intro E
    have K := congrArg (fun g : Braids => Multiplicative.toAdd (charge g)) E
    change Multiplicative.toAdd (charge (braidGen i)) =
      Multiplicative.toAdd (charge 1) at K
    rw [H, map_one charge] at K
    exact (by decide : (1 : ℤ) ≠ 0) K
  · intro E
    have K := congrArg (fun g : Braids => Multiplicative.toAdd (charge g)) E
    change Multiplicative.toAdd (charge (braidGen i * braidGen i)) =
      Multiplicative.toAdd (charge 1) at K
    rw [map_mul charge, H, map_one charge] at K
    exact (by decide : (2 : ℤ) ≠ 0) K

theorem braid_lobster_linear {m : Braids → Braids → Braids → Braids} (h : IsLobster m)
    (inv : ∀ r x y z : Braids, r * m x y z = m (r * x) (r * y) (r * z)) :
    IsLinearMedian m := by
  let P (i : Index) : Equiv.Perm Braids := Equiv.mulLeft (braidGen i)
  let A (i : Index) := Axis m ((P i).trans (P i))
  have respects (i : Index) : Respects m (P i) := inv (braidGen i)
  have no_fix (i : Index) (x : Braids) : P i x ≠ x :=
    fun E => (braidGen_nontrivial i).1 (mul_eq_right.mp E)
  have no_fix_square (i : Index) (x : Braids) : P i (P i x) ≠ x := by
    intro E
    change braidGen i * (braidGen i * x) = x at E
    rw [← mul_assoc] at E
    exact (braidGen_nontrivial i).2 (mul_eq_right.mp E)
  have distant {i j : Index} (D : i.val + 2 ≤ j.val) : A i = A j := by
    apply square_axes_equal h (respects i) (respects j) (no_fix i) (no_fix j)
      (no_fix_square i) (no_fix_square j)
    intro x
    change braidGen i * (braidGen j * x) = braidGen j * (braidGen i * x)
    rw [← mul_assoc, ← mul_assoc, braidGen_comm D]
  -- Any two generators commute with a common distant generator.
  have equal_axes (i j : Index) : A i = A j := by
    let k := braidIndex (max i.val j.val + 2)
    have I : i.val + 2 ≤ k.val := Nat.add_le_add_right (le_max_left _ _) 2
    have J : j.val + 2 ≤ k.val := Nat.add_le_add_right (le_max_right _ _) 2
    exact (distant I).trans (distant J).symm
  let base := braidIndex 0
  let S := A base
  have preserve (i : Index) {x : Braids} (H : x ∈ S) : P i x ∈ S := by
    have E : S = A i := equal_axes base i
    rw [E] at H ⊢
    exact axis_image (g := (P i).trans (P i)) (respects i) (fun _ => rfl) H
  have preserve_inv (i : Index) {x : Braids} (H : x ∈ S) : (P i).symm x ∈ S := by
    have E : S = A i := equal_axes base i
    rw [E] at H ⊢
    have C : ∀ y, P i ((P i).trans (P i) y) = (P i).trans (P i) (P i y) := fun _ => rfl
    exact axis_image (symm_respects (respects i)) (symm_comm C) H
  obtain ⟨x, hx⟩ : S.Nonempty :=
    axis_square_nonempty h (respects base) (no_fix base) (no_fix_square base) 1
  have preserve_all (g : Braids) : ∀ y ∈ S, g * y ∈ S := by
    refine PresentedGroup.induction_on (C := fun g => ∀ y ∈ S, g * y ∈ S) g ?_
    intro z
    refine FreeGroup.induction_on (C := fun z => ∀ y ∈ S,
      PresentedGroup.mk (braidRels ⊤) z * y ∈ S) z ?_ ?_ ?_ ?_
    · intro y H
      simpa only [map_one, one_mul] using H
    · intro i y H
      exact preserve i H
    · intro i _ y H
      simp only [map_inv]
      exact preserve_inv i H
    · intro u v U V y H
      simpa only [map_mul, mul_assoc] using U _ (V _ H)
  have full (y : Braids) : y ∈ S := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using preserve_all (y * x⁻¹) x hx
  obtain ⟨L, O⟩ := order_of_median_hits h id Function.injective_id
    (fun a b c => axis_linear h (square_respects (respects base)) (no_fix_square base)
      (full a) (full b) (full c))
  exact ⟨L, fun a b c => ordered_median (Y := Braids) h id O a b c⟩

end BraidedLobsters

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327635.main) := by
  rintro ⟨m, hm, hn, hi⟩
  exact hn (BraidedLobsters.braid_lobster_linear hm hi)
