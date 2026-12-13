import OMAStatements.S_mo_430763
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187327 by xor2k.

/-!
Disproof for mo-430763. Mal'cev's cancellative monoid with generators a b c d x y u v
(letters 0 to 7) and relations ax = by, cx = dy, au = bv is cancellative and graded by word
length, but cu and dv are different. Modulo every power of the augmentation ideal each monoid
element becomes a unit (1 - m is nilpotent there), and in a group the relations force
cu = dv; hence cu - dv lies in every power of the ideal although it is nonzero.
The monoid is built from normal forms: words are reduced on a stack by the rules
by to ax, dy to cx, bv to au (no overlaps, so a single left-to-right pass suffices).
-/

namespace OMA.P_mo_430763

open OMA.S_mo_430763

/-- Letters: a=0 b=1 c=2 d=3 x=4 y=5 u=6 v=7. Rewriting by -> ax, dy -> cx, bv -> au, applied
on a stack (head = last letter of the word). -/
def push (s : List (Fin 8)) (l : Fin 8) : List (Fin 8) :=
  match s with
  | [] => [l]
  | h :: t => if h = 1 ∧ l = 5 then 4 :: 0 :: t else if h = 3 ∧ l = 5 then 4 :: 2 :: t
      else if h = 1 ∧ l = 7 then 6 :: 0 :: t else l :: h :: t

def act (s : List (Fin 8)) (w : List (Fin 8)) : List (Fin 8) := w.foldl push s

def nf (w : List (Fin 8)) : List (Fin 8) := act [] w

lemma act_append (s w z : List (Fin 8)) : act s (w ++ z) = act (act s w) z := by
  simp [act, List.foldl_append]

lemma act_cons (s : List (Fin 8)) (l : Fin 8) (w : List (Fin 8)) :
    act s (l :: w) = act (push s l) w := rfl

lemma act_nil (s : List (Fin 8)) : act s [] = s := rfl

lemma act_single (s : List (Fin 8)) (l : Fin 8) : act s [l] = push s l := rfl

lemma push_plain (s : List (Fin 8)) (l : Fin 8) (hl : l ≠ 5 ∧ l ≠ 7) : push s l = l :: s := by
  cases s with
  | nil => rfl
  | cons h t =>
    simp only [push]
    rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]

lemma push_rev (s t : List (Fin 8)) (l : Fin 8) :
    act s (push t l).reverse = push (act s t.reverse) l := by
  cases t with
  | nil => rfl
  | cons h t =>
    simp only [push]
    split_ifs with h1 h2 h3
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [List.reverse_cons, act_append, act_single, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [show act (act s t.reverse) [0, 4] = push (push (act s t.reverse) 0) 4 from rfl,
        push_plain _ 0 (by decide), push_plain _ 4 (by decide), push_plain _ 1 (by decide)]
      simp
    · obtain ⟨rfl, rfl⟩ := h2
      simp only [List.reverse_cons, act_append, act_single, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [show act (act s t.reverse) [2, 4] = push (push (act s t.reverse) 2) 4 from rfl,
        push_plain _ 2 (by decide), push_plain _ 4 (by decide), push_plain _ 3 (by decide)]
      simp
    · obtain ⟨rfl, rfl⟩ := h3
      simp only [List.reverse_cons, act_append, act_single, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [show act (act s t.reverse) [0, 6] = push (push (act s t.reverse) 0) 6 from rfl,
        push_plain _ 0 (by decide), push_plain _ 6 (by decide), push_plain _ 1 (by decide)]
      simp
    · simp only [List.reverse_cons, act_append, act_single]
      rfl

lemma nf_append (w z : List (Fin 8)) : nf (w ++ z) = act (nf w) z := by
  simp [nf, act_append]

lemma act_nf (s w : List (Fin 8)) : act s w = act s (nf w).reverse := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w l ih =>
    rw [act_append, act_single, ih, nf_append, act_single, push_rev]

lemma push_inj {s1 s2 : List (Fin 8)} {l : Fin 8} (h : push s1 l = push s2 l) : s1 = s2 := by
  cases s1 <;> cases s2 <;> simp only [push] at h <;> (try split_ifs at h) <;> (try simp_all)

lemma act_inj (z : List (Fin 8)) : ∀ s1 s2, act s1 z = act s2 z → s1 = s2 := by
  induction z with
  | nil => intro s1 s2 h; exact h
  | cons l z ih => intro s1 s2 h; exact push_inj (ih _ _ h)

lemma length_act (s w : List (Fin 8)) : (act s w).length = s.length + w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons l w ih =>
    rw [act_cons, ih]
    have : (push s l).length = s.length + 1 := by
      cases s with
      | nil => rfl
      | cons h t => simp only [push]; split_ifs <;> simp
    simp [this]; omega


def R (p q : Fin 8) : Prop := ¬ ((q = 1 ∧ p = 5) ∨ (q = 3 ∧ p = 5) ∨ (q = 1 ∧ p = 7))

/-- Normal stacks: no redex (stack head is the last letter). -/
def Norm (s : List (Fin 8)) : Prop := List.IsChain R s

lemma norm_push {s : List (Fin 8)} (hs : Norm s) (l : Fin 8) : Norm (push s l) := by
  cases s with
  | nil => exact List.isChain_singleton _
  | cons h t =>
    simp only [push]
    split_ifs with h1 h2 h3
    · cases t with
      | nil => exact List.IsChain.cons_cons (by simp [R]) (List.isChain_singleton _)
      | cons k t' =>
        have := (List.isChain_cons_cons.1 hs).2
        exact List.IsChain.cons_cons (by simp [R]) (List.IsChain.cons_cons (by simp [R]) this)
    · cases t with
      | nil => exact List.IsChain.cons_cons (by simp [R]) (List.isChain_singleton _)
      | cons k t' =>
        have := (List.isChain_cons_cons.1 hs).2
        exact List.IsChain.cons_cons (by simp [R]) (List.IsChain.cons_cons (by simp [R]) this)
    · cases t with
      | nil => exact List.IsChain.cons_cons (by simp [R]) (List.isChain_singleton _)
      | cons k t' =>
        have := (List.isChain_cons_cons.1 hs).2
        exact List.IsChain.cons_cons (by simp [R]) (List.IsChain.cons_cons (by simp [R]) this)
    · exact List.IsChain.cons_cons (by unfold R; tauto) hs

lemma norm_act (w : List (Fin 8)) : ∀ s, Norm s → Norm (act s w) := by
  induction w with
  | nil => intro s hs; exact hs
  | cons l w ih => intro s hs; exact ih _ (norm_push hs l)

lemma norm_nf (w : List (Fin 8)) : Norm (nf w) := norm_act w [] List.isChain_nil

lemma push_ok {t : Fin 8} {B : List (Fin 8)} {r : Fin 8} (h : R r t) :
    push (t :: B) r = r :: t :: B := by
  simp only [push]
  unfold R at h
  rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]

lemma act_normal (m : List (Fin 8)) : ∀ (t : Fin 8) (B : List (Fin 8)), Norm (m ++ [t]) →
    act (t :: B) m.reverse = m ++ t :: B := by
  induction m using List.reverseRecOn with
  | nil => intro t B _; rfl
  | append_singleton m r ih =>
    intro t B h
    have h' := List.isChain_append.1 h
    have hrt : R r t := h'.2.2 r (by simp) t (by simp)
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, act_cons, push_ok hrt,
      ih r (t :: B) h'.1]
    simp

lemma norm_snoc {m : List (Fin 8)} (hm : Norm m) {t : Fin 8} (ht : t ≠ 1 ∧ t ≠ 3) :
    Norm (m ++ [t]) := by
  refine List.isChain_append.2 ⟨hm, List.isChain_singleton _, ?_⟩
  intro x _ y hy
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hy; unfold R; tauto

lemma push_two : ∀ l q : Fin 8, ∃ t l', push [l] q = [t, l'] ∧ (t = q ∨ (t ≠ 1 ∧ t ≠ 3)) := by
  decide

lemma push_two_inj : ∀ l q q' : Fin 8, push [l] q = push [l] q' → q = q' := by
  decide

lemma left_letter (l : Fin 8) (n1 n2 : List (Fin 8)) (h1 : Norm n1) (h2 : Norm n2)
    (h : act [l] n1.reverse = act [l] n2.reverse) : n1 = n2 := by
  have hlen : n1.length = n2.length := by
    have := congrArg List.length h
    rw [length_act, length_act] at this
    simpa using this
  rcases List.eq_nil_or_concat n1 with rfl | ⟨m1, q1, rfl⟩
  · simp only [List.length_nil] at hlen; exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  rcases List.eq_nil_or_concat n2 with rfl | ⟨m2, q2, rfl⟩
  · simp at hlen
  simp only [List.concat_eq_append] at h1 h2 h hlen ⊢
  rw [List.reverse_append, List.reverse_append, List.reverse_singleton, List.reverse_singleton,
    List.singleton_append, List.singleton_append, act_cons, act_cons] at h
  obtain ⟨t1, l1, e1, ht1⟩ := push_two l q1
  obtain ⟨t2, l2, e2, ht2⟩ := push_two l q2
  have hn1 : Norm (m1 ++ [t1]) := by
    rcases ht1 with rfl | ht1
    · exact h1
    · exact norm_snoc (List.isChain_append.1 h1).1 ht1
  have hn2 : Norm (m2 ++ [t2]) := by
    rcases ht2 with rfl | ht2
    · exact h2
    · exact norm_snoc (List.isChain_append.1 h2).1 ht2
  have h' := h
  rw [e1, e2, act_normal m1 t1 [l1] hn1, act_normal m2 t2 [l2] hn2] at h'
  have hl : m1.length = m2.length := by simpa using hlen
  obtain ⟨hm, ht⟩ := List.append_inj h' hl
  have hq : q1 = q2 := by
    apply push_two_inj l
    rw [e1, e2, ht]
  rw [hm, hq]


/-- Mal'cev's monoid: words modulo equality of normal forms. -/
def malCon : Con (FreeMonoid (Fin 8)) where
  r w1 w2 := nf w1.toList = nf w2.toList
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  mul' := by
    intro w1 w2 z1 z2 h1 h2
    change nf (w1.toList ++ z1.toList) = nf (w2.toList ++ z2.toList)
    rw [nf_append, nf_append, act_nf (nf w1.toList) z1.toList, act_nf (nf w2.toList) z2.toList]
    rw [show nf w1.toList = nf w2.toList from h1, show nf z1.toList = nf z2.toList from h2]

abbrev Mal : Type := malCon.Quotient

lemma left_cancel_list (z : List (Fin 8)) : ∀ w1 w2 : List (Fin 8),
    nf (z ++ w1) = nf (z ++ w2) → nf w1 = nf w2 := by
  induction z with
  | nil => intro w1 w2 h; exact h
  | cons l z ih =>
    intro w1 w2 h
    apply ih
    change act [l] (z ++ w1) = act [l] (z ++ w2) at h
    rw [act_nf, act_nf [l] (z ++ w2)] at h
    exact left_letter l _ _ (norm_nf _) (norm_nf _) h

instance : IsCancelMul Mal where
  mul_left_cancel a := by
    intro b c h
    induction a using Con.induction_on
    induction b using Con.induction_on
    induction c using Con.induction_on
    rename_i z w1 w2
    have h' : malCon (z * w1) (z * w2) := (Con.eq _).1 h
    apply (Con.eq _).2
    change nf (z.toList ++ w1.toList) = nf (z.toList ++ w2.toList) at h'
    exact left_cancel_list _ _ _ h'
  mul_right_cancel a := by
    intro b c h
    induction a using Con.induction_on
    induction b using Con.induction_on
    induction c using Con.induction_on
    rename_i z w1 w2
    have h' : malCon (w1 * z) (w2 * z) := (Con.eq _).1 h
    apply (Con.eq _).2
    change nf (w1.toList ++ z.toList) = nf (w2.toList ++ z.toList) at h'
    rw [nf_append, nf_append] at h'
    exact act_inj _ _ _ h'

lemma length_nf (w : List (Fin 8)) : (nf w).length = w.length := by
  simp [nf, length_act]

def len (q : Mal) : ℕ :=
  Con.liftOn q (fun w => w.toList.length) (fun a b h => by
    change nf a.toList = nf b.toList at h
    rw [← length_nf a.toList, ← length_nf b.toList, h])

lemma len_mul (p q : Mal) : len (p * q) = len p + len q := by
  induction p using Con.induction_on
  induction q using Con.induction_on
  rename_i a b
  change (a * b).toList.length = a.toList.length + b.toList.length
  rw [FreeMonoid.toList_mul, List.length_append]

lemma len_one : len (1 : Mal) = 0 := rfl

lemma len_zero (p : Mal) (h : len p = 0) : p = 1 := by
  induction p using Con.induction_on
  rename_i a
  change a.toList.length = 0 at h
  have : a = 1 := FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero h)
  rw [this]; rfl

/-- The letter `i` of Mal'cev's monoid. -/
def L (i : Fin 8) : Mal := ((FreeMonoid.of i : FreeMonoid (Fin 8)) : Mal)

lemma rel (i j k l : Fin 8) (h : nf [i, j] = nf [k, l]) : L i * L j = L k * L l := by
  unfold L
  rw [← Con.coe_mul, ← Con.coe_mul]
  exact (Con.eq _).2 h

lemma hax : L 0 * L 4 = L 1 * L 5 := rel _ _ _ _ (by decide)
lemma hcx : L 2 * L 4 = L 3 * L 5 := rel _ _ _ _ (by decide)
lemma hau : L 0 * L 6 = L 1 * L 7 := rel _ _ _ _ (by decide)

lemma hne : L 2 * L 6 ≠ L 3 * L 7 := by
  unfold L
  rw [← Con.coe_mul, ← Con.coe_mul]
  intro h
  have h' := (Con.eq _).1 h
  change nf [2, 6] = nf [3, 7] at h'
  revert h'; decide

variable {M : Type} [Monoid M]

lemma aug_mul (p q : MonoidAlgebra ℤ M) :
    MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) (p * q) =
      MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) p * MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) q :=
  map_mul _ _ _

lemma idealPow_ideal (n : ℕ) : ∀ r z : MonoidAlgebra ℤ M, z ∈ idealPow (augIdeal M) n →
    r * z ∈ idealPow (augIdeal M) n ∧ z * r ∈ idealPow (augIdeal M) n := by
  induction n with
  | zero => intro r z _; exact ⟨AddSubgroup.mem_top _, AddSubgroup.mem_top _⟩
  | succ n ih =>
    intro r z hz
    simp only [idealPow] at hz ⊢
    induction hz using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hw
      constructor
      · apply AddSubgroup.subset_closure
        refine ⟨r * x, ?_, y, hy, by rw [mul_assoc]⟩
        change MonoidAlgebra.lift ℤ ℤ M 1 (r * x) = 0
        rw [aug_mul]
        rw [show MonoidAlgebra.lift ℤ ℤ M 1 x = 0 from hx, mul_zero]
      · apply AddSubgroup.subset_closure
        exact ⟨x, hx, y * r, (ih r y hy).2, by rw [mul_assoc]⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [mul_add, add_mul]
      exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
    | neg a _ ha =>
      rw [mul_neg, neg_mul]
      exact ⟨neg_mem ha.1, neg_mem ha.2⟩

lemma one_sub_pow_mem (m : M) (n : ℕ) :
    (1 - MonoidAlgebra.of ℤ M m) ^ n ∈ idealPow (augIdeal M) n := by
  induction n with
  | zero => exact AddSubgroup.mem_top _
  | succ n ih =>
    rw [pow_succ']
    apply AddSubgroup.subset_closure
    refine ⟨1 - MonoidAlgebra.of ℤ M m, ?_, _, ih, rfl⟩
    change MonoidAlgebra.lift ℤ ℤ M 1 (1 - MonoidAlgebra.of ℤ M m) = 0
    rw [map_sub, map_one, MonoidAlgebra.lift_of]; simp

/-- The congruence modulo `I ^ n`. -/
def con (n : ℕ) : RingCon (MonoidAlgebra ℤ M) where
  r a b := a - b ∈ idealPow (augIdeal M) n
  iseqv := {
    refl := fun a => by simp
    symm := fun {a b} h => by rw [← neg_sub]; exact neg_mem h
    trans := fun {a b c} h1 h2 => by
      rw [show a - c = (a - b) + (b - c) by abel]; exact add_mem h1 h2 }
  add' := fun {a b c d} h1 h2 => by
    rw [show a + c - (b + d) = (a - b) + (c - d) by abel]; exact add_mem h1 h2
  mul' := fun {a b c d} h1 h2 => by
    rw [show a * c - b * d = a * (c - d) + (a - b) * d by noncomm_ring]
    exact add_mem (idealPow_ideal n a _ h2).1 (idealPow_ideal n d _ h1).2

lemma key (n : ℕ) {a b c d x y u v : M} (hax : a * x = b * y) (hcx : c * x = d * y)
    (hau : a * u = b * v) :
    MonoidAlgebra.of ℤ M (c * u) - MonoidAlgebra.of ℤ M (d * v) ∈ idealPow (augIdeal M) n := by
  let Q := (con (M := M) n).Quotient
  let f : M →* Q := ((con (M := M) n).mk' : MonoidAlgebra ℤ M →+* Q).toMonoidHom.comp
    (MonoidAlgebra.of ℤ M)
  have hu : ∀ m : M, IsUnit (f m) := by
    intro m
    have hn : IsNilpotent (1 - f m) := by
      refine ⟨n, ?_⟩
      have : ((con (M := M) n).mk' ((1 - MonoidAlgebra.of ℤ M m) ^ n) : Q) =
          (con (M := M) n).mk' 0 := by
        change (((1 - MonoidAlgebra.of ℤ M m) ^ n : MonoidAlgebra ℤ M) : Q) =
          ((0 : MonoidAlgebra ℤ M) : Q)
        rw [RingCon.eq]
        change _ - 0 ∈ _
        rw [sub_zero]; exact one_sub_pow_mem m n
      simpa [f] using this
    simpa using hn.isUnit_one_sub
  have hg : f (c * u) = f (d * v) := by
    let U : M → Qˣ := fun m => (hu m).unit
    have hU : ∀ m, ((U m : Qˣ) : Q) = f m := fun m => (hu m).unit_spec
    have e : ∀ p q r s : M, p * q = r * s → U p * U q = U r * U s := by
      intro p q r s h
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hU, hU, hU, hU, ← map_mul, ← map_mul, h]
    have h1 := e _ _ _ _ hax
    have h2 := e _ _ _ _ hcx
    have h3 := e _ _ _ _ hau
    have h4 : (U x)⁻¹ * U u = (U y)⁻¹ * U v := by
      calc (U x)⁻¹ * U u = (U a * U x)⁻¹ * (U a * U u) := by group
        _ = (U b * U y)⁻¹ * (U b * U v) := by rw [h1, h3]
        _ = (U y)⁻¹ * U v := by group
    have h5 : U c * U u = U d * U v := by
      calc U c * U u = (U c * U x) * ((U x)⁻¹ * U u) := by group
        _ = (U d * U y) * ((U y)⁻¹ * U v) := by rw [h2, h4]
        _ = U d * U v := by group
    have := congrArg Units.val h5
    rw [Units.val_mul, Units.val_mul, hU, hU, hU, hU, ← map_mul, ← map_mul] at this
    exact this
  have := (RingCon.eq (con (M := M) n)).1 hg
  exact this

end OMA.P_mo_430763

open OMA.P_mo_430763 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430763.main) := by
  intro h
  have hp := h Mal len len_one len_mul len_zero
    (MonoidAlgebra.of ℤ Mal (L 2 * L 6) - MonoidAlgebra.of ℤ Mal (L 3 * L 7))
    (fun n _ => key n hax hcx hau)
  exact hne (MonoidAlgebra.of_injective (sub_eq_zero.1 hp))
