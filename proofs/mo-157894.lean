import OMAStatements.S_mo_157894
import Mathlib

-- Orientable genus of K(m,2,2,2) (MathOverflow 157894): lower bounds by face counting, the m = 4 exception by a
-- finite kernel-checked search, upper bounds by explicit rotation tables and an m to m+2 step.

namespace OMA.S_mo_157894

/-! Basic facts about darts -/

/-- octahedron darts: both ends in the `Fin 6` part -/
def isOct {m : ℕ} (d : Dart m) : Prop := d.val.1.isRight = true ∧ d.val.2.isRight = true

instance {m : ℕ} (d : Dart m) : Decidable (isOct d) := by unfold isOct; infer_instance

lemma Dart.fst_ne_snd {m : ℕ} (d : Dart m) : d.val.1 ≠ d.val.2 := by
  intro h; exact d.property (by rw [h])

/-- every dart has a sibling with the same source -/
lemma exists_sibling {m : ℕ} (d : Dart m) : ∃ e : Dart m, e.val.1 = d.val.1 ∧ e ≠ d := by
  obtain ⟨⟨u, v⟩, h⟩ := d
  rcases u with i | c
  · by_cases hv : v = .inr 0
    · refine ⟨⟨(.inl i, .inr 1), by simp [part]⟩, rfl, ?_⟩
      intro h''; have h' := congrArg (fun x : Dart m => x.val.2) h''; simp only at h'
      rw [hv] at h'; exact absurd (Sum.inr.inj h') (by decide)
    · refine ⟨⟨(.inl i, .inr 0), by simp [part]⟩, rfl, ?_⟩
      intro h''; have h' := congrArg (fun x : Dart m => x.val.2) h''; simp only at h'
      exact hv h'.symm
  · have key : ∀ c : Fin 6, ∃ a b : Fin 6, a ≠ b ∧ c.val / 2 ≠ a.val / 2 ∧ c.val / 2 ≠ b.val / 2 := by
      decide
    obtain ⟨a, b, hab, ha, hb⟩ := key c
    by_cases hv : v = .inr a
    · refine ⟨⟨(.inr c, .inr b), by simp [part]; omega⟩, rfl, ?_⟩
      intro h''; have h' := congrArg (fun x : Dart m => x.val.2) h''; simp only at h'
      rw [hv] at h'; exact hab (Sum.inr.inj h').symm
    · refine ⟨⟨(.inr c, .inr a), by simp [part]; omega⟩, rfl, ?_⟩
      intro h''; have h' := congrArg (fun x : Dart m => x.val.2) h''; simp only at h'
      exact hv h'.symm

lemma tri_key {m : ℕ} (u v w : Vertex m) (h1 : part u ≠ part v) (h2 : part v ≠ part w)
    (h3 : part w ≠ part u) :
    (u.isRight = true ∧ v.isRight = true) ∨ (v.isRight = true ∧ w.isRight = true) ∨
      (w.isRight = true ∧ u.isRight = true) := by
  rcases u with u | u <;> rcases v with v | v <;> rcases w with w | w <;> simp [part] at h1 h2 h3 ⊢

section rot
variable {m : ℕ} (rot : Equiv.Perm (Dart m))
  (hstar : ∀ d e : Dart m, rot.SameCycle d e ↔ d.val.1 = e.val.1)
include hstar

lemma rot_src (d : Dart m) : (rot d).val.1 = d.val.1 :=
  ((hstar d (rot d)).mp (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))).symm

lemma rot_ne (d : Dart m) : rot d ≠ d := by
  intro h
  obtain ⟨e, he, hne⟩ := exists_sibling d
  have hs : rot.SameCycle d e := (hstar d e).mpr he.symm
  exact hne (hs.eq_of_left h).symm

omit hstar in
lemma face_apply (d : Dart m) : ((reverse m).trans rot) d = rot (reverse m d) := rfl

lemma face_src (d : Dart m) : (((reverse m).trans rot) d).val.1 = d.val.2 := by
  rw [face_apply, rot_src rot hstar]; rfl

lemma face_ne (d : Dart m) : ((reverse m).trans rot) d ≠ d := by
  intro h
  have := face_src rot hstar d
  rw [h] at this
  exact Dart.fst_ne_snd d this

lemma face_face_ne (d : Dart m) :
    ((reverse m).trans rot) (((reverse m).trans rot) d) ≠ d := by
  intro h
  set e := ((reverse m).trans rot) d with he
  have h1 : e.val.1 = d.val.2 := face_src rot hstar d
  have h2 : (((reverse m).trans rot) e).val.1 = e.val.2 := face_src rot hstar e
  rw [h] at h2
  have hrev : reverse m e = d := by
    apply Subtype.ext
    show e.val.swap = d.val
    ext <;> simp [h1, h2]
  have : ((reverse m).trans rot) e = rot d := by rw [face_apply, hrev]
  rw [h] at this
  exact rot_ne rot hstar d this.symm

lemma face_tri (d : Dart m)
    (h3 : ((reverse m).trans rot) (((reverse m).trans rot) (((reverse m).trans rot) d)) = d) :
    isOct d ∨ isOct (((reverse m).trans rot) d) ∨
      isOct (((reverse m).trans rot) (((reverse m).trans rot) d)) := by
  set f := (reverse m).trans rot with hf
  have e1 : (f d).val.1 = d.val.2 := face_src rot hstar d
  have e2 : (f (f d)).val.1 = (f d).val.2 := face_src rot hstar (f d)
  have e3 : (f (f (f d))).val.1 = (f (f d)).val.2 := face_src rot hstar (f (f d))
  rw [h3] at e3
  have hk := tri_key d.val.1 d.val.2 (f d).val.2 d.property
    (by rw [← e1]; exact (f d).property) (by rw [← e2, e3]; exact (f (f d)).property)
  unfold isOct
  rw [e1, e2, ← e3]
  exact hk

end rot

/-! Orbit counting -/

section count
variable {α : Type*} [Fintype α] [DecidableEq α] (f : Equiv.Perm α)

noncomputable instance instFintypeQuotSameCycle {β : Type*} [Fintype β] (g : Equiv.Perm β) :
    Fintype (Quotient (Equiv.Perm.SameCycle.setoid g)) := Fintype.ofFinite _

open Classical in
/-- the darts in the face-orbit `q` -/
noncomputable def orb (q : Quotient (Equiv.Perm.SameCycle.setoid f)) : Finset α :=
  Finset.univ.filter (fun a => (Quotient.mk _ a : Quotient (Equiv.Perm.SameCycle.setoid f)) = q)

lemma mem_orb_iff (a b : α) : b ∈ orb f (Quotient.mk _ a) ↔ f.SameCycle a b := by
  classical
  unfold orb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact (Quotient.exact h).symm
  · intro h; exact Quotient.sound h.symm

lemma pow_mem_orb (a : α) (n : ℕ) : (f ^ n) a ∈ orb f (Quotient.mk _ a) :=
  (mem_orb_iff f a _).mpr (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _))

lemma orb_subset_of_pow3 (a : α) (h : f (f (f a)) = a) :
    orb f (Quotient.mk _ a) ⊆ {a, f a, f (f a)} := by
  intro b hb
  obtain ⟨n, rfl⟩ := ((mem_orb_iff f a b).mp hb).exists_nat_pow_eq
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (pow_mem_orb f a n)
    rw [pow_succ', Equiv.Perm.mul_apply]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ih' ⊢
    rcases ih' with h' | h' | h' <;> rw [h'] <;> simp [h]

lemma orb_subset_of_pow4 (a : α) (h : f (f (f (f a))) = a) :
    orb f (Quotient.mk _ a) ⊆ {a, f a, f (f a), f (f (f a))} := by
  intro b hb
  obtain ⟨n, rfl⟩ := ((mem_orb_iff f a b).mp hb).exists_nat_pow_eq
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (pow_mem_orb f a n)
    rw [pow_succ', Equiv.Perm.mul_apply]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ih' ⊢
    rcases ih' with h' | h' | h' | h' <;> rw [h'] <;> simp [h]

variable (h1 : ∀ a, f a ≠ a) (h2 : ∀ a, f (f a) ≠ a)
include h1 h2

lemma three_le_card_orb (q : Quotient (Equiv.Perm.SameCycle.setoid f)) : 3 ≤ (orb f q).card := by
  induction q using Quotient.ind with
  | _ a =>
  have hsub : ({a, f a, f (f a)} : Finset α) ⊆ orb f (Quotient.mk _ a) := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · simpa using pow_mem_orb f b 0
    · simpa using pow_mem_orb f a 1
    · simpa [pow_two] using pow_mem_orb f a 2
  have hc : ({a, f a, f (f a)} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact h1 (f a) ∘ Eq.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(h1 a).symm, (h2 a).symm⟩
  exact hc ▸ Finset.card_le_card hsub

lemma pow3_of_card_orb (a : α) (hc : (orb f (Quotient.mk _ a)).card ≤ 3) : f (f (f a)) = a := by
  have hsub : ({a, f a, f (f a)} : Finset α) ⊆ orb f (Quotient.mk _ a) := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · simpa using pow_mem_orb f b 0
    · simpa using pow_mem_orb f a 1
    · simpa [pow_two] using pow_mem_orb f a 2
  have hc3 : ({a, f a, f (f a)} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact h1 (f a) ∘ Eq.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(h1 a).symm, (h2 a).symm⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hm : f (f (f a)) ∈ orb f (Quotient.mk _ a) := by
    simpa [pow_succ, Equiv.Perm.mul_apply] using pow_mem_orb f a 3
  rw [← heq] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h
  · exact h
  · exact absurd (f.injective h) (h2 a)
  · exact absurd h (h1 (f (f a)))

end count


/-! Cardinalities -/

def OD := {p : Fin 6 × Fin 6 // p.1.val / 2 ≠ p.2.val / 2}

instance : Fintype OD := by unfold OD; infer_instance

lemma card_OD : Fintype.card OD = 24 := by unfold OD; decide

def dartEquiv (m : ℕ) : Dart m ≃ (Fin m × Fin 6) ⊕ (Fin 6 × Fin m) ⊕ OD where
  toFun d := match d with
    | ⟨(.inl i, .inr c), _⟩ => .inl (i, c)
    | ⟨(.inr c, .inl i), _⟩ => .inr (.inl (c, i))
    | ⟨(.inr a, .inr b), h⟩ => .inr (.inr ⟨(a, b), fun h' => h (by simp only [part]; simp only at h'; omega)⟩)
    | ⟨(.inl _, .inl _), h⟩ => absurd rfl h
  invFun x := match x with
    | .inl (i, c) => ⟨(.inl i, .inr c), by simp only [part]; omega⟩
    | .inr (.inl (c, i)) => ⟨(.inr c, .inl i), by simp only [part]; omega⟩
    | .inr (.inr ⟨(a, b), h⟩) => ⟨(.inr a, .inr b), fun h' => h (by simp only [part] at h'; simp only; omega)⟩
  left_inv d := by
    rcases d with ⟨⟨u | u, v | v⟩, h⟩
    · exact absurd rfl h
    all_goals rfl
  right_inv x := by
    rcases x with ⟨i, c⟩ | ⟨c, i⟩ | ⟨⟨a, b⟩, h⟩ <;> rfl

lemma card_dart (m : ℕ) : Fintype.card (Dart m) = 12 * m + 24 := by
  rw [Fintype.card_congr (dartEquiv m)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_OD]
  ring

def octEmb (m : ℕ) : OD ↪ Dart m where
  toFun p := ⟨(.inr p.val.1, .inr p.val.2), fun h => p.property (by simp only [part] at h; omega)⟩
  inj' p q h := by
    have h1 := congrArg (fun x : Dart m => x.val.1) h
    have h2 := congrArg (fun x : Dart m => x.val.2) h
    simp only [Sum.inr.injEq] at h1 h2
    exact Subtype.ext (Prod.ext h1 h2)

lemma card_oct (m : ℕ) : (Finset.univ.filter (fun d : Dart m => isOct d)).card = 24 := by
  have : Finset.univ.filter (fun d : Dart m => isOct d) = Finset.univ.map (octEmb m) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rcases d with ⟨⟨u | u, v | v⟩, h⟩ <;> simp [isOct]
      exact ⟨⟨(u, v), fun h' => h (by simp only [part]; simp only at h'; omega)⟩, rfl⟩
    · rintro ⟨p, -, rfl⟩
      exact ⟨rfl, rfl⟩
  rw [this, Finset.card_map, Finset.card_univ, card_OD]

/-! Counting faces -/

section facecount
variable {m : ℕ}

lemma four_le_orb (f : Equiv.Perm (Dart m)) (h1 : ∀ a, f a ≠ a) (h2 : ∀ a, f (f a) ≠ a)
    (htri : ∀ a, f (f (f a)) = a → isOct a ∨ isOct (f a) ∨ isOct (f (f a)))
    (q : Quotient (Equiv.Perm.SameCycle.setoid f)) :
    4 ≤ (orb f q).card + ((orb f q).filter (fun d => isOct d)).card := by
  induction q using Quotient.ind with
  | _ a =>
  by_cases hc : 4 ≤ (orb f (Quotient.mk _ a)).card
  · omega
  have h3 : f (f (f a)) = a := pow3_of_card_orb f h1 h2 a (by omega)
  have ht := htri a h3
  have m0 : a ∈ orb f (Quotient.mk _ a) := by simpa using pow_mem_orb f a 0
  have m1 : f a ∈ orb f (Quotient.mk _ a) := by simpa using pow_mem_orb f a 1
  have m2 : f (f a) ∈ orb f (Quotient.mk _ a) := by simpa [pow_two] using pow_mem_orb f a 2
  have : 1 ≤ ((orb f (Quotient.mk _ a)).filter (fun d => isOct d)).card := by
    apply Finset.card_pos.mpr
    rcases ht with h | h | h
    · exact ⟨a, Finset.mem_filter.mpr ⟨m0, h⟩⟩
    · exact ⟨f a, Finset.mem_filter.mpr ⟨m1, h⟩⟩
    · exact ⟨f (f a), Finset.mem_filter.mpr ⟨m2, h⟩⟩
  have := three_le_card_orb f h1 h2 (Quotient.mk _ a)
  omega

lemma sum_orb (f : Equiv.Perm (Dart m)) :
    ∑ q : Quotient (Equiv.Perm.SameCycle.setoid f), (orb f q).card = 12 * m + 24 := by
  classical
  rw [← card_dart m, ← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (Equiv.Perm.SameCycle.setoid f))
    (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  apply Finset.sum_congr rfl
  intro q _
  unfold orb
  congr 1

lemma sum_orb_oct (f : Equiv.Perm (Dart m)) :
    ∑ q : Quotient (Equiv.Perm.SameCycle.setoid f),
      ((orb f q).filter (fun d => isOct d)).card = 24 := by
  classical
  rw [← card_oct m]
  rw [Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (Equiv.Perm.SameCycle.setoid f))
    (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  apply Finset.sum_congr rfl
  intro q _
  unfold orb
  rw [Finset.filter_filter, Finset.filter_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

lemma card_quot (f : Equiv.Perm (Dart m)) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) =
      (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid f))).card := by
  rw [Nat.card_eq_fintype_card, Finset.card_univ]

/-- generic counting: no 1- or 2-orbits and every 3-orbit meets the octahedron darts -/
theorem count_bounds_of (f : Equiv.Perm (Dart m)) (h1 : ∀ a, f a ≠ a) (h2 : ∀ a, f (f a) ≠ a)
    (htri : ∀ a, f (f (f a)) = a → isOct a ∨ isOct (f a) ∨ isOct (f (f a))) :
    3 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) ≤ 12 * m + 24 ∧
    4 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) ≤ 12 * m + 48 := by
  rw [card_quot]
  constructor
  · calc 3 * (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid f))).card
        = ∑ _q : Quotient (Equiv.Perm.SameCycle.setoid f), 3 := by simp [mul_comm]
      _ ≤ ∑ q : Quotient (Equiv.Perm.SameCycle.setoid f), (orb f q).card :=
          Finset.sum_le_sum (fun q _ => three_le_card_orb f h1 h2 q)
      _ = 12 * m + 24 := sum_orb f
  · calc 4 * (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid f))).card
        = ∑ _q : Quotient (Equiv.Perm.SameCycle.setoid f), 4 := by simp [mul_comm]
      _ ≤ ∑ q : Quotient (Equiv.Perm.SameCycle.setoid f),
            ((orb f q).card + ((orb f q).filter (fun d => isOct d)).card) :=
          Finset.sum_le_sum (fun q _ => four_le_orb f h1 h2 htri q)
      _ = 12 * m + 48 := by rw [Finset.sum_add_distrib, sum_orb f, sum_orb_oct f]

theorem face_count_bounds (rot : Equiv.Perm (Dart m))
    (hstar : ∀ d e : Dart m, rot.SameCycle d e ↔ d.val.1 = e.val.1) :
    3 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ((reverse m).trans rot))) ≤ 12 * m + 24 ∧
    4 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ((reverse m).trans rot))) ≤ 12 * m + 48 :=
  count_bounds_of _ (face_ne rot hstar) (face_face_ne rot hstar) (face_tri rot hstar)

end facecount

/-! Lower bound, arithmetic form -/

theorem lower_arith (m g : ℕ) (h : realizes m g) :
    ∃ F, F + 2 * g = 5 * m + 8 ∧ 3 * F ≤ 12 * m + 24 ∧ 4 * F ≤ 12 * m + 48 := by
  obtain ⟨rot, hstar, hF⟩ := h
  have hb := face_count_bounds rot hstar
  simp only at hF
  exact ⟨_, by omega, hb.1, hb.2⟩


/-! Certificates for exact face counts -/

section cert
variable {m : ℕ}

/-- local certificate for optimal embeddings: every octahedron dart lies in a triangle with no
other octahedron dart, every other dart lies in a face of length ≤ 4 -/
def Loc (f : Equiv.Perm (Dart m)) : Prop :=
  ∀ d : Dart m, (isOct d → f (f (f d)) = d ∧ ¬ isOct (f d) ∧ ¬ isOct (f (f d))) ∧
    (¬ isOct d → ¬ isOct (f d) → ¬ isOct (f (f d)) → f (f (f (f d))) = d)

lemma mem_orb_self (f : Equiv.Perm (Dart m)) (a : Dart m) : a ∈ orb f (Quotient.mk _ a) := by
  simpa using pow_mem_orb f a 0

lemma orb_eq_of_mem (f : Equiv.Perm (Dart m)) {a b : Dart m} (h : b ∈ orb f (Quotient.mk _ a)) :
    orb f (Quotient.mk _ b) = orb f (Quotient.mk _ a) := by
  classical
  unfold orb at h ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  rw [h]

lemma orb_le_four (f : Equiv.Perm (Dart m)) (hL : Loc f)
    (q : Quotient (Equiv.Perm.SameCycle.setoid f)) :
    (orb f q).card + ((orb f q).filter (fun d => isOct d)).card ≤ 4 := by
  induction q using Quotient.ind with
  | _ a =>
  by_cases hS : ∃ s ∈ orb f (Quotient.mk _ a), isOct s
  · obtain ⟨s, hs, hso⟩ := hS
    rw [← orb_eq_of_mem f hs]
    obtain ⟨h3, hn1, hn2⟩ := (hL s).1 hso
    have hsub := orb_subset_of_pow3 f s h3
    have c1 : (orb f (Quotient.mk _ s)).card ≤ 3 :=
      (Finset.card_le_card hsub).trans Finset.card_le_three
    have c2 : ((orb f (Quotient.mk _ s)).filter (fun d => isOct d)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      simp only [Finset.mem_filter] at hx hy
      have hx' := hsub hx.1
      have hy' := hsub hy.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> tauto
    omega
  · push Not at hS
    have hf0 : ((orb f (Quotient.mk _ a)).filter (fun d => isOct d)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact hS
    have n0 := hS a (mem_orb_self f a)
    have n1 := hS (f a) (by simpa using pow_mem_orb f a 1)
    have n2 := hS (f (f a)) (by simpa [pow_two] using pow_mem_orb f a 2)
    have h4 := (hL a).2 n0 n1 n2
    have := (Finset.card_le_card (orb_subset_of_pow4 f a h4)).trans Finset.card_le_four
    omega

theorem count_of_loc (f : Equiv.Perm (Dart m)) (hL : Loc f) :
    12 * m + 48 ≤ 4 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) := by
  rw [card_quot]
  calc 12 * m + 48 = ∑ q : Quotient (Equiv.Perm.SameCycle.setoid f),
            ((orb f q).card + ((orb f q).filter (fun d => isOct d)).card) := by
          rw [Finset.sum_add_distrib, sum_orb f, sum_orb_oct f]
    _ ≤ ∑ _q : Quotient (Equiv.Perm.SameCycle.setoid f), 4 :=
          Finset.sum_le_sum (fun q _ => orb_le_four f hL q)
    _ = 4 * (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid f))).card := by
          simp [mul_comm]

/-- optimal embeddings: star condition + local certificate give genus `m - 2` -/
theorem realizes_of_loc (m : ℕ) (hm : 2 ≤ m) (rot : Equiv.Perm (Dart m))
    (hstar : ∀ d e : Dart m, rot.SameCycle d e ↔ d.val.1 = e.val.1)
    (hL : Loc ((reverse m).trans rot)) : realizes m (m - 2) := by
  refine ⟨rot, hstar, ?_⟩
  have h1 := count_of_loc _ hL
  have h2 := (face_count_bounds rot hstar).2
  simp only
  omega

/-- certificate for small explicit cases: `T` = darts in quadrilaterals, the rest in triangles -/
def QCert (f : Equiv.Perm (Dart m)) (T : Dart m → Prop) : Prop :=
  ∀ d : Dart m, (T d → T (f d) ∧ f (f (f (f d))) = d) ∧ (¬ T d → ¬ T (f d) ∧ f (f (f d)) = d)

instance instDecQCert (f : Equiv.Perm (Dart m)) (T : Dart m → Prop) [DecidablePred T] :
    Decidable (QCert f T) := by unfold QCert; infer_instance

instance instDecLoc (f : Equiv.Perm (Dart m)) : Decidable (Loc f) := by
  unfold Loc
  have h : ∀ d : Dart m, Decidable ((isOct d → f (f (f d)) = d ∧ ¬isOct (f d) ∧ ¬isOct (f (f d))) ∧
      (¬isOct d → ¬isOct (f d) → ¬isOct (f (f d)) → f (f (f (f d))) = d)) := by
    intro d
    have h1 : Decidable (isOct d → f (f (f d)) = d ∧ ¬isOct (f d) ∧ ¬isOct (f (f d))) :=
      inferInstance
    have h2 : Decidable (¬isOct d → ¬isOct (f d) → ¬isOct (f (f d)) → f (f (f (f d))) = d) :=
      inferInstance
    exact instDecidableAnd
  exact Fintype.decidableForallFintype

lemma qcert_pow (f : Equiv.Perm (Dart m)) (T : Dart m → Prop) (hQ : QCert f T) (a : Dart m)
    (n : ℕ) : (T ((f ^ n) a) ↔ T a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    by_cases h : T ((f ^ n) a)
    · exact ⟨fun _ => ih.mp h, fun _ => ((hQ _).1 h).1⟩
    · exact ⟨fun h' => absurd h' ((hQ _).2 h).1, fun h' => absurd (ih.mpr h') h⟩

lemma orb_qcert (f : Equiv.Perm (Dart m)) (h1 : ∀ a, f a ≠ a) (h2 : ∀ a, f (f a) ≠ a)
    (T : Dart m → Prop) [DecidablePred T] (hQ : QCert f T)
    (q : Quotient (Equiv.Perm.SameCycle.setoid f)) :
    4 * (orb f q).card = 12 + ((orb f q).filter T).card := by
  induction q using Quotient.ind with
  | _ a =>
  have hmem : ∀ b ∈ orb f (Quotient.mk _ a), (T b ↔ T a) := by
    intro b hb
    obtain ⟨n, rfl⟩ := ((mem_orb_iff f a b).mp hb).exists_nat_pow_eq
    exact qcert_pow f T hQ a n
  have h3le := three_le_card_orb f h1 h2 (Quotient.mk _ a)
  by_cases hT : T a
  · have hall : (orb f (Quotient.mk _ a)).filter T = orb f (Quotient.mk _ a) :=
      Finset.filter_true_of_mem (fun b hb => (hmem b hb).mpr hT)
    rw [hall]
    have h4 := ((hQ a).1 hT).2
    have hle := (Finset.card_le_card (orb_subset_of_pow4 f a h4)).trans Finset.card_le_four
    have hne : (orb f (Quotient.mk _ a)).card ≠ 3 := by
      intro hc
      have h3 := pow3_of_card_orb f h1 h2 a (by omega)
      rw [h3] at h4
      exact h1 a h4
    omega
  · have hnone : (orb f (Quotient.mk _ a)).filter T = ∅ :=
      Finset.filter_false_of_mem (fun b hb hb' => hT ((hmem b hb).mp hb'))
    rw [hnone, Finset.card_empty]
    have h3 := ((hQ a).2 hT).2
    have hle := (Finset.card_le_card (orb_subset_of_pow3 f a h3)).trans Finset.card_le_three
    omega

theorem count_of_qcert (f : Equiv.Perm (Dart m)) (h1 : ∀ a, f a ≠ a) (h2 : ∀ a, f (f a) ≠ a)
    (T : Dart m → Prop) [DecidablePred T] (hQ : QCert f T) :
    12 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) + (Finset.univ.filter T).card =
      4 * (12 * m + 24) := by
  classical
  rw [card_quot, ← sum_orb f, Finset.mul_sum]
  have hT : (Finset.univ.filter T).card =
      ∑ q : Quotient (Equiv.Perm.SameCycle.setoid f), ((orb f q).filter T).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (Equiv.Perm.SameCycle.setoid f))
      (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro q _
    unfold orb
    rw [Finset.filter_filter, Finset.filter_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [hT, Finset.sum_congr rfl (fun q _ => orb_qcert f h1 h2 T hQ q), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- small explicit cases -/
theorem realizes_of_qcert (m g : ℕ) (rot : Equiv.Perm (Dart m))
    (hstar : ∀ d e : Dart m, rot.SameCycle d e ↔ d.val.1 = e.val.1)
    (T : Dart m → Prop) [DecidablePred T] (hQ : QCert ((reverse m).trans rot) T)
    (hg : 12 * (5 * m + 8) + (Finset.univ.filter T).card = 4 * (12 * m + 24) + 24 * g) :
    realizes m g := by
  refine ⟨rot, hstar, ?_⟩
  have := count_of_qcert _ (face_ne rot hstar) (face_face_ne rot hstar) T hQ
  simp only
  omega

end cert


/-! Table-driven rotation systems -/

def enc {m : ℕ} : Vertex m → ℕ
  | .inl i => i.val
  | .inr c => m + c.val

def dec (m n : ℕ) : Vertex m :=
  if h : n < m then .inl ⟨n, h⟩ else .inr ⟨(n - m) % 6, Nat.mod_lt _ (by norm_num)⟩

def cycSucc (l : List ℕ) (u : ℕ) : ℕ :=
  match l.idxOf? u with
  | some i => l.getD ((i + 1) % l.length) 0
  | none => u

def cycPred (l : List ℕ) (u : ℕ) : ℕ :=
  match l.idxOf? u with
  | some i => l.getD ((i + l.length - 1) % l.length) 0
  | none => u

def tabNext (m : ℕ) (tab : List (List ℕ)) (p : Vertex m × Vertex m) : Vertex m × Vertex m :=
  (p.1, dec m (cycSucc (tab.getD (enc p.1) []) (enc p.2)))

def tabPrev (m : ℕ) (tab : List (List ℕ)) (p : Vertex m × Vertex m) : Vertex m × Vertex m :=
  (p.1, dec m (cycPred (tab.getD (enc p.1) []) (enc p.2)))

/-- a rotation table is valid if successor/predecessor stay darts and are mutually inverse -/
def TabOK (m : ℕ) (tab : List (List ℕ)) : Prop :=
  ∀ d : Dart m, part (tabNext m tab d.val).1 ≠ part (tabNext m tab d.val).2 ∧
    part (tabPrev m tab d.val).1 ≠ part (tabPrev m tab d.val).2 ∧
    tabPrev m tab (tabNext m tab d.val) = d.val ∧ tabNext m tab (tabPrev m tab d.val) = d.val

instance (m : ℕ) (tab : List (List ℕ)) : Decidable (TabOK m tab) := by
  unfold TabOK; infer_instance

def tabRot (m : ℕ) (tab : List (List ℕ)) (h : TabOK m tab) : Equiv.Perm (Dart m) where
  toFun d := ⟨tabNext m tab d.val, (h d).1⟩
  invFun d := ⟨tabPrev m tab d.val, (h d).2.1⟩
  left_inv d := Subtype.ext (by simpa using (h d).2.2.1)
  right_inv d := Subtype.ext (by simpa using (h d).2.2.2)

lemma tabRot_apply (m : ℕ) (tab : List (List ℕ)) (h : TabOK m tab) (d : Dart m) :
    (tabRot m tab h d).val = tabNext m tab d.val := rfl

lemma star_of_iter {m : ℕ} (rot : Equiv.Perm (Dart m)) (hsrc : ∀ d, (rot d).val.1 = d.val.1)
    (N : ℕ) (hit : ∀ d e : Dart m, d.val.1 = e.val.1 → ∃ n < N, (⇑rot)^[n] d = e) :
    ∀ d e : Dart m, rot.SameCycle d e ↔ d.val.1 = e.val.1 := by
  intro d e
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hsrc]; exact ih
  · intro h
    obtain ⟨n, -, hn⟩ := hit d e h
    exact ⟨(n : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; exact hn⟩

/-- iteration bound check, stated for decide -/
def IterOK (m : ℕ) (tab : List (List ℕ)) (h : TabOK m tab) (N : ℕ) : Prop :=
  ∀ d e : Dart m, d.val.1 = e.val.1 → ∃ n < N, (⇑(tabRot m tab h))^[n] d = e

lemma star_of_tab (m : ℕ) (tab : List (List ℕ)) (h : TabOK m tab) (N : ℕ) (hI : IterOK m tab h N) :
    ∀ d e : Dart m, (tabRot m tab h).SameCycle d e ↔ d.val.1 = e.val.1 :=
  star_of_iter _ (fun _ => rfl) N hI


def tabM0 : List (List ℕ) := [[5, 3, 4, 2], [2, 4, 3, 5], [1, 5, 0, 4], [1, 4, 0, 5], [0, 3, 1, 2], [0, 2, 1, 3]]

lemma tabOKM0 : TabOK 0 tabM0 := by decide +kernel

lemma iterOKM0 : IterOK 0 tabM0 tabOKM0 4 := by unfold IterOK; decide +kernel

def quadTM0 (d : Dart 0) : Prop :=
  ((reverse 0).trans (tabRot 0 tabM0 tabOKM0))^[3] d ≠ d

instance (d : Dart 0) : Decidable (quadTM0 d) := by unfold quadTM0; infer_instance

lemma qcertM0 : QCert ((reverse 0).trans (tabRot 0 tabM0 tabOKM0)) quadTM0 := by
  decide +kernel

lemma cardTM0 : 12 * (5 * 0 + 8) + (Finset.univ.filter quadTM0).card = 4 * (12 * 0 + 24) + 24 * 0 := by
  unfold quadTM0; decide +kernel

theorem realizesM0 : realizes 0 0 :=
  realizes_of_qcert 0 0 _ (star_of_tab 0 tabM0 tabOKM0 4 iterOKM0) quadTM0 qcertM0 cardTM0

def tabM1 : List (List ℕ) := [[2, 4, 6, 1, 5, 3], [3, 6, 4, 5, 0], [5, 4, 0, 6, 3], [6, 0, 5, 2, 1], [2, 5, 1, 6, 0], [1, 4, 2, 3, 0], [1, 2, 3, 0, 4]]

lemma tabOKM1 : TabOK 1 tabM1 := by decide +kernel

lemma iterOKM1 : IterOK 1 tabM1 tabOKM1 6 := by unfold IterOK; decide +kernel

def quadTM1 (d : Dart 1) : Prop :=
  ((reverse 1).trans (tabRot 1 tabM1 tabOKM1))^[3] d ≠ d

instance (d : Dart 1) : Decidable (quadTM1 d) := by unfold quadTM1; infer_instance

lemma qcertM1 : QCert ((reverse 1).trans (tabRot 1 tabM1 tabOKM1)) quadTM1 := by
  decide +kernel

lemma cardTM1 : 12 * (5 * 1 + 8) + (Finset.univ.filter quadTM1).card = 4 * (12 * 1 + 24) + 24 * 1 := by
  unfold quadTM1; decide +kernel

theorem realizesM1 : realizes 1 1 :=
  realizes_of_qcert 1 1 _ (star_of_tab 1 tabM1 tabOKM1 6 iterOKM1) quadTM1 qcertM1 cardTM1

def tabM2 : List (List ℕ) := [[5, 7, 2, 4, 3, 6], [2, 7, 4, 6, 3, 5], [5, 6, 4, 0, 7, 1], [5, 1, 6, 0, 4, 7], [1, 7, 3, 0, 2, 6], [3, 7, 0, 6, 2, 1], [5, 0, 3, 1, 4, 2], [2, 0, 5, 3, 4, 1]]

lemma tabOKM2 : TabOK 2 tabM2 := by decide +kernel

lemma iterOKM2 : IterOK 2 tabM2 tabOKM2 6 := by unfold IterOK; decide +kernel

def quadTM2 (d : Dart 2) : Prop :=
  ((reverse 2).trans (tabRot 2 tabM2 tabOKM2))^[3] d ≠ d

instance (d : Dart 2) : Decidable (quadTM2 d) := by unfold quadTM2; infer_instance

lemma qcertM2 : QCert ((reverse 2).trans (tabRot 2 tabM2 tabOKM2)) quadTM2 := by
  decide +kernel

lemma cardTM2 : 12 * (5 * 2 + 8) + (Finset.univ.filter quadTM2).card = 4 * (12 * 2 + 24) + 24 * 1 := by
  unfold quadTM2; decide +kernel

theorem realizesM2 : realizes 2 1 :=
  realizes_of_qcert 2 1 _ (star_of_tab 2 tabM2 tabOKM2 6 iterOKM2) quadTM2 qcertM2 cardTM2

def tabM3 : List (List ℕ) := [[3, 5, 7, 6, 8, 4], [3, 6, 7, 5, 4, 8], [7, 6, 4, 5, 8, 3], [2, 8, 6, 1, 5, 0, 7], [7, 0, 8, 1, 5, 2, 6], [3, 8, 2, 4, 1, 7, 0], [1, 3, 8, 0, 4, 2, 7], [4, 0, 5, 1, 6, 2, 3], [0, 6, 3, 2, 5, 1, 4]]

lemma tabOKM3 : TabOK 3 tabM3 := by decide +kernel

lemma iterOKM3 : IterOK 3 tabM3 tabOKM3 7 := by unfold IterOK; decide +kernel

def quadTM3 (d : Dart 3) : Prop :=
  ((reverse 3).trans (tabRot 3 tabM3 tabOKM3))^[3] d ≠ d

instance (d : Dart 3) : Decidable (quadTM3 d) := by unfold quadTM3; infer_instance

lemma qcertM3 : QCert ((reverse 3).trans (tabRot 3 tabM3 tabOKM3)) quadTM3 := by
  decide +kernel

lemma cardTM3 : 12 * (5 * 3 + 8) + (Finset.univ.filter quadTM3).card = 4 * (12 * 3 + 24) + 24 * 2 := by
  unfold quadTM3; decide +kernel

theorem realizesM3 : realizes 3 2 :=
  realizes_of_qcert 3 2 _ (star_of_tab 3 tabM3 tabOKM3 7 iterOKM3) quadTM3 qcertM3 cardTM3

def tabM4 : List (List ℕ) := [[7, 5, 9, 8, 4, 6], [5, 6, 8, 7, 4, 9], [7, 8, 9, 6, 5, 4], [9, 6, 4, 5, 8, 7], [1, 7, 2, 3, 0, 8, 6, 9], [6, 1, 9, 0, 7, 8, 3, 2], [1, 5, 2, 9, 0, 3, 4, 8], [4, 1, 8, 5, 0, 9, 3, 2], [1, 6, 4, 0, 2, 3, 5, 7], [1, 4, 3, 7, 6, 2, 0, 5]]

lemma tabOKM4 : TabOK 4 tabM4 := by decide +kernel

lemma iterOKM4 : IterOK 4 tabM4 tabOKM4 8 := by unfold IterOK; decide +kernel

def quadTM4 (d : Dart 4) : Prop :=
  ((reverse 4).trans (tabRot 4 tabM4 tabOKM4))^[3] d ≠ d

instance (d : Dart 4) : Decidable (quadTM4 d) := by unfold quadTM4; infer_instance

lemma qcertM4 : QCert ((reverse 4).trans (tabRot 4 tabM4 tabOKM4)) quadTM4 := by
  decide +kernel

lemma cardTM4 : 12 * (5 * 4 + 8) + (Finset.univ.filter quadTM4).card = 4 * (12 * 4 + 24) + 24 * 3 := by
  unfold quadTM4; decide +kernel

theorem realizesM4 : realizes 4 3 :=
  realizes_of_qcert 4 3 _ (star_of_tab 4 tabM4 tabOKM4 8 iterOKM4) quadTM4 qcertM4 cardTM4

/-- the old rotation as a total function on vertex pairs (identity off darts) -/
def rotP {m : ℕ} (rot : Equiv.Perm (Dart m)) (p : Vertex m × Vertex m) : Vertex m × Vertex m :=
  if h : part p.1 ≠ part p.2 then (rot ⟨p, h⟩).val else p

/-- splice data for the pair step: for each out-vertex `c` (with `b = θ c`) the quadrilateral
face `(w c, c, u c, b)` -/
def Spl {m : ℕ} (rot : Equiv.Perm (Dart m)) (θ : Fin 6 → Fin 6) (isOut : Fin 6 → Bool)
    (w u : Fin 6 → Fin m) : Prop :=
  ∀ c, isOut c = true →
    rotP rot (.inr c, .inl (w c)) = (.inr c, .inl (u c)) ∧
    rotP rot (.inr (θ c), .inl (u c)) = (.inr (θ c), .inl (w c)) ∧
    rotP rot (.inl (w c), .inr (θ c)) = (.inl (w c), .inr c) ∧
    rotP rot (.inl (u c), .inr c) = (.inl (u c), .inr (θ c))

instance {m : ℕ} (rot : Equiv.Perm (Dart m)) (θ : Fin 6 → Fin 6) (isOut : Fin 6 → Bool)
    (w u : Fin 6 → Fin m) : Decidable (Spl rot θ isOut w u) := by unfold Spl; infer_instance

def tabB5 : List (List ℕ) := [[5, 6, 7, 9, 8, 10], [5, 7, 10, 6, 8, 9], [5, 8, 9, 6, 10, 7], [5, 9, 7, 10, 8, 6], [5, 10, 7, 6, 9, 8], [0, 10, 4, 8, 2, 7, 1, 9, 3], [0, 3, 8, 1, 10, 2, 9, 4, 7], [0, 6, 4, 10, 1, 5, 2, 3, 9], [0, 9, 2, 5, 4, 1, 6, 3, 10], [0, 7, 3, 5, 1, 4, 6, 2, 8], [0, 8, 3, 2, 6, 1, 7, 4, 5]]

lemma tabOKB5 : TabOK 5 tabB5 := by decide +kernel

lemma iterOKB5 : IterOK 5 tabB5 tabOKB5 9 := by unfold IterOK; decide +kernel

lemma locB5 : Loc ((reverse 5).trans (tabRot 5 tabB5 tabOKB5)) := by decide +kernel

def thetaB5 : Fin 6 → Fin 6 := ![4, 0, 5, 2, 3, 1]
def outB5 : Fin 6 → Bool := ![false, true, true, false, true, false]
def wB5 : Fin 6 → Fin 5 := ![0, 0, 2, 0, 1, 0]
def uB5 : Fin 6 → Fin 5 := ![0, 3, 3, 0, 4, 0]

lemma splB5 : Spl (tabRot 5 tabB5 tabOKB5) thetaB5 outB5 wB5 uB5 := by
  decide +kernel

theorem realizesB5 : realizes 5 (5 - 2) :=
  realizes_of_loc 5 (by norm_num) _ (star_of_tab 5 tabB5 tabOKB5 9 iterOKB5) locB5

def tabB6 : List (List ℕ) := [[6, 8, 7, 10, 9, 11], [6, 11, 9, 10, 7, 8], [6, 8, 10, 7, 11, 9], [6, 9, 11, 7, 10, 8], [6, 8, 11, 7, 9, 10], [6, 10, 9, 7, 11, 8], [0, 11, 1, 2, 9, 3, 4, 10, 5, 8], [0, 8, 1, 3, 5, 9, 4, 11, 2, 10], [0, 6, 5, 11, 4, 3, 10, 2, 1, 7], [0, 10, 4, 7, 5, 1, 3, 6, 2, 11], [0, 7, 2, 8, 3, 1, 5, 6, 4, 9], [0, 9, 2, 7, 4, 8, 5, 3, 1, 6]]

lemma tabOKB6 : TabOK 6 tabB6 := by decide +kernel

lemma iterOKB6 : IterOK 6 tabB6 tabOKB6 10 := by unfold IterOK; decide +kernel

lemma locB6 : Loc ((reverse 6).trans (tabRot 6 tabB6 tabOKB6)) := by decide +kernel

def thetaB6 : Fin 6 → Fin 6 := ![2, 4, 1, 5, 3, 0]
def outB6 : Fin 6 → Bool := ![true, true, false, true, false, false]
def wB6 : Fin 6 → Fin 6 := ![1, 1, 0, 1, 0, 0]
def uB6 : Fin 6 → Fin 6 := ![2, 3, 0, 3, 0, 0]

lemma splB6 : Spl (tabRot 6 tabB6 tabOKB6) thetaB6 outB6 wB6 uB6 := by
  decide +kernel

theorem realizesB6 : realizes 6 (6 - 2) :=
  realizes_of_loc 6 (by norm_num) _ (star_of_tab 6 tabB6 tabOKB6 10 iterOKB6) locB6
/-! The pair step m → m+2 -/

section step

lemma rotP_dart {m : ℕ} (rot : Equiv.Perm (Dart m)) (d : Dart m) : rotP rot d.val = (rot d).val := by
  unfold rotP; rw [dif_pos d.property]

lemma rotP_inv_rotP {m : ℕ} (rot : Equiv.Perm (Dart m)) (d : Dart m) :
    rotP rot⁻¹ (rotP rot d.val) = d.val := by
  rw [rotP_dart, rotP_dart]; simp

def ιv {m : ℕ} : Vertex m → Vertex (m + 2)
  | .inl i => .inl (Fin.castAdd 2 i)
  | .inr c => .inr c

def ιP {m : ℕ} (p : Vertex m × Vertex m) : Vertex (m + 2) × Vertex (m + 2) := (ιv p.1, ιv p.2)

lemma part_ιv {m : ℕ} (v : Vertex m) : part (ιv v) = part v := by cases v <;> rfl

lemma ιv_injective {m : ℕ} : Function.Injective (ιv (m := m)) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp [ιv] at h
  · exact congrArg _ (Fin.ext (by simpa [Fin.ext_iff] using h))
  · exact congrArg _ h

def ιd {m : ℕ} (d : Dart m) : Dart (m + 2) :=
  ⟨ιP d.val, by simp only [ιP, part_ιv]; exact d.property⟩

lemma ιd_injective {m : ℕ} : Function.Injective (ιd (m := m)) := by
  intro a b h
  have h1 := congrArg (fun x : Dart (m + 2) => x.val.1) h
  have h2 := congrArg (fun x : Dart (m + 2) => x.val.2) h
  simp only [ιd, ιP] at h1 h2
  exact Subtype.ext (Prod.ext (ιv_injective h1) (ιv_injective h2))

def zv (m : ℕ) : Vertex (m + 2) := .inl ⟨m, by omega⟩
def zv' (m : ℕ) : Vertex (m + 2) := .inl ⟨m + 1, by omega⟩

structure SD (m : ℕ) where
  rot : Equiv.Perm (Dart m)
  θ : Fin 6 → Fin 6
  θi : Fin 6 → Fin 6
  isOut : Fin 6 → Bool
  w : Fin 6 → Fin m
  u : Fin 6 → Fin m

namespace SD
variable {m : ℕ} (S : SD m)

def spl (c : Fin 6) : Fin m := if S.isOut c then S.w c else S.u (S.θi c)
def spl' (c : Fin 6) : Fin m := if S.isOut c then S.u c else S.w (S.θi c)

def F (p : Vertex (m + 2) × Vertex (m + 2)) : Vertex (m + 2) × Vertex (m + 2) :=
  match p with
  | (.inl i, .inr c) =>
      if h : i.val < m then ιP (rotP S.rot (.inl ⟨i.val, h⟩, .inr c))
      else if i.val = m then (.inl i, .inr (S.θ c)) else (.inl i, .inr (S.θi c))
  | (.inr c, .inr c') => ιP (rotP S.rot (.inr c, .inr c'))
  | (.inr c, .inl j) =>
      if h : j.val < m then
        (if (⟨j.val, h⟩ : Fin m) = S.spl c then (.inr c, if S.isOut c then zv m else zv' m)
         else ιP (rotP S.rot (.inr c, .inl ⟨j.val, h⟩)))
      else if j.val = m then (.inr c, if S.isOut c then zv' m else ιv (.inl (S.w (S.θi c))))
      else (.inr c, if S.isOut c then ιv (.inl (S.u c)) else zv m)
  | (.inl i, .inl j) => (.inl i, .inl j)

def G (p : Vertex (m + 2) × Vertex (m + 2)) : Vertex (m + 2) × Vertex (m + 2) :=
  match p with
  | (.inl i, .inr c) =>
      if h : i.val < m then ιP (rotP S.rot⁻¹ (.inl ⟨i.val, h⟩, .inr c))
      else if i.val = m then (.inl i, .inr (S.θi c)) else (.inl i, .inr (S.θ c))
  | (.inr c, .inr c') => ιP (rotP S.rot⁻¹ (.inr c, .inr c'))
  | (.inr c, .inl j) =>
      if h : j.val < m then
        (if (⟨j.val, h⟩ : Fin m) = S.spl' c then (.inr c, if S.isOut c then zv' m else zv m)
         else ιP (rotP S.rot⁻¹ (.inr c, .inl ⟨j.val, h⟩)))
      else if j.val = m then (.inr c, if S.isOut c then ιv (.inl (S.w c)) else zv' m)
      else (.inr c, if S.isOut c then zv m else ιv (.inl (S.u (S.θi c))))
  | (.inl i, .inl j) => (.inl i, .inl j)

/-! equation lemmas -/

lemma F_m (i : Fin m) (c : Fin 6) : S.F (ιv (.inl i), .inr c) = ιP (rotP S.rot (.inl i, .inr c)) := by
  simp [F, ιv]

lemma F_z (c : Fin 6) : S.F (zv m, .inr c) = (zv m, .inr (S.θ c)) := by
  simp [F, zv]

lemma F_z' (c : Fin 6) : S.F (zv' m, .inr c) = (zv' m, .inr (S.θi c)) := by
  simp [F, zv']

lemma F_oo (c c' : Fin 6) : S.F (.inr c, .inr c') = ιP (rotP S.rot (.inr c, .inr c')) := rfl

lemma F_oj (c : Fin 6) (j : Fin m) (hj : j ≠ S.spl c) :
    S.F (.inr c, ιv (.inl j)) = ιP (rotP S.rot (.inr c, .inl j)) := by
  simp [F, ιv, hj]

lemma F_os (c : Fin 6) : S.F (.inr c, ιv (.inl (S.spl c))) = (.inr c, if S.isOut c then zv m else zv' m) := by
  simp [F, ιv]

lemma F_oz (c : Fin 6) :
    S.F (.inr c, zv m) = (.inr c, if S.isOut c then zv' m else ιv (.inl (S.w (S.θi c)))) := by
  simp [F, zv]

lemma F_oz' (c : Fin 6) :
    S.F (.inr c, zv' m) = (.inr c, if S.isOut c then ιv (.inl (S.u c)) else zv m) := by
  simp [F, zv']

lemma G_m (i : Fin m) (c : Fin 6) : S.G (ιv (.inl i), .inr c) = ιP (rotP S.rot⁻¹ (.inl i, .inr c)) := by
  simp [G, ιv]

lemma G_z (c : Fin 6) : S.G (zv m, .inr c) = (zv m, .inr (S.θi c)) := by
  simp [G, zv]

lemma G_z' (c : Fin 6) : S.G (zv' m, .inr c) = (zv' m, .inr (S.θ c)) := by
  simp [G, zv']

lemma G_oo (c c' : Fin 6) : S.G (.inr c, .inr c') = ιP (rotP S.rot⁻¹ (.inr c, .inr c')) := rfl

lemma G_oj (c : Fin 6) (j : Fin m) (hj : j ≠ S.spl' c) :
    S.G (.inr c, ιv (.inl j)) = ιP (rotP S.rot⁻¹ (.inr c, .inl j)) := by
  simp [G, ιv, hj]

lemma G_os (c : Fin 6) :
    S.G (.inr c, ιv (.inl (S.spl' c))) = (.inr c, if S.isOut c then zv' m else zv m) := by
  simp [G, ιv]

lemma G_oz (c : Fin 6) :
    S.G (.inr c, zv m) = (.inr c, if S.isOut c then ιv (.inl (S.w c)) else zv' m) := by
  simp [G, zv]

lemma G_oz' (c : Fin 6) :
    S.G (.inr c, zv' m) = (.inr c, if S.isOut c then zv m else ιv (.inl (S.u (S.θi c)))) := by
  simp [G, zv']

end SD

/-- classification of the darts of `Dart (m+2)` -/
lemma dart_cases {m : ℕ} (d : Dart (m + 2)) :
    (∃ x : Dart m, d = ιd x) ∨ (∃ c, d.val = (zv m, .inr c)) ∨ (∃ c, d.val = (zv' m, .inr c)) ∨
      (∃ c, d.val = (.inr c, zv m)) ∨ (∃ c, d.val = (.inr c, zv' m)) := by
  obtain ⟨⟨v, x⟩, h⟩ := d
  rcases v with i | c <;> rcases x with j | c'
  · exact absurd rfl h
  · by_cases hi : i.val < m
    · left
      refine ⟨⟨(.inl ⟨i.val, hi⟩, .inr c'), by simp only [part]; omega⟩, ?_⟩
      apply Subtype.ext; simp [ιd, ιP, ιv]
    · by_cases hi' : i.val = m
      · right; left; refine ⟨c', ?_⟩; simp [zv, Fin.ext_iff, hi']
      · right; right; left; refine ⟨c', ?_⟩; simp [zv', Fin.ext_iff]; omega
  · by_cases hj : j.val < m
    · left
      refine ⟨⟨(.inr c, .inl ⟨j.val, hj⟩), by simp only [part]; omega⟩, ?_⟩
      apply Subtype.ext; simp [ιd, ιP, ιv]
    · by_cases hj' : j.val = m
      · right; right; right; left; refine ⟨c, ?_⟩; simp [zv, Fin.ext_iff, hj']
      · right; right; right; right; refine ⟨c, ?_⟩; simp [zv', Fin.ext_iff]; omega
  · left
    refine ⟨⟨(.inr c, .inr c'), by simpa [part] using h⟩, ?_⟩
    rfl

end step

section step2
variable {m : ℕ}

structure SD.Good (S : SD m) : Prop where
  star : ∀ d e : Dart m, S.rot.SameCycle d e ↔ d.val.1 = e.val.1
  spl : Spl S.rot S.θ S.isOut S.w S.u
  θθi : ∀ c, S.θi (S.θ c) = c
  θiθ : ∀ c, S.θ (S.θi c) = c
  alt : ∀ c, S.isOut (S.θ c) = !S.isOut c
  cyc : ∀ c c', ∃ n < 6, S.θ^[n] c = c'
  cyci : ∀ c c', ∃ n < 6, S.θi^[n] c = c'

namespace SD
variable {S : SD m} (hS : S.Good)
include hS

lemma altI (c : Fin 6) : S.isOut (S.θi c) = !S.isOut c := by
  have := hS.alt (S.θi c); rw [hS.θiθ] at this; rw [this]; simp

lemma rotP_spl (c : Fin 6) : rotP S.rot (.inr c, .inl (S.spl c)) = (.inr c, .inl (S.spl' c)) := by
  unfold spl spl'
  cases hc : S.isOut c
  · have h0 : S.isOut (S.θi c) = true := by rw [altI hS, hc]; rfl
    have := (hS.spl (S.θi c) h0).2.1
    rw [hS.θiθ] at this
    simpa using this
  · simpa using (hS.spl c hc).1

lemma rot_src (d : Dart m) : (S.rot d).val.1 = d.val.1 :=
  OMA.S_mo_157894.rot_src S.rot hS.star d

lemma rot_inv_src (d : Dart m) : (S.rot⁻¹ d).val.1 = d.val.1 := by
  have := rot_src hS (S.rot⁻¹ d); simp at this; exact this.symm

omit hS in
lemma F_old (x : Dart m) (hx : ∀ c, x.val ≠ (.inr c, .inl (S.spl c))) :
    S.F (ιP x.val) = ιP (rotP S.rot x.val) := by
  obtain ⟨⟨a, b⟩, h⟩ := x
  rcases a with i | c <;> rcases b with j | c'
  · exact absurd rfl h
  · exact S.F_m i c'
  · exact S.F_oj c j (fun hj => hx c (by rw [hj]))
  · rfl

omit hS in
lemma G_old (x : Dart m) (hx : ∀ c, x.val ≠ (.inr c, .inl (S.spl' c))) :
    S.G (ιP x.val) = ιP (rotP S.rot⁻¹ x.val) := by
  obtain ⟨⟨a, b⟩, h⟩ := x
  rcases a with i | c <;> rcases b with j | c'
  · exact absurd rfl h
  · exact S.G_m i c'
  · exact S.G_oj c j (fun hj => hx c (by rw [hj]))
  · rfl

/-- the special dart at octahedron vertex `c` -/
def sd (c : Fin 6) : Dart m := ⟨(.inr c, .inl (S.spl c)), by simp only [part]; omega⟩

omit hS in
lemma sd_val (c : Fin 6) : (sd (S := S) c).val = (.inr c, .inl (S.spl c)) := rfl

lemma rot_sd (c : Fin 6) : (S.rot (sd (S := S) c)).val = (.inr c, .inl (S.spl' c)) := by
  rw [← rotP_dart, sd_val, rotP_spl hS]

lemma rot_ne_spl' (x : Dart m) (hx : ∀ c, x.val ≠ (.inr c, .inl (S.spl c))) (c : Fin 6) :
    (S.rot x).val ≠ (.inr c, .inl (S.spl' c)) := by
  intro h
  rw [← rot_sd hS c] at h
  have := S.rot.injective (Subtype.ext h)
  exact hx c (by rw [this]; rfl)

lemma GF (d : Dart (m + 2)) : S.G (S.F d.val) = d.val := by
  rcases dart_cases d with ⟨x, rfl⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · show S.G (S.F (ιP x.val)) = ιP x.val
    by_cases hx : ∃ c, x.val = (.inr c, .inl (S.spl c))
    · obtain ⟨c, hc⟩ := hx
      rw [hc]
      have e1 : ιP ((.inr c, .inl (S.spl c)) : Vertex m × Vertex m) = (.inr c, ιv (.inl (S.spl c))) := rfl
      rw [e1, S.F_os]
      cases ho : S.isOut c
      · simp only [Bool.false_eq_true, if_false]
        rw [S.G_oz']; simp [ho, spl]
      · simp only [if_true]
        rw [S.G_oz]; simp [ho, spl]
    · push Not at hx
      rw [F_old x hx, rotP_dart]
      rw [G_old (S.rot x) (rot_ne_spl' hS x hx), rotP_dart]
      simp
  · rw [hc, S.F_z, S.G_z, hS.θθi]
  · rw [hc, S.F_z', S.G_z', hS.θiθ]
  · rw [hc, S.F_oz]
    cases ho : S.isOut c
    · simp only [Bool.false_eq_true, if_false]
      have : (Sum.inr c, ιv (Sum.inl (S.w (S.θi c)))) = ((.inr c, ιv (.inl (S.spl' c))) :
        Vertex (m + 2) × Vertex (m + 2)) := by simp [spl', ho]
      rw [this, S.G_os]; simp [ho]
    · simp only [if_true]
      rw [S.G_oz']; simp [ho]
  · rw [hc, S.F_oz']
    cases ho : S.isOut c
    · simp only [Bool.false_eq_true, if_false]
      rw [S.G_oz]; simp [ho]
    · simp only [if_true]
      have : (Sum.inr c, ιv (Sum.inl (S.u c))) = ((.inr c, ιv (.inl (S.spl' c))) :
        Vertex (m + 2) × Vertex (m + 2)) := by simp [spl', ho]
      rw [this, S.G_os]; simp [ho]

lemma F_valid (d : Dart (m + 2)) : part (S.F d.val).1 ≠ part (S.F d.val).2 := by
  rcases dart_cases d with ⟨x, rfl⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · show part (S.F (ιP x.val)).1 ≠ part (S.F (ιP x.val)).2
    by_cases hx : ∃ c, x.val = (.inr c, .inl (S.spl c))
    · obtain ⟨c, hc⟩ := hx
      rw [hc]
      have e1 : ιP ((.inr c, .inl (S.spl c)) : Vertex m × Vertex m) = (.inr c, ιv (.inl (S.spl c))) := rfl
      rw [e1, S.F_os]
      split_ifs <;> simp [part, zv, zv'] <;> omega
    · push Not at hx
      rw [F_old x hx, rotP_dart]
      simp only [ιP, part_ιv]
      exact (S.rot x).property
  · rw [hc, S.F_z]; simp [part, zv]; omega
  · rw [hc, S.F_z']; simp [part, zv']; omega
  · rw [hc, S.F_oz]; split_ifs <;> simp [part, zv, zv', ιv] <;> omega
  · rw [hc, S.F_oz']; split_ifs <;> simp [part, zv, zv', ιv] <;> omega

/-- the new rotation system on `Dart (m+2)` -/
noncomputable def rot' : Equiv.Perm (Dart (m + 2)) :=
  Equiv.ofBijective (fun d => ⟨S.F d.val, F_valid hS d⟩) (by
    have hinj : Function.Injective (fun d : Dart (m + 2) => (⟨S.F d.val, F_valid hS d⟩ : Dart (m + 2))) := by
      intro a b h
      have h' := congrArg (fun x : Dart (m + 2) => S.G x.val) h
      simp only [GF hS] at h'
      exact Subtype.ext h'
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

lemma rot'_val (d : Dart (m + 2)) : (rot' hS d).val = S.F d.val := rfl

end SD
end step2

section step3
variable {m : ℕ}

lemma ιv_ne_zv (v : Vertex m) : ιv v ≠ zv m := by
  rcases v with i | c <;> simp [ιv, zv, Fin.ext_iff]; omega

lemma ιv_ne_zv' (v : Vertex m) : ιv v ≠ zv' m := by
  rcases v with i | c <;> simp [ιv, zv', Fin.ext_iff]; omega

lemma zv_ne_zv' : zv m ≠ zv' m := by simp [zv, zv', Fin.ext_iff]

namespace SD
variable {S : SD m} (hS : S.Good)
include hS

lemma rot'_old (x : Dart m) (hx : ∀ c, x.val ≠ (.inr c, .inl (S.spl c))) :
    rot' hS (ιd x) = ιd (S.rot x) := by
  apply Subtype.ext
  rw [rot'_val]
  show S.F (ιP x.val) = ιP (S.rot x).val
  rw [F_old x hx, rotP_dart]

lemma rot'_sd3 (c : Fin 6) :
    rot' hS (rot' hS (rot' hS (ιd (sd (S := S) c)))) = ιd (S.rot (sd (S := S) c)) := by
  apply Subtype.ext
  rw [rot'_val, rot'_val, rot'_val]
  show S.F (S.F (S.F (.inr c, ιv (.inl (S.spl c))))) = ιP (S.rot (sd (S := S) c)).val
  rw [rot_sd hS, S.F_os]
  cases ho : S.isOut c
  · simp only [Bool.false_eq_true, if_false]
    rw [S.F_oz']; simp only [ho, Bool.false_eq_true, if_false]
    rw [S.F_oz]; simp [ho, ιP, spl', ιv]
  · simp only [if_true]
    rw [S.F_oz]; simp only [ho, if_true]
    rw [S.F_oz']; simp [ho, ιP, spl', ιv]

lemma sc_step (x : Dart m) : (rot' hS).SameCycle (ιd x) (ιd (S.rot x)) := by
  by_cases hx : ∃ c, x.val = (.inr c, .inl (S.spl c))
  · obtain ⟨c, hc⟩ := hx
    have : x = sd c := Subtype.ext hc
    subst this
    rw [← rot'_sd3 hS c]
    exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr
      (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)))
  · push Not at hx
    rw [← rot'_old hS x hx]
    exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)

lemma sc_transport {x y : Dart m} (h : S.rot.SameCycle x y) :
    (rot' hS).SameCycle (ιd x) (ιd y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simpa using Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (sc_step hS _)

lemma rot'_src (d : Dart (m + 2)) : (rot' hS d).val.1 = d.val.1 := by
  rw [rot'_val]
  rcases dart_cases d with ⟨x, rfl⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · show (S.F (ιP x.val)).1 = (ιP x.val).1
    by_cases hx : ∃ c, x.val = (.inr c, .inl (S.spl c))
    · obtain ⟨c, hc⟩ := hx
      rw [hc]
      show (S.F (.inr c, ιv (.inl (S.spl c)))).1 = _
      rw [S.F_os]; rfl
    · push Not at hx
      rw [F_old x hx, rotP_dart]
      simp only [ιP]
      rw [rot_src hS]
  · rw [hc, S.F_z]
  · rw [hc, S.F_z']
  · rw [hc, S.F_oz]
  · rw [hc, S.F_oz']

lemma iter_z (c : Fin 6) (n : ℕ) (h : part (zv m, (.inr c : Vertex (m + 2))).1 ≠
    part (zv m, (.inr c : Vertex (m + 2))).2) :
    ((⇑(rot' hS))^[n] ⟨(zv m, .inr c), h⟩).val = (zv m, .inr (S.θ^[n] c)) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [rot'_val]
    have := ih c h
    rw [this, S.F_z, ← Function.iterate_succ_apply' S.θ]

lemma iter_z' (c : Fin 6) (n : ℕ) (h : part (zv' m, (.inr c : Vertex (m + 2))).1 ≠
    part (zv' m, (.inr c : Vertex (m + 2))).2) :
    ((⇑(rot' hS))^[n] ⟨(zv' m, .inr c), h⟩).val = (zv' m, .inr (S.θi^[n] c)) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [rot'_val]
    have := ih c h
    rw [this, S.F_z', ← Function.iterate_succ_apply' S.θi]

lemma sc_of_iter {a b : Dart (m + 2)} (n : ℕ) (h : (⇑(rot' hS))^[n] a = b) :
    (rot' hS).SameCycle a b :=
  ⟨(n : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; exact h⟩

/-- every dart at an old vertex is in the same cycle as an embedded old dart at that vertex -/
lemma to_old (d : Dart (m + 2)) (v : Vertex m) (hv : d.val.1 = ιv v) :
    ∃ x : Dart m, x.val.1 = v ∧ (rot' hS).SameCycle d (ιd x) := by
  rcases dart_cases d with ⟨x, rfl⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · refine ⟨x, ιv_injective hv, Equiv.Perm.SameCycle.refl _ _⟩
  · rw [hc] at hv; exact absurd hv.symm (ιv_ne_zv v)
  · rw [hc] at hv; exact absurd hv.symm (ιv_ne_zv' v)
  · rw [hc] at hv
    have hvc : v = .inr c := ιv_injective hv.symm
    cases ho : S.isOut c
    · -- in-vertex: rot' (c, z) = (c, w (θi c)) = ιd (rot (sd (S := S) c))
      refine ⟨S.rot (sd (S := S) c), by rw [rot_src hS, sd_val, hvc], ?_⟩
      have e : rot' hS d = ιd (S.rot (sd (S := S) c)) := by
        apply Subtype.ext; rw [rot'_val, hc, S.F_oz]
        show _ = ιP (S.rot (sd (S := S) c)).val
        rw [rot_sd hS]; simp [ho, ιP, spl', ιv]
      rw [← e]; exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
    · -- out-vertex: rot' (ιd (sd (S := S) c)) = (c, z)
      refine ⟨sd (S := S) c, by rw [sd_val, hvc], ?_⟩
      have e : rot' hS (ιd (sd (S := S) c)) = d := by
        apply Subtype.ext; rw [rot'_val, hc]
        show S.F (.inr c, ιv (.inl (S.spl c))) = _
        rw [S.F_os]; simp [ho]
      rw [← e]; exact (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)).symm
  · rw [hc] at hv
    have hvc : v = .inr c := ιv_injective hv.symm
    cases ho : S.isOut c
    · -- in-vertex: rot' (ιd (sd (S := S) c)) = (c, z')
      refine ⟨sd (S := S) c, by rw [sd_val, hvc], ?_⟩
      have e : rot' hS (ιd (sd (S := S) c)) = d := by
        apply Subtype.ext; rw [rot'_val, hc]
        show S.F (.inr c, ιv (.inl (S.spl c))) = _
        rw [S.F_os]; simp [ho]
      rw [← e]; exact (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)).symm
    · -- out-vertex: rot' (c, z') = (c, u c) = ιd (rot (sd (S := S) c))
      refine ⟨S.rot (sd (S := S) c), by rw [rot_src hS, sd_val, hvc], ?_⟩
      have e : rot' hS d = ιd (S.rot (sd (S := S) c)) := by
        apply Subtype.ext; rw [rot'_val, hc, S.F_oz']
        show _ = ιP (S.rot (sd (S := S) c)).val
        rw [rot_sd hS]; simp [ho, ιP, spl', ιv]
      rw [← e]; exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)

theorem star' : ∀ d e : Dart (m + 2), (rot' hS).SameCycle d e ↔ d.val.1 = e.val.1 := by
  intro d e
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, rot'_src hS]; exact ih
  · intro hde
    -- classify the common source
    rcases dart_cases d with ⟨x, rfl⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
    · -- old source
      obtain ⟨y, hy, hey⟩ := to_old hS e x.val.1 (by rw [← hde]; rfl)
      exact (sc_transport hS ((hS.star x y).mpr hy.symm)).trans hey.symm
    · -- source z
      rcases dart_cases e with ⟨y, rfl⟩ | ⟨c', hc'⟩ | ⟨c', hc'⟩ | ⟨c', hc'⟩ | ⟨c', hc'⟩
      · rw [hc] at hde; exact absurd hde (ιv_ne_zv _).symm
      · obtain ⟨n, -, hn⟩ := hS.cyc c c'
        apply sc_of_iter hS n
        apply Subtype.ext
        have hd : d = ⟨(zv m, .inr c), by rw [← hc]; exact d.property⟩ := Subtype.ext hc
        rw [hd, iter_z hS, hn, hc']
      · rw [hc, hc'] at hde; exact absurd hde zv_ne_zv'
      · rw [hc, hc'] at hde; simp [zv] at hde
      · rw [hc, hc'] at hde; simp [zv] at hde
    · -- source z'
      rcases dart_cases e with ⟨y, rfl⟩ | ⟨c', hc'⟩ | ⟨c', hc'⟩ | ⟨c', hc'⟩ | ⟨c', hc'⟩
      · rw [hc] at hde; exact absurd hde (ιv_ne_zv' _).symm
      · rw [hc, hc'] at hde; exact absurd hde.symm zv_ne_zv'
      · obtain ⟨n, -, hn⟩ := hS.cyci c c'
        apply sc_of_iter hS n
        apply Subtype.ext
        have hd : d = ⟨(zv' m, .inr c), by rw [← hc]; exact d.property⟩ := Subtype.ext hc
        rw [hd, iter_z' hS, hn, hc']
      · rw [hc, hc'] at hde; simp [zv'] at hde
      · rw [hc, hc'] at hde; simp [zv'] at hde
    · -- source inr c
      obtain ⟨x, hx, hdx⟩ := to_old hS d (.inr c) (by rw [hc]; rfl)
      obtain ⟨y, hy, hey⟩ := to_old hS e (.inr c) (by rw [← hde, hc]; rfl)
      exact hdx.trans ((sc_transport hS ((hS.star x y).mpr (hx.trans hy.symm))).trans hey.symm)
    · obtain ⟨x, hx, hdx⟩ := to_old hS d (.inr c) (by rw [hc]; rfl)
      obtain ⟨y, hy, hey⟩ := to_old hS e (.inr c) (by rw [← hde, hc]; rfl)
      exact hdx.trans ((sc_transport hS ((hS.star x y).mpr (hx.trans hy.symm))).trans hey.symm)

end SD
end step3

section step4
variable {m : ℕ}

def LocAt {k : ℕ} (f : Equiv.Perm (Dart k)) (d : Dart k) : Prop :=
  (isOct d → f (f (f d)) = d ∧ ¬ isOct (f d) ∧ ¬ isOct (f (f d))) ∧
    (¬ isOct d → ¬ isOct (f d) → ¬ isOct (f (f d)) → f (f (f (f d))) = d)

lemma loc_iff {k : ℕ} (f : Equiv.Perm (Dart k)) : Loc f ↔ ∀ d, LocAt f d := Iff.rfl

lemma locAt_quad {k : ℕ} (f : Equiv.Perm (Dart k)) (q1 q2 q3 q4 : Dart k)
    (h1 : f q1 = q2) (h2 : f q2 = q3) (h3 : f q3 = q4) (h4 : f q4 = q1)
    (n1 : ¬ isOct q1) (n2 : ¬ isOct q2) (n3 : ¬ isOct q3) (n4 : ¬ isOct q4) :
    LocAt f q1 ∧ LocAt f q2 ∧ LocAt f q3 ∧ LocAt f q4 := by
  refine ⟨⟨fun h => absurd h n1, fun _ _ _ => ?_⟩, ⟨fun h => absurd h n2, fun _ _ _ => ?_⟩,
    ⟨fun h => absurd h n3, fun _ _ _ => ?_⟩, ⟨fun h => absurd h n4, fun _ _ _ => ?_⟩⟩
  · rw [h1, h2, h3, h4]
  · rw [h2, h3, h4, h1]
  · rw [h3, h4, h1, h2]
  · rw [h4, h1, h2, h3]

lemma isOct_ιd (x : Dart m) : isOct (ιd x) ↔ isOct x := by
  obtain ⟨⟨a, b⟩, h⟩ := x
  rcases a with a | a <;> rcases b with b | b <;> simp [isOct, ιd, ιP, ιv]

lemma not_isOct_of_inl {k : ℕ} (d : Dart k) (i : Fin k) (h : d.val.1 = .inl i ∨ d.val.2 = .inl i) :
    ¬ isOct d := by
  unfold isOct; rcases h with h | h <;> rw [h] <;> simp

lemma reverse_ιd (x : Dart m) : reverse (m + 2) (ιd x) = ιd (reverse m x) := rfl

namespace SD
variable {S : SD m} (hS : S.Good)
include hS

lemma face'_val (d : Dart (m + 2)) : (((reverse (m + 2)).trans (rot' hS)) d).val = S.F d.val.swap := rfl

omit hS in
lemma face_val (x : Dart m) : (((reverse m).trans S.rot) x).val = rotP S.rot x.val.swap := by
  show (S.rot (reverse m x)).val = _
  rw [← rotP_dart]; rfl

/-- the old darts on the three splice faces -/
def inSF (x : Dart m) : Prop :=
  ∃ c, S.isOut c = true ∧ (x.val = (.inl (S.w c), .inr c) ∨ x.val = (.inr c, .inl (S.u c)) ∨
    x.val = (.inl (S.u c), .inr (S.θ c)) ∨ x.val = (.inr (S.θ c), .inl (S.w c)))

lemma face'_old (y : Dart m) (hy : ¬ inSF (S := S) y) :
    ((reverse (m + 2)).trans (rot' hS)) (ιd y) = ιd (((reverse m).trans S.rot) y) := by
  show rot' hS (reverse (m + 2) (ιd y)) = ιd (S.rot (reverse m y))
  rw [reverse_ιd]
  apply rot'_old hS
  intro c hc
  apply hy
  have hy' : y.val = (.inl (S.spl c), .inr c) := by
    have := congrArg Prod.swap hc
    simpa [reverse] using this
  unfold spl at hy'
  cases ho : S.isOut c
  · refine ⟨S.θi c, by rw [altI hS, ho]; rfl, Or.inr (Or.inr (Or.inl ?_))⟩
    rw [hy', hS.θiθ]; simp [ho]
  · exact ⟨c, ho, Or.inl (by rw [hy']; simp [ho])⟩

/-- the splice face as four darts -/
def a1 (c : Fin 6) : Dart m := ⟨(.inl (S.w c), .inr c), by simp only [part]; omega⟩
def a2 (c : Fin 6) : Dart m := ⟨(.inr c, .inl (S.u c)), by simp only [part]; omega⟩
def a3 (c : Fin 6) : Dart m := ⟨(.inl (S.u c), .inr (S.θ c)), by simp only [part]; omega⟩
def a4 (c : Fin 6) : Dart m := ⟨(.inr (S.θ c), .inl (S.w c)), by simp only [part]; omega⟩

lemma face_a (c : Fin 6) (hc : S.isOut c = true) :
    ((reverse m).trans S.rot) (a1 (S := S) c) = a2 (S := S) c ∧
    ((reverse m).trans S.rot) (a2 (S := S) c) = a3 (S := S) c ∧
    ((reverse m).trans S.rot) (a3 (S := S) c) = a4 (S := S) c ∧
    ((reverse m).trans S.rot) (a4 (S := S) c) = a1 (S := S) c := by
  obtain ⟨s1, s2, s3, s4⟩ := hS.spl c hc
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;> rw [face_val]
  · exact s1
  · exact s4
  · exact s2
  · exact s3

lemma inSF_of_face (y : Dart m) (h : inSF (S := S) (((reverse m).trans S.rot) y)) : inSF (S := S) y := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := face_a hS c hc
  have inj := ((reverse m).trans S.rot).injective
  rcases h with h | h | h | h
  · have : y = a4 (S := S) c := inj (by rw [f4]; exact Subtype.ext h)
    exact ⟨c, hc, Or.inr (Or.inr (Or.inr (by rw [this]; rfl)))⟩
  · have : y = a1 (S := S) c := inj (by rw [f1]; exact Subtype.ext h)
    exact ⟨c, hc, Or.inl (by rw [this]; rfl)⟩
  · have : y = a2 (S := S) c := inj (by rw [f2]; exact Subtype.ext h)
    exact ⟨c, hc, Or.inr (Or.inl (by rw [this]; rfl))⟩
  · have : y = a3 (S := S) c := inj (by rw [f3]; exact Subtype.ext h)
    exact ⟨c, hc, Or.inr (Or.inr (Or.inl (by rw [this]; rfl)))⟩

lemma locAt_old (hL : Loc ((reverse m).trans S.rot)) (x : Dart m) (hx : ¬ inSF (S := S) x) :
    LocAt ((reverse (m + 2)).trans (rot' hS)) (ιd x) := by
  set f := (reverse m).trans S.rot with hf
  set f' := (reverse (m + 2)).trans (rot' hS) with hf'
  have n1 : ¬ inSF (S := S) (f x) := fun h => hx (inSF_of_face hS x h)
  have n2 : ¬ inSF (S := S) (f (f x)) := fun h => n1 (inSF_of_face hS _ h)
  have n3 : ¬ inSF (S := S) (f (f (f x))) := fun h => n2 (inSF_of_face hS _ h)
  have e1 : f' (ιd x) = ιd (f x) := face'_old hS x hx
  have e2 : f' (ιd (f x)) = ιd (f (f x)) := face'_old hS _ n1
  have e3 : f' (ιd (f (f x))) = ιd (f (f (f x))) := face'_old hS _ n2
  have e4 : f' (ιd (f (f (f x)))) = ιd (f (f (f (f x)))) := face'_old hS _ n3
  obtain ⟨l1, l2⟩ := hL x
  constructor
  · intro ho
    rw [isOct_ιd] at ho
    obtain ⟨r1, r2, r3⟩ := l1 ho
    rw [e1, e2, e3, r1, isOct_ιd, isOct_ιd]
    exact ⟨rfl, r2, r3⟩
  · intro o0 o1 o2
    rw [isOct_ιd] at o0
    rw [e1, isOct_ιd] at o1
    rw [e1, e2, isOct_ιd] at o2
    rw [e1, e2, e3, e4, l2 o0 o1 o2]

lemma ιv_inl (i : Fin m) : (ιv (.inl i) : Vertex (m + 2)) = .inl (Fin.castAdd 2 i) := rfl

lemma spl_out (c : Fin 6) (hc : S.isOut c = true) : S.spl c = S.w c := by simp [spl, hc]

lemma spl_in (c : Fin 6) (hc : S.isOut c = true) : S.spl (S.θ c) = S.u c := by
  have : S.isOut (S.θ c) = false := by rw [hS.alt, hc]; rfl
  simp [spl, this, hS.θθi]

/-- quadrilateral X1: (w,c,z,b) -/
lemma quadX1 (c : Fin 6) (hc : S.isOut c = true) :
    let f' := (reverse (m + 2)).trans (rot' hS)
    let q1 : Dart (m + 2) := ⟨(ιv (.inl (S.w c)), .inr c), by simp only [ιv, part]; omega⟩
    let q2 : Dart (m + 2) := ⟨(.inr c, zv m), by simp only [zv, part]; omega⟩
    let q3 : Dart (m + 2) := ⟨(zv m, .inr (S.θ c)), by simp only [zv, part]; omega⟩
    let q4 : Dart (m + 2) := ⟨(.inr (S.θ c), ιv (.inl (S.w c))), by simp only [ιv, part]; omega⟩
    LocAt f' q1 ∧ LocAt f' q2 ∧ LocAt f' q3 ∧ LocAt f' q4 := by
  intro f' q1 q2 q3 q4
  have hb : S.isOut (S.θ c) = false := by rw [hS.alt, hc]; rfl
  apply locAt_quad
  · apply Subtype.ext; rw [face'_val]
    show S.F (.inr c, ιv (.inl (S.w c))) = _
    rw [← spl_out hS c hc, S.F_os]; simp [hc, q2]
  · apply Subtype.ext; rw [face'_val]
    show S.F (zv m, .inr c) = _
    rw [S.F_z]
  · apply Subtype.ext; rw [face'_val]
    show S.F (.inr (S.θ c), zv m) = _
    rw [S.F_oz]; simp [hb, hS.θθi, q4]
  · apply Subtype.ext; rw [face'_val]
    show S.F (ιv (.inl (S.w c)), .inr (S.θ c)) = _
    rw [S.F_m, (hS.spl c hc).2.2.1]; rfl
  · exact not_isOct_of_inl _ (Fin.castAdd 2 (S.w c)) (Or.inl rfl)
  · exact not_isOct_of_inl _ ⟨m, by omega⟩ (Or.inr rfl)
  · exact not_isOct_of_inl _ ⟨m, by omega⟩ (Or.inl rfl)
  · exact not_isOct_of_inl _ (Fin.castAdd 2 (S.w c)) (Or.inr rfl)

/-- quadrilateral X2: (z',c,u,b) -/
lemma quadX2 (c : Fin 6) (hc : S.isOut c = true) :
    let f' := (reverse (m + 2)).trans (rot' hS)
    let q1 : Dart (m + 2) := ⟨(.inr c, ιv (.inl (S.u c))), by simp only [ιv, part]; omega⟩
    let q2 : Dart (m + 2) := ⟨(ιv (.inl (S.u c)), .inr (S.θ c)), by simp only [ιv, part]; omega⟩
    let q3 : Dart (m + 2) := ⟨(.inr (S.θ c), zv' m), by simp only [zv', part]; omega⟩
    let q4 : Dart (m + 2) := ⟨(zv' m, .inr c), by simp only [zv', part]; omega⟩
    LocAt f' q1 ∧ LocAt f' q2 ∧ LocAt f' q3 ∧ LocAt f' q4 := by
  intro f' q1 q2 q3 q4
  have hb : S.isOut (S.θ c) = false := by rw [hS.alt, hc]; rfl
  apply locAt_quad
  · apply Subtype.ext; rw [face'_val]
    show S.F (ιv (.inl (S.u c)), .inr c) = _
    rw [S.F_m, (hS.spl c hc).2.2.2]; rfl
  · apply Subtype.ext; rw [face'_val]
    show S.F (.inr (S.θ c), ιv (.inl (S.u c))) = _
    rw [← spl_in hS c hc, S.F_os]; simp [hb, q3]
  · apply Subtype.ext; rw [face'_val]
    show S.F (zv' m, .inr (S.θ c)) = _
    rw [S.F_z', hS.θθi]
  · apply Subtype.ext; rw [face'_val]
    show S.F (.inr c, zv' m) = _
    rw [S.F_oz']; simp [hc, q1]
  · exact not_isOct_of_inl _ (Fin.castAdd 2 (S.u c)) (Or.inr rfl)
  · exact not_isOct_of_inl _ (Fin.castAdd 2 (S.u c)) (Or.inl rfl)
  · exact not_isOct_of_inl _ ⟨m + 1, by omega⟩ (Or.inr rfl)
  · exact not_isOct_of_inl _ ⟨m + 1, by omega⟩ (Or.inl rfl)

/-- quadrilateral X3: (z, c, z', θ⁻¹ c) for an out-vertex c -/
lemma quadX3 (c : Fin 6) (hc : S.isOut c = true) :
    let f' := (reverse (m + 2)).trans (rot' hS)
    let q1 : Dart (m + 2) := ⟨(zv m, .inr c), by simp only [zv, part]; omega⟩
    let q2 : Dart (m + 2) := ⟨(.inr c, zv' m), by simp only [zv', part]; omega⟩
    let q3 : Dart (m + 2) := ⟨(zv' m, .inr (S.θi c)), by simp only [zv', part]; omega⟩
    let q4 : Dart (m + 2) := ⟨(.inr (S.θi c), zv m), by simp only [zv, part]; omega⟩
    LocAt f' q1 ∧ LocAt f' q2 ∧ LocAt f' q3 ∧ LocAt f' q4 := by
  intro f' q1 q2 q3 q4
  have hb : S.isOut (S.θi c) = false := by rw [altI hS, hc]; rfl
  apply locAt_quad
  · apply Subtype.ext; rw [face'_val]
    show S.F (.inr c, zv m) = _
    rw [S.F_oz]; simp [hc, q2]
  · apply Subtype.ext; rw [face'_val]
    show S.F (zv' m, .inr c) = _
    rw [S.F_z']
  · apply Subtype.ext; rw [face'_val]
    show S.F (.inr (S.θi c), zv' m) = _
    rw [S.F_oz']; simp [hb, q4]
  · apply Subtype.ext; rw [face'_val]
    show S.F (zv m, .inr (S.θi c)) = _
    rw [S.F_z, hS.θiθ]
  · exact not_isOct_of_inl _ ⟨m, by omega⟩ (Or.inl rfl)
  · exact not_isOct_of_inl _ ⟨m + 1, by omega⟩ (Or.inr rfl)
  · exact not_isOct_of_inl _ ⟨m + 1, by omega⟩ (Or.inl rfl)
  · exact not_isOct_of_inl _ ⟨m, by omega⟩ (Or.inr rfl)

theorem loc' (hL : Loc ((reverse m).trans S.rot)) : Loc ((reverse (m + 2)).trans (rot' hS)) := by
  rw [loc_iff]
  intro d
  rcases dart_cases d with ⟨x, rfl⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · by_cases hx : inSF (S := S) x
    · obtain ⟨c, ho, h⟩ := hx
      rcases h with h | h | h | h
      · have e : ιd x = ⟨(ιv (.inl (S.w c)), .inr c), by simp only [ιv, part]; omega⟩ :=
          Subtype.ext (by simp [ιd, ιP, h, ιv])
        rw [e]; exact (quadX1 hS c ho).1
      · have e : ιd x = ⟨(.inr c, ιv (.inl (S.u c))), by simp only [ιv, part]; omega⟩ :=
          Subtype.ext (by simp [ιd, ιP, h, ιv])
        rw [e]; exact (quadX2 hS c ho).1
      · have e : ιd x = ⟨(ιv (.inl (S.u c)), .inr (S.θ c)), by simp only [ιv, part]; omega⟩ :=
          Subtype.ext (by simp [ιd, ιP, h, ιv])
        rw [e]; exact (quadX2 hS c ho).2.1
      · have e : ιd x = ⟨(.inr (S.θ c), ιv (.inl (S.w c))), by simp only [ιv, part]; omega⟩ :=
          Subtype.ext (by simp [ιd, ιP, h, ιv])
        rw [e]; exact (quadX1 hS c ho).2.2.2
    · exact locAt_old hS hL x hx
  · cases ho : S.isOut c
    · have h0 : S.isOut (S.θi c) = true := by rw [altI hS, ho]; rfl
      have e : d = ⟨(zv m, .inr (S.θ (S.θi c))), by simp only [zv, part]; omega⟩ :=
        Subtype.ext (by rw [hc]; show _ = ((zv m, .inr (S.θ (S.θi c))) : Vertex (m + 2) × Vertex (m + 2)); rw [hS.θiθ])
      rw [e]; exact (quadX1 hS (S.θi c) h0).2.2.1
    · have e : d = ⟨(zv m, .inr c), by simp only [zv, part]; omega⟩ := Subtype.ext hc
      rw [e]; exact (quadX3 hS c ho).1
  · cases ho : S.isOut c
    · have h0 : S.isOut (S.θ c) = true := by rw [hS.alt, ho]; rfl
      have e : d = ⟨(zv' m, .inr (S.θi (S.θ c))), by simp only [zv', part]; omega⟩ :=
        Subtype.ext (by rw [hc]; show _ = ((zv' m, .inr (S.θi (S.θ c))) : Vertex (m + 2) × Vertex (m + 2)); rw [hS.θθi])
      rw [e]; exact (quadX3 hS (S.θ c) h0).2.2.1
    · have e : d = ⟨(zv' m, .inr c), by simp only [zv', part]; omega⟩ := Subtype.ext hc
      rw [e]; exact (quadX2 hS c ho).2.2.2
  · cases ho : S.isOut c
    · have h0 : S.isOut (S.θ c) = true := by rw [hS.alt, ho]; rfl
      have e : d = ⟨(.inr (S.θi (S.θ c)), zv m), by simp only [zv, part]; omega⟩ :=
        Subtype.ext (by rw [hc]; show _ = ((.inr (S.θi (S.θ c)), zv m) : Vertex (m + 2) × Vertex (m + 2)); rw [hS.θθi])
      rw [e]; exact (quadX3 hS (S.θ c) h0).2.2.2
    · have e : d = ⟨(.inr c, zv m), by simp only [zv, part]; omega⟩ := Subtype.ext hc
      rw [e]; exact (quadX1 hS c ho).2.1
  · cases ho : S.isOut c
    · have h0 : S.isOut (S.θi c) = true := by rw [altI hS, ho]; rfl
      have e : d = ⟨(.inr (S.θ (S.θi c)), zv' m), by simp only [zv', part]; omega⟩ :=
        Subtype.ext (by rw [hc]; show _ = ((.inr (S.θ (S.θi c)), zv' m) : Vertex (m + 2) × Vertex (m + 2)); rw [hS.θiθ])
      rw [e]; exact (quadX2 hS (S.θi c) h0).2.2.1
    · have e : d = ⟨(.inr c, zv' m), by simp only [zv', part]; omega⟩ := Subtype.ext hc
      rw [e]; exact (quadX3 hS c ho).2.1

/-- the new step data -/
noncomputable def next : SD (m + 2) where
  rot := rot' hS
  θ := S.θ
  θi := S.θi
  isOut := S.isOut
  w := fun _ => ⟨m + 1, by omega⟩
  u := fun c => Fin.castAdd 2 (S.u c)

lemma rotP_rot' (p : Vertex (m + 2) × Vertex (m + 2)) (h : part p.1 ≠ part p.2) :
    rotP (rot' hS) p = S.F p := by
  unfold rotP; rw [dif_pos h]; rfl

theorem next_good : (next hS).Good where
  star := star' hS
  spl := by
    intro c hc
    change S.isOut c = true at hc
    have hb : S.isOut (S.θ c) = false := by rw [hS.alt, hc]; rfl
    simp only [next]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rotP_rot' hS _ (by simp only [part]; omega)]
      show S.F (.inr c, zv' m) = _
      rw [S.F_oz']; simp [hc, ιv]
    · rw [rotP_rot' hS _ (by simp only [part]; omega)]
      show S.F (.inr (S.θ c), ιv (.inl (S.u c))) = _
      rw [← spl_in hS c hc, S.F_os]; simp [hb, zv']
    · rw [rotP_rot' hS _ (by simp only [part]; omega)]
      show S.F (zv' m, .inr (S.θ c)) = _
      rw [S.F_z', hS.θθi]; rfl
    · rw [rotP_rot' hS _ (by simp only [part]; omega)]
      show S.F (ιv (.inl (S.u c)), .inr c) = _
      rw [S.F_m, (hS.spl c hc).2.2.2]; rfl
  θθi := hS.θθi
  θiθ := hS.θiθ
  alt := hS.alt
  cyc := hS.cyc
  cyci := hS.cyci

theorem next_loc (hL : Loc ((reverse m).trans S.rot)) : Loc ((reverse (m + 2)).trans (next hS).rot) :=
  loc' hS hL

end SD

theorem step_exists {m : ℕ} (S : SD m) (hS : S.Good) (hL : Loc ((reverse m).trans S.rot)) :
    ∃ S' : SD (m + 2), S'.Good ∧ Loc ((reverse (m + 2)).trans S'.rot) :=
  ⟨SD.next hS, SD.next_good hS, SD.next_loc hS hL⟩

theorem family {k : ℕ} (S : SD k) (hS : S.Good) (hL : Loc ((reverse k).trans S.rot)) (s : ℕ) :
    ∃ S' : SD (k + 2 * s), S'.Good ∧ Loc ((reverse (k + 2 * s)).trans S'.rot) := by
  induction s with
  | zero => exact ⟨S, hS, hL⟩
  | succ s ih =>
    obtain ⟨S', hS', hL'⟩ := ih
    exact step_exists S' hS' hL'

theorem realizes_family {k : ℕ} (hk : 2 ≤ k) (S : SD k) (hS : S.Good) (hL : Loc ((reverse k).trans S.rot))
    (s : ℕ) : realizes (k + 2 * s) (k + 2 * s - 2) := by
  obtain ⟨S', hS', hL'⟩ := family S hS hL s
  exact realizes_of_loc _ (by omega) S'.rot hS'.star hL'

end step4


section inst

def thetaIB5 : Fin 6 → Fin 6 := ![1, 5, 3, 4, 0, 2]

def sdB5 : SD 5 := ⟨tabRot 5 tabB5 tabOKB5, thetaB5, thetaIB5, outB5, wB5, uB5⟩

lemma goodB5 : sdB5.Good where
  star := star_of_tab 5 tabB5 tabOKB5 9 iterOKB5
  spl := splB5
  θθi := by decide +kernel
  θiθ := by decide +kernel
  alt := by decide +kernel
  cyc := by decide +kernel
  cyci := by decide +kernel

theorem familyB5 (s : ℕ) : realizes (5 + 2 * s) (5 + 2 * s - 2) :=
  realizes_family (by norm_num) sdB5 goodB5 locB5 s

def thetaIB6 : Fin 6 → Fin 6 := ![5, 2, 0, 4, 1, 3]

def sdB6 : SD 6 := ⟨tabRot 6 tabB6 tabOKB6, thetaB6, thetaIB6, outB6, wB6, uB6⟩

lemma goodB6 : sdB6.Good where
  star := star_of_tab 6 tabB6 tabOKB6 10 iterOKB6
  spl := splB6
  θθi := by decide +kernel
  θiθ := by decide +kernel
  alt := by decide +kernel
  cyc := by decide +kernel
  cyci := by decide +kernel

theorem familyB6 (s : ℕ) : realizes (6 + 2 * s) (6 + 2 * s - 2) :=
  realizes_family (by norm_num) sdB6 goodB6 locB6 s

end inst

/-! m = 4 finite check -/
def L32 : Fin 32 → Fin 6 → Fin 6 := ![![2, 3, 4, 5, 1, 0],
  ![2, 3, 5, 4, 0, 1],
  ![2, 4, 1, 5, 3, 0],
  ![2, 4, 5, 0, 3, 1],
  ![2, 4, 5, 1, 0, 3],
  ![2, 5, 1, 4, 0, 3],
  ![2, 5, 4, 0, 1, 3],
  ![2, 5, 4, 1, 3, 0],
  ![3, 2, 4, 5, 0, 1],
  ![3, 2, 5, 4, 1, 0],
  ![3, 4, 0, 5, 2, 1],
  ![3, 4, 1, 5, 0, 2],
  ![3, 4, 5, 1, 2, 0],
  ![3, 5, 0, 4, 1, 2],
  ![3, 5, 1, 4, 2, 0],
  ![3, 5, 4, 1, 0, 2],
  ![4, 2, 0, 5, 3, 1],
  ![4, 2, 5, 0, 1, 3],
  ![4, 2, 5, 1, 3, 0],
  ![4, 3, 0, 5, 1, 2],
  ![4, 3, 1, 5, 2, 0],
  ![4, 3, 5, 0, 2, 1],
  ![4, 5, 0, 1, 3, 2],
  ![4, 5, 1, 0, 2, 3],
  ![5, 2, 0, 4, 1, 3],
  ![5, 2, 4, 0, 3, 1],
  ![5, 2, 4, 1, 0, 3],
  ![5, 3, 0, 4, 2, 1],
  ![5, 3, 1, 4, 0, 2],
  ![5, 3, 4, 0, 1, 2],
  ![5, 4, 0, 1, 2, 3],
  ![5, 4, 1, 0, 3, 2]]

def inv6 (f : Fin 6 → Fin 6) (a : Fin 6) : Fin 6 := ((List.finRange 6).find? (fun b => f b = a)).getD 0

def who (p : Fin 4 → Fin 6 → Fin 6) (a e : Fin 6) : Fin 4 :=
  ((List.finRange 4).find? (fun x => p x a = e)).getD 0

def Rm (p : Fin 4 → Fin 6 → Fin 6) (a : Fin 6) : Fin 4 ⊕ Fin 6 → Fin 4 ⊕ Fin 6
  | .inl x => .inr (inv6 (p x) a)
  | .inr e => .inl (who p a e)

def CycOK (f : Fin 6 → Fin 6) : Prop :=
  ∃ N < 7, 0 < N ∧ f^[N] 0 = 0 ∧ ((∀ c : Fin 6, ∃ j < N, f^[j] 0 = c) → ∃ k : Fin 32, ∀ c, L32 k c = f c)

instance (f : Fin 6 → Fin 6) : Decidable (CycOK f) := by unfold CycOK; infer_instance

def A5 (v0 v1 v2 v3 v4 : Fin 6) : Prop :=
  ∀ v5 : Fin 6, (v5.val / 2 ≠ 2 ∧ v5 ≠ v0 ∧ v5 ≠ v1 ∧ v5 ≠ v2 ∧ v5 ≠ v3 ∧ v5 ≠ v4) →
    CycOK ![v0, v1, v2, v3, v4, v5]

instance (v0 v1 v2 v3 v4 : Fin 6) : Decidable (A5 v0 v1 v2 v3 v4) := by unfold A5; infer_instance

def A4 (v0 v1 v2 v3 : Fin 6) : Prop :=
  ∀ v4 : Fin 6, (v4.val / 2 ≠ 2 ∧ v4 ≠ v0 ∧ v4 ≠ v1 ∧ v4 ≠ v2 ∧ v4 ≠ v3) → A5 v0 v1 v2 v3 v4

instance (v0 v1 v2 v3 : Fin 6) : Decidable (A4 v0 v1 v2 v3) := by unfold A4; infer_instance

def A3 (v0 v1 v2 : Fin 6) : Prop :=
  ∀ v3 : Fin 6, (v3.val / 2 ≠ 1 ∧ v3 ≠ v0 ∧ v3 ≠ v1 ∧ v3 ≠ v2) → A4 v0 v1 v2 v3

instance (v0 v1 v2 : Fin 6) : Decidable (A3 v0 v1 v2) := by unfold A3; infer_instance

lemma lemA0 : ∀ v0 : Fin 6, v0.val / 2 ≠ 0 → ∀ v1 : Fin 6, (v1.val / 2 ≠ 0 ∧ v1 ≠ v0) →
    ∀ v2 : Fin 6, (v2.val / 2 ≠ 1 ∧ v2 ≠ v0 ∧ v2 ≠ v1) → A3 v0 v1 v2 := by
  decide +kernel

lemma lemA (v0 : Fin 6) (h00 : v0.val / 2 ≠ 0) (v1 : Fin 6) (h10 : v1.val / 2 ≠ 0) (h11 : v1 ≠ v0)
    (v2 : Fin 6) (h20 : v2.val / 2 ≠ 1) (h21 : v2 ≠ v0) (h22 : v2 ≠ v1)
    (v3 : Fin 6) (h30 : v3.val / 2 ≠ 1) (h31 : v3 ≠ v0) (h32 : v3 ≠ v1) (h33 : v3 ≠ v2)
    (v4 : Fin 6) (h40 : v4.val / 2 ≠ 2) (h41 : v4 ≠ v0) (h42 : v4 ≠ v1) (h43 : v4 ≠ v2) (h44 : v4 ≠ v3)
    (v5 : Fin 6) (h50 : v5.val / 2 ≠ 2) (h51 : v5 ≠ v0) (h52 : v5 ≠ v1) (h53 : v5 ≠ v2) (h54 : v5 ≠ v3)
    (h55 : v5 ≠ v4) : CycOK ![v0, v1, v2, v3, v4, v5] :=
  lemA0 v0 h00 v1 ⟨h10, h11⟩ v2 ⟨h20, h21, h22⟩ v3 ⟨h30, h31, h32, h33⟩ v4 ⟨h40, h41, h42, h43, h44⟩
    v5 ⟨h50, h51, h52, h53, h54, h55⟩

def Inj2 (f g : Fin 6 → Fin 6) : Prop := ∀ b, f b ≠ g b

instance (f g : Fin 6 → Fin 6) : Decidable (Inj2 f g) := by unfold Inj2; infer_instance

def Surj (p : Fin 4 → Fin 6 → Fin 6) : Prop := ∀ a e : Fin 6, e.val / 2 ≠ a.val / 2 → ∃ x, p x a = e

instance (p : Fin 4 → Fin 6 → Fin 6) : Decidable (Surj p) := by unfold Surj; infer_instance

/-- at some octahedron vertex `a`, the rotation returns to the dart towards `0` after 4 steps
(so the 8 darts at `a` do not form one cycle) -/
def BadAt (p : Fin 4 → Fin 6 → Fin 6) : Prop := ∃ a : Fin 6, (Rm p a)^[4] (.inl 0) = .inl 0

instance (p : Fin 4 → Fin 6 → Fin 6) : Decidable (BadAt p) := by unfold BadAt; infer_instance

lemma lemB : ∀ k0 k1 : Fin 32, Inj2 (L32 k1) (L32 k0) →
    ∀ k2 : Fin 32, Inj2 (L32 k2) (L32 k0) → Inj2 (L32 k2) (L32 k1) →
    ∀ k3 : Fin 32, Inj2 (L32 k3) (L32 k0) → Inj2 (L32 k3) (L32 k1) → Inj2 (L32 k3) (L32 k2) →
    Surj ![L32 k0, L32 k1, L32 k2, L32 k3] ∧ BadAt ![L32 k0, L32 k1, L32 k2, L32 k3] := by
  decide +kernel

/-! m = 4: no embedding with 24 faces -/

section m4

def dA (x : Fin 4) (c : Fin 6) : Dart 4 := ⟨(.inl x, .inr c), by simp only [part]; omega⟩
def dB (c : Fin 6) (x : Fin 4) : Dart 4 := ⟨(.inr c, .inl x), by simp only [part]; omega⟩

def piR (rot : Equiv.Perm (Dart 4)) (x : Fin 4) (c : Fin 6) : Fin 6 :=
  match (rot (dA x c)).val.2 with
  | .inr c' => c'
  | .inl _ => 0

lemma src_inl (d : Dart 4) (x : Fin 4) (h : d.val.1 = .inl x) : ∃ c, d = dA x c := by
  obtain ⟨⟨s, t⟩, hd⟩ := d
  simp only at h
  subst h
  rcases t with j | c
  · exact absurd rfl hd
  · exact ⟨c, rfl⟩

lemma find_spec {n : ℕ} (P : Fin n → Bool) (z : Fin n) (h : ∃ x, P x = true) :
    P (((List.finRange n).find? P).getD z) = true := by
  obtain ⟨x, hx⟩ := h
  cases hf : (List.finRange n).find? P with
  | none =>
    exact absurd hx (by simpa using List.find?_eq_none.mp hf x (List.mem_finRange x))
  | some y => exact List.find?_some hf

lemma inv6_spec (f : Fin 6 → Fin 6) (a : Fin 6) (h : ∃ b, f b = a) : f (inv6 f a) = a := by
  obtain ⟨b, hb⟩ := h
  have := find_spec (fun b => decide (f b = a)) 0 ⟨b, by simp [hb]⟩
  simpa [inv6] using this

lemma who_spec (p : Fin 4 → Fin 6 → Fin 6) (a e : Fin 6) (h : ∃ x, p x a = e) : p (who p a e) a = e := by
  obtain ⟨x, hx⟩ := h
  have := find_spec (fun x => decide (p x a = e)) 0 ⟨x, by simp [hx]⟩
  simpa [who] using this

lemma iterate_mod_of_periodic {α : Type*} (f : α → α) (s : α) (N n : ℕ) (hN : f^[N] s = s) :
    f^[n % N] s = f^[n] s :=
  Function.IsPeriodicPt.iterate_mod_apply hN n

section rot4
variable (rot : Equiv.Perm (Dart 4)) (hstar : ∀ d e : Dart 4, rot.SameCycle d e ↔ d.val.1 = e.val.1)
include hstar

lemma rot_dA (x : Fin 4) (c : Fin 6) : rot (dA x c) = dA x (piR rot x c) := by
  obtain ⟨c', hc'⟩ := src_inl (rot (dA x c)) x (by rw [rot_src rot hstar]; rfl)
  unfold piR; rw [hc']; rfl

lemma piR_inj (x : Fin 4) {b1 b2 : Fin 6} (h : piR rot x b1 = piR rot x b2) : b1 = b2 := by
  have h' : rot (dA x b1) = rot (dA x b2) := by rw [rot_dA rot hstar, rot_dA rot hstar, h]
  have := congrArg (fun d : Dart 4 => d.val.2) (rot.injective h')
  simpa [dA] using this

variable (h3 : ∀ d, ((reverse 4).trans rot) (((reverse 4).trans rot) (((reverse 4).trans rot) d)) = d)
include h3

lemma key (x : Fin 4) (b : Fin 6) :
    (rot (dB (piR rot x b) x)).val = (.inr (piR rot x b), .inr b) ∧
    ∀ e : Dart 4, e.val = (.inr b, .inr (piR rot x b)) → (rot e).val = (.inr b, .inl x) := by
  have hd := h3 (dA x (piR rot x b))
  generalize hc : piR rot x b = c at hd ⊢
  generalize he1 : ((reverse 4).trans rot) (dA x c) = e1 at hd
  generalize he2 : ((reverse 4).trans rot) e1 = e2 at hd
  have s1 : e1.val.1 = .inr c := by rw [← he1, face_src rot hstar]; rfl
  have s2 : e2.val.1 = e1.val.2 := by rw [← he2, face_src rot hstar]
  have s3 : e2.val.2 = .inl x := by rw [← face_src rot hstar e2, hd]; rfl
  obtain ⟨t, ht⟩ : ∃ t, e1.val.2 = .inr t := by
    have hp := e2.property
    rw [s2, s3] at hp
    rcases h : e1.val.2 with j | t
    · rw [h] at hp; exact absurd rfl hp
    · exact ⟨t, rfl⟩
  have hr : reverse 4 e2 = dA x t := Subtype.ext (by
    show e2.val.swap = (.inl x, .inr t)
    rw [Prod.swap, s3, s2, ht])
  have hft : ((reverse 4).trans rot) e2 = rot (dA x t) := by rw [face_apply, hr]
  rw [hd, rot_dA rot hstar] at hft
  have htc : piR rot x t = c := by
    have := congrArg (fun d : Dart 4 => d.val.2) hft
    simp only [dA, Sum.inr.injEq] at this
    exact this.symm
  have htb : t = b := piR_inj rot hstar x (htc.trans hc.symm)
  subst htb
  constructor
  · have : rot (dB c x) = e1 := by rw [← he1]; rfl
    rw [this]
    exact Prod.ext s1 ht
  · intro e hev
    have hre : e = reverse 4 e1 := Subtype.ext (by
      rw [hev]; show _ = e1.val.swap; rw [Prod.swap, s1, ht])
    have : rot e = e2 := by rw [hre, ← he2]; rfl
    rw [this]
    exact Prod.ext (s2.trans ht) s3

lemma adjR (x : Fin 4) (b : Fin 6) : (piR rot x b).val / 2 ≠ b.val / 2 := by
  have hp := (rot (dB (piR rot x b) x)).property
  rw [(key rot hstar h3 x b).1] at hp
  simp only [part] at hp; omega

lemma colInj (b : Fin 6) (x y : Fin 4) (h : piR rot x b = piR rot y b) : x = y := by
  let e : Dart 4 := ⟨(.inr b, .inr (piR rot x b)), by
    have := adjR rot hstar h3 x b; simp only [part]; omega⟩
  have hx := (key rot hstar h3 x b).2 e rfl
  have hy := (key rot hstar h3 y b).2 e
    (by show ((Sum.inr b, Sum.inr (piR rot x b)) : Vertex 4 × Vertex 4) = _; rw [h])
  rw [hx] at hy
  have := congrArg Prod.snd hy
  simpa using this

lemma iter_dA (x : Fin 4) (n : ℕ) : (rot ^ n) (dA x 0) = dA x ((piR rot x)^[n] 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, rot_dA rot hstar, Function.iterate_succ_apply']

lemma reach_x (x : Fin 4) (c : Fin 6) : ∃ n, (piR rot x)^[n] 0 = c := by
  obtain ⟨n, hn⟩ := ((hstar (dA x 0) (dA x c)).mpr rfl).exists_nat_pow_eq
  rw [iter_dA rot hstar h3] at hn
  refine ⟨n, ?_⟩
  have := congrArg (fun d : Dart 4 => d.val.2) hn
  simpa [dA] using this

lemma inL32 (x : Fin 4) : ∃ k : Fin 32, ∀ c, L32 k c = piR rot x c := by
  have e : piR rot x = ![piR rot x 0, piR rot x 1, piR rot x 2, piR rot x 3, piR rot x 4, piR rot x 5] := by
    funext c; fin_cases c <;> rfl
  have hc : CycOK (piR rot x) := by
    have a := adjR rot hstar h3 x
    have i : ∀ b1 b2 : Fin 6, b1 ≠ b2 → piR rot x b1 ≠ piR rot x b2 :=
      fun b1 b2 hne h => hne (piR_inj rot hstar x h)
    rw [e]
    exact lemA _ (a 0) _ (a 1) (i 1 0 (by decide)) _ (a 2) (i 2 0 (by decide)) (i 2 1 (by decide))
      _ (a 3) (i 3 0 (by decide)) (i 3 1 (by decide)) (i 3 2 (by decide))
      _ (a 4) (i 4 0 (by decide)) (i 4 1 (by decide)) (i 4 2 (by decide)) (i 4 3 (by decide))
      _ (a 5) (i 5 0 (by decide)) (i 5 1 (by decide)) (i 5 2 (by decide)) (i 5 3 (by decide))
      (i 5 4 (by decide))
  obtain ⟨N, -, hN0, hper, hcov⟩ := hc
  obtain ⟨k, hk⟩ := hcov (fun c => by
    obtain ⟨n, hn⟩ := reach_x rot hstar h3 x c
    exact ⟨n % N, Nat.mod_lt _ hN0, by rw [iterate_mod_of_periodic _ _ _ _ hper]; exact hn⟩)
  exact ⟨k, hk⟩

lemma corr (hS : Surj (piR rot)) (a : Fin 6) (d : Dart 4) (hd : d.val.1 = .inr a) :
    (rot d).val = (.inr a, Rm (piR rot) a d.val.2) := by
  obtain ⟨⟨s, t⟩, hp⟩ := d
  simp only at hd
  subst hd
  rcases t with x | e
  · have hsurj : ∃ b, piR rot x b = a :=
      Finite.injective_iff_surjective.mp (fun b1 b2 h => piR_inj rot hstar x h) a
    have hb := inv6_spec (piR rot x) a hsurj
    have := (key rot hstar h3 x (inv6 (piR rot x) a)).1
    rw [hb] at this
    exact this
  · have hex : ∃ x, piR rot x a = e := hS a e (by simp only [part] at hp; omega)
    have hw := who_spec (piR rot) a e hex
    have := (key rot hstar h3 (who (piR rot) a e) a).2 ⟨(.inr a, .inr e), hp⟩ (by rw [hw])
    exact this

lemma iter_a (hS : Surj (piR rot)) (a : Fin 6) (n : ℕ) :
    ((rot ^ n) (dB a 0)).val = (.inr a, (Rm (piR rot) a)^[n] (.inl 0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply,
      corr rot hstar h3 hS a _ (by rw [ih]), ih, Function.iterate_succ_apply']

theorem m4_false : False := by
  choose k hk using inL32 rot hstar h3
  have hp : piR rot = ![L32 (k 0), L32 (k 1), L32 (k 2), L32 (k 3)] := by
    funext x c; fin_cases x <;> exact (hk _ c).symm
  have ci : ∀ x y : Fin 4, x ≠ y → Inj2 (L32 (k x)) (L32 (k y)) := by
    intro x y hxy b h
    rw [hk, hk] at h
    exact hxy (colInj rot hstar h3 b x y h)
  obtain ⟨hS, hB⟩ := lemB (k 0) (k 1) (ci 1 0 (by decide)) (k 2) (ci 2 0 (by decide)) (ci 2 1 (by decide))
    (k 3) (ci 3 0 (by decide)) (ci 3 1 (by decide)) (ci 3 2 (by decide))
  rw [← hp] at hS hB
  obtain ⟨a, hper⟩ := hB
  obtain ⟨x, hx0, hx2⟩ : ∃ x : Fin 4, x ≠ 0 ∧ (Rm (piR rot) a)^[2] (.inl 0) ≠ .inl x := by
    rcases h : (Rm (piR rot) a)^[2] (.inl 0) with y | e
    · by_cases hy : y = 1
      · exact ⟨2, by decide, by rw [hy]; decide⟩
      · exact ⟨1, by decide, fun h' => hy (Sum.inl.inj h')⟩
    · exact ⟨1, by decide, Sum.inr_ne_inl⟩
  obtain ⟨n, hn⟩ := ((hstar (dB a 0) (dB a x)).mpr rfl).exists_nat_pow_eq
  have h1 := iter_a rot hstar h3 hS a n
  rw [hn] at h1
  have h2 : (Rm (piR rot) a)^[n] (.inl 0) = .inl x := (congrArg Prod.snd h1).symm
  rw [← iterate_mod_of_periodic _ _ _ _ hper] at h2
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n % 4 = r at h2 hr
  interval_cases r
  · change Sum.inl 0 = Sum.inl x at h2
    exact hx0 (Sum.inl.inj h2).symm
  · change Sum.inr _ = Sum.inl x at h2
    exact Sum.inr_ne_inl h2
  · exact hx2 h2
  · change Sum.inr _ = Sum.inl x at h2
    exact Sum.inr_ne_inl h2

end rot4

/-- if F = D/3 then every face is a triangle -/
lemma face3_of_card {m : ℕ} (f : Equiv.Perm (Dart m)) (h1 : ∀ a, f a ≠ a) (h2 : ∀ a, f (f a) ≠ a)
    (hF : 3 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) = 12 * m + 24) :
    ∀ d, f (f (f d)) = d := by
  intro d
  apply pow3_of_card_orb f h1 h2
  by_contra hlt
  rw [not_le] at hlt
  rw [card_quot] at hF
  have hs : ∑ _q : Quotient (Equiv.Perm.SameCycle.setoid f), 3 <
      ∑ q : Quotient (Equiv.Perm.SameCycle.setoid f), (orb f q).card :=
    Finset.sum_lt_sum (fun q _ => three_le_card_orb f h1 h2 q) ⟨_, Finset.mem_univ _, hlt⟩
  rw [sum_orb, Finset.sum_const, smul_eq_mul] at hs
  omega

theorem not_realizes_4_2 : ¬ realizes 4 2 := by
  rintro ⟨rot, hstar, hF⟩
  simp only at hF
  have h3 := face3_of_card ((reverse 4).trans rot) (face_ne rot hstar) (face_face_ne rot hstar) (by omega)
  exact m4_false rot hstar h3

end m4

/-! Main theorem -/

theorem main_proof : ∀ m : ℕ, IsLeast {g : ℕ | realizes m g}
    (match m with
     | 0 => 0
     | 1 | 2 => 1
     | 3 => 2
     | 4 => 3
     | _ => m - 2) := by
  intro m
  match m with
  | 0 => exact ⟨realizesM0, by intro g _; exact Nat.zero_le g⟩
  | 1 =>
    refine ⟨realizesM1, ?_⟩
    intro g hg
    obtain ⟨F, h1, h2, h3⟩ := lower_arith 1 g hg
    show 1 ≤ g
    omega
  | 2 =>
    refine ⟨realizesM2, ?_⟩
    intro g hg
    obtain ⟨F, h1, h2, h3⟩ := lower_arith 2 g hg
    show 1 ≤ g
    omega
  | 3 =>
    refine ⟨realizesM3, ?_⟩
    intro g hg
    obtain ⟨F, h1, h2, h3⟩ := lower_arith 3 g hg
    show 2 ≤ g
    omega
  | 4 =>
    refine ⟨realizesM4, ?_⟩
    intro g hg
    obtain ⟨F, h1, h2, h3⟩ := lower_arith 4 g hg
    show 3 ≤ g
    by_contra hlt
    have hg2 : g = 2 := by omega
    rw [hg2] at hg
    exact not_realizes_4_2 hg
  | k + 5 =>
    show IsLeast {g : ℕ | realizes (k + 5) g} (k + 5 - 2)
    refine ⟨?_, ?_⟩
    · show realizes (k + 5) (k + 5 - 2)
      obtain ⟨s, hs | hs⟩ := Nat.even_or_odd' k
      · have h := familyB5 s
        rw [show 5 + 2 * s = k + 5 by omega] at h
        exact h
      · have h := familyB6 s
        rw [show 6 + 2 * s = k + 5 by omega] at h
        exact h
    · intro g hg
      obtain ⟨F, h1, h2, h3⟩ := lower_arith (k + 5) g hg
      show k + 5 - 2 ≤ g
      omega

end OMA.S_mo_157894

theorem OMA.solution : type_of% @OMA.S_mo_157894.main := OMA.S_mo_157894.main_proof
