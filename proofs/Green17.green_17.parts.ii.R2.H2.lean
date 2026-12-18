import OMAReductions.R_Green17_green_17_parts_ii_R2

/-!
Ben Green, 100 open problems (2024), Problem 17(ii).
The Formal Conjectures authors define the restricted progressions.
We implement the sampling idea of @andrewleber's reduction R2 (PR 166616)
by a finite covering count, using Mathlib's Finset image and union bounds.
-/

open Green17 Finset
noncomputable section
namespace GreenSampling

abbrev I (k : ℕ) := Bool × Fin k
abbrev V (k : ℕ) := I k → ZMod 3
abbrev L (n k : ℕ) := Fin n → I k
abbrev X (n : ℕ) := Fin n → ZMod 3

variable {n k : ℕ}

def dir (e : Equiv.Perm (I k)) : V k := fun i => if (e i).1 then 1 else 0
def pull (l : L n k) (v : V k) : X n := fun j => v (l j)
def ev (p : L n k × X n) (v : V k) : X n := p.2 + pull p.1 v

open scoped Classical in
def keep (A : Finset (X n)) (p : L n k × X n) : Finset (V k) :=
  univ.filter fun v => ev p v ∈ A ∧ ∀ e : Equiv.Perm (I k),
    ¬ (ev p (v + dir e) ∈ A ∧ ev p (v + 2 • dir e) ∈ A)

lemma free (A : Finset (X n)) (p : L n k × X n) (v : V k) (e : Equiv.Perm (I k)) :
    ¬ (v ∈ keep A p ∧ v + dir e ∈ keep A p ∧ v + 2 • dir e ∈ keep A p) := by
  classical
  simp only [keep, mem_filter, mem_univ, true_and]
  exact fun h => h.1.2 e ⟨h.2.1.1, h.2.2.1⟩

open scoped Classical in
def pairs (A : Finset (X n)) : Finset (X n × X n) :=
  (univ.filter fun p : X n × X n => IsRestrictedAP A p.1 p.2) ∪
    A.image (fun x => (x, 0))

lemma pairs_bound (A : Finset (X n)) :
    (pairs A).card ≤ numRestrictedAPs A + A.card := by
  classical
  unfold pairs
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
  rw [numRestrictedAPs, Nat.card_eq_fintype_card, Fintype.card_subtype]

-- A direction records the Boolean component of each permuted label.
-- Its Fin k component is the only extra data needed to recover the label.
def decode (e : Equiv.Perm (I k)) (r : Fin n → Fin k) (d : X n) : L n k :=
  fun j => e.symm (decide (d j = 1), r j)

lemma recover (l : L n k) (e : Equiv.Perm (I k)) :
    decode e (fun j => (e (l j)).2) (pull l (dir e)) = l := by
  funext j
  apply e.injective
  simp only [decode, pull, dir, Equiv.apply_symm_apply]
  have bit : ∀ b : Bool, decide ((if b then (1 : ZMod 3) else 0) = 1) = b := by decide
  exact Prod.ext (bit _) rfl

abbrev Code (n k : ℕ) := V k × Equiv.Perm (I k) × (Fin n → Fin k) × X n × X n

def unpack (c : Code n k) : V k × L n k × X n :=
  (c.1, decode c.2.1 c.2.2.1 c.2.2.2.2, c.2.2.2.1)

def missed (A : Finset (X n)) (k : ℕ) : Finset (V k × L n k × X n) :=
  (univ ×ˢ univ ×ˢ univ ×ˢ pairs A).image (@unpack n k)

def saved (A : Finset (X n)) (p : L n k × X n) : Finset (V k × L n k × X n) :=
  (keep A p).image fun v => (v, p.1, ev p v)

-- Index an incidence by (template point, labels, ambient point in A).
-- Subtraction recovers the translation. Every discarded incidence has a
-- witness among the codes, even when the ambient difference is zero.
lemma cover (A : Finset (X n)) (k : ℕ) :
    (univ ×ˢ univ ×ˢ A : Finset (V k × L n k × X n)) ⊆
      (univ.biUnion (fun p : L n k × X n => saved A p)) ∪ missed A k := by
  classical
  rintro ⟨v,l,x⟩ h
  have hx : x ∈ A := (mem_product.mp (mem_product.mp h).2).2
  let p : L n k × X n := (l, x - pull l v)
  have he : ev p v = x := sub_add_cancel _ _
  apply mem_union.mpr
  by_cases hv : v ∈ keep A p
  · exact Or.inl (mem_biUnion.mpr ⟨p, mem_univ _, mem_image.mpr
      ⟨v, hv, by rw [he]⟩⟩)
  right
  simp only [keep, mem_filter, mem_univ, true_and, he, hx] at hv
  push Not at hv
  obtain ⟨e,h₁,h₂⟩ := hv
  let d := pull l (dir e)
  have hpair : (x,d) ∈ pairs A := by
    apply mem_union.mpr
    by_cases hd : d = 0
    · exact Or.inr (mem_image.mpr ⟨x,hx, by rw [hd]⟩)
    left
    refine mem_filter.mpr ⟨mem_univ _,hd,?_,hx,?_,?_⟩
    · intro i
      change (if (e (l i)).1 then (1 : ZMod 3) else 0) = 0 ∨
        (if (e (l i)).1 then (1 : ZMod 3) else 0) = 1
      split <;> simp
    · change x + d ∈ A
      have eq : ev p (v + dir e) = x + d := by
        change x - pull l v + (pull l v + d) = _
        rw [← add_assoc, sub_add_cancel]
      rwa [eq] at h₁
    · change x + 2 • d ∈ A
      have eq : ev p (v + 2 • dir e) = x + 2 • d := by
        change x - pull l v + (pull l v + 2 • d) = _
        rw [← add_assoc, sub_add_cancel]
      rwa [eq] at h₂
  refine mem_image.mpr ⟨(v,e,(fun j => (e (l j)).2),x,d), ?_, ?_⟩
  · simp only [mem_product, mem_univ, true_and, hpair]
  · exact congrArg (fun l' => (v,l',x)) (recover l e)

end GreenSampling
open GreenSampling

theorem OMA.solution : OMA.R_Green17_green_17_parts_ii_R2.H2 := by
  classical
  intro n k hk A
  let _ : NeZero k := ⟨hk.ne'⟩
  -- The largest surviving fiber is at least the average surviving size.
  obtain ⟨p, _, hp⟩ := exists_max_image (univ : Finset (L n k × X n))
    (fun p => (keep A p).card) univ_nonempty
  let B := keep A p
  refine ⟨B, free A p, ?_⟩
  have good := card_biUnion_le_card_mul (univ : Finset (L n k × X n))
    (fun p => saved A p) B.card (fun q hq => card_image_le.trans (hp q hq))
  have bad : (missed A k).card ≤ Fintype.card (V k) *
      (Fintype.card (Equiv.Perm (I k)) * (Fintype.card (Fin n → Fin k) *
      (numRestrictedAPs A + A.card))) := by
    unfold missed
    refine card_image_le.trans ?_
    simp only [card_product,card_univ]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pairs_bound A)))
  have h := (card_le_card (cover A k)).trans
    ((card_union_le _ _).trans (Nat.add_le_add good bad))
  simp only [card_product,card_univ,Fintype.card_prod,V,L,X,I,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,ZMod.card] at h
  have h' : (3 : ℝ)^(2*k) * ((2*(k:ℝ))^n * A.card) ≤
      ((2*(k:ℝ))^n * 3^n) * B.card +
      3^(2*k) * ((Fintype.card (Equiv.Perm (I k)) : ℝ) *
        ((k:ℝ)^n * ((numRestrictedAPs A : ℝ) + A.card))) := by
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show 0 < (3 : ℝ)^(2*k) * 6^n * (k:ℝ)^n by positivity)
  calc
    _ = (3 : ℝ)^(2*k) * ((2*(k:ℝ))^n * A.card) := by
      rw [show (6:ℝ) = 2*3 by norm_num, mul_pow, mul_pow]
      field_simp
    _ ≤ _ := h'
    _ = _ := by
      rw [show (6:ℝ) = 2*3 by norm_num]
      simp only [mul_pow]
      field_simp


