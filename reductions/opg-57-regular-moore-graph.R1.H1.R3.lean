import OMAReductions.R_opg_57_regular_moore_graph_R1

/-!
Delete one branch of the depth-two tree at a root. The remaining leaves
form a permutation lift on 56 fibres. The missing branch is recoverable
from a low-rank matrix. A direct edge and each common neighbour consume
one unit of the budget between two different fibres.

The spectral search uses the eigenvalues 7 and -8. On the fibre-constant
subspace the lift acts by the all-ones matrix minus the identity. On the
orthogonal complement the defect operator is 56I - A - A². Thus the
multiplicity threshold leaves room for only 55 transverse dimensions
and the constant line in its image. The identity block in any one fibre
then gives a basis. The reconstruction below uses the resulting row
expansion without assuming any restrictions on short cycles of the lift.
-/

namespace OMA.R_opg_57_regular_moore_graph_R1_H1_R3

open Finset
open scoped Classical

private abbrev I := Fin 56
private abbrev V := I × I
private abbrev Family := I → I → I → I

private def Reciprocal (p : Family) : Prop :=
  ∀ i j a, i ≠ j → p j i (p i j a) = a

private abbrev R (p : Family) (x y : V) : Prop :=
  x.1 ≠ y.1 ∧ p x.1 y.1 x.2 = y.2

private noncomputable def A (p : Family) : Matrix V V ℚ :=
  Matrix.of fun x y => if R p x y then 1 else 0

private noncomputable def mult (p : Family) (r : ℚ) :=
  Module.finrank ℚ (Module.End.eigenspace (A p).mulVecLin r)

private noncomputable def common (p : Family) (x y : V) : Finset V :=
  univ.filter fun z => R p x z ∧ R p y z

private noncomputable def D (p : Family) (x y : V) : ℚ :=
  if x.1 = y.1 then (if x.2 = y.2 then 1 else 0)
  else 1 - (if R p x y then 1 else 0) - ((common p x y).card : ℚ)

/-- Find a symmetric permutation lift with the specified spectral mass. -/
def H1 : Prop :=
  ∃ p : Fin 56 → Fin 56 → Fin 56 → Fin 56,
    (∀ i j a, i ≠ j → p j i (p i j a) = a) ∧
    let R := fun x y : Fin 56 × Fin 56 => x.1 ≠ y.1 ∧ p x.1 y.1 x.2 = y.2
    let A := Matrix.of fun x y => if R x y then (1 : ℚ) else 0
    let m := fun r : ℚ => Module.finrank ℚ (Module.End.eigenspace A.mulVecLin r)
    3025 ≤ m 7 + m (-8)

/-- Spectral compression to the rows of the zeroth fibre. -/
def H2 : Prop :=
  ∀ p : Fin 56 → Fin 56 → Fin 56 → Fin 56,
    (∀ i j a, i ≠ j → p j i (p i j a) = a) →
    let R := fun x y : Fin 56 × Fin 56 => x.1 ≠ y.1 ∧ p x.1 y.1 x.2 = y.2
    let A := Matrix.of fun x y => if R x y then (1 : ℚ) else 0
    let m := fun r : ℚ => Module.finrank ℚ (Module.End.eigenspace A.mulVecLin r)
    let D := fun x y : Fin 56 × Fin 56 =>
      if x.1 = y.1 then (if x.2 = y.2 then (1 : ℚ) else 0)
      else 1 - A x y - ((univ.filter fun z => R x z ∧ R y z).card : ℚ)
    3025 ≤ m 7 + m (-8) →
      ∀ x, ∃ w : Fin 56 → ℚ, ∀ y, D x y = ∑ c, w c * D (0,c) y

variable {p : Family}

private lemma rev (hp : Reciprocal p) {x y : V} (h : R p x y) : R p y x :=
  ⟨h.1.symm, by rw [← h.2, hp _ _ _ h.1]⟩

private lemma dsymm (hp : Reciprocal p) (x y : V) : D p x y = D p y x := by
  have hc : common p x y = common p y x := by ext; simp [common, and_comm]
  have hr : R p x y ↔ R p y x := ⟨rev hp, rev hp⟩
  unfold D
  simp only [hc, hr, eq_comm]

set_option maxRecDepth 4096 in
/-- Among the 56 destinations at least one is missed by the 55 routes. -/
private lemma missed (hp : Reciprocal p) (x : V) : ∃ a : I, D p x (0,a) = 1 := by
  by_cases hx : x.1 = 0
  · exact ⟨x.2, by simp [D, hx]⟩
  let f := fun k : I => if k = 0 then p x.1 0 x.2 else p k 0 (p x.1 k x.2)
  have hlt : ((univ.erase x.1).image f).card < (univ : Finset I).card := by
    exact lt_of_le_of_lt card_image_le (card_erase_lt_of_mem (mem_univ _))
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hn : ¬ R p x (0,a) := fun h =>
    ha (mem_image.mpr ⟨0, mem_erase.mpr ⟨Ne.symm hx, mem_univ _⟩, by simpa [f] using h.2⟩)
  have hc : common p x (0,a) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    simp only [common, mem_filter] at hz
    obtain ⟨_, h, g⟩ := hz
    have t := rev hp g
    apply ha
    refine mem_image.mpr ⟨z.1, mem_erase.mpr ⟨h.1.symm, mem_univ _⟩, ?_⟩
    exact (if_neg (show z.1 ≠ 0 from t.1)).trans (by rw [h.2]; exact t.2)
  exact ⟨a, by simp [D, hx, hn, hc]⟩

set_option maxRecDepth 4096 in
private lemma labels (hp : Reciprocal p) (hm : 3025 ≤ mult p 7 + mult p (-8)) (hs : H2) :
    ∃ f : V → I, ∀ x y, D p x y = if f x = f y then 1 else 0 := by
  choose f hf using missed hp
  have copy (x y : V) : D p x y = D p (0, f x) y := by
    obtain ⟨w, hw⟩ : ∃ w : I → ℚ, ∀ z, D p x z = ∑ c, w c * D p (0,c) z :=
      hs p hp hm x
    have val (a : I) : D p x (0,a) = w a := by
      rw [hw]
      have h (c : I) : D p (0,c) (0,a) = if c = a then 1 else 0 := by simp [D]
      simp_rw [h]
      simp [mul_ite]
    have hsq : ∑ c, w c * w c = 1 := by
      refine Eq.trans (b := D p x x) ?_ (by simp [D])
      conv => rhs; rw [hw]
      exact sum_congr rfl fun c _ => by rw [dsymm hp (0,c), val]
    have wf := (val (f x)).symm.trans (hf x)
    have hz : ∑ c ∈ univ.erase (f x), w c * w c = 0 := by
      have h := add_sum_erase univ (fun c => w c * w c) (mem_univ (f x))
      rw [hsq, wf] at h
      linarith
    have hzero := (sum_eq_zero_iff_of_nonneg
      (fun c (_ : c ∈ univ.erase (f x)) => mul_self_nonneg (w c))).mp hz
    rw [hw, sum_eq_single_of_mem (f x) (mem_univ _) _, wf, one_mul]
    intro c hc hne
    have h := hzero c (mem_erase.mpr ⟨hne, hc⟩)
    rw [mul_self_eq_zero.mp h, zero_mul]
  refine ⟨f, fun x y => ?_⟩
  rw [copy x y, dsymm hp, copy y]
  simp [D, eq_comm]

private abbrev J := Option I

private inductive Node
  | root
  | hub (i : J)
  | tip (i : J) (a : I)
  deriving Fintype


private def Fits (p : Family) (f : V → I) : Prop :=
  ∀ x y, D p x y = if f x = f y then 1 else 0

variable {f : V → I}

private lemma inj (hf : Fits p f) (i : I) : Function.Injective (fun a => f (i,a)) := by
  intro a b h
  by_contra hn
  change f (i,a) = f (i,b) at h
  simpa [D, h, hn] using hf (i,a) (i,b)

private lemma avoid (hf : Fits p f) {x y : V} (h : R p x y) : f x ≠ f y := by
  intro he
  have t := hf x y
  rw [D, if_neg h.1, if_pos h, if_pos he] at t
  linarith [Nat.cast_nonneg (α := ℚ) (common p x y).card]

set_option maxRecDepth 4096 in
private lemma two (hp : Reciprocal p) (hf : Fits p f) {x y z : V}
    (h : x ≠ y) (a : R p x z) (b : R p y z) :
    f x ≠ f y ∧ ¬ R p x y ∧ ∀ w, R p x w → R p y w → z = w := by
  have he : x.1 ≠ y.1 := by
    intro hxy
    have u := (rev hp a).2
    rw [hxy, (rev hp b).2] at u
    exact h (Prod.ext hxy u.symm)
  have hz : z ∈ common p x y := by
    simp only [common, mem_filter, mem_univ]
    exact ⟨trivial, a, b⟩
  have hc : 1 ≤ ((common p x y).card : ℚ) := by
    exact_mod_cast (show 1 ≤ (common p x y).card from card_pos.mpr ⟨z, hz⟩)
  have ht := hf x y
  rw [D, if_neg he] at ht
  have key : f x ≠ f y ∧ ¬ R p x y ∧ ((common p x y).card : ℚ) ≤ 1 := by
    split_ifs at ht <;> first | exfalso; linarith | exact ⟨by assumption, by assumption, by linarith⟩
  refine ⟨key.1, key.2.1, fun w hw gw => ?_⟩
  have hcard : (common p x y).card ≤ 1 := by exact_mod_cast key.2.2
  apply card_le_one.mp hcard z hz w
  simp only [common, mem_filter, mem_univ]
  exact ⟨trivial, hw, gw⟩

private def L (p : Family) (f : V → I) : J → I → J → I → Prop
  | none, _, none, _ => False
  | none, a, some j, b => f (j,b) = a
  | some i, a, none, b => f (i,a) = b
  | some i, a, some j, b => R p (i,a) (j,b)

variable {i j k l : J} {a b c d : I}

private lemma flipL (hp : Reciprocal p) (h : L p f i a j b) : L p f j b i a := by
  cases i <;> cases j <;> first | exact h | exact rev hp h

private lemma diffL (h : L p f i a j b) : i ≠ j := by
  rintro rfl
  cases i with
  | none => exact h
  | some i => exact (show R p (i,a) (i,b) from h).1 rfl

private lemma uniqL (hf : Fits p f) (u : L p f i a j b) (v : L p f i a j c) : b = c := by
  cases i <;> cases j <;> simp only [L, R] at u v
  · exact inj hf _ (u.trans v.symm)
  · exact u.symm.trans v
  · exact u.2.symm.trans v.2

private lemma hasL (hf : Fits p f) (hne : i ≠ j) (a : I) : ∃ b, L p f i a j b := by
  cases i <;> cases j <;> simp only [L, R, ne_eq, Option.some.injEq] at *
  · contradiction
  · exact (Finite.injective_iff_surjective.mp (inj hf _)) a
  · exact ⟨_, rfl⟩
  · exact ⟨_, hne, rfl⟩

private lemma triL (hp : Reciprocal p) (hf : Fits p f)
    (u : L p f i a k c) (v : L p f j b k c) (t : L p f i a j b) : False := by
  have h := diffL t
  cases i <;> cases j <;> cases k <;> simp only [L, ne_eq, Option.some.injEq] at *
  · exact avoid hf v (t.trans u.symm)
  · exact avoid hf u (t.trans v.symm)
  · exact avoid hf t (u.trans v.symm)
  · exact (two hp hf (fun e => h (congrArg Prod.fst e)) u v).2.1 t

private lemma sqL (hp : Reciprocal p) (hf : Fits p f) (h : i ≠ j) (g : k ≠ l)
    (u : L p f i a k c) (v : L p f j b k c)
    (w : L p f i a l d) (t : L p f j b l d) : False := by
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp only [L, ne_eq, Option.some.injEq] at *
  all_goals try contradiction
  · exact (two hp hf (fun e => g (congrArg Prod.fst e)) (rev hp v) (rev hp t)).1 (u.trans w.symm)
  · exact (two hp hf (fun e => g (congrArg Prod.fst e)) (rev hp u) (rev hp w)).1 (v.trans t.symm)
  · exact (two hp hf (fun e => h (congrArg Prod.fst e)) w t).1 (u.trans v.symm)
  · exact (two hp hf (fun e => h (congrArg Prod.fst e)) u v).1 (w.trans t.symm)
  · exact g (congrArg Prod.fst ((two hp hf (fun e => h (congrArg Prod.fst e)) u v).2.2 _ w t))



open Node

private def E (p : Family) (f : V → I) : Node → Node → Prop
  | root, hub _ => True
  | hub _, root => True
  | hub i, tip j _ => i = j
  | tip i _, hub j => i = j
  | tip i a, tip j b => L p f i a j b
  | _, _ => False

private lemma symE (hp : Reciprocal p) {x y : Node} (h : E p f x y) : E p f y x := by
  cases x <;> cases y <;> simp only [E] at *
  all_goals first | trivial | exact Eq.symm h | exact flipL hp h

private lemma irE (x : Node) : ¬ E p f x x := by
  cases x <;> simp only [E, not_false_eq_true]
  exact fun h => diffL h rfl

private lemma triE (hp : Reciprocal p) (hf : Fits p f) (x y z : Node)
    (h : E p f x y) (g : E p f y z) (t : E p f z x) : False := by
  cases x <;> cases y <;> cases z <;> simp only [E] at *
  · exact diffL g (h.symm.trans t.symm)
  · exact diffL t (g.symm.trans h.symm)
  · exact diffL h (t.symm.trans g.symm)
  · exact triL hp hf (flipL hp t) g h

set_option maxHeartbeats 800000 in
private lemma sqE (hp : Reciprocal p) (hf : Fits p f) (x y z w : Node)
    (u : E p f x z) (v : E p f y z) (s : E p f x w) (t : E p f y w) :
    x = y ∨ z = w := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp only [E] at *
  all_goals try solve | grind only
  all_goals try solve | grind only [uniqL hf, flipL hp]
  rename_i i a j b k c l d
  by_cases h : i = j
  · subst j
    exact Or.inl (congrArg (tip i) (uniqL hf (flipL hp u) (flipL hp v)))
  by_cases g : k = l
  · subst l
    exact Or.inr (congrArg (tip k) (uniqL hf u s))
  exact (sqL hp hf h g u v s t).elim

private def idx : Node → Node → J
  | root, hub j => j
  | hub _, tip _ a => some a
  | tip i _, hub _ => i
  | tip _ _, tip j _ => j
  | _, _ => none

private lemma slots (hf : Fits p f) (x : Node) :
    Function.Bijective (fun y : {y // E p f x y} => idx x y.val) := by
  constructor
  · rintro ⟨y, hy⟩ ⟨z, hz⟩ h
    apply Subtype.ext
    change idx x y = idx x z at h
    change y = z
    cases x <;> cases y <;> cases z <;> simp only [E, idx] at *
    all_goals grind only [diffL, uniqL hf]
  · intro j
    cases x with
    | root => exact ⟨⟨hub j, trivial⟩, rfl⟩
    | hub i =>
      cases j with
      | none => exact ⟨⟨root, trivial⟩, rfl⟩
      | some a => exact ⟨⟨tip i a, rfl⟩, rfl⟩
    | tip i a =>
      by_cases h : i = j
      · exact ⟨⟨hub i, rfl⟩, h⟩
      obtain ⟨b, hb⟩ := hasL hf h a
      exact ⟨⟨tip j b, hb⟩, rfl⟩


set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_opg_57_regular_moore_graph_R1.H1 := by
  rintro ⟨p, hp, hm⟩ hs
  obtain ⟨f, hf⟩ := labels hp hm hs
  have size : Fintype.card Node = 3250 := by
    let enc : Node ≃ Option (J × J) :=
      { toFun := fun x => match x with
          | root => none
          | hub i => some (i, none)
          | tip i a => some (i, some a)
        invFun := fun x => match x with
          | none => root
          | some (i, none) => hub i
          | some (i, some a) => tip i a
        left_inv := by intro x; cases x <;> rfl
        right_inv := by rintro (_ | ⟨i, _ | a⟩) <;> rfl }
    rw [Fintype.card_congr enc]
    simp [J, I]
  let e : Fin 3250 ≃ Node := Fintype.equivOfCardEq (by rw [Fintype.card_fin, size])
  let G : SimpleGraph (Fin 3250) :=
    { Adj := fun x y => E p f (e x) (e y)
      symm := ⟨fun _ _ => symE hp⟩
      loopless := ⟨fun x => irE (e x)⟩ }
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x
    let h : {y // G.Adj x y} ≃ {z // E p f (e x) z} :=
      Equiv.subtypeEquiv e (fun _ => Iff.rfl)
    rw [Nat.card_congr (h.trans (Equiv.ofBijective _ (slots hf (e x)))), Nat.card_eq_fintype_card]
    simp [J, I]
  · intro x y z
    exact triE hp hf (e x) (e y) (e z)
  · intro x z y w u v s t
    exact (sqE hp hf (e x) (e y) (e z) (e w) u (symE hp v) (symE hp t) s).imp
      (fun h => e.injective h) (fun h => e.injective h)

end OMA.R_opg_57_regular_moore_graph_R1_H1_R3
