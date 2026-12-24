import OMAStatements.S_mo_379806

/-!
A counterexample using two copies of the closure of the braid
  σ₂⁻³ σ₁ σ₂⁻¹ σ₁ σ₂⁻² σ₁².
The diagrams are connected sums, differing by reflection of the second factor
in the drawing plane (preserving which strand passes over). We count maps
from the two groups to the same finite group. The unequal counts rely on the
*orientation* of the common meridian when amalgamating the two factors.
-/

namespace DowkerPair

open OMA.S_mo_379806

def partner : Equiv.Perm (Fin 20) where
  toFun := ![3, 4, 6, 7, 8, 1, 9, 2, 0, 5, 13, 14, 16, 17, 18, 11, 19, 12, 10, 15]
  invFun := ![8, 5, 7, 0, 1, 9, 2, 3, 4, 6, 18, 15, 17, 10, 11, 19, 12, 13, 14, 16]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

/-- The parameter reflects only the second summand. All even visits pass under. -/
def diagram (m : Bool) : Diagram 20 where
  evenPartner := partner
  evenUnder := fun _ => true
  oddOutToEvenOutCCW := ![true, false, false, false, true, false, true, false, false, true, !m, m, m, m, !m, m, !m, m, m, !m]

section Faces

private theorem cycle_label {A : Type} (p : Equiv.Perm A)
    (L : A → Fin 22) (h : ∀ a, L (p a) = L a) {x y : A}
    (c : p.SameCycle x y) : L x = L y := by
  have pos (i : ℕ) (u : A) : L ((p ^ i) u) = L u := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
  obtain ⟨i, rfl⟩ := c
  obtain ⟨k, rfl | rfl⟩ := i.eq_nat_or_neg
  · rw [zpow_natCast, pos]
  · rw [zpow_neg, zpow_natCast, ← pos k (((p ^ k)⁻¹) x)]
    simp

private theorem faces_by_table {A : Type} (p : Equiv.Perm A)
    (L : A → Fin 22) (R : Fin 22 → A)
    (hr : ∀ i, L (R i) = i) (hl : ∀ a, L (p a) = L a)
    (hc : ∀ a, ∃ i : Fin 10, (p ^ i.val) (R (L a)) = a) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p)) = 22 := by
  let e : Quotient (Equiv.Perm.SameCycle.setoid p) ≃ Fin 22 := {
    toFun := Quotient.lift L (fun _ _ => cycle_label p L hl)
    invFun := fun i => Quotient.mk _ (R i)
    left_inv := by
      intro q
      induction q using Quotient.inductionOn with
      | _ a =>
        apply Quotient.sound
        change p.SameCycle (R (L a)) a
        obtain ⟨i, hi⟩ := hc a
        exact (Equiv.Perm.sameCycle_pow_right.mpr
          (Equiv.Perm.SameCycle.refl p (R (L a))) |>.trans
          (Eq.sameCycle hi p))
    right_inv := hr }
  exact (Nat.card_congr e).trans (Nat.card_fin 22)

private def lbl (m : Bool) (d : Dart 20) : Fin 22 :=
  let v : Fin 80 → Fin 22 :=
    if m then
      ![0, 1, 2, 3, 4, 5, 6, 3, 7, 8, 9, 3, 10, 1, 9, 2, 0, 4, 6, 3, 5, 7, 6, 11, 0, 7, 9, 3, 8, 10, 9, 3, 1, 4, 2, 6, 0, 7, 11, 9, 0, 12, 13, 14, 15, 16, 17, 18, 15, 0, 19, 20, 15, 0, 13, 9, 12, 16, 14, 17, 15, 16, 18, 9, 21, 0, 18, 19, 15, 0, 20, 13, 15, 12, 14, 9, 16, 21, 18, 9]
    else
      ![0, 1, 2, 3, 4, 5, 6, 3, 7, 8, 9, 3, 10, 1, 9, 2, 0, 4, 6, 3, 5, 7, 6, 11, 0, 7, 9, 3, 8, 10, 9, 3, 1, 4, 2, 6, 0, 7, 11, 9, 0, 12, 13, 14, 15, 16, 17, 14, 18, 19, 9, 14, 20, 12, 9, 13, 0, 15, 17, 14, 16, 18, 17, 21, 0, 18, 9, 14, 19, 20, 9, 14, 12, 15, 13, 17, 0, 18, 21, 9]
  v ⟨4 * d.1.1.val + 2 * d.1.2.toNat + d.2.toNat, by
    have := d.1.1.isLt
    have := Bool.toNat_le d.1.2
    have := Bool.toNat_le d.2
    omega⟩

private def rep (m : Bool) : Fin 22 → Dart 20 :=
  if m then
    ![((0, false), false), ((0, false), true), ((0, true), false), ((0, true), true), ((1, false), false), ((1, false), true), ((1, true), false), ((2, false), false), ((2, false), true), ((2, true), false), ((3, false), false), ((5, true), true), ((10, false), true), ((10, true), false), ((10, true), true), ((11, false), false), ((11, false), true), ((11, true), false), ((11, true), true), ((12, true), false), ((12, true), true), ((16, false), false)]
  else
    ![((0, false), false), ((0, false), true), ((0, true), false), ((0, true), true), ((1, false), false), ((1, false), true), ((1, true), false), ((2, false), false), ((2, false), true), ((2, true), false), ((3, false), false), ((5, true), true), ((10, false), true), ((10, true), false), ((10, true), true), ((11, false), false), ((11, false), true), ((11, true), false), ((12, false), false), ((12, false), true), ((13, false), false), ((15, true), true)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem planar (m : Bool) : (diagram m).IsPlanar := by
  right
  apply faces_by_table _ (lbl m) (rep m)
  · cases m <;> decide +kernel
  · cases m <;> decide +kernel
  · cases m <;> decide +kernel

end Faces

section Wiring

/-- Each row records over-arc, incoming and outgoing under-arcs, and whether
the conjugating meridian has exponent +1. Rows are indexed by the underpass. -/
private def wiring (m : Bool) : Fin 20 → Fin 20 × Fin 20 × Fin 20 × Bool :=
  ![(8, 0, 1, false), (5, 1, 2, false), (7, 2, 3, false), (0, 3, 4, true), (1, 4, 5, false),
    (9, 5, 6, true), (2, 6, 7, false), (3, 7, 8, false), (4, 8, 9, true), (6, 9, 10, true),
    (18, 10, 11, m), (15, 11, 12, m), (17, 12, 13, m), (10, 13, 14, !m), (11, 14, 15, m),
    (19, 15, 16, !m), (12, 16, 17, m), (13, 17, 18, m), (14, 18, 19, !m), (16, 19, 0, !m)]

private def readWire (d : Diagram 20) (i : Fin 20) :
    Fin 20 × Fin 20 × Fin 20 × Bool :=
  let under := visitIndex (d.visit i (d.evenUnder i))
  let overCut := visitIndex (d.visit i (!d.evenUnder i))
  (d.arc overCut, d.arc under, d.arc (under + 1), d.oddOutToEvenOutCCW i == d.evenUnder i)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem wiring_ok : ∀ (m : Bool) (i : Fin 20),
    readWire (diagram m) (partner.symm i) = wiring m i := by
  decide +kernel

variable {G : Type} [Group G]

def turn (s : Bool) (a b : G) : G :=
  let g := if s then a else a⁻¹
  g * b * g⁻¹

def orient (m : Bool) (a : G) : G := if m then a⁻¹ else a

theorem orient_twice (m : Bool) (a : G) : orient m (orient m a) = a := by
  cases m <;> simp [orient]

private theorem orient_turn (m s : Bool) (a b c : G) :
    orient m c = turn s (orient m a) (orient m b) ↔
    c = turn (if s then !m else m) a b := by
  have inv (u v : G) : u⁻¹ = v ↔ u = v⁻¹ := by
    constructor <;> intro h
    · rw [← h, inv_inv]
    · rw [h, inv_inv]
  cases m <;> cases s <;> simp [orient, turn, inv, mul_assoc]

/-- Open up the first strand in a single copy. Arc 0 is x, arcs 1–9 are a,
and arc 10 is y. -/
def Half (x y : G) (a : Fin 9 → G) : Prop :=
  a 0 = turn false (a 7) x ∧
  a 1 = turn false (a 4) (a 0) ∧
  a 2 = turn false (a 6) (a 1) ∧
  a 3 = turn true x (a 2) ∧
  a 4 = turn false (a 0) (a 3) ∧
  a 5 = turn true (a 8) (a 4) ∧
  a 6 = turn false (a 1) (a 5) ∧
  a 7 = turn false (a 2) (a 6) ∧
  a 8 = turn true (a 3) (a 7) ∧
  y = turn true (a 5) (a 8)

private def first (f : Fin 20 → G) : Fin 9 → G :=
  fun i => f ⟨i.val + 1, by omega⟩

private def second (m : Bool) (f : Fin 20 → G) : Fin 9 → G :=
  fun i => orient m (f ⟨i.val + 11, by omega⟩)

private def wireHolds (f : Fin 20 → G)
    (w : Fin 20 × Fin 20 × Fin 20 × Bool) : Prop :=
  f w.2.2.1 = turn w.2.2.2 (f w.1) (f w.2.1)

private theorem read_ok (d : Diagram 20) (f : Fin 20 → G) (i : Fin 20) :
    FreeGroup.lift f (d.wirtingerRelator i) = 1 ↔ wireHolds f (readWire d i) := by
  simp only [Diagram.wirtingerRelator, map_mul, map_inv, apply_ite (FreeGroup.lift f),
    FreeGroup.lift_apply_of, mul_inv_eq_one]
  exact eq_comm

private def Rel (m : Bool) (f : Fin 20 → G) : Prop :=
  ∀ r ∈ Set.range (diagram m).wirtingerRelator, FreeGroup.lift f r = 1

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private theorem rel_iff (m : Bool) (f : Fin 20 → G) :
    Rel m f ↔
      Half (f 0) (f 10) (first f) ∧
      Half (orient m (f 10)) (orient m (f 0)) (second m f) := by
  unfold Rel
  rw [Set.forall_mem_range, Equiv.forall_congr_left partner]
  simp only [read_ok, wiring_ok, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  simp only [Half, second, orient_turn, and_assoc]
  rfl

end Wiring

section Splitting

variable {G : Type} [Group G]

/-- At each braid crossing the ordered product is preserved. In particular
one cannot return from a summand with the meridian changed. -/
theorem ends_equal {x y : G} {a : Fin 9 → G} (h : Half x y a) : x = y := by
  have neg {u v w : G} (h : w = turn false u v) : v * u = u * w := by
    rw [h]; simp [turn, mul_assoc]
  have pos {u v w : G} (h : w = turn true u v) : u * v = w * u := by
    rw [h]; simp [turn]
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  suffices x * (a 5 * a 1) = y * (a 5 * a 1) from mul_right_cancel this
  calc
    x * (a 5 * a 1) = x * (a 1 * a 6) := by rw [neg h6]
    _ = x * (a 6 * a 2) := by rw [neg h2]
    _ = x * (a 2 * a 7) := by rw [neg h7]
    _ = a 3 * (x * a 7) := by rw [← mul_assoc, pos h3, mul_assoc]
    _ = a 3 * (a 7 * a 0) := by rw [neg h0]
    _ = a 8 * (a 3 * a 0) := by rw [← mul_assoc, pos h8, mul_assoc]
    _ = a 8 * (a 0 * a 4) := by rw [neg h4]
    _ = a 8 * (a 4 * a 1) := by rw [neg h1]
    _ = a 5 * (a 8 * a 1) := by rw [← mul_assoc, pos h5, mul_assoc]
    _ = y * (a 5 * a 1) := by rw [← mul_assoc, pos h9, mul_assoc]

abbrev Col (x : G) := {a : Fin 9 → G // Half x x a}

abbrev Sums (m : Bool) (G : Type) [Group G] :=
  Σ x : G, Col x × Col (orient m x)

private def pack (m : Bool) (x : G) (a b : Fin 9 → G) : Fin 20 → G :=
  ![x, a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, x,
    orient m (b 0), orient m (b 1), orient m (b 2), orient m (b 3),
    orient m (b 4), orient m (b 5), orient m (b 6), orient m (b 7), orient m (b 8)]

private theorem first_pack (m : Bool) (x : G) (a b : Fin 9 → G) :
    first (pack m x a b) = a := by
  funext i; fin_cases i <;> rfl

private theorem second_pack (m : Bool) (x : G) (a b : Fin 9 → G) :
    second m (pack m x a b) = b := by
  funext i; fin_cases i <;> exact orient_twice m _

private theorem pack_eq (m : Bool) (f : Fin 20 → G) (hf : f 0 = f 10) :
    pack m (f 0) (first f) (second m f) = f := by
  funext i
  fin_cases i <;> first | rfl | exact hf | exact orient_twice m _

private def sumMap (m : Bool) : Sums m G → {f : Fin 20 → G // Rel m f}
  | ⟨x, ⟨a, ha⟩, ⟨b, hb⟩⟩ =>
    ⟨pack m x a b, by
      rw [rel_iff, first_pack, second_pack]
      exact ⟨ha, hb⟩⟩

private def splitMap (m : Bool) : {f : Fin 20 → G // Rel m f} → Sums m G
  | ⟨f, hf⟩ =>
    let h := (rel_iff m f).mp hf
    let e := ends_equal h.1
    ⟨f 0, ⟨first f, by simpa only [e] using h.1⟩,
      ⟨second m f, by simpa only [e] using h.2⟩⟩

private def splitEquiv (m : Bool) : {f : Fin 20 → G // Rel m f} ≃ Sums m G where
  toFun := splitMap m
  invFun := sumMap m
  left_inv := by
    rintro ⟨f,hf⟩
    apply Subtype.ext
    exact pack_eq m f (ends_equal ((rel_iff m f).mp hf).1)
  right_inv := by
    rintro ⟨x,⟨a,ha⟩,⟨b,hb⟩⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact Prod.ext (Subtype.ext (first_pack m x a b)) (Subtype.ext (second_pack m x a b))

private def homEquiv (m : Bool) :
    ((diagram m).knotGroup →* G) ≃ {f : Fin 20 → G // Rel m f} where
  toFun φ := ⟨fun i => φ (PresentedGroup.of i), by
    intro r hr
    have e : FreeGroup.lift (fun i => φ (PresentedGroup.of i)) =
        φ.comp (PresentedGroup.mk (Set.range (diagram m).wirtingerRelator)) := by
      ext i
      rw [FreeGroup.lift_apply_of]
      rfl
    erw [e, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]⟩
  invFun f := PresentedGroup.toGroup f.property
  left_inv := by
    intro φ
    apply PresentedGroup.ext
    intro i
    exact PresentedGroup.toGroup.of _
  right_inv := by
    intro f
    apply Subtype.ext
    funext i
    exact PresentedGroup.toGroup.of _

end Splitting

section Counting

variable {G : Type} [Group G]

noncomputable def countCol (x : G) : ℤ := Nat.card (Col x)

private theorem count_hom (m : Bool) (G : Type) [Group G] [Fintype G] :
    (Nat.card ((diagram m).knotGroup →* G) : ℤ) =
      ∑ x : G, countCol x * countCol (orient m x) := by
  rw [Nat.card_congr ((homEquiv m).trans (splitEquiv m))]
  unfold Sums
  rw [Nat.card_sigma]
  simp only [Nat.card_prod, Nat.cast_sum, Nat.cast_mul, countCol]

private theorem balanced [Fintype G] (f : G → ℤ)
    (h : ∑ x, f x * f x = ∑ x, f x * f x⁻¹) (x : G) : f x = f x⁻¹ := by
  have invsum : ∑ y, f y⁻¹ * f y⁻¹ = ∑ y, f y * f y :=
    Equiv.sum_comp (Equiv.inv G) (fun y => f y * f y)
  have ss : ∑ y, (f y - f y⁻¹)^2 = 0 := by
    calc
      _ = ∑ y, (f y * f y + f y⁻¹ * f y⁻¹ - 2 * (f y * f y⁻¹)) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, invsum, h]
        ring
  have van := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => sq_nonneg (f y - f y⁻¹))).mp ss x (Finset.mem_univ _)
  nlinarith

/-- An abstract group isomorphism, with no marking at all, would force a
symmetry between the counts at each meridian and its inverse. -/
theorem symmetry [Fintype G] (x : G)
    (e : (diagram false).knotGroup ≃* (diagram true).knotGroup) :
    countCol x = countCol x⁻¹ := by
  let E : ((diagram false).knotGroup →* G) ≃ ((diagram true).knotGroup →* G) := {
    toFun := fun f => f.comp e.symm.toMonoidHom
    invFun := fun f => f.comp e.toMonoidHom
    left_inv := by intro f; apply MonoidHom.ext; intro z; simp
    right_inv := by intro f; apply MonoidHom.ext; intro z; simp }
  have eq : (Nat.card ((diagram false).knotGroup →* G) : ℤ) =
      (Nat.card ((diagram true).knotGroup →* G) : ℤ) :=
    congrArg (fun t : ℕ => (t : ℤ)) (Nat.card_congr E)
  rw [count_hom, count_hom] at eq
  exact balanced countCol eq x

end Counting

section Witness

/-!
The following 28 permutations are the affine conjugates of Frobenius on
the eight-element field. The order-28 quandle in Clark, Elhamdadi, Saito,
Yeatman (arXiv:1312.3307, Table B.2, T7) motivated this choice. We need
no field calculations or identifications: we check the permutations and
their conjugation table directly and take the normalizer of the set.
Rows are packed in base 8 and base 28 respectively, lowest digit first.
-/

abbrev Q := Fin 28

private def actionRow : Q → ℕ :=
  ![7072520, 13824720, 12130776, 15521184, 8863400, 4073328, 5622904,
    16146585, 13125609, 1750329, 10212930, 15744330, 2281370, 12534795,
    3701411, 15370355, 8297604, 1406860, 16359980, 5902029, 14882581,
    1032885, 15026886, 9347534, 11568830, 12703887, 7913815, 4646439]

private def act (i : Q) (t : Fin 8) : Fin 8 :=
  ⟨actionRow i / 8 ^ t.val % 8, Nat.mod_lt _ (by decide)⟩

private def conjRow : Q → ℕ :=
  ![18368712440954350634680457767673054214996, 28193970315802228662212790699245884625664,
    25693846310582891602355649683781659879253, 30775746975711611976982507274779851674262,
    22051106953410730538035595544404594617017, 9781188630525094118876232622245764855514,
    12362689837800124894922465655722057839263, 7519579370414777429891461215430217883693,
    6830400836221692778512248690798425768167, 19397453134424064638270711345220638733759,
    24056794119675476859837860645232249867624, 2740971668115842465371081474263150948633,
    18026317661531615401578636453751946186712, 17503118656579815690281659266388205375145,
    1977346061930427376684091351554518244596, 14403740845497176083174712007440398147710,
    11125767874160069058650045347739853295542, 29073886100603228673507943822262549988249,
    20717514346533071799436885756452204867852, 26154238208331300763673713164871635560439,
    11869854071424852433480118694543423961692, 13382197122515383437971537393784052481565,
    19498920576895059594111187217098636405050, 2215244086776594847869842637145790234415,
    20389617159155422415529612489411313261446, 9551340472504956606705199886976762352107,
    1123474974410554799915036921239532473947, 32774379198381986051567507696186113584810]

private def op (i j : Q) : Q :=
  ⟨conjRow i / 28 ^ j.val % 28, Nat.mod_lt _ (by decide)⟩

private theorem cube : ∀ (i : Q) (t : Fin 8), act i (act i (act i t)) = t := by
  decide +kernel

private def perm (i : Q) : Equiv.Perm (Fin 8) where
  toFun := act i
  invFun := fun t => act i (act i t)
  left_inv := cube i
  right_inv := cube i

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem table :
    ∀ i j : Q, ∀ t : Fin 8, act i (act j t) = act (op i j) (act i t) := by
  decide +kernel

private theorem perm_turn (i j : Q) :
    perm i * perm j * (perm i)⁻¹ = perm (op i j) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Equiv.ext
  intro t
  exact table i j t

abbrev target := Subgroup.normalizer (Set.range perm)
abbrev H := ↥target

def q (i : Q) : H :=
  ⟨perm i, by
    apply Subgroup.mem_normalizer_fintype
    rintro _ ⟨j,rfl⟩
    exact ⟨op i j, (perm_turn i j).symm⟩⟩

private theorem q_injective : Function.Injective q := by
  have sep : ∀ i j : Q, act i 0 = act j 0 → act i 1 = act j 1 → i = j := by
    decide +kernel
  intro i j h
  exact sep i j (congrArg (fun a : H => a.val 0) h) (congrArg (fun a : H => a.val 1) h)

private theorem q_pos (i j : Q) : turn true (q i) (q j) = q (op i j) := by
  apply Subtype.ext
  exact perm_turn i j

private theorem q_neg (i j : Q) : turn false (q i) (q j) = q (op i (op i j)) := by
  have back : ∀ i j : Q, op i (op i (op i j)) = j := by decide +kernel
  have e := q_pos i (op i (op i j))
  rw [back] at e
  rw [← e]
  simp [turn, mul_assoc]

def cross (s : Bool) (i j : Q) : Q :=
  if s then op i j else op i (op i j)

def colour (b : Bool) (i : Q) : H := orient b (q i)

private theorem colour_injective (b : Bool) : Function.Injective (colour b) := by
  intro i j h
  exact q_injective (by simpa only [colour, orient_twice] using congrArg (orient b) h)

private theorem colour_turn (b s : Bool) (i j : Q) :
    turn s (colour b i) (colour b j) =
      colour b (cross (if s then !b else b) i j) := by
  symm
  apply (orient_turn b s (q i) (q j) _).mpr
  cases b <;> cases s <;> first | exact (q_pos i j).symm | exact (q_neg i j).symm

/-- All arc colours lie in the same oriented set, since conjugation by
*any* element of the target preserves it. -/
private theorem closedUnderTurn (b s : Bool) (h : H) (i : Q) :
    ∃ j, colour b j = turn s h (colour b i) := by
  let g : H := if s then h else h⁻¹
  obtain ⟨j,hj⟩ := ((Subgroup.mem_set_normalizer_iff.mp g.property) (perm i)).mp
    (Set.mem_range_self i)
  have he : q j = g * q i * g⁻¹ := Subtype.ext hj
  refine ⟨j, ?_⟩
  change orient b (q j) = g * orient b (q i) * g⁻¹
  rw [he]
  cases b <;> simp [orient, mul_assoc]

end Witness

section Calculation

private def step (b s : Bool) : Q → Q → Q := cross (if s then !b else b)

/-- With meridian 0 and two additional input colours, follow the three strands
down the braid. Seven crossings determine the seven remaining internal arcs. -/
private def tracks (b : Bool) (p : Q × Q) : Fin 9 → Q :=
  let a5 := p.1
  let a1 := p.2
  let a6 := step b false a1 a5
  let a2 := step b false a6 a1
  let a7 := step b false a2 a6
  let a3 := step b true 0 a2
  let a0 := step b false a7 0
  let a8 := step b true a3 a7
  let a4 := step b false a0 a3
  ![a0, a1, a2, a3, a4, a5, a6, a7, a8]

/-- The other three crossings impose the closure conditions. -/
private def good (b : Bool) (p : Q × Q) : Prop :=
  let a := tracks b p
  a 1 = step b false (a 4) (a 0) ∧
  a 5 = step b true (a 8) (a 4) ∧
  0 = step b true (a 5) (a 8)

private def paint (b : Bool) (p : Q × Q) : Fin 9 → H :=
  fun i => colour b (tracks b p i)

private theorem paint_ok (b : Bool) (p : Q × Q) :
    Half (colour b 0) (colour b 0) (paint b p) ↔ good b p := by
  simp only [Half, paint, colour_turn, (colour_injective b).eq_iff]
  constructor
  · rintro ⟨_,h1,_,_,_,h5,_,_,_,h9⟩
    exact ⟨h1,h5,h9⟩
  · rintro ⟨h1,h5,h9⟩
    exact ⟨rfl,h1,rfl,rfl,rfl,h5,rfl,rfl,rfl,h9⟩

private theorem nextColour (b s : Bool) (h : H) {u v : H}
    (hu : ∃ i, colour b i = u) (hv : v = turn s h u) :
    ∃ j, colour b j = v := by
  obtain ⟨i,rfl⟩ := hu
  rw [hv]
  exact closedUnderTurn b s h i

private theorem paint_all (b : Bool) (a : Fin 9 → H)
    (h : Half (colour b 0) (colour b 0) a) : ∃ p, paint b p = a := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := h
  have n0 := nextColour b _ _ ⟨0,rfl⟩ h0
  have n1 := nextColour b _ _ n0 h1
  have n2 := nextColour b _ _ n1 h2
  have n3 := nextColour b _ _ n2 h3
  have n4 := nextColour b _ _ n3 h4
  -- Follow the fifth crossing as well, to find the second input colour.
  have n5 := nextColour b _ _ n4 h5
  obtain ⟨i,hi⟩ := n5
  obtain ⟨j,hj⟩ := n1
  let p := (i,j)
  let w := paint b p
  have v1 : a 1 = w 1 := hj.symm
  have v5 : a 5 = w 5 := hi.symm
  have v6 : a 6 = w 6 := by rw [h6,v1,v5]; exact colour_turn b false _ _
  have v2 : a 2 = w 2 := by rw [h2,v6,v1]; exact colour_turn b false _ _
  have v7 : a 7 = w 7 := by rw [h7,v2,v6]; exact colour_turn b false _ _
  have v3 : a 3 = w 3 := by rw [h3,v2]; exact colour_turn b true _ _
  have v0 : a 0 = w 0 := by rw [h0,v7]; exact colour_turn b false _ _
  have v8 : a 8 = w 8 := by rw [h8,v3,v7]; exact colour_turn b true _ _
  have v4 : a 4 = w 4 := by rw [h4,v0,v3]; exact colour_turn b false _ _
  refine ⟨p, Eq.symm ?_⟩
  funext k
  fin_cases k
  · exact v0
  · exact v1
  · exact v2
  · exact v3
  · exact v4
  · exact v5
  · exact v6
  · exact v7
  · exact v8

private theorem counts (b : Bool) :
    countCol (colour b 0) = Nat.card {p : Q × Q // good b p} := by
  let f : {p : Q × Q // good b p} → Col (colour b 0) :=
    fun p => ⟨paint b p.val, (paint_ok b p.val).mpr p.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro p p' h
      apply Subtype.ext
      exact Prod.ext (colour_injective b (congrArg (fun z => z.val 5) h))
        (colour_injective b (congrArg (fun z => z.val 1) h))
    · rintro ⟨a,ha⟩
      obtain ⟨p,rfl⟩ := paint_all b a ha
      exact ⟨⟨p, (paint_ok b p).mp ha⟩, rfl⟩
  exact congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_congr (Equiv.ofBijective f bij).symm)

private instance (b : Bool) : DecidablePred (good b) := fun p => by
  unfold good
  infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem direct_count : Nat.card {p : Q × Q // good false p} = 28 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem inverse_count : Nat.card {p : Q × Q // good true p} = 16 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

theorem distinct : ¬ Nonempty ((diagram false).knotGroup ≃* (diagram true).knotGroup) := by
  let _ : Fintype H := Fintype.ofFinite H
  rintro ⟨e⟩
  have contradiction : countCol (colour false 0) = countCol (colour true 0) :=
    symmetry (q 0) e
  rw [counts, counts, direct_count, inverse_count] at contradiction
  norm_num at contradiction

theorem codes : (diagram false).code = (diagram true).code := by
  simp only [Diagram.code, diagram]

end Calculation

end DowkerPair

open DowkerPair

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379806.main) := by
  intro h
  exact distinct (h (diagram false) (diagram true) (planar false) (planar true) codes)
