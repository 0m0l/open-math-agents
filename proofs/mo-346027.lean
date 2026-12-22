import OMAStatements.S_mo_346027
import Mathlib

open OMA.S_mo_346027

namespace OMA.P_mo_346027

open Finset

section Basic
variable (F : FinField)

theorem mul_zero' (x : F.Carrier) : F.mul x F.zero = F.zero := by
  have h1 := F.left_distrib x F.zero F.zero
  rw [F.zero_add] at h1
  have h2 := congrArg (F.add (F.neg (F.mul x F.zero))) h1
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2.symm

def ns : Nat → F.Carrier → F.Carrier
  | 0, _ => F.zero
  | n + 1, a => F.add (ns n a) a

def crInst : CommRing F.Carrier where
  add := F.add
  zero := F.zero
  neg := F.neg
  mul := F.mul
  one := F.one
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := fun a => by
    show F.add a F.zero = a
    rw [F.add_comm]; exact F.zero_add a
  add_comm := F.add_comm
  neg_add_cancel := F.add_left_neg
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := fun a => by
    show F.mul a F.one = a
    rw [F.mul_comm]; exact F.one_mul a
  left_distrib := F.left_distrib
  right_distrib := fun a b c => by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  zero_mul := fun a => by
    show F.mul F.zero a = F.zero
    rw [F.mul_comm]; exact mul_zero' F a
  mul_zero := mul_zero' F
  mul_comm := F.mul_comm
  nsmul := ns F
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun z a => match z with
    | Int.ofNat n => ns F n a
    | Int.negSucc n => F.neg (ns F (n + 1) a)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

instance instDecEqF : DecidableEq F.Carrier := F.decEq

instance instField : Field F.Carrier :=
  { crInst F with
    inv := fun x => if x = F.zero then F.zero else F.inv x
    mul_inv_cancel := fun a ha => by
      show F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
      have h' : ¬ (a = F.zero) := ha
      rw [if_neg h']
      exact F.mul_inv_cancel a h'
    inv_zero := by
      show (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
      rw [if_pos rfl]
    exists_pair_ne := ⟨F.zero, F.one, F.zero_ne_one⟩
    nnqsmul := _
    qsmul := _ }

@[simp] theorem add_eq (x y : F.Carrier) : F.add x y = x + y := rfl
@[simp] theorem mul_eq (x y : F.Carrier) : F.mul x y = x * y := rfl
@[simp] theorem neg_eq (x : F.Carrier) : F.neg x = -x := rfl
@[simp] theorem zero_eq : F.zero = 0 := rfl
@[simp] theorem one_eq : F.one = 1 := rfl

theorem inv_eq (x : F.Carrier) (h : x ≠ 0) : F.inv x = x⁻¹ := by
  show F.inv x = if x = F.zero then F.zero else F.inv x
  have h' : ¬ (x = F.zero) := h
  rw [if_neg h']

@[simp] theorem det2_eq (a b c d : F.Carrier) : det2 F a b c d = a * d - b * c := by
  simp [det2, sub_eq_add_neg]

theorem det_ne (g : GL2 F) : g.a * g.d - g.b * g.c ≠ 0 := by
  have := g.det_ne_zero
  simpa using this

theorem cp_eq (g : GL2 F) (l : F.Carrier) :
    charPolyEval F g l = l * l - (g.a + g.d) * l + (g.a * g.d - g.b * g.c) := by
  simp [charPolyEval]; ring

instance instFT : Fintype F.Carrier := ⟨⟨F.elems, F.elems_nodup⟩, F.elems_complete⟩

theorem card_F : Fintype.card F.Carrier = q F := rfl

instance instDecP1 : DecidableEq (P1 F) := p1DecEq F

theorem p1_nodup : (p1Elems F).Nodup := by
  unfold p1Elems
  refine List.nodup_cons.2 ⟨?_, F.elems_nodup.map (fun _ _ h => P1.pt.inj h)⟩
  simp

theorem p1_mem (L : P1 F) : L ∈ p1Elems F := by
  cases L with
  | pt u => simp [p1Elems, F.elems_complete]
  | inf => simp [p1Elems]

instance instFTP1 : Fintype (P1 F) := ⟨⟨p1Elems F, p1_nodup F⟩, p1_mem F⟩

theorem card_P1 : Fintype.card (P1 F) = q F + 1 := by
  show (p1Elems F).length = _
  simp [p1Elems, q]

end Basic

theorem foldl_eq {α : Type*} (f : α → ℤ) (l : List α) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

theorem listsum_eq {α : Type*} [Fintype α] (l : List α) (hn : l.Nodup) (hc : ∀ x, x ∈ l)
    (f : α → ℤ) : (l.map f).sum = ∑ x, f x := by
  classical
  rw [← List.sum_toFinset f hn]
  congr 1
  ext x; simp [hc]

theorem filter_len {α : Type*} (p : α → Bool) (l : List α) :
    ((l.filter p).length : ℤ) = (l.map (fun x => if p x = true then (1:ℤ) else 0)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : p x = true
    · simp [List.filter_cons, h, ih]; ring
    · simp [List.filter_cons, h, ih]

section Geo
variable (F : FinField)

theorem gl2_ext {g h : GL2 F} (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c)
    (hd : g.d = h.d) : g = h := by
  cases g; cases h
  simp only at ha hb hc hd
  subst ha hb hc hd
  rfl

@[simp] theorem mul_a (g h : GL2 F) : (gl2Mul F g h).a = g.a * h.a + g.b * h.c := rfl
@[simp] theorem mul_b (g h : GL2 F) : (gl2Mul F g h).b = g.a * h.b + g.b * h.d := rfl
@[simp] theorem mul_c (g h : GL2 F) : (gl2Mul F g h).c = g.c * h.a + g.d * h.c := rfl
@[simp] theorem mul_d (g h : GL2 F) : (gl2Mul F g h).d = g.c * h.b + g.d * h.d := rfl
@[simp] theorem one_a : (gl2One F).a = 1 := rfl
@[simp] theorem one_b : (gl2One F).b = 0 := rfl
@[simp] theorem one_c : (gl2One F).c = 0 := rfl
@[simp] theorem one_d : (gl2One F).d = 1 := rfl

theorem inv_mul' (g : GL2 F) : gl2Mul F (gl2Inv F g) g = gl2One F := by
  have hδ := det_ne F g
  have key : (g.a * g.d - g.b * g.c)⁻¹ * (g.a * g.d - g.b * g.c) = 1 := inv_mul_cancel₀ hδ
  apply gl2_ext <;> simp [gl2Inv, inv_eq F _ hδ]
  · linear_combination key
  · ring
  · ring
  · linear_combination key

theorem mul_assoc' (x y z : GL2 F) : gl2Mul F (gl2Mul F x y) z = gl2Mul F x (gl2Mul F y z) :=
  gl2_ext F (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)

theorem one_mul' (x : GL2 F) : gl2Mul F (gl2One F) x = x :=
  gl2_ext F (by simp) (by simp) (by simp) (by simp)

theorem mul_one' (x : GL2 F) : gl2Mul F x (gl2One F) = x :=
  gl2_ext F (by simp) (by simp) (by simp) (by simp)

instance instGroup : Group (GL2 F) where
  mul := gl2Mul F
  one := gl2One F
  inv := gl2Inv F
  mul_assoc := mul_assoc' F
  one_mul := one_mul' F
  mul_one := mul_one' F
  inv_mul_cancel := inv_mul' F

def vx : P1 F → F.Carrier
  | P1.pt u => u
  | P1.inf => 1

def vy : P1 F → F.Carrier
  | P1.pt _ => 1
  | P1.inf => 0

@[simp] theorem vx_inf : vx F P1.inf = 1 := rfl
@[simp] theorem vy_inf : vy F P1.inf = 0 := rfl
@[simp] theorem vx_pt (u : F.Carrier) : vx F (P1.pt u) = u := rfl
@[simp] theorem vy_pt (u : F.Carrier) : vy F (P1.pt u) = 1 := rfl

def lineOf (x y : F.Carrier) : P1 F := if y = 0 then P1.inf else P1.pt (x / y)

theorem act_eq (g : GL2 F) (L : P1 F) :
    gl2ActP1 F g L = lineOf F (g.a * vx F L + g.b * vy F L) (g.c * vx F L + g.d * vy F L) := by
  cases L with
  | inf =>
    simp only [gl2ActP1]
    split
    · rename_i h _
      simp only [zero_eq] at h
      simp [lineOf, vx, vy, h]
    · rename_i h _
      simp only [zero_eq] at h
      simp [lineOf, vx, vy, h, inv_eq F _ h, div_eq_mul_inv]
  | pt u =>
    simp only [gl2ActP1]
    split
    · rename_i h _
      simp only [add_eq, mul_eq, zero_eq] at h
      simp [lineOf, vx, vy, h]
    · rename_i h _
      simp only [add_eq, mul_eq, zero_eq] at h
      simp [lineOf, vx, vy, h, inv_eq F _ h, div_eq_mul_inv]

theorem lineOf_smul (t x y : F.Carrier) (ht : t ≠ 0) : lineOf F (t * x) (t * y) = lineOf F x y := by
  unfold lineOf
  by_cases hy : y = 0
  · simp [hy]
  · have : t * y ≠ 0 := mul_ne_zero ht hy
    rw [if_neg this, if_neg hy, mul_div_mul_left x y ht]

theorem rep_lineOf (x y : F.Carrier) (h : ¬ (x = 0 ∧ y = 0)) :
    ∃ t : F.Carrier, t ≠ 0 ∧ vx F (lineOf F x y) = t * x ∧ vy F (lineOf F x y) = t * y := by
  unfold lineOf
  by_cases hy : y = 0
  · have hx : x ≠ 0 := fun hx => h ⟨hx, hy⟩
    refine ⟨x⁻¹, inv_ne_zero hx, ?_, ?_⟩ <;> simp [hy, vx, vy, hx]
  · refine ⟨y⁻¹, inv_ne_zero hy, ?_, ?_⟩
    · simp [hy, vx, div_eq_mul_inv, mul_comm]
    · simp [hy, vy]

theorem v_ne (L : P1 F) : ¬ (vx F L = 0 ∧ vy F L = 0) := by
  cases L <;> simp [vx, vy]

theorem lineOf_v (L : P1 F) : lineOf F (vx F L) (vy F L) = L := by
  cases L <;> simp [lineOf, vx, vy]

theorem mulvec_ne (g : GL2 F) (x y : F.Carrier) (h : ¬ (x = 0 ∧ y = 0)) :
    ¬ (g.a * x + g.b * y = 0 ∧ g.c * x + g.d * y = 0) := by
  rintro ⟨h1, h2⟩
  have hδ := det_ne F g
  apply h
  constructor
  · have : (g.a * g.d - g.b * g.c) * x = 0 := by linear_combination g.d * h1 - g.b * h2
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hδ
    · exact h'
  · have : (g.a * g.d - g.b * g.c) * y = 0 := by linear_combination g.a * h2 - g.c * h1
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hδ
    · exact h'

theorem act_mul (g h : GL2 F) (L : P1 F) :
    gl2ActP1 F (gl2Mul F g h) L = gl2ActP1 F g (gl2ActP1 F h L) := by
  obtain ⟨t, ht, h1, h2⟩ := rep_lineOf F (h.a * vx F L + h.b * vy F L)
    (h.c * vx F L + h.d * vy F L) (mulvec_ne F h _ _ (v_ne F L))
  rw [act_eq F (gl2Mul F g h), act_eq F g, act_eq F h, h1, h2]
  rw [← lineOf_smul F t _ _ ht]
  congr 1 <;> simp <;> ring

theorem act_one (L : P1 F) : gl2ActP1 F (gl2One F) L = L := by
  rw [act_eq]; simp [lineOf_v]

instance instMA : MulAction (GL2 F) (P1 F) where
  smul := gl2ActP1 F
  one_smul := act_one F
  mul_smul := act_mul F

theorem smul_def (g : GL2 F) (L : P1 F) : g • L = gl2ActP1 F g L := rfl

theorem lineOf_inf (x y : F.Carrier) : lineOf F x y = P1.inf ↔ y = 0 := by
  unfold lineOf; by_cases hy : y = 0 <;> simp [hy]

theorem sigma2 (L1 L2 : P1 F) (h : L1 ≠ L2) :
    ∃ g : GL2 F, gl2ActP1 F g P1.inf = L1 ∧ gl2ActP1 F g (P1.pt 0) = L2 := by
  have hd : det2 F (vx F L1) (vx F L2) (vy F L1) (vy F L2) ≠ F.zero := by
    rw [det2_eq, zero_eq]
    cases L1 <;> cases L2 <;> simp_all [vx, vy, sub_eq_zero]
  refine ⟨⟨vx F L1, vx F L2, vy F L1, vy F L2, hd⟩, ?_, ?_⟩
  · rw [act_eq]; simp [lineOf_v]
  · rw [act_eq]; simp [lineOf_v]

theorem pair_trans (L1 L2 M1 M2 : P1 F) (h : L1 ≠ L2) (h' : M1 ≠ M2) :
    ∃ g : GL2 F, g • L1 = M1 ∧ g • L2 = M2 := by
  obtain ⟨s, hs1, hs2⟩ := sigma2 F L1 L2 h
  obtain ⟨t, ht1, ht2⟩ := sigma2 F M1 M2 h'
  refine ⟨t * s⁻¹, ?_, ?_⟩
  · rw [mul_smul, inv_smul_eq_iff.2 (by rw [smul_def, hs1]), smul_def, ht1]
  · rw [mul_smul, inv_smul_eq_iff.2 (by rw [smul_def, hs2]), smul_def, ht2]

def other : P1 F → P1 F
  | P1.inf => P1.pt 0
  | P1.pt _ => P1.inf

theorem other_ne (L : P1 F) : L ≠ other F L := by
  cases L <;> simp [other]

theorem trans (L1 L2 : P1 F) : ∃ g : GL2 F, g • L1 = L2 := by
  obtain ⟨g, hg, _⟩ := pair_trans F L1 (other F L1) L2 (other F L2) (other_ne F L1) (other_ne F L2)
  exact ⟨g, hg⟩

theorem gl2_mem (g : GL2 F) : g ∈ gl2Elems F := by
  unfold gl2Elems
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨g.a, F.elems_complete _, g.b, F.elems_complete _, g.c, F.elems_complete _, g.d,
    F.elems_complete _, ?_⟩
  split
  · rename_i h _; exact absurd h g.det_ne_zero
  · rfl

theorem nodup_aux (M : F.Carrier → F.Carrier → F.Carrier → F.Carrier → Option (GL2 F))
    (hM : ∀ a b c d g, M a b c d = some g → g.a = a ∧ g.b = b ∧ g.c = c ∧ g.d = d) :
    (F.elems.flatMap fun a => F.elems.flatMap fun b => F.elems.flatMap fun c =>
      F.elems.filterMap fun d => M a b c d).Nodup := by
  have m1 : ∀ a b c g, g ∈ F.elems.filterMap (fun d => M a b c d) →
      g.a = a ∧ g.b = b ∧ g.c = c := by
    intro a b c g hg
    rw [List.mem_filterMap] at hg
    obtain ⟨d, _, hd⟩ := hg
    exact ⟨(hM _ _ _ _ _ hd).1, (hM _ _ _ _ _ hd).2.1, (hM _ _ _ _ _ hd).2.2.1⟩
  have m2 : ∀ a b g, g ∈ F.elems.flatMap (fun c => F.elems.filterMap (fun d => M a b c d)) →
      g.a = a ∧ g.b = b := by
    intro a b g hg
    rw [List.mem_flatMap] at hg
    obtain ⟨c, _, hc⟩ := hg
    exact ⟨(m1 _ _ _ _ hc).1, (m1 _ _ _ _ hc).2.1⟩
  have m3 : ∀ a g, g ∈ F.elems.flatMap (fun b => F.elems.flatMap
      (fun c => F.elems.filterMap (fun d => M a b c d))) → g.a = a := by
    intro a g hg
    rw [List.mem_flatMap] at hg
    obtain ⟨b, _, hb⟩ := hg
    exact (m2 _ _ _ hb).1
  refine List.nodup_flatMap.2 ⟨fun a _ => List.nodup_flatMap.2 ⟨fun b _ =>
    List.nodup_flatMap.2 ⟨fun c _ => F.elems_nodup.filterMap ?_,
      F.elems_nodup.pairwise_of_forall_ne ?_⟩, F.elems_nodup.pairwise_of_forall_ne ?_⟩,
      F.elems_nodup.pairwise_of_forall_ne ?_⟩
  · intro d d' g h1 h2
    exact (hM _ _ _ _ _ h1).2.2.2.symm.trans (hM _ _ _ _ _ h2).2.2.2
  · intro c _ c' _ hne
    simp only [Function.onFun]
    intro g h1 h2
    exact hne ((m1 _ _ _ _ h1).2.2.symm.trans (m1 _ _ _ _ h2).2.2)
  · intro b _ b' _ hne
    simp only [Function.onFun]
    intro g h1 h2
    exact hne ((m2 _ _ _ h1).2.symm.trans (m2 _ _ _ h2).2)
  · intro a _ a' _ hne
    simp only [Function.onFun]
    intro g h1 h2
    exact hne ((m3 _ _ h1).symm.trans (m3 _ _ h2))

theorem gl2_nodup : (gl2Elems F).Nodup := by
  unfold gl2Elems
  apply nodup_aux
  intro a b c d g h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

instance instFTG : Fintype (GL2 F) := ⟨⟨gl2Elems F, gl2_nodup F⟩, gl2_mem F⟩

theorem card_G_len : Fintype.card (GL2 F) = (gl2Elems F).length := rfl

theorem p1_sum (f : P1 F → ℤ) : ∑ L, f L = f P1.inf + ∑ u, f (P1.pt u) := by
  rw [← listsum_eq (p1Elems F) (p1_nodup F) (p1_mem F) f,
    ← listsum_eq F.elems F.elems_nodup F.elems_complete (fun u => f (P1.pt u))]
  simp [p1Elems, Function.comp_def]

/-- number of fixed points -/
def fix (g : GL2 F) : ℤ := ∑ L : P1 F, if gl2ActP1 F g L = L then (1:ℤ) else 0

theorem lfc_id (g : GL2 F) : lusztigFiberCount F WeylElt.id g = fix F g := by
  unfold lusztigFiberCount
  rw [Int.ofNat_eq_natCast, filter_len, listsum_eq _ (p1_nodup F) (p1_mem F)]
  refine Finset.sum_congr rfl (fun L _ => ?_)
  generalize inRelPosDec F WeylElt.id L (gl2ActP1 F g L) = d
  cases d with
  | isTrue h =>
    simp only [inRelPos] at h
    simp [h.symm]
  | isFalse h =>
    simp only [inRelPos] at h
    have h' : ¬ gl2ActP1 F g L = L := fun e => h e.symm
    simp [h']

theorem lfc_s (g : GL2 F) : lusztigFiberCount F WeylElt.s g = (q F + 1 : ℤ) - fix F g := by
  unfold lusztigFiberCount
  rw [Int.ofNat_eq_natCast, filter_len, listsum_eq _ (p1_nodup F) (p1_mem F)]
  have hc : ((q F + 1 : ℕ) : ℤ) = ∑ _L : P1 F, (1 : ℤ) := by
    rw [Finset.sum_const, Finset.card_univ, card_P1]; simp
  push_cast at hc
  rw [hc, fix, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun L _ => ?_)
  generalize inRelPosDec F WeylElt.s L (gl2ActP1 F g L) = d
  cases d with
  | isTrue h =>
    simp only [inRelPos] at h
    have h' : ¬ gl2ActP1 F g L = L := fun e => h e.symm
    simp [h']
  | isFalse h =>
    simp only [inRelPos, not_not] at h
    simp [h.symm]

theorem fix_card (g : GL2 F) :
    fix F g = ((univ.filter (fun L : P1 F => g • L = L)).card : ℤ) := by
  rw [Finset.natCast_card_filter]; rfl

theorem fix_conj (h g : GL2 F) : fix F (gl2Conj F h g) = fix F g := by
  unfold fix
  rw [← Equiv.sum_comp (MulAction.toPerm h)]
  refine Finset.sum_congr rfl (fun L _ => ?_)
  have : gl2ActP1 F (gl2Conj F h g) ((MulAction.toPerm h) L) = h • (g • L) := by
    show (h * g * h⁻¹) • (h • L) = _
    rw [mul_smul, mul_smul, inv_smul_smul]
  rw [this]
  show (if h • (g • L) = h • L then (1:ℤ) else 0) = if g • L = L then 1 else 0
  simp only [smul_left_cancel_iff]

theorem fix_inv (g : GL2 F) : fix F (gl2Inv F g) = fix F g := by
  unfold fix
  refine Finset.sum_congr rfl (fun L _ => ?_)
  show (if g⁻¹ • L = L then (1:ℤ) else 0) = if g • L = L then 1 else 0
  simp only [inv_smul_eq_iff]
  by_cases h : g • L = L
  · simp [h]
  · have h' : ¬ L = g • L := fun e => h e.symm
    simp [h, h']

theorem p1Sum_eq (φ : P1 F → ℤ) : p1Sum F φ = ∑ L, φ L := by
  unfold p1Sum
  rw [foldl_eq, listsum_eq _ (p1_nodup F) (p1_mem F)]; simp

theorem classInner_eq (f1 f2 : GL2 F → ℤ) : classInner F f1 f2 = ∑ g, f1 g * f2 g := by
  unfold classInner
  rw [foldl_eq, listsum_eq (gl2Elems F) (gl2_nodup F) (gl2_mem F) (fun g => f1 g * f2 g)]; simp

theorem chiSt_eq (g : GL2 F) : chiSt F g = fix F g - 1 := by
  unfold chiSt; rw [lfc_id]

/-! Burnside -/

theorem burnside1 : ∑ g : GL2 F, fix F g = Fintype.card (GL2 F) := by
  classical
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (GL2 F) (P1 F)
  have h1 : Fintype.card (Quotient (MulAction.orbitRel (GL2 F) (P1 F))) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨Quotient.mk _ P1.inf, fun x => Quotient.inductionOn x (fun L => ?_)⟩
    apply Quotient.sound
    exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 (trans F P1.inf L))
  rw [h1, one_mul] at hB
  have h2 : ∀ g : GL2 F, Fintype.card (MulAction.fixedBy (P1 F) g) =
      (univ.filter (fun L : P1 F => g • L = L)).card := by
    intro g
    exact Fintype.card_of_subtype _ (fun L => by simp [MulAction.mem_fixedBy])
  simp only [h2] at hB
  simp only [fix_card]
  exact_mod_cast hB

theorem burnside2 : ∑ g : GL2 F, fix F g ^ 2 = 2 * Fintype.card (GL2 F) := by
  classical
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (GL2 F) (P1 F × P1 F)
  have h1 : Fintype.card (Quotient (MulAction.orbitRel (GL2 F) (P1 F × P1 F))) = 2 := by
    let e : Quotient (MulAction.orbitRel (GL2 F) (P1 F × P1 F)) ≃ Bool :=
      { toFun := Quotient.lift (fun p : P1 F × P1 F => decide (p.1 = p.2)) (by
          rintro ⟨a, b⟩ ⟨c, d⟩ hab
          obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hab)
          simp only [Prod.smul_mk, Prod.mk.injEq] at hg
          obtain ⟨hg1, hg2⟩ := hg
          subst hg1 hg2
          simp [smul_left_cancel_iff])
        invFun := fun b => if b then Quotient.mk _ (P1.inf, P1.inf)
          else Quotient.mk _ (P1.inf, P1.pt 0)
        left_inv := by
          intro x
          induction x using Quotient.inductionOn with
          | h p =>
            obtain ⟨a, b⟩ := p
            simp only [Quotient.lift_mk]
            by_cases hab : a = b
            · subst hab
              simp only [decide_true, if_true]
              apply Quotient.sound
              obtain ⟨g, hg⟩ := trans F a P1.inf
              exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g, by simp [hg]⟩)
            · simp only [hab, decide_false]
              simp only [Bool.false_eq_true, if_false]
              apply Quotient.sound
              obtain ⟨g, hg1, hg2⟩ := pair_trans F a b P1.inf (P1.pt 0) hab (by simp)
              exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g, by simp [hg1, hg2]⟩)
        right_inv := by
          intro b
          cases b
          · simp
          · simp }
    rw [Fintype.card_congr e]; rfl
  rw [h1] at hB
  have h2 : ∀ g : GL2 F, Fintype.card (MulAction.fixedBy (P1 F × P1 F) g) =
      ((univ.filter (fun L : P1 F => g • L = L)) ×ˢ (univ.filter (fun L : P1 F => g • L = L))).card := by
    intro g
    refine Fintype.card_of_subtype _ (fun p => ?_)
    obtain ⟨a, b⟩ := p
    simp [MulAction.mem_fixedBy]
  simp only [h2, Finset.card_product] at hB
  simp only [fix_card, sq]
  exact_mod_cast hB

end Geo

section Count
variable (F : FinField)

theorem ite_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1:ℤ) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]

theorem line_count (a c : F.Carrier) (h : ¬ (a = 0 ∧ c = 0)) :
    (univ.filter (fun w : F.Carrier × F.Carrier => a * w.2 - w.1 * c = 0)).card = q F := by
  have hinj : Function.Injective (fun t : F.Carrier => (t * a, t * c)) := by
    intro t t' htt
    simp only [Prod.mk.injEq] at htt
    by_cases ha : a = 0
    · have hc : c ≠ 0 := fun hc => h ⟨ha, hc⟩
      exact mul_right_cancel₀ hc htt.2
    · exact mul_right_cancel₀ ha htt.1
  have himg : univ.filter (fun w : F.Carrier × F.Carrier => a * w.2 - w.1 * c = 0) =
      univ.image (fun t : F.Carrier => (t * a, t * c)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · intro hxy
      by_cases ha : a = 0
      · have hc : c ≠ 0 := fun hc => h ⟨ha, hc⟩
        subst ha
        have hx : x = 0 := by
          have : x * c = 0 := by linear_combination -hxy
          rcases mul_eq_zero.1 this with h' | h'
          · exact h'
          · exact absurd h' hc
        refine ⟨y / c, ?_, ?_⟩
        · simp [hx]
        · exact div_mul_cancel₀ y hc
      · refine ⟨x / a, div_mul_cancel₀ x ha, ?_⟩
        rw [div_mul_eq_mul_div, div_eq_iff ha]
        linear_combination -hxy
    · rintro ⟨t, rfl, rfl⟩; ring
  rw [himg, card_image_of_injective _ hinj, card_univ, card_F]

theorem inner_count (a c : F.Carrier) :
    (∑ w : F.Carrier × F.Carrier, if a * w.2 - w.1 * c ≠ 0 then (1:ℤ) else 0) =
      if a = 0 ∧ c = 0 then 0 else (q F : ℤ) * q F - q F := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h1 : (∑ w : F.Carrier × F.Carrier, if a * w.2 - w.1 * c ≠ 0 then (1:ℤ) else 0) =
        ∑ w : F.Carrier × F.Carrier, ((1:ℤ) - if a * w.2 - w.1 * c = 0 then 1 else 0) := by
      refine sum_congr rfl (fun w _ => ?_); split_ifs <;> simp_all
    rw [h1, sum_sub_distrib, ← natCast_card_filter, line_count F a c h]
    simp [card_univ, Fintype.card_prod, card_F]

theorem card_G : (Fintype.card (GL2 F) : ℤ) = q F * (q F - 1) * (q F - 1) * (q F + 1) := by
  let e : GL2 F ≃ {p : (F.Carrier × F.Carrier) × (F.Carrier × F.Carrier) //
      p.1.1 * p.2.2 - p.2.1 * p.1.2 ≠ 0} :=
    { toFun := fun g => ⟨((g.a, g.c), (g.b, g.d)), det_ne F g⟩
      invFun := fun p => ⟨p.1.1.1, p.1.2.1, p.1.1.2, p.1.2.2, by simpa using p.2⟩
      left_inv := fun g => rfl
      right_inv := fun p => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype, natCast_card_filter, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl (fun x _ => inner_count F x.1 x.2)).trans ?_
  have h2 : ∀ x : F.Carrier × F.Carrier,
      (if x.1 = 0 ∧ x.2 = 0 then (0:ℤ) else (q F : ℤ) * q F - q F) =
        ((q F : ℤ) * q F - q F) - if x = 0 then ((q F : ℤ) * q F - q F) else 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have : ¬ (x.1 = 0 ∧ x.2 = 0) := fun h => hx (Prod.ext h.1 h.2)
      simp [hx, this]
  rw [sum_congr rfl (fun x _ => h2 x), sum_sub_distrib]
  simp [card_univ, Fintype.card_prod, card_F]
  ring

theorem order_eq : gl2Order F = Fintype.card (GL2 F) := by
  rw [card_G_len]; rfl

theorem fix_split (g : GL2 F) : fix F g = (if gl2ActP1 F g P1.inf = P1.inf then 1 else 0) +
    ∑ u, if gl2ActP1 F g (P1.pt u) = P1.pt u then (1:ℤ) else 0 := by
  unfold fix; rw [p1_sum]

theorem inf_fixed_iff (g : GL2 F) : gl2ActP1 F g P1.inf = P1.inf ↔ g.c = 0 := by
  rw [act_eq, lineOf_inf]; simp

theorem pt_fixed_iff (g : GL2 F) (u : F.Carrier) :
    gl2ActP1 F g (P1.pt u) = P1.pt u ↔ g.c * u * u + (g.d - g.a) * u - g.b = 0 := by
  rw [act_eq]
  simp only [vx_pt, vy_pt, mul_one]
  unfold lineOf
  constructor
  · intro h
    by_cases hd : g.c * u + g.d = 0
    · rw [if_pos hd] at h; cases h
    · rw [if_neg hd] at h
      have h' := P1.pt.inj h
      rw [div_eq_iff hd] at h'
      linear_combination -h'
  · intro h
    have hd : g.c * u + g.d ≠ 0 := by
      intro hd
      have hn : g.a * u + g.b = 0 := by linear_combination u * hd - h
      exact mulvec_ne F g u 1 (by simp) ⟨by simpa using hn, by simpa using hd⟩
    rw [if_neg hd]
    congr 1
    rw [div_eq_iff hd]
    linear_combination -h

theorem fix_ns (g : GL2 F) (hns : ¬ isScalar F g) :
    fix F g = ∑ l, if charPolyEval F g l = 0 then (1:ℤ) else 0 := by
  rw [fix_split]
  have hδ := det_ne F g
  have ecp : ∀ l, (if charPolyEval F g l = 0 then (1:ℤ) else 0) =
      if l * l - (g.a + g.d) * l + (g.a * g.d - g.b * g.c) = 0 then (1:ℤ) else 0 := by
    intro l; apply ite_iff; rw [cp_eq]
  have ept : ∀ u, (if gl2ActP1 F g (P1.pt u) = P1.pt u then (1:ℤ) else 0) =
      if g.c * u * u + (g.d - g.a) * u - g.b = 0 then (1:ℤ) else 0 := by
    intro u; exact ite_iff (pt_fixed_iff F g u)
  rw [sum_congr rfl (fun l _ => ecp l), sum_congr rfl (fun u _ => ept u)]
  by_cases hc : g.c = 0
  · rw [if_pos ((inf_fixed_iff F g).2 hc)]
    by_cases hadeq : g.a = g.d
    · have hb : g.b ≠ 0 := fun hb => hns ⟨hb, hc, hadeq⟩
      have e1 : ∀ u, (if g.c * u * u + (g.d - g.a) * u - g.b = 0 then (1:ℤ) else 0) = 0 := by
        intro u; rw [if_neg]; rw [hc, hadeq]; intro h; apply hb; linear_combination -h
      have e2 : ∀ l, (if l * l - (g.a + g.d) * l + (g.a * g.d - g.b * g.c) = 0 then (1:ℤ) else 0) =
          if l = g.a then 1 else 0 := by
        intro l
        apply ite_iff
        have : l * l - (g.a + g.d) * l + (g.a * g.d - g.b * g.c) = (l - g.a) * (l - g.a) := by
          rw [hc, ← hadeq]; ring
        rw [this, mul_self_eq_zero, sub_eq_zero]
      rw [sum_congr rfl (fun u _ => e1 u), sum_congr rfl (fun l _ => e2 l)]
      simp
    · have hda : g.d - g.a ≠ 0 := sub_ne_zero.2 (Ne.symm hadeq)
      have e1 : ∀ u, (if g.c * u * u + (g.d - g.a) * u - g.b = 0 then (1:ℤ) else 0) =
          if u = g.b / (g.d - g.a) then 1 else 0 := by
        intro u
        apply ite_iff
        rw [hc, eq_div_iff hda]
        constructor <;> intro h <;> linear_combination h
      have e2 : ∀ l, (if l * l - (g.a + g.d) * l + (g.a * g.d - g.b * g.c) = 0 then (1:ℤ) else 0) =
          (if l = g.a then 1 else 0) + (if l = g.d then 1 else 0) := by
        intro l
        have : l * l - (g.a + g.d) * l + (g.a * g.d - g.b * g.c) = (l - g.a) * (l - g.d) := by
          rw [hc]; ring
        rw [this]
        by_cases h1 : l = g.a
        · simp [h1, hadeq]
        · by_cases h2 : l = g.d
          · simp [h2, Ne.symm hadeq]
          · simp [h1, h2, sub_eq_zero]
      rw [sum_congr rfl (fun u _ => e1 u), sum_congr rfl (fun l _ => e2 l), sum_add_distrib]
      norm_num
  · rw [if_neg (fun h => hc ((inf_fixed_iff F g).1 h)), zero_add]
    have e1 : ∀ u, (if g.c * u * u + (g.d - g.a) * u - g.b = 0 then (1:ℤ) else 0) =
        if (g.c * u + g.d) * (g.c * u + g.d) - (g.a + g.d) * (g.c * u + g.d) +
          (g.a * g.d - g.b * g.c) = 0 then (1:ℤ) else 0 := by
      intro u
      apply ite_iff
      have : (g.c * u + g.d) * (g.c * u + g.d) - (g.a + g.d) * (g.c * u + g.d) +
          (g.a * g.d - g.b * g.c) = g.c * (g.c * u * u + (g.d - g.a) * u - g.b) := by ring
      rw [this, mul_eq_zero]
      simp [hc]
    have hbij : Function.Bijective (fun u => g.c * u + g.d) := by
      constructor
      · intro u v huv
        simp only at huv
        exact mul_left_cancel₀ hc (add_right_cancel huv)
      · intro l
        refine ⟨(l - g.d) / g.c, ?_⟩
        have : g.c * ((l - g.d) / g.c) = l - g.d := by field_simp
        simp only [this]; ring
    exact Fintype.sum_bijective _ hbij _ _ e1

theorem fix_scalar (g : GL2 F) (hs : isScalar F g) : fix F g = q F + 1 := by
  obtain ⟨hb, hc, had⟩ := hs
  have ha : g.a ≠ 0 := by
    intro ha; have := det_ne F g; rw [hb, hc, ← had, ha] at this; simp at this
  have hall : ∀ L, gl2ActP1 F g L = L := by
    intro L
    rw [act_eq, show g.b = 0 from hb, show g.c = 0 from hc, ← had]
    simp only [zero_mul, add_zero, zero_add]
    rw [lineOf_smul F _ _ _ ha, lineOf_v]
  unfold fix
  simp [hall, card_P1]

theorem fix_unip (g : GL2 F) (h : isUnipotentType F g) : fix F g = 1 := by
  obtain ⟨hns, lam, hl, hu⟩ := h
  rw [fix_ns F g hns]
  have : ∀ l, (if charPolyEval F g l = 0 then (1:ℤ) else 0) = if l = lam then 1 else 0 := by
    intro l; apply ite_iff; exact ⟨fun h => hu l h, fun h => by rw [h]; exact hl⟩
  rw [sum_congr rfl (fun l _ => this l)]; simp

theorem fix_split2 (g : GL2 F) (h : isSplitRegSS F g) : fix F g = 2 := by
  obtain ⟨l1, l2, hne, h1, h2⟩ := h
  have h1' : l1 * l1 - (g.a + g.d) * l1 + (g.a * g.d - g.b * g.c) = 0 := by
    rw [← cp_eq]; exact h1
  have h2' : l2 * l2 - (g.a + g.d) * l2 + (g.a * g.d - g.b * g.c) = 0 := by
    rw [← cp_eq]; exact h2
  have hs : g.a + g.d = l1 + l2 := by
    have : (l1 - l2) * (l1 + l2 - (g.a + g.d)) = 0 := by linear_combination h1' - h2'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linear_combination -h
  have hp : g.a * g.d - g.b * g.c = l1 * l2 := by linear_combination h1' + l1 * hs
  have hfac : ∀ l, charPolyEval F g l = (l - l1) * (l - l2) := by
    intro l; rw [cp_eq, hs, hp]; ring
  have hns : ¬ isScalar F g := by
    rintro ⟨hb, hc, had⟩
    have e : ∀ l, charPolyEval F g l = (l - g.a) * (l - g.a) := by
      intro l; rw [cp_eq, show g.b = 0 from hb, show g.c = 0 from hc, ← had]; ring
    have e1 : (l1 - g.a) * (l1 - g.a) = 0 := by rw [← e]; exact h1
    have e2 : (l2 - g.a) * (l2 - g.a) = 0 := by rw [← e]; exact h2
    exact hne ((sub_eq_zero.1 (mul_self_eq_zero.1 e1)).trans
      (sub_eq_zero.1 (mul_self_eq_zero.1 e2)).symm)
  rw [fix_ns F g hns]
  have : ∀ l, (if charPolyEval F g l = 0 then (1:ℤ) else 0) =
      (if l = l1 then 1 else 0) + (if l = l2 then 1 else 0) := by
    intro l
    rw [hfac]
    by_cases e1 : l = l1
    · simp [e1, hne]
    · by_cases e2 : l = l2
      · simp [e2, Ne.symm hne]
      · simp [e1, e2, sub_eq_zero]
  rw [sum_congr rfl (fun l _ => this l), sum_add_distrib]
  norm_num

theorem fix_ell (g : GL2 F) (h : isEllipticRegSS F g) : fix F g = 0 := by
  have hns : ¬ isScalar F g := by
    rintro ⟨hb, hc, had⟩
    apply h g.a
    rw [cp_eq, show g.b = 0 from hb, show g.c = 0 from hc, ← had, zero_eq]; ring
  rw [fix_ns F g hns]
  apply Finset.sum_eq_zero
  intro l _
  exact if_neg (h l)

theorem classify (g : GL2 F) :
    isScalar F g ∨ isUnipotentType F g ∨ isSplitRegSS F g ∨ isEllipticRegSS F g := by
  classical
  by_cases hs : isScalar F g
  · exact Or.inl hs
  by_cases he : isEllipticRegSS F g
  · exact Or.inr (Or.inr (Or.inr he))
  unfold isEllipticRegSS at he
  push_neg at he
  obtain ⟨lam, hl⟩ := he
  by_cases hu : ∀ mu : F.Carrier, charPolyEval F g mu = F.zero → mu = lam
  · exact Or.inr (Or.inl ⟨hs, lam, hl, hu⟩)
  push_neg at hu
  obtain ⟨mu, hmu, hne⟩ := hu
  exact Or.inr (Or.inr (Or.inl ⟨lam, mu, Ne.symm hne, hl, hmu⟩))

def u0 : GL2 F := ⟨F.one, F.one, F.zero, F.one, by simp⟩

@[simp] theorem u0_a : (u0 F).a = 1 := rfl
@[simp] theorem u0_b : (u0 F).b = 1 := rfl
@[simp] theorem u0_c : (u0 F).c = 0 := rfl
@[simp] theorem u0_d : (u0 F).d = 1 := rfl

theorem u0_unip : isUnipotentType F (u0 F) := by
  refine ⟨fun h => F.zero_ne_one h.1.symm, F.one, ?_, ?_⟩
  · rw [cp_eq]; simp only [u0_a, u0_b, u0_c, u0_d, one_eq, zero_eq]; ring
  · intro mu hmu
    rw [cp_eq] at hmu
    simp only [u0_a, u0_b, u0_c, u0_d, zero_eq] at hmu
    have : (mu - 1) * (mu - 1) = 0 := by linear_combination hmu
    exact sub_eq_zero.1 (mul_self_eq_zero.1 this)

theorem one_scalar : isScalar F (gl2One F) := ⟨rfl, rfl, rfl⟩

theorem inner_quad (f1 f2 : GL2 F → ℤ) (A B C : ℤ)
    (h : ∀ g, f1 g * f2 g = A + B * fix F g + C * fix F g ^ 2) :
    classInner F f1 f2 = (A + B + 2 * C) * Fintype.card (GL2 F) := by
  rw [classInner_eq, sum_congr rfl (fun g _ => h g), sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, burnside1, burnside2, sum_const, card_univ]
  simp only [nsmul_eq_mul]; ring

theorem sb (u : F.Carrier) (L : P1 F) : steinbergBasis F u L =
    (if L = P1.pt u then 1 else 0) - (if L = P1.inf then 1 else 0) := by
  unfold steinbergBasis
  generalize p1DecEq F L (P1.pt u) = d1
  generalize p1DecEq F L P1.inf = d2
  cases d1 <;> cases d2 <;> simp_all
  rename_i h1 h2
  exact absurd (h1.symm.trans h2) (by simp)

end Count

end OMA.P_mo_346027

open OMA.P_mo_346027 Finset

theorem OMA.solution : type_of% @OMA.S_mo_346027.main := by
  intro F
  simp only [Int.ofNat_eq_natCast]
  have hN := order_eq F
  have hq := card_G F
  have ts : ∀ g, lusztigFiberCount F WeylElt.s g = (q F + 1 : ℤ) - fix F g := lfc_s F
  have tid : ∀ g, lusztigFiberCount F WeylElt.id g = fix F g := lfc_id F
  have st : ∀ g, chiSt F g = fix F g - 1 := chiSt_eq F
  have ct : ∀ g, chiTriv F g = 1 := fun _ => rfl
  refine ⟨⟨act_one F, act_mul F, ⟨gl2_nodup F, gl2_mem F, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨classify F, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hN, hq]
  · exact fun L1 L2 => trans F L1 L2
  · exact fun L1 L2 M1 M2 h h' => pair_trans F L1 L2 M1 M2 h h'
  · intro g φ
    have hφ := φ.2
    rw [p1Sum_eq] at hφ
    rw [p1Sum_eq]
    exact (Equiv.sum_comp (MulAction.toPerm (gl2Inv F g)) φ.1).trans hφ
  · intro u
    rw [p1Sum_eq]
    simp only [sb, sum_sub_distrib]
    simp
  · intro g
    unfold steinbergTrace
    rw [foldl_eq, listsum_eq F.elems F.elems_nodup F.elems_complete, zero_add]
    have hb : ∀ u, gl2ActFun F g (steinbergBasis F u) (P1.pt u) =
        (if gl2ActP1 F (gl2Inv F g) (P1.pt u) = P1.pt u then 1 else 0) -
        (if gl2ActP1 F (gl2Inv F g) (P1.pt u) = P1.inf then 1 else 0) := fun u => sb F u _
    simp only [hb, sum_sub_distrib]
    have A := fix_split F (gl2Inv F g)
    have B : ∑ L : P1 F, (if gl2ActP1 F (gl2Inv F g) L = P1.inf then (1:ℤ) else 0) = 1 := by
      have : ∀ L, (if gl2ActP1 F (gl2Inv F g) L = P1.inf then (1:ℤ) else 0) =
          if L = g • P1.inf then 1 else 0 := by
        intro L; apply ite_iff; show g⁻¹ • L = P1.inf ↔ L = g • P1.inf; exact inv_smul_eq_iff
      rw [sum_congr rfl (fun L _ => this L)]; simp
    rw [p1_sum] at B
    rw [fix_inv] at A
    rw [st]
    linarith
  · intro g; rw [tid, st, ct]; ring
  · intro g; rw [ts, st, ct]; ring
  · intro g; rw [tid, ts, ct]; ring
  · intro w h g
    cases w
    · rw [tid, tid, fix_conj]
    · rw [ts, ts, fix_conj]
  · intro h g; rw [st, st, fix_conj]
  · intro g hs; rw [ts, st, fix_scalar F g hs]; constructor <;> ring
  · intro g hs; rw [ts, st, fix_unip F g hs]; constructor <;> ring
  · intro g hs; rw [ts, st, fix_split2 F g hs]; constructor <;> ring
  · intro g hs; rw [ts, st, fix_ell F g hs]; constructor <;> ring
  · rw [inner_quad F _ _ 1 0 0 (fun g => by rw [ct]; ring), hN]; ring
  · rw [inner_quad F _ _ (-1) 1 0 (fun g => by rw [ct, st]; ring)]; ring
  · rw [inner_quad F _ _ 1 (-2) 1 (fun g => by rw [st]; ring), hN]; ring
  · rw [inner_quad F _ _ (q F + 1) (-1) 0 (fun g => by rw [ts, ct]; ring), hN]; ring
  · rw [inner_quad F _ _ (-(q F + 1)) (q F + 2) (-1) (fun g => by rw [ts, st]; ring), hN]; ring
  · rw [inner_quad F _ _ ((q F + 1) ^ 2) (-2 * (q F + 1)) 1 (fun g => by rw [ts]; ring), hN]; ring
  · intro c1 c2 hc
    have h1 := hc (gl2One F)
    have h2 := hc (u0 F)
    rw [ts, st, ct, fix_scalar F _ (one_scalar F)] at h1
    rw [ts, st, ct, fix_unip F _ (u0_unip F)] at h2
    have hq0 : (q F : ℤ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨(0 : F.Carrier)⟩ : 0 < q F).ne'
    have e1 : c1 = q F := by linarith
    refine ⟨e1, ?_⟩
    rw [e1] at h1
    have : (c2 + 1) * (q F : ℤ) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hq0
  · intro g; unfold dlElliptic; rw [ts, ct, st]; ring
  · rw [inner_quad F _ _ 0 0 1 (fun g => by unfold dlSplit; rw [ct, st]; ring), hN]; ring
  · rw [inner_quad F _ _ 4 (-4) 1 (fun g => by unfold dlElliptic; rw [ct, st]; ring), hN]; ring
  · rw [inner_quad F _ _ 0 2 (-1) (fun g => by unfold dlSplit dlElliptic; rw [ct, st]; ring)]; ring
