import OMAStatements.S_mo_365463

namespace OMA_mo_365463

open OMA.S_mo_365463

private def gen {n : ℕ} (i : Generator n) : BraidGroup n := PresentedGroup.of i

private theorem gen_comm {n : ℕ} (i j : Generator n) (h : i.val + 2 ≤ j.val) :
    Commute (gen i) (gen j) := by
  show gen i * gen j = gen j * gen i
  simpa only [gen, PresentedGroup.of, ← map_mul] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := artinRelators n)
      (x := FreeGroup.of i * FreeGroup.of j) (y := FreeGroup.of j * FreeGroup.of i)
      ⟨i, j, Or.inl ⟨h, rfl⟩⟩)

private theorem gen_braid {n : ℕ} (i j : Generator n) (h : i.val + 1 = j.val) :
    gen i * gen j * gen i = gen j * gen i * gen j := by
  simpa only [gen, PresentedGroup.of, ← map_mul] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := artinRelators n)
      (x := FreeGroup.of i * FreeGroup.of j * FreeGroup.of i)
      (y := FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)
      ⟨i, j, Or.inr ⟨h, rfl⟩⟩)

private def braidLift {n : ℕ} {G : Type*} [Group G] (a : Generator n → G)
    (hc : ∀ i j, i.val + 2 ≤ j.val → a i * a j = a j * a i)
    (hb : ∀ i j, i.val + 1 = j.val → a i * a j * a i = a j * a i * a j) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup (f := a) (by
    rintro w ⟨i, j, (⟨h, rfl⟩ | ⟨h, rfl⟩)⟩
    · simp [hc i j h]
    · simp [hb i j h])

@[simp] private theorem braidLift_gen {n : ℕ} {G : Type*} [Group G]
    (a : Generator n → G) (hc) (hb) (i : Generator n) :
    braidLift a hc hb (gen i) = a i := PresentedGroup.toGroup.of _

private def exponent (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  braidLift (fun _ => Multiplicative.ofAdd (1 : ℤ)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

@[simp] private theorem exponent_gen {n : ℕ} (i : Generator n) :
    (exponent n (gen i)).toAdd = 1 := by simp [exponent]

private def natGen (n i : ℕ) : BraidGroup n :=
  if h : i < n - 1 then gen ⟨i, h⟩ else 1

@[simp] private theorem natGen_of_lt {n i : ℕ} (h : i < n - 1) :
    natGen n i = gen ⟨i, h⟩ := dif_pos h

private theorem natGen_comm (n : ℕ) {i j : ℕ} (h : i + 2 ≤ j) (hj : j < n - 1) :
    Commute (natGen n i) (natGen n j) := by
  rw [natGen_of_lt (by omega : i < n - 1), natGen_of_lt hj]
  exact gen_comm _ _ h

private theorem natGen_braid (n : ℕ) {i : ℕ} (h : i + 1 < n - 1) :
    natGen n i * natGen n (i + 1) * natGen n i =
      natGen n (i + 1) * natGen n i * natGen n (i + 1) := by
  rw [natGen_of_lt (by omega : i < n - 1), natGen_of_lt h]
  exact gen_braid _ _ rfl

section FullTwist

variable {G : Type*} [Group G]

-- The ordered product of consecutive generators beginning at index a.
private def word (s : ℕ → G) (a : ℕ) : ℕ → G
  | 0 => 1
  | k + 1 => word s a k * s (a + k)

private theorem word_left (s : ℕ → G) (a k : ℕ) :
    word s a (k + 1) = s a * word s (a + 1) k := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word, ih, word, mul_assoc, show a + (k + 1) = a + 1 + k by omega]

private theorem word_commute (s : ℕ → G) (x : G) (a k : ℕ)
    (h : ∀ i < k, Commute x (s (a + i))) : Commute x (word s a k) := by
  induction k with
  | zero => exact Commute.one_right x
  | succ k ih => exact (ih (fun i hi => h i (by omega))).mul_right (h k (by omega))

private theorem word_slide (s : ℕ → G) (k : ℕ)
    (hc : ∀ i j, i + 2 ≤ j → j < k → Commute (s i) (s j))
    (hb : ∀ i, i + 1 < k → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1))
    (i : ℕ) (hi : i + 1 < k) : word s 0 k * s i = s (i + 1) * word s 0 k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases h : i + 1 < k
    · have hp := ih (fun a b hab hl => hc a b hab (by omega))
        (fun a ha => hb a (by omega)) i h
      simp only [word, Nat.zero_add, mul_assoc]
      rw [← (hc i k (by omega) (by omega)).eq, ← mul_assoc, hp, mul_assoc]
    · have hk : k = i + 1 := by omega
      subst k
      have hp : Commute (s (i + 1)) (word s 0 i) :=
        word_commute s _ _ _ (fun j hj => (hc (0 + j) (i + 1) (by omega) (by omega)).symm)
      simp only [word, Nat.zero_add]
      calc
        (word s 0 i * s i * s (i + 1)) * s i =
            word s 0 i * (s i * s (i + 1) * s i) := by simp only [mul_assoc]
        _ = word s 0 i * (s (i + 1) * s i * s (i + 1)) := by rw [hb i hi]
        _ = s (i + 1) * (word s 0 i * s i * s (i + 1)) := by
          simp only [← hp.eq, ← mul_assoc]

private theorem fullTwist_commute (s : ℕ → G) (k : ℕ)
    (hc : ∀ i j, i + 2 ≤ j → j < k + 1 → Commute (s i) (s j))
    (hb : ∀ i, i + 1 < k + 1 → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1))
    (i : ℕ) (hi : i < k + 1) :
    Commute (word s 0 (k + 1) ^ (k + 2)) (s i) := by
  let d := word s 0 (k + 1)
  have hs (j : ℕ) (hj : j < k) : d * s j = s (j + 1) * d :=
    word_slide s (k + 1) hc hb j (by omega)
  have hblock (j : ℕ) (hj : j ≤ k) : d * word s 0 j = word s 1 j * d := by
    induction j with
    | zero => simp [word]
    | succ j ih =>
      simp only [word, Nat.zero_add, Nat.add_comm 1 j]
      rw [← mul_assoc, ih (by omega), mul_assoc, hs j (by omega), ← mul_assoc]
  have hlast : d ^ 2 * s k = s 0 * d ^ 2 := by
    have hl : d = s 0 * word s 1 k := word_left s 0 k
    have hr : d = word s 0 k * s k := by simp [d, word]
    rw [pow_two]
    calc
      d * d * s k = s 0 * (word s 1 k * d) * s k := by rw [← mul_assoc, ← hl]
      _ = s 0 * (d * word s 0 k) * s k := by rw [hblock k le_rfl]
      _ = s 0 * (d * d) := by simp only [mul_assoc, ← hr]
  have hshift (j : ℕ) (hj : j ≤ k) : d ^ j * s 0 = s j * d ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, ih (by omega), ← mul_assoc, hs j (by omega), mul_assoc]
  have hzero : Commute (d ^ (k + 2)) (s 0) := by
    show d ^ (k + 2) * s 0 = s 0 * d ^ (k + 2)
    rw [Nat.add_comm k 2, pow_add, mul_assoc, hshift k le_rfl, ← mul_assoc, hlast, mul_assoc]
  change Commute (d ^ (k + 2)) (s i)
  apply (mul_right_cancel (b := d ^ i))
  have hd : Commute (d ^ (k + 2)) (d ^ i) := (Commute.refl d).pow_pow _ _
  calc
    d ^ (k + 2) * s i * d ^ i = d ^ (k + 2) * (d ^ i * s 0) := by
      rw [mul_assoc, hshift i (by omega)]
    _ = d ^ i * (d ^ (k + 2) * s 0) := by rw [← mul_assoc, hd.eq, mul_assoc]
    _ = s i * d ^ (k + 2) * d ^ i := by
      rw [hzero.eq, ← mul_assoc, hshift i (by omega), mul_assoc, ← hd.eq, ← mul_assoc]

end FullTwist

section CrossingCounts

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α] [Fintype α]

private abbrev StrandPair (α : Type*) [Fintype α] :=
  ↥((Finset.univ : Finset α).offDiag)

private def strandPair (a b : α) (h : a ≠ b) : StrandPair α :=
  ⟨(a, b), by simp [Finset.mem_offDiag, h]⟩

private def pairPerm (p : Perm α) : Perm (StrandPair α) where
  toFun x := strandPair (p x.val.1) (p x.val.2)
    (p.injective.ne (Finset.mem_offDiag.mp x.property).2.2)
  invFun x := strandPair (p.symm x.val.1) (p.symm x.val.2)
    (p.symm.injective.ne (Finset.mem_offDiag.mp x.property).2.2)
  left_inv x := Subtype.ext (by simp [strandPair])
  right_inv x := Subtype.ext (by simp [strandPair])

omit [DecidableEq α] in
@[simp] private theorem pairPerm_pair (p : Perm α) (a b : α) (h : a ≠ b) :
    pairPerm p (strandPair a b h) = strandPair (p a) (p b) (p.injective.ne h) := rfl

private abbrev Counts (α : Type*) [Fintype α] := Multiplicative (StrandPair α → ℤ)

private def countsAction : Perm α →* MulAut (Counts α) where
  toFun p :=
    { toFun := fun v => Multiplicative.ofAdd (fun x => v.toAdd ((pairPerm p).symm x))
      invFun := fun v => Multiplicative.ofAdd (fun x => v.toAdd (pairPerm p x))
      left_inv := fun v => Multiplicative.toAdd.injective (funext fun x => by simp)
      right_inv := fun v => Multiplicative.toAdd.injective (funext fun x => by simp)
      map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro v
    exact Multiplicative.toAdd.injective (funext fun x =>
      congrArg v.toAdd (Subtype.ext (by rfl)))
  map_mul' p q := by
    apply MulEquiv.ext
    intro v
    exact Multiplicative.toAdd.injective (funext fun x =>
      congrArg v.toAdd (Subtype.ext (by rfl)))

private abbrev CrossingGroup (α : Type*) [DecidableEq α] [Fintype α] :=
  Counts α ⋊[countsAction] Perm α

private def basis (x : StrandPair α) : Counts α :=
  Multiplicative.ofAdd (fun y => if y = x then 1 else 0)

@[simp] private theorem countsAction_basis (p : Perm α) (x : StrandPair α) :
    countsAction p (basis x) = basis (pairPerm p x) := by
  apply Multiplicative.toAdd.injective
  funext y
  change (if (pairPerm p).symm y = x then (1 : ℤ) else 0) =
    if y = pairPerm p x then 1 else 0
  simp only [Equiv.symm_apply_eq]

private def liftedSwap (a b : α) (h : a ≠ b) : CrossingGroup α :=
  ⟨basis (strandPair a b h), Equiv.swap a b⟩

private theorem liftedSwap_comm {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    liftedSwap a b hab * liftedSwap c d hcd = liftedSwap c d hcd * liftedSwap a b hab := by
  have ha := swap_apply_of_ne_of_ne hac had
  have hb := swap_apply_of_ne_of_ne hbc hbd
  have hc := swap_apply_of_ne_of_ne hac.symm hbc.symm
  have hd := swap_apply_of_ne_of_ne had.symm hbd.symm
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, liftedSwap, countsAction_basis, pairPerm_pair,
      ha, hb, hc, hd]
    exact mul_comm _ _
  · change Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b
    rw [mul_swap_eq_swap_mul (Equiv.swap a b), hc, hd]

private theorem liftedSwap_braid {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    liftedSwap a b hab * liftedSwap b c hbc * liftedSwap a b hab =
      liftedSwap b c hbc * liftedSwap a b hab * liftedSwap b c hbc := by
  have ha := swap_apply_of_ne_of_ne hab hac
  have hc := swap_apply_of_ne_of_ne hac.symm hbc.symm
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, liftedSwap,
      countsAction_basis, pairPerm_pair, mul_apply, swap_apply_left, swap_apply_right, ha, hc]
    ac_rfl
  · change Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c
    calc
      _ = Equiv.swap a c := by rw [mul_swap_eq_swap_mul (Equiv.swap a b), swap_apply_right,
        hc, mul_swap_mul_self]
      _ = _ := by rw [mul_swap_eq_swap_mul (Equiv.swap b c), ha, swap_apply_left,
        mul_swap_mul_self]

private theorem liftedSwap_braid_of_eq {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d)
    (hbc : b = c) (had : a ≠ d) :
    liftedSwap a b hab * liftedSwap c d hcd * liftedSwap a b hab =
      liftedSwap c d hcd * liftedSwap a b hab * liftedSwap c d hcd := by
  subst c
  exact liftedSwap_braid hab had hcd

private def sumCounts (α : Type*) [Fintype α] [DecidableEq α] :
    CrossingGroup α →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (∑ p, x.left.toAdd p)
  map_one' := by
    apply Multiplicative.toAdd.injective
    change (∑ _ : StrandPair α, (0 : ℤ)) = 0
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change (∑ p, (x.left.toAdd p + y.left.toAdd ((pairPerm x.right).symm p))) =
      (∑ p, x.left.toAdd p) + ∑ p, y.left.toAdd p
    rw [Finset.sum_add_distrib, (pairPerm x.right).symm.sum_comp]

@[simp] private theorem sumCounts_liftedSwap (a b : α) (hab : a ≠ b) :
    sumCounts α (liftedSwap a b hab) = Multiplicative.ofAdd (1 : ℤ) := by
  apply Multiplicative.toAdd.injective
  change (∑ p : StrandPair α, if p = strandPair a b hab then (1 : ℤ) else 0) = 1
  simp

end CrossingCounts

section Target

open Equiv Equiv.Perm

private def strandLeft {n : ℕ} (i : Generator n) : Fin n :=
  ⟨i.val, by have := i.isLt; omega⟩

private def strandRight {n : ℕ} (i : Generator n) : Fin n :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

private theorem strand_ne {n : ℕ} (i : Generator n) : strandLeft i ≠ strandRight i := by
  intro h
  have hh := congrArg Fin.val h
  change i.val = i.val + 1 at hh
  omega

private def crossing (n : ℕ) : BraidGroup n →* CrossingGroup (Fin n) :=
  braidLift (fun i => liftedSwap (strandLeft i) (strandRight i) (strand_ne i))
    (by
      intro i j h
      apply liftedSwap_comm
      all_goals
        intro he
        have hh := congrArg Fin.val he
        simp only [strandLeft, strandRight] at hh
        omega)
    (by
      intro i j h
      apply liftedSwap_braid_of_eq (strand_ne i) (strand_ne j) (Fin.ext h)
      intro he
      have hval := congrArg Fin.val he
      change i.val = j.val + 1 at hval
      omega)

@[simp] private theorem crossing_gen {n : ℕ} (i : Generator n) :
    crossing n (gen i) = liftedSwap (strandLeft i) (strandRight i) (strand_ne i) := by
  simp [crossing]

private theorem sumCounts_crossing (n : ℕ) :
    (sumCounts (Fin n)).comp (crossing n) = exponent n := by
  apply PresentedGroup.ext
  intro i
  change sumCounts _ (crossing n (gen i)) = exponent n (gen i)
  simp [exponent]

private def permutation (n : ℕ) : BraidGroup n →* Perm (Fin n) :=
  SemidirectProduct.rightHom.comp (crossing n)

private theorem permutation_surj {n : ℕ} (hn : 0 < n) :
    Function.Surjective (permutation n) := by
  cases n with
  | zero => omega
  | succ k =>
    apply MonoidHom.mrange_eq_top.mp
    apply top_unique
    rw [← mclosure_swap_castSucc_succ k, Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    let j : Generator (k + 1) := ⟨i.val, i.isLt⟩
    refine ⟨gen j, ?_⟩
    simp only [permutation, MonoidHom.comp_apply, crossing_gen, SemidirectProduct.rightHom_eq_right]
    change Equiv.swap (strandLeft j) (strandRight j) = Equiv.swap i.castSucc i.succ
    rfl

private theorem perm_fixed_of_commute {n : ℕ} (hn : 3 ≤ n) (p : Perm (Fin n))
    (h : ∀ q : Perm (Fin n), p * q = q * p) : p = 1 := by
  apply Equiv.ext
  intro a
  change p a = a
  by_contra ha
  obtain ⟨c, hca, hcp⟩ := Fin.exists_ne_and_ne_of_two_lt a (p a) (by omega)
  have he := congrArg (fun q : Perm (Fin n) => q a) (h (Equiv.swap a c))
  simp only [mul_apply, swap_apply_left, swap_apply_of_ne_of_ne ha hcp.symm] at he
  exact hca (p.injective he)

private theorem orderedPairs_transitive {α : Type*} [DecidableEq α] [Fintype α]
    (x y : StrandPair α) : ∃ p : Perm α, pairPerm p x = y := by
  rcases x with ⟨⟨a, b⟩, hx⟩
  rcases y with ⟨⟨c, d⟩, hy⟩
  have hab : a ≠ b := (Finset.mem_offDiag.mp hx).2.2
  have hcd : c ≠ d := (Finset.mem_offDiag.mp hy).2.2
  let p := Equiv.swap a c
  have hpa : p a = c := swap_apply_left _ _
  have hpb : c ≠ p b := hpa ▸ p.injective.ne hab
  refine ⟨Equiv.swap (p b) d * p, Subtype.ext ?_⟩
  change (Equiv.swap (p b) d (p a), Equiv.swap (p b) d (p b)) = (c, d)
  rw [hpa, swap_apply_of_ne_of_ne hpb hcd, swap_apply_left]

-- A central braid has the same signed crossing count on every ordered pair.
private theorem central_exponent {n : ℕ} (hn : 3 ≤ n) (z : BraidGroup n)
    (hz : ∀ y : BraidGroup n, Commute z y) :
    (↑(n * (n - 1)) : ℤ) ∣ (exponent n z).toAdd := by
  have hcomm (y : BraidGroup n) :
      crossing n z * crossing n y = crossing n y * crossing n z := by
    simpa only [map_mul] using congrArg (crossing n) (hz y).eq
  have hp : (crossing n z).right = 1 := by
    apply perm_fixed_of_commute hn
    intro q
    obtain ⟨y, hy⟩ := permutation_surj (by omega : 0 < n) q
    change (crossing n y).right = q at hy
    simpa only [SemidirectProduct.mul_right, hy] using
      congrArg SemidirectProduct.right (hcomm y)
  have hinv (q : Perm (Fin n)) :
      countsAction q (crossing n z).left = (crossing n z).left := by
    obtain ⟨y, hy⟩ := permutation_surj (by omega : 0 < n) q
    change (crossing n y).right = q at hy
    have he := congrArg SemidirectProduct.left (hcomm y)
    simp only [SemidirectProduct.mul_left, hp, map_one, MulAut.one_apply, hy] at he
    rw [mul_comm (crossing n z).left (crossing n y).left] at he
    exact (mul_left_cancel he).symm
  let i : Generator n := ⟨0, by omega⟩
  let x := strandPair (strandLeft i) (strandRight i) (strand_ne i)
  let c : ℤ := (crossing n z).left.toAdd x
  have hcoord (y : StrandPair (Fin n)) : (crossing n z).left.toAdd y = c := by
    obtain ⟨p, hp⟩ := orderedPairs_transitive x y
    have he := congrArg (fun v : Counts (Fin n) => v.toAdd (pairPerm p x)) (hinv p)
    change (crossing n z).left.toAdd ((pairPerm p).symm (pairPerm p x)) =
      (crossing n z).left.toAdd (pairPerm p x) at he
    rw [Equiv.symm_apply_apply, hp] at he
    exact he.symm
  have hcard : Fintype.card (StrandPair (Fin n)) = n * (n - 1) := by
    simp only [StrandPair, Fintype.card_coe, Finset.offDiag_card,
      Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  refine ⟨c, ?_⟩
  rw [← sumCounts_crossing n]
  change (∑ p : StrandPair (Fin n), (crossing n z).left.toAdd p) = ↑(n * (n - 1)) * c
  simp only [hcoord, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

end Target

private def twist (n : ℕ) : BraidGroup n := word (natGen n) 0 (n - 1) ^ n

private theorem twist_central {n : ℕ} (hn : 2 ≤ n) (x : BraidGroup n) :
    Commute (twist n) x := by
  have he : n - 2 + 1 = n - 1 := by omega
  have hf : n - 2 + 2 = n := by omega
  have hgen (i : Generator n) : Commute (twist n) (gen i) := by
    have hi : i.val < n - 2 + 1 := by rw [he]; exact i.isLt
    have hh := fullTwist_commute (natGen n) (n - 2)
      (fun a b hab hl => natGen_comm n hab (by omega))
      (fun a ha => natGen_braid n (by omega)) i.val hi
    rw [he, hf, natGen_of_lt i.isLt] at hh
    exact hh
  have hx := PresentedGroup.generated_by (artinRelators n)
    (Subgroup.centralizer {twist n})
    (fun i => Subgroup.mem_centralizer_singleton_iff.mpr (hgen i).eq.symm) x
  exact (Subgroup.mem_centralizer_singleton_iff.mp hx).symm

private theorem exponent_twist (n : ℕ) :
    (exponent n (twist n)).toAdd = (↑(n * (n - 1)) : ℤ) := by
  have hword (k : ℕ) (h : k ≤ n - 1) :
      (exponent n (word (natGen n) 0 k)).toAdd = (k : ℤ) := by
    induction k with
    | zero => simp [word]
    | succ k ih =>
      simp only [word, Nat.zero_add, map_mul, toAdd_mul,
        ih (by omega), natGen_of_lt (by omega : k < n - 1), exponent_gen, Nat.cast_succ]
  rw [twist, map_pow, Int.toAdd_pow, hword _ le_rfl]
  simp [mul_comm]

private def scale (c : ℤ) : Multiplicative ℤ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (c * x.toAdd)
  map_one' := Multiplicative.toAdd.injective (mul_zero c)
  map_mul' x y := Multiplicative.toAdd.injective (mul_add c x.toAdd y.toAdd)

private theorem exponent_factor {n : ℕ} (f : BraidGroup n →* Multiplicative ℤ) :
    ∃ c : ℤ, ∀ x : BraidGroup n, (f x).toAdd = c * (exponent n x).toAdd := by
  let c := (f (natGen n 0)).toAdd
  have hs (i : ℕ) (hi : i < n - 1) : (f (natGen n i)).toAdd = c := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have he := congrArg (fun x => (f x).toAdd) (natGen_braid n hi)
      simp only [map_mul, toAdd_mul] at he
      linarith [ih (by omega)]
  have heq : f = (scale c).comp (exponent n) := by
    apply PresentedGroup.ext
    intro i
    change f (gen i) = (scale c) (exponent n (gen i))
    apply Multiplicative.toAdd.injective
    change (f (gen i)).toAdd = c * (exponent n (gen i)).toAdd
    rw [exponent_gen, mul_one]
    simpa only [natGen_of_lt i.isLt] using hs i.val i.isLt
  exact ⟨c, fun x => congrArg (fun g : BraidGroup n →* Multiplicative ℤ => (g x).toAdd) heq⟩

end OMA_mo_365463

open OMA.S_mo_365463 OMA_mo_365463 in
theorem OMA.solution : type_of% @OMA.S_mo_365463.main := by
  intro m n hm hmn
  rintro ⟨f, hf⟩
  have hn : 3 ≤ n := by omega
  obtain ⟨c, hc⟩ := exponent_factor ((exponent n).comp f)
  let first : Generator n := ⟨0, by omega⟩
  obtain ⟨y, hy⟩ := hf (gen first)
  have hunit : c * (exponent m y).toAdd = 1 := by
    simpa only [MonoidHom.comp_apply, hy, exponent_gen] using (hc y).symm
  have hcentral (z : BraidGroup n) : Commute (f (twist m)) z := by
    obtain ⟨x, rfl⟩ := hf z
    exact (twist_central hm x).map f
  obtain ⟨k, hk⟩ := central_exponent hn (f (twist m)) hcentral
  have he : c * (↑(m * (m - 1)) : ℤ) = ↑(n * (n - 1)) * k := by
    simpa only [MonoidHom.comp_apply, exponent_twist] using (hc (twist m)).symm.trans hk
  have hd : (↑(n * (n - 1)) : ℤ) ∣ (↑(m * (m - 1)) : ℤ) := by
    refine ⟨k * (exponent m y).toAdd, ?_⟩
    calc
      (↑(m * (m - 1)) : ℤ) = (c * (exponent m y).toAdd) * ↑(m * (m - 1)) := by
        rw [hunit, one_mul]
      _ = (c * ↑(m * (m - 1))) * (exponent m y).toAdd := by ring
      _ = _ := by rw [he, mul_assoc]
  have hdiv : n * (n - 1) ∣ m * (m - 1) := Int.natCast_dvd_natCast.mp hd
  have hlt : m * (m - 1) < n * (n - 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega : m - 1 < n - 1) (by omega : 0 < m)
      |>.trans_le (Nat.mul_le_mul_right _ hmn.le)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdiv)
