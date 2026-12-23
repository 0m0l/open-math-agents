import OMAStatements.S_oeis_a080572

/-!
# A080572. Local development against Lean and Mathlib v4.33.1

The definitions are copied from statements/oeis-a080572.lean.
The final reduction takes explicit hypotheses. The power-of-two result is unconditional.
-/

namespace A080572

def bitAndCount (n : ℕ) : ℕ :=
  (((Finset.range n).product (Finset.range n)).filter fun p => (p.1 &&& p.2) ≠ 0).card

abbrev f := bitAndCount

section Counting
open Finset

private def hit (i j : ℕ) : ℕ := if (i &&& j) ≠ 0 then 1 else 0

private lemma f_sum (n : ℕ) :
    f n = ∑ i ∈ range n, ∑ j ∈ range n, hit i j := by
  unfold f bitAndCount
  rw [card_filter]
  exact sum_product' (range n) (range n) hit

private lemma sum_split_bit (m : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ range (2 * m), g i =
      (∑ i ∈ range m, g (Nat.bit false i)) + (∑ i ∈ range m, g (Nat.bit true i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ,
      Nat.bit_false_apply, Nat.bit_true_apply]
    omega

private lemma hit_even (i j : ℕ) (b : Bool) :
    hit (Nat.bit false i) (Nat.bit b j) = hit i j := by
  simp only [hit, Nat.land_bit, ne_eq, Nat.bit_eq_zero_iff]
  simp

private lemma hit_odd_even (i j : ℕ) :
    hit (Nat.bit true i) (Nat.bit false j) = hit i j := by
  simp only [hit, Nat.land_bit, ne_eq, Nat.bit_eq_zero_iff]
  simp

private lemma hit_odd (i j : ℕ) :
    hit (Nat.bit true i) (Nat.bit true j) = 1 := by
  simp only [hit, Nat.land_bit, ne_eq, Nat.bit_eq_zero_iff]
  simp

theorem f_even (m : ℕ) : f (2 * m) = m ^ 2 + 3 * f m := by
  simp only [f_sum, sum_split_bit, hit_even, hit_odd_even, hit_odd, sum_add_distrib,
    sum_const, card_range, Nat.nsmul_eq_mul, mul_one, sq]
  omega

private lemma f_step (m : ℕ) (hm : 0 < m) :
    f (m + 1) = f m + 2 * (∑ j ∈ range m, hit m j) + 1 := by
  have comm : (∑ i ∈ range m, hit i m) = ∑ i ∈ range m, hit m i := by
    apply sum_congr rfl
    intro i _
    simp only [hit, Nat.and_comm i m]
  have diag : hit m m = 1 := by simp [hit, Nat.ne_of_gt hm]
  simp only [f_sum, sum_range_succ, sum_add_distrib, comm, diag]
  omega

theorem f_odd (m : ℕ) (hm : 0 < m) :
    f (2 * m + 1) = m ^ 2 + f m + 2 * f (m + 1) - 1 := by
  have row : (∑ j ∈ range (2 * m), hit (2 * m) j) = 2 * (∑ j ∈ range m, hit m j) := by
    rw [sum_split_bit]
    change (∑ j ∈ range m, hit (Nat.bit false m) (Nat.bit false j)) +
      (∑ j ∈ range m, hit (Nat.bit false m) (Nat.bit true j)) = _
    simp only [hit_even, two_mul]
  rw [f_step _ (by omega), f_even, f_step m hm, row]
  omega

end Counting

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) (Fin n)

def IsLatin {n : ℕ} (L : Square n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ ∀ j, Function.Bijective (fun i => L i j)

def Determines {n : ℕ} (L : Square n) (C : Finset (Fin n × Fin n)) : Prop :=
  ∀ M : Square n, IsLatin M → (∀ p ∈ C, M p.1 p.2 = L p.1 p.2) → M = L

def IsCritical {n : ℕ} (L : Square n) (C : Finset (Fin n × Fin n)) : Prop :=
  IsLatin L ∧ Determines L C ∧ ∀ D ⊂ C, ¬ Determines L D

/-- Each clue lies in an intercalate meeting the clue set only there. -/
def HasPrivate {n : ℕ} (L : Square n) (C : Finset (Fin n × Fin n)) : Prop :=
  ∀ i j, (i,j) ∈ C → ∃ k l, k ≠ i ∧ l ≠ j ∧ L k l = L i j ∧ L k j = L i l ∧
    (k,j) ∉ C ∧ (i,l) ∉ C ∧ (k,l) ∉ C

/-- Flip the private intercalate of any clue missing from the proposed subset. -/
theorem critical_of_private {n : ℕ} {L : Square n} {C : Finset (Fin n × Fin n)}
    (hL : IsLatin L) (hD : Determines L C) (hp : HasPrivate L C) : IsCritical L C := by
  refine ⟨hL, hD, ?_⟩
  intro D hDC hdet
  obtain ⟨⟨i,j⟩, hij, hmiss⟩ := Finset.exists_of_ssubset hDC
  obtain ⟨k,l,_,hl,ha,hb,hkj,hil,hkl⟩ := hp i j hij
  let M : Square n := Matrix.of fun x y =>
    if x = i ∨ x = k then L x (Equiv.swap j l y) else L x y
  have hM : IsLatin M := by
    constructor
    · intro x
      change Function.Bijective (fun y => M x y)
      by_cases hx : x = i ∨ x = k
      · simpa [M, hx, Function.comp_def] using (hL.1 x).comp (Equiv.swap j l).bijective
      · simpa [M, hx] using hL.1 x
    · intro y
      by_cases hy : y = j ∨ y = l
      · have hcol : (fun x => M x y) = (fun x => L x y) ∘ Equiv.swap i k := by
          funext x
          by_cases hx : x = i ∨ x = k
          · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [M, ha, hb]
          · obtain ⟨hi,hk⟩ := not_or.mp hx
            simp [M, hx, Equiv.swap_apply_of_ne_of_ne hi hk]
        rw [hcol]
        exact (hL.2 y).comp (Equiv.swap i k).bijective
      · obtain ⟨hj,hl'⟩ := not_or.mp hy
        simpa [M, Equiv.swap_apply_of_ne_of_ne hj hl'] using hL.2 y
  have hsame : M = L := by
    apply hdet M hM
    rintro ⟨x,y⟩ hxy
    by_cases hx : x = i ∨ x = k
    · by_cases hy : y = j ∨ y = l
      · have hC := hDC.1 hxy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hmiss hxy).elim
        · exact (hil hC).elim
        · exact (hkj hC).elim
        · exact (hkl hC).elim
      · obtain ⟨hj,hl'⟩ := not_or.mp hy
        simp [M, Equiv.swap_apply_of_ne_of_ne hj hl']
    · simp [M, hx]
  apply hl
  apply (hL.1 i).1
  simpa [M] using congrArg (fun A : Square n => A i j) hsame

/-- Every wrong symbol is already visible in the row or column. -/
def Forced {n : ℕ} (L : Square n) (K : Fin n → Fin n → Prop) (i j : Fin n) : Prop :=
  ∀ s, s ≠ L i j → (∃ l, K i l ∧ L i l = s) ∨ (∃ k, K k j ∧ L k j = s)

/-- Single-cell propagation reaches the entire board. On a finite board this
is equivalent to existence of a filling order, by running propagation to a fixed point. -/
def Fills {n : ℕ} (L : Square n) (C : Finset (Fin n × Fin n)) : Prop :=
  ∀ K : Fin n → Fin n → Prop, (∀ i j, (i,j) ∈ C → K i j) →
    (∀ i j, Forced L K i j → K i j) → ∀ i j, K i j

theorem Fills.determines {n : ℕ} {L : Square n} {C : Finset (Fin n × Fin n)}
    (h : Fills L C) : Determines L C := by
  intro M hM agree
  apply Matrix.ext
  apply h (fun i j => M i j = L i j) (fun i j => agree (i,j))
  intro i j hf
  by_contra ne
  rcases hf _ ne with ⟨l, hl, he⟩ | ⟨k, hk, he⟩
  · have : l = j := (hM.1 i).1 (hl.trans he)
    exact ne (this ▸ hl : M i j = L i j)
  · have : k = i := (hM.2 j).1 (hk.trans he)
    exact ne (this ▸ hk : M i j = L i j)

structure CleanCriticalSet (n : ℕ) where
  L : Square n
  C : Finset (Fin n × Fin n)
  latin : IsLatin L
  fill : Fills L C
  inter : HasPrivate L C

theorem CleanCriticalSet.critical {n : ℕ} (S : CleanCriticalSet n) : IsCritical S.L S.C :=
  critical_of_private S.latin S.fill.determines S.inter

namespace Lift

variable {m : ℕ}

/-- A block bit followed by a local coordinate. -/
def coord (m : ℕ) : Bool × Fin m ≃ Fin (2 * m) :=
  (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv

abbrev atBit (a : Bool) (i : Fin m) := coord m (a,i)

@[simp] theorem atBit_eq {a b : Bool} {i j : Fin m} :
    atBit a i = atBit b j ↔ a = b ∧ i = j := by
  simp [atBit]

theorem splitCoord (x : Fin (2 * m)) : ∃ a i, x = atBit a i :=
  ⟨_, _, ((coord m).apply_symm_apply x).symm⟩

def square (L : Square m) : Square (2 * m) :=
  Matrix.of fun x y =>
    let u := (coord m).symm x
    let v := (coord m).symm y
    atBit (u.1 ^^ v.1) (L u.2 v.2)

@[simp] theorem square_apply (L : Square m) (a b : Bool) (i j : Fin m) :
    square L (atBit a i) (atBit b j) = atBit (a ^^ b) (L i j) := by
  simp [square, atBit]

theorem latin {L : Square m} (h : IsLatin L) : IsLatin (square L) := by
  constructor
  · intro x
    apply Finite.injective_iff_bijective.mp
    intro y z
    obtain ⟨a,i,rfl⟩ := splitCoord x
    obtain ⟨b,j,rfl⟩ := splitCoord y
    obtain ⟨c,k,rfl⟩ := splitCoord z
    simp only [square_apply, atBit_eq, Bool.xor_right_inj]
    exact fun e => ⟨e.1, (h.1 i).1 e.2⟩
  · intro y
    apply Finite.injective_iff_bijective.mp
    intro x z
    obtain ⟨a,i,rfl⟩ := splitCoord x
    obtain ⟨b,j,rfl⟩ := splitCoord y
    obtain ⟨c,k,rfl⟩ := splitCoord z
    simp only [square_apply, atBit_eq, Bool.xor_left_inj]
    exact fun e => ⟨e.1, (h.2 j).1 e.2⟩

private def tile (m : ℕ) :
    ((Bool × Bool) × (Fin m × Fin m)) ↪ (Fin (2*m) × Fin (2*m)) where
  toFun p := (atBit p.1.1 p.2.1, atBit p.1.2 p.2.2)
  inj' := by
    rintro ⟨⟨a,b⟩,i,j⟩ ⟨⟨c,d⟩,k,l⟩
    simp only [Prod.mk.injEq, atBit_eq]
    exact fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩

private def other : Finset (Bool × Bool) :=
  {(false,false), (false,true), (true,false)}

private theorem mem_other (a b : Bool) :
    (a,b) ∈ other ↔ ¬(a = true ∧ b = true) := by cases a <;> cases b <;> decide

def clues (C : Finset (Fin m × Fin m)) : Finset (Fin (2*m) × Fin (2*m)) :=
  ((({(true,true)} : Finset (Bool × Bool)) ×ˢ (Finset.univ : Finset (Fin m × Fin m))).disjUnion
    (other ×ˢ C) (by
      rw [Finset.disjoint_left]
      rintro ⟨⟨a,b⟩,i,j⟩
      cases a <;> cases b <;> simp [mem_other])).map (tile m)

@[simp] theorem mem_clues (C : Finset (Fin m × Fin m)) (a b : Bool) (i j : Fin m) :
    (atBit a i, atBit b j) ∈ clues C ↔ (a = true ∧ b = true) ∨ (i,j) ∈ C := by
  unfold clues
  change tile m ((a,b),i,j) ∈ _ ↔ _
  rw [Finset.mem_map', Finset.mem_disjUnion]
  cases a <;> cases b <;> simp [mem_other]

theorem card_clues (C : Finset (Fin m × Fin m)) :
    (clues C).card = m ^ 2 + 3 * C.card := by
  have h : other.card = 3 := by decide
  rw [clues, Finset.card_map, Finset.card_disjUnion]
  rw [Finset.card_product, Finset.card_product]
  simp [h, Nat.pow_two]

/-- A completed neighbour rules out every symbol with the wrong bit. -/
private theorem fill_block (S : CleanCriticalSet m) (K : Fin (2*m) → Fin (2*m) → Prop)
    (init : ∀ x y, (x,y) ∈ clues S.C → K x y)
    (step : ∀ x y, Forced (square S.L) K x y → K x y)
    (a b : Bool)
    (adj : (∀ i l, K (atBit a i) (atBit (!b) l)) ∨
           (∀ k j, K (atBit (!a) k) (atBit b j))) :
    ∀ i j, K (atBit a i) (atBit b j) := by
  apply S.fill (fun i j => K (atBit a i) (atBit b j))
  · exact fun i j h => init _ _ ((mem_clues ..).mpr (.inr h))
  intro i j hf
  apply step
  intro s hs
  obtain ⟨c,t,rfl⟩ := splitCoord s
  rw [square_apply] at hs
  by_cases e : c = (a ^^ b)
  · subst c
    rcases hf t (fun eq => hs (by rw [eq])) with ⟨l,hl,el⟩ | ⟨k,hk,ek⟩
    · exact .inl ⟨atBit b l, hl, by rw [square_apply, el]⟩
    · exact .inr ⟨atBit a k, hk, by rw [square_apply, ek]⟩
  · rcases adj with hor | ver
    · obtain ⟨l,hl⟩ := (S.latin.1 i).2 t
      have hc : (a ^^ (!b)) = c := by
        cases a <;> cases b <;> cases c <;> first | rfl | contradiction
      exact .inl ⟨atBit (!b) l, hor i l, by rw [square_apply, hc, hl]⟩
    · obtain ⟨k,hk⟩ := (S.latin.2 j).2 t
      have hc : ((!a) ^^ b) = c := by
        cases a <;> cases b <;> cases c <;> first | rfl | contradiction
      exact .inr ⟨atBit (!a) k, ver k j, by rw [square_apply, hc, show S.L k j = t from hk]⟩

theorem fills (S : CleanCriticalSet m) : Fills (square S.L) (clues S.C) := by
  intro K init step x y
  have h11 : ∀ i j : Fin m, K (atBit true i) (atBit true j) :=
    fun _ _ => init _ _ ((mem_clues ..).mpr (.inl ⟨rfl,rfl⟩))
  have h10 := fill_block S K init step true false (.inl h11)
  have h01 := fill_block S K init step false true (.inr h11)
  have h00 := fill_block S K init step false false (.inl h01)
  obtain ⟨a,i,rfl⟩ := splitCoord x
  obtain ⟨b,j,rfl⟩ := splitCoord y
  cases a <;> cases b
  · exact h00 i j
  · exact h01 i j
  · exact h10 i j
  · exact h11 i j

theorem inter {L : Square m} {C : Finset (Fin m × Fin m)} (hp : HasPrivate L C) :
    HasPrivate (square L) (clues C) := by
  intro x y h
  obtain ⟨a,i,rfl⟩ := splitCoord x
  obtain ⟨b,j,rfl⟩ := splitCoord y
  rw [mem_clues] at h
  by_cases full : a = true ∧ b = true
  · obtain ⟨rfl,rfl⟩ := full
    by_cases hc : (i,j) ∈ C
    · obtain ⟨k,l,_,_,ha,hb,hk,hl,hkl⟩ := hp i j hc
      refine ⟨atBit false k, atBit false l, ?_⟩
      simp [ha,hb,hk,hl,hkl]
    · refine ⟨atBit false i, atBit false j, ?_⟩
      simp [hc]
  · obtain ⟨k,l,hki,hlj,ha,hb,hk,hl,hkl⟩ := hp i j (h.resolve_left full)
    refine ⟨atBit a k, atBit b l, ?_⟩
    simp only [ne_eq, atBit_eq, true_and, square_apply, ha, hb, mem_clues]
    simp [hki,hlj,full,hk,hl,hkl]

end Lift

namespace CleanCriticalSet

def double {m : ℕ} (S : CleanCriticalSet m) : CleanCriticalSet (2*m) where
  L := Lift.square S.L
  C := Lift.clues S.C
  latin := Lift.latin S.latin
  fill := Lift.fills S
  inter := Lift.inter S.inter

theorem card_double {m : ℕ} (S : CleanCriticalSet m) :
    S.double.C.card = m ^ 2 + 3 * S.C.card := Lift.card_clues S.C

def one : CleanCriticalSet 1 where
  L := Matrix.of fun _ _ => 0
  C := ∅
  latin := by
    constructor <;> intro i <;> apply Finite.injective_iff_bijective.mp
      <;> exact fun _ _ _ => Subsingleton.elim _ _
  fill := by
    intro K _ step i j
    exact step i j fun _ h => (h (Subsingleton.elim _ _)).elim
  inter := by simp [HasPrivate]

def two : CleanCriticalSet 2 := one.double

theorem card_one : one.C.card = 0 := rfl
theorem card_two : two.C.card = 1 := by
  rw [two, card_double, card_one]
  decide

end CleanCriticalSet

/-- The original existential conclusion at a fixed order. -/
def GoalAt (n : ℕ) : Prop :=
  ∃ (L : Square n) (C : Finset (Fin n × Fin n)), IsCritical L C ∧ bitAndCount n ≤ C.card

/-- Retain a protected subset of a determining set. The alternative completions
may use trades of any size and need only be supplied for the protected clues. -/
theorem protected_subset {n : ℕ} {L : Square n} {T P : Finset (Fin n × Fin n)}
    (lat : IsLatin L) (det : Determines L T) (sub : P ⊆ T)
    (alt : ∀ p ∈ P, ∃ M : Square n, IsLatin M ∧ M ≠ L ∧
      ∀ q ∈ T, q ≠ p → M q.1 q.2 = L q.1 q.2) :
    ∃ C ⊆ T, P ⊆ C ∧ IsCritical L C := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : ∀ D ⊂ T, ¬ Determines L D
    · exact ⟨T, fun _ hq => hq, sub, lat, det, h⟩
    obtain ⟨D, h⟩ := not_forall.mp h
    obtain ⟨hD, hn⟩ := Classical.not_imp.mp h
    have dD := not_not.mp hn
    have hp : P ⊆ D := by
      intro p hP
      by_contra miss
      obtain ⟨M, hM, ne, agree⟩ := alt p hP
      exact ne (dD M hM fun q hq => agree q (hD.1 hq) (fun e => miss (e ▸ hq)))
    have altD : ∀ p ∈ P, ∃ M : Square n, IsLatin M ∧ M ≠ L ∧
        ∀ q ∈ D, q ≠ p → M q.1 q.2 = L q.1 q.2 := by
      intro p hP
      obtain ⟨M, hM, ne, agree⟩ := alt p hP
      exact ⟨M, hM, ne, fun q hq => agree q (hD.1 hq)⟩
    obtain ⟨C, hC, hPC, crit⟩ := ih D hD dD hp altD
    exact ⟨C, fun _ hq => hD.1 (hC hq), hPC, crit⟩

structure ProtectedSet (n : ℕ) where
  L : Square n
  T : Finset (Fin n × Fin n)
  P : Finset (Fin n × Fin n)
  latin : IsLatin L
  det : Determines L T
  sub : P ⊆ T
  trades : ∀ p ∈ P, ∃ M : Square n, IsLatin M ∧ M ≠ L ∧
    ∀ q ∈ T, q ≠ p → M q.1 q.2 = L q.1 q.2

theorem ProtectedSet.goal {n : ℕ} (S : ProtectedSet n) (size : f n ≤ S.P.card) : GoalAt n := by
  obtain ⟨C, _, h, crit⟩ := protected_subset S.latin S.det S.sub S.trades
  exact ⟨S.L, C, crit, size.trans (Finset.card_le_card h)⟩

theorem power_clean (k : ℕ) : ∃ S : CleanCriticalSet (2 ^ k), S.C.card = f (2 ^ k) := by
  induction k with
  | zero =>
    rw [Nat.pow_zero]
    exact ⟨.one, by rw [CleanCriticalSet.card_one]; decide⟩
  | succ k ih =>
    obtain ⟨S,h⟩ := ih
    rw [Nat.pow_succ']
    exact ⟨S.double, by rw [CleanCriticalSet.card_double, f_even, h]⟩

theorem power_two (k : ℕ) : GoalAt (2 ^ k) := by
  obtain ⟨S,h⟩ := power_clean k
  exact ⟨S.L, S.C, S.critical, h.ge⟩

theorem clean_family {m : ℕ} (S : CleanCriticalSet m) (h : f m ≤ S.C.card) (k : ℕ) :
    GoalAt (2 ^ k * m) := by
  induction k generalizing m with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact ⟨S.L, S.C, S.critical, h⟩
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    apply ih S.double
    rw [f_even, CleanCriticalSet.card_double]
    omega

/- Open interfaces are propositions. All conditional results take explicit arguments. -/
def OddConstruction : Prop := ∀ m : ℕ, 0 < m → GoalAt (2*m+1)

/-- The asymmetric construction only has to protect this many clues. -/
def OddGlue : Prop := ∀ m : ℕ, 0 < m → ∃ S : ProtectedSet (2*m+1),
  m^2 + f m + 2*f (m+1) - 1 ≤ S.P.card

theorem odd_of_glue (glue : OddGlue) : OddConstruction := by
  intro m hm
  obtain ⟨S,h⟩ := glue m hm
  exact S.goal (by rw [f_odd m hm]; exact h)

/-- A sufficient condition for all even multiples of odd orders greater than one. -/
def FirstDoubleSeed : Prop := ∀ m : ℕ, 0 < m →
  ∃ S : CleanCriticalSet (2*(2*m+1)), f (2*(2*m+1)) ≤ S.C.card

/-- A weaker interface permits separate, ordinary witnesses at every even multiple. -/
def EvenTowers : Prop := ∀ m : ℕ, 0 < m → ∀ k : ℕ, GoalAt (2^k * (2*(2*m+1)))

theorem towers_of_seed (seed : FirstDoubleSeed) : EvenTowers := by
  intro m hm k
  obtain ⟨S,h⟩ := seed m hm
  exact clean_family S h k

theorem reduction (odd : OddConstruction) (even : EvenTowers) :
    ∀ n : ℕ, 0 < n → ∃ (L : Square n) (C : Finset (Fin n × Fin n)),
      IsCritical L C ∧ bitAndCount n ≤ C.card := by
  have aux (q : ℕ) (hq : 0 < q) : ∀ k : ℕ, GoalAt (2^k * q) := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro k
      by_cases one : q = 1
      · rw [one, Nat.mul_one]
        exact power_two k
      rcases Nat.mod_two_eq_zero_or_one q with he | ho
      · have e : q = 2 * (q/2) := by omega
        have r := ih (q/2) (by omega) (by omega) (k+1)
        rw [Nat.pow_succ, Nat.mul_assoc, ← e] at r
        exact r
      · have e : q = 2 * (q/2) + 1 := by omega
        have pos : 0 < q/2 := by omega
        rw [e]
        cases k with
        | zero => rw [Nat.pow_zero, Nat.one_mul]; exact odd _ pos
        | succ k => rw [Nat.pow_succ, Nat.mul_assoc]; exact even _ pos k
  intro n hn
  have r := aux n hn 0
  rw [Nat.pow_zero, Nat.one_mul] at r
  exact r

theorem main_of_glue_and_seed (glue : OddGlue) (seed : FirstDoubleSeed) :
    ∀ n : ℕ, 0 < n →
      ∃ (L : Square n) (C : Finset (Fin n × Fin n)), IsCritical L C ∧ bitAndCount n ≤ C.card :=
  reduction (odd_of_glue glue) (towers_of_seed seed)

end A080572

/-!
# A080572: sparse repair of the Boolean square

The theorems `minus_one`, `minus_two` and `minus_three` give critical sets of
cardinality exactly `f n + 1`.  They all instantiate `repair_family`.

A point is a full block with a low coordinate, or a point of the short tail.
Distinct full blocks use XOR.  A full block together with the tail is a
small Latin square, R for block zero and D otherwise.  The three-block
restriction on 0, i and the complement of i transports the same finite
trade certificate to every positive i.

Only the definitions of the matrix problem are repeated here, in a separate
namespace so this file can be imported alongside the development module.
The concrete proofs use kernel reduction of finite checks.
-/

namespace A080572.Repair

def bitAndCount (n : ℕ) : ℕ :=
  (((Finset.range n).product (Finset.range n)).filter fun p => (p.1 &&& p.2) ≠ 0).card

abbrev f := bitAndCount
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) (Fin n)

def IsLatin {n : ℕ} (L : Square n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ ∀ j, Function.Bijective (fun i => L i j)

def Determines {n : ℕ} (L : Square n) (C : Finset (Fin n × Fin n)) : Prop :=
  ∀ M : Square n, IsLatin M → (∀ p ∈ C, M p.1 p.2 = L p.1 p.2) → M = L

def IsCritical {n : ℕ} (L : Square n) (C : Finset (Fin n × Fin n)) : Prop :=
  IsLatin L ∧ Determines L C ∧ ∀ D ⊂ C, ¬ Determines L D

/-- Local alphabet of one full block and the tail. -/
abbrev I (b t : ℕ) := Fin b ⊕ Fin t

/-- Global alphabet of m full blocks and the shared tail. -/
abbrev X (m b t : ℕ) := (Fin m × Fin b) ⊕ Fin t
abbrev Op (α : Type) := α → α → α
abbrev Mask (α : Type) := α → α → Prop

/-- Injectivity suffices on the finite alphabets used below. -/
def Latin {α : Type} (L : Op α) : Prop :=
  (∀ i, Function.Injective (L i)) ∧ ∀ j, Function.Injective (fun i => L i j)

def Forced {α : Type} (L : Op α) (K : Mask α) (i j : α) : Prop :=
  ∀ s, s ≠ L i j → (∃ l, K i l ∧ L i l = s) ∨ (∃ k, K k j ∧ L k j = s)

def Fills {α : Type} (L : Op α) (C : Mask α) : Prop :=
  ∀ K : Mask α, (∀ i j, C i j → K i j) →
    (∀ i j, Forced L K i j → K i j) → ∀ i j, K i j

/-- A second Latin square agreeing on every other clue. -/
def Pin {α : Type} (L : Op α) (C : Mask α) (a b : α) : Prop :=
  ∃ M : Op α, Latin M ∧ M a b ≠ L a b ∧
    ∀ i j, C i j → (i ≠ a ∨ j ≠ b) → M i j = L i j

def bit {m : ℕ} (i j : Fin m) : Prop := i.val &&& j.val ≠ 0

/-- High part of the off-diagonal law. The modulus is inert for distinct inputs. -/
def hh {m : ℕ} (i j : Fin m) : Fin m :=
  ⟨(m ^^^ i.val ^^^ j.val) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- R and D agree on the tail subsquare of order t.
C is the mask on R. The off-diagonal blocks use the separate low operation. -/
structure Tile (b t : ℕ) where
  low : Op (Fin b)
  R : Op (I b t)
  D : Op (I b t)
  C : Mask (I b t)

variable {m b t : ℕ}

def emb (i : Fin m) : I b t → X m b t
  | .inl u => .inl (i,u)
  | .inr u => .inr u

/-- Replace the AND mask only on block zero together with the tail. -/
def mask (T : Tile b t) : Mask (X m b t)
  | .inl (i,u), .inl (j,v) =>
    if i.val = 0 ∧ j.val = 0 then T.C (.inl u) (.inl v) else bit i j ∨ bit u v
  | .inl (i,u), .inr v => if i.val = 0 then T.C (.inl u) (.inr v) else True
  | .inr u, .inl (j,v) => if j.val = 0 then T.C (.inr u) (.inl v) else True
  | .inr u, .inr v => T.C (.inr u) (.inr v)

def localOp (T : Tile b t) (i : Fin m) := if i.val = 0 then T.R else T.D

def grid [NeZero m] (T : Tile b t) : Op (X m b t)
  | .inl (i,u), .inl (j,v) => if i = j then
      emb i (localOp T i (.inl u) (.inl v)) else .inl (hh i j,T.low u v)
  | .inl (i,u), .inr v => emb i (localOp T i (.inl u) (.inr v))
  | .inr u, .inl (j,v) => emb j (localOp T j (.inr u) (.inl v))
  | .inr u, .inr v => emb 0 (T.R (.inr u) (.inr v))

/-- The strengthened conclusion, with exactly one extra clue. -/
def Plus (n : ℕ) : Prop :=
  ∃ (L : Square n) (C : Finset (Fin n × Fin n)), IsCritical L C ∧ C.card = f n + 1

def Inter {α : Type} (L : Op α) (C : Mask α) (i j : α) : Prop :=
  ∃ k l, k ≠ i ∧ l ≠ j ∧ L k l = L i j ∧ L k j = L i l ∧
    ¬ C k j ∧ ¬ C i l ∧ ¬ C k l

/-- Finite requirements independent of the number of high bits. -/
structure Valid (T : Tile b t) : Prop where
  low : Latin T.low
  fillLow : Fills T.low bit
  inter : ∀ i j, bit i j → Inter T.low bit i j
  core : Latin T.R
  sat : Latin T.D
  tail : ∀ u v : Fin t, ∃ w, T.R (.inr u) (.inr v) = .inr w ∧
                                T.D (.inr u) (.inr v) = .inr w
  fill : Fills T.R T.C
  pins : ∀ i j, T.C i j → Pin T.R T.C i j
  /-- The three-block Latin law is supplied by the general assembly proof. -/
  localPins : Latin (grid (m:=3) T) → ∀ u v : I b t, ((∃ a, u = .inl a) ∨ (∃ a, v = .inl a)) →
    Pin (grid (m:=3) T) (mask T) (emb 1 u) (emb 1 v)

/- The deleted XOR high layer. All arithmetic is on natural values. -/

private theorem hi_xor_cancel {x y z : ℕ} (h : x ^^^ y = x ^^^ z) : y = z := by
  have e := congrArg (fun a => x ^^^ a) h
  simpa only [Nat.xor_xor_cancel_left] using e

theorem hh_val (hp : ∃ r : ℕ, m+1=2^r) (i j : Fin m) (h : i ≠ j) :
    (hh i j).val = m ^^^ i.val ^^^ j.val := by
  obtain ⟨r, hr⟩ := hp
  have hm : m < 2^r := hr ▸ Nat.lt_succ_self m
  have hl := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hm (i.isLt.trans hm)) (j.isLt.trans hm)
  have hn : m ^^^ i.val ^^^ j.val ≠ m := by
    intro e
    rw [Nat.xor_assoc] at e
    apply h
    exact Fin.ext (Nat.xor_eq_zero_iff.mp (hi_xor_cancel (e.trans (Nat.xor_zero m).symm)))
  exact Nat.mod_eq_of_lt (by omega)

theorem hh_comm (_hp : ∃ r : ℕ, m+1=2^r) (i j : Fin m) : hh i j = hh j i := by
  apply Fin.ext
  simp only [hh, Nat.xor_assoc, Nat.xor_comm i.val j.val]

theorem hh_ne_right (hp : ∃ r : ℕ, m+1=2^r) (i j : Fin m) (h : i ≠ j) :
    hh i j ≠ j := by
  intro e
  have he := (hh_val hp i j h).symm.trans (congrArg Fin.val e)
  have he' := congrArg (fun x => x ^^^ j.val) he
  have hz : m ^^^ i.val = 0 := by simpa only [Nat.xor_xor_cancel_right, Nat.xor_self] using he'
  exact i.isLt.ne' (Nat.xor_eq_zero_iff.mp hz)

theorem hh_ne_left (hp : ∃ r : ℕ, m+1=2^r) (i j : Fin m) (h : i ≠ j) :
    hh i j ≠ i := by
  rw [hh_comm hp i j]
  exact hh_ne_right hp j i h.symm

theorem hh_inj (hp : ∃ r : ℕ, m+1=2^r) (i j k : Fin m)
    (hij : i ≠ j) (hik : i ≠ k) (e : hh i j = hh i k) : j = k := by
  have he := congrArg Fin.val e
  rw [hh_val hp i j hij, hh_val hp i k hik] at he
  exact Fin.ext (hi_xor_cancel he)

theorem hh_inv (hp : ∃ r : ℕ, m+1=2^r) (i j : Fin m) (h : i ≠ j) :
    hh i (hh i j) = j := by
  apply Fin.ext
  rw [hh_val hp i _ (hh_ne_left hp i j h).symm, hh_val hp i j h, Nat.xor_xor_cancel_left]

theorem hi_partner [NeZero m] (hp : ∃ r : ℕ, m+1=2^r) (i : Fin m) (hi : i ≠ 0) :
    ∃ k, k ≠ 0 ∧ k ≠ i ∧ hh 0 i = k ∧ hh 0 k = i ∧ hh i k = 0 ∧ ¬bit i k := by
  refine ⟨hh 0 i, hh_ne_left hp _ _ hi.symm, hh_ne_right hp _ _ hi.symm, rfl,
    hh_inv hp _ _ hi.symm, ?_, ?_⟩
  · rw [hh_comm hp 0 i, hh_inv hp _ _ hi]
  · have he := hh_val hp 0 i hi.symm
    obtain ⟨r, hr⟩ := hp
    have hl : i.val < 2^r := by omega
    have hm : i.val &&& m = i.val := by
      have e : m = 2^r-1 := by omega
      have ex := Nat.and_two_pow_sub_one_of_lt_two_pow hl
      rw [← e] at ex
      exact ex
    unfold bit
    rw [he, Fin.val_zero, Nat.xor_zero, Nat.and_xor_distrib_left,
      hm, Nat.and_self, Nat.xor_self]
    exact not_not_intro rfl

private theorem hi_grow {a b d : ℕ} (hab : a &&& b = 0) (hd : d ≠ 0) :
    b < b ^^^ d ∨ a < a ^^^ d := by
  obtain ⟨r, hr, ht⟩ := Nat.exists_most_significant_bit hd
  have step (x : ℕ) (hx : x.testBit r = false) : x < x ^^^ d := by
    apply Nat.lt_of_testBit r hx
    · rw [Nat.testBit_xor, hx, hr]
      rfl
    · intro j hj
      simp only [Nat.testBit_xor, ht j hj, Bool.bne_false]
  cases hb : b.testBit r with
  | false => exact Or.inl (step b hb)
  | true =>
    have ha := congrArg (fun x : ℕ => x.testBit r) hab
    exact Or.inr (step a (by simpa only [Nat.testBit_and, hb, Bool.and_true,
      Nat.zero_testBit] using ha))

theorem hi_force [NeZero m] (hp : ∃ r : ℕ, m+1=2^r) (i j s : Fin m)
    (_hi : i ≠ 0) (_hj : j ≠ 0) (hij : i ≠ j) (hb : ¬bit i j)
    (hsi : s ≠ i) (hsj : s ≠ j) (hs : s ≠ hh i j) :
    (∃ l, l ≠ 0 ∧ i ≠ l ∧ j.val < l.val ∧ hh i l = s) ∨
    (∃ k, k ≠ 0 ∧ k ≠ j ∧ i.val < k.val ∧ hh k j = s) := by
  have grow := hi_grow (a := i.val) (b := j.val) (not_not.mp hb)
    (Nat.xor_ne_zero_iff.mpr (Fin.val_ne_of_ne hs.symm))
  rcases grow with h | h
  · rw [hh_val hp i j hij, ← Nat.xor_assoc, Nat.xor_comm j.val,
      Nat.xor_xor_cancel_right, ← hh_val hp i s hsi.symm] at h
    exact Or.inl ⟨hh i s, by intro e; rw [e, Fin.val_zero] at h; omega,
      (hh_ne_left hp i s hsi.symm).symm, h, hh_inv hp i s hsi.symm⟩
  · rw [hh_comm hp i j, hh_val hp j i hij.symm, ← Nat.xor_assoc, Nat.xor_comm i.val,
      Nat.xor_xor_cancel_right, ← hh_val hp j s hsj.symm] at h
    exact Or.inr ⟨hh j s, by intro e; rw [e, Fin.val_zero] at h; omega,
      hh_ne_left hp j s hsj.symm, h, (hh_comm hp _ _).trans (hh_inv hp j s hsj.symm)⟩

private theorem hi_cut_le (x y : ℕ) : x ^^^ (x &&& y) ≤ x := by
  apply Nat.le_of_testBit
  intro t
  cases hx : x.testBit t <;> simp [hx]

private theorem hi_cut_zero (x y : ℕ) : (x ^^^ (x &&& y)) &&& y = 0 := by
  rw [Nat.and_xor_distrib_right, Nat.and_assoc, Nat.and_self, Nat.xor_self]

theorem hi_inter (hp : ∃ r : ℕ, m+1=2^r) (i j : Fin m) (hij : i ≠ j) (hb : bit i j) :
    ∃ k l, k ≠ i ∧ l ≠ j ∧ k ≠ j ∧ i ≠ l ∧ k ≠ l ∧
      hh k l = hh i j ∧ hh k j = hh i l ∧ ¬bit k j ∧ ¬bit i l ∧ ¬bit k l := by
  let d := i.val &&& j.val
  have hd : d ≠ 0 := hb
  let k : Fin m := ⟨i.val ^^^ d, (hi_cut_le _ _).trans_lt i.isLt⟩
  let l : Fin m := ⟨j.val ^^^ d, by
    unfold d
    rw [Nat.and_comm]
    exact (hi_cut_le _ _).trans_lt j.isLt⟩
  have hk : k.val = i.val ^^^ d := rfl
  have hl : l.val = j.val ^^^ d := rfl
  have hki : k ≠ i := by
    intro e
    exact hd (hi_xor_cancel (hk.symm.trans ((congrArg Fin.val e).trans (Nat.xor_zero _).symm)))
  have hlj : l ≠ j := by
    intro e
    exact hd (hi_xor_cancel (hl.symm.trans ((congrArg Fin.val e).trans (Nat.xor_zero _).symm)))
  have bkj : k.val &&& j.val = 0 := hi_cut_zero _ _
  have bil : i.val &&& l.val = 0 := by
    rw [Nat.and_comm, hl]
    unfold d
    rw [Nat.and_comm i.val]
    exact hi_cut_zero _ _
  have hkj : k ≠ j := by
    intro e
    rw [e, Nat.and_self] at bkj
    exact hd (by unfold d; rw [bkj, Nat.and_zero])
  have hil : i ≠ l := by
    intro e
    rw [← e, Nat.and_self] at bil
    exact hd (by unfold d; rw [bil, Nat.zero_and])
  have hkl : k ≠ l := by
    intro e
    have he := hk.symm.trans ((congrArg Fin.val e).trans hl)
    rw [Nat.xor_comm i.val, Nat.xor_comm j.val] at he
    exact hij (Fin.ext (hi_xor_cancel he))
  refine ⟨k, l, hki, hlj, hkj, hil, hkl, ?_, ?_, not_not_intro bkj, not_not_intro bil, ?_⟩
  · apply Fin.ext
    rw [hh_val hp _ _ hkl, hh_val hp _ _ hij, hk, hl, Nat.xor_assoc, Nat.xor_assoc i.val,
      Nat.xor_comm j.val, Nat.xor_xor_cancel_left, Nat.xor_assoc]
  · apply Fin.ext
    rw [hh_val hp _ _ hkj, hh_val hp _ _ hil, hk, hl, Nat.xor_assoc, Nat.xor_assoc i.val,
      Nat.xor_comm d, Nat.xor_assoc]
  · apply not_not_intro
    rw [hl, Nat.and_xor_distrib_left, bkj]
    unfold d
    rw [Nat.and_comm i.val, ← Nat.and_assoc, bkj, Nat.zero_and, Nat.xor_zero]

/-! ## Latin property by restriction to full lines and tail lines -/

section Assembly
variable {T : Tile b t}
abbrev cell (i : Fin m) (u : Fin b) : X m b t := .inl (i,u)

theorem emb_inj (i : Fin m) : Function.Injective (emb (b:=b) (t:=t) i) := by
  rintro (u | u) (v | v) e <;> simp [emb] at e ⊢ <;> exact e

theorem emb_ne {i j : Fin m} (h : i ≠ j) (u : I b t) (v : Fin b) :
    emb i u ≠ cell j v := by
  cases u <;> simp [emb,cell,h]

variable [NeZero m]

theorem grid_diag (V : Valid T) (i : Fin m) (u v : I b t) :
    grid T (emb i u) (emb i v) = emb i (localOp T i u v) := by
  cases u <;> cases v <;> simp [grid,emb]
  rename_i a b'
  obtain ⟨w, hw, hw'⟩ := V.tail a b'
  by_cases e : i.val = 0 <;> simp_all [localOp]

theorem grid_cross (i j : Fin m) (h : i ≠ j) (u v : Fin b) :
    grid T (cell i u) (cell j v) = cell (hh i j) (T.low u v) := by
  simp [cell,grid,h]

omit [NeZero m] in
theorem local_latin (V : Valid T) (i : Fin m) : Latin (localOp T i) := by
  unfold localOp
  split
  · exact V.core
  · exact V.sat

omit [NeZero m] in
theorem local_tail (V : Valid T) (i : Fin m) (u v : Fin t) :
    ∃ w, localOp T i (.inr u) (.inr v) = .inr w := by
  obtain ⟨w,hr,hd⟩ := V.tail u v
  exact ⟨w,by unfold localOp; split <;> assumption⟩

omit [NeZero m] in
private theorem line_full (hp : ∃ r : ℕ, m+1 = 2^r) (i : Fin m)
    (F : X m b t → X m b t) (A : I b t → I b t) (B : Fin b → Fin b)
    (ha : Function.Injective A) (hb : Function.Injective B)
    (diag : ∀ u, F (emb i u) = emb i (A u))
    (cross : ∀ j, i ≠ j → ∀ u, F (cell j u) = cell (hh i j) (B u)) :
    Function.Injective F := by
  have decomp (x : X m b t) :
      (∃ u, x = emb i u) ∨ ∃ j v, i ≠ j ∧ x = cell j v := by
    rcases x with ⟨j,v⟩ | a
    · by_cases e : i = j
      · subst j; exact .inl ⟨.inl v,rfl⟩
      · exact .inr ⟨j,v,e,rfl⟩
    · exact .inl ⟨.inr a,rfl⟩
  intro x y eq
  rcases decomp x with ⟨u,rfl⟩ | ⟨j,u,hj,rfl⟩ <;>
    rcases decomp y with ⟨v,rfl⟩ | ⟨k,v,hk,rfl⟩
  · rw [diag,diag] at eq
    exact congrArg (emb i) (ha (emb_inj i eq))
  · rw [diag,cross k hk] at eq
    exact (emb_ne (hh_ne_left hp i k hk).symm _ _ eq).elim
  · rw [diag,cross j hj] at eq
    exact (emb_ne (hh_ne_left hp i j hj).symm _ _ eq.symm).elim
  · rw [cross j hj,cross k hk] at eq
    simp only [cell, Sum.inl.injEq, Prod.mk.injEq] at eq
    rw [hh_inj hp i j k hj hk eq.1, hb eq.2]

private theorem line_tail (F : X m b t → X m b t)
    (A : Fin m → I b t → I b t)
    (ha : ∀ i, Function.Injective (A i))
    (ht : ∀ i u, ∃ v, A i (.inr u) = .inr v)
    (diag : ∀ i u, F (emb i u) = emb i (A i u)) :
    Function.Injective F := by
  have one (i : Fin m) (u v : I b t) (e : F (emb i u) = F (emb i v)) :
      emb i u = emb i v := by
    rw [diag,diag] at e
    exact congrArg (emb i) (ha i (emb_inj i e))
  have keep (i : Fin m) (u : Fin b) : ∃ v, F (cell i u) = cell i v := by
    have onto : Function.Surjective (fun y : Fin t => (ht i y).choose) := by
      apply Finite.surjective_of_injective
      intro x y e
      change (ht i x).choose = (ht i y).choose at e
      have ee := (ht i x).choose_spec
      rw [e, ← (ht i y).choose_spec] at ee
      exact Sum.inr.inj (ha i ee)
    cases he : A i (.inl u) with
    | inl v =>
      exact ⟨v,(diag i (.inl u)).trans (congrArg (emb i) he)⟩
    | inr w =>
      obtain ⟨y,rfl⟩ := onto w
      cases ha i (he.trans (ht i y).choose_spec.symm)
  rintro (⟨i,u⟩ | u) (⟨j,v⟩ | v) e
  · obtain ⟨w,hw⟩ := keep i u
    obtain ⟨z,hz⟩ := keep j v
    have ij := congrArg Prod.fst (Sum.inl.inj (hw.symm.trans (e.trans hz)))
    change i = j at ij
    subst j
    exact one i (.inl u) (.inl v) e
  · exact one i (.inl u) (.inr v) e
  · exact one j (.inr u) (.inl v) e
  · exact one 0 (.inr u) (.inr v) e

theorem grid_latin (V : Valid T) (hp : ∃ r : ℕ, m+1 = 2^r) : Latin (grid (m:=m) T) := by
  constructor
  · rintro (⟨i,u⟩ | u)
    · exact line_full hp i _ (localOp T i (.inl u)) (T.low u)
        ((local_latin V i).1 _) (V.low.1 _) (grid_diag V i (.inl u))
        (fun j hij v => grid_cross i j hij u v)
    · exact line_tail _ (fun i => localOp T i (.inr u))
        (fun i => (local_latin V i).1 _) (fun i => local_tail V i u)
        (fun i => grid_diag V i (.inr u))
  · rintro (⟨i,u⟩ | u)
    · exact line_full hp i _ (fun v => localOp T i v (.inl u)) (fun v => T.low v u)
        ((local_latin V i).2 _) (V.low.2 _) (fun v => grid_diag V i v (.inl u))
        (fun j hij v => by rw [grid_cross j i hij.symm, hh_comm hp j i])
    · exact line_tail _ (fun i v => localOp T i v (.inr u))
        (fun i => (local_latin V i).2 _) (fun i v => local_tail V i v u)
        (fun i v => grid_diag V i v (.inr u))
end Assembly

/-! ## Propagation in descending high-index sum, then the axes, then R -/

section Propagation

private def Blocked {α : Type} (G : Op α) (K : Mask α) (x y s : α) : Prop :=
  (∃ l, K x l ∧ G x l = s) ∨ (∃ k, K k y ∧ G k y = s)

/-- Transfer a small filling order to a rectangle once all foreign symbols are blocked. -/
private theorem fill_block {α β : Type} {G : Op β} {L : Op α} {C : Mask α} {K : Mask β}
    (close : ∀ x y, Forced G K x y → K x y)
    (small : Fills L C) (R Q S : α → β)
    (action : ∀ u v, G (R u) (Q v) = S (L u v))
    (start : ∀ u v, C u v → K (R u) (Q v))
    (foreign : ∀ u v s, (∀ a, S a ≠ s) → Blocked G K (R u) (Q v) s) :
    ∀ u v, K (R u) (Q v) := by
  apply small (fun u v => K (R u) (Q v)) start
  intro u v h
  apply close
  intro s hs
  by_cases yes : ∃ a, S a = s
  · obtain ⟨a,rfl⟩ := yes
    have ne : a ≠ L u v := fun e => hs ((congrArg S e).trans (action u v).symm)
    rcases h a ne with ⟨l,hl,he⟩ | ⟨k,hk,he⟩
    · exact .inl ⟨Q l,hl,(action u l).trans (congrArg S he)⟩
    · exact .inr ⟨R k,hk,(action k v).trans (congrArg S he)⟩
  · exact foreign u v s (fun a e => yes ⟨a,e⟩)

variable {T : Tile b t} [NeZero m]

theorem core_action (V : Valid T) (u v : I b t) :
    grid T (emb (0 : Fin m) u) (emb 0 v) = emb 0 (T.R u v) := by
  simpa [localOp] using grid_diag V (0 : Fin m) u v

theorem core_mask (T : Tile b t) (u v : I b t) :
    mask T (emb (0 : Fin m) u) (emb 0 v) ↔ T.C u v := by
  cases u <;> cases v <;> simp [mask, emb]

omit [NeZero m] in
theorem mask_cross (i j : Fin m) (h : i ≠ j) (u v : Fin b) :
    mask T (cell i u) (cell j v) ↔ bit i j ∨ bit u v := by
  have ne : ¬ (i.val = 0 ∧ j.val = 0) := fun e => h (Fin.ext (e.1.trans e.2.symm))
  simp only [mask, if_neg ne]

theorem mask_sat (i : Fin m) (hi : i ≠ 0) (u : Fin b) (v : I b t) :
    mask T (cell i u) (emb i v) ∧ mask T (emb i v) (cell i u) := by
  have hn : i.val ≠ 0 := fun e => hi (Fin.ext e)
  cases v <;> simp [mask,cell,emb,bit,hn]

private theorem fill_positive (V : Valid T) (hp : ∃ r : ℕ, m+1=2^r)
    (K : Mask (X m b t)) (given : ∀ x y, mask T x y → K x y)
    (close : ∀ x y, Forced (grid T) K x y → K x y)
    (i j : Fin m) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    ∀ u v, K (cell i u) (cell j v) := by
  suffices allBlocks : ∀ n : ℕ, ∀ a c : Fin m, a ≠ 0 → c ≠ 0 → a ≠ c →
      2*m ≤ n + a.val + c.val → ∀ u v, K (cell a u) (cell c v) from
    allBlocks (2*m) i j hi hj hij (by omega)
  intro n
  induction n with
  | zero => intro a c _ _ _ h; omega
  | succ n ih =>
    intro a c ha hc hac size
    by_cases h : bit a c
    · exact fun u v => given _ _ ((mask_cross a c hac u v).mpr (.inl h))
    apply fill_block close V.fillLow (cell a) (cell c) (cell (hh a c))
      (grid_cross a c hac) (fun u v huv => given _ _ ((mask_cross a c hac u v).mpr (.inr huv)))
    intro u v s hs
    have left (w : I b t) : Blocked (grid T) K (cell a u) (cell c v) (emb a w) := by
      obtain ⟨l,hl⟩ := Finite.surjective_of_injective ((local_latin V a).1 (.inl u)) w
      exact .inl ⟨emb a l, given _ _ (mask_sat a ha u l).1,
        (grid_diag V a (.inl u) l).trans (congrArg (emb a) hl)⟩
    have right (w : I b t) : Blocked (grid T) K (cell a u) (cell c v) (emb c w) := by
      obtain ⟨k,hk⟩ := Finite.surjective_of_injective ((local_latin V c).2 (.inl v)) w
      exact .inr ⟨emb c k, given _ _ (mask_sat c hc v k).2,
        (grid_diag V c k (.inl v)).trans (congrArg (emb c) hk)⟩
    rcases s with ⟨d,w⟩ | w
    · by_cases da : d = a
      · subst d; exact left (.inl w)
      by_cases dc : d = c
      · subst d; exact right (.inl w)
      have ne : d ≠ hh a c := by
        intro e
        subst d
        exact hs w rfl
      rcases hi_force hp a c d ha hc hac h da dc ne with
        ⟨l,hl,hal,grow,he⟩ | ⟨k,hk,hkc,grow,he⟩
      · obtain ⟨z,hz⟩ := Finite.surjective_of_injective (V.low.1 u) w
        refine .inl ⟨cell l z, ih a l ha hl hal (by omega) u z, ?_⟩
        rw [grid_cross a l hal, he, hz]
      · obtain ⟨z,hz⟩ := Finite.surjective_of_injective (V.low.2 v) w
        change T.low z v = w at hz
        refine .inr ⟨cell k z, ih k c hk hc hkc (by omega) z v, ?_⟩
        rw [grid_cross k c hkc, he, hz]
    · exact left (.inr w)

theorem grid_fills (V : Valid T) (hp : ∃ r : ℕ, m+1=2^r) :
    Fills (grid (m:=m) T) (mask T) := by
  intro K given close
  have latin := grid_latin V hp
  have pos (i j : Fin m) (hi : i ≠ 0) (hj : j ≠ 0) (u v : Fin b) :
      K (cell i u) (cell j v) := by
    by_cases e : i = j
    · subst j; exact given _ _ (mask_sat i hi u (.inl v)).1
    exact fill_positive V hp K given close i j hi hj e u v
  have row (i : Fin m) (hi : i ≠ 0) (u : Fin b) (y : X m b t) : K (cell i u) y := by
    rcases y with ⟨j,v⟩ | v
    · by_cases hj : j = 0
      · subst j
        refine fill_block close V.fillLow (cell i) (cell 0) (cell (hh i 0))
          (grid_cross i 0 hi)
          (fun a c h => given _ _ ((mask_cross i 0 hi a c).mpr (.inr h))) ?_ u v
        intro a c s hs
        obtain ⟨l,hl⟩ := Finite.surjective_of_injective (latin.1 (cell i a)) s
        refine .inl ⟨l,?_,hl⟩
        rcases l with ⟨k,z⟩ | z
        · by_cases hk : k = 0
          · subst k
            exact (hs (T.low a z) ((grid_cross i 0 hi a z).symm.trans hl)).elim
          exact pos i k hi hk a z
        · exact given _ _ (mask_sat i hi a (.inr z)).1
      exact pos i j hi hj u v
    · exact given _ _ (mask_sat i hi u (.inr v)).1
  have col (j : Fin m) (hj : j ≠ 0) (x : X m b t) (v : Fin b) : K x (cell j v) := by
    rcases x with ⟨i,u⟩ | u
    · by_cases hi : i = 0
      · subst i
        refine fill_block close V.fillLow (cell 0) (cell j) (cell (hh 0 j))
          (grid_cross 0 j hj.symm)
          (fun a c h => given _ _ ((mask_cross 0 j hj.symm a c).mpr (.inr h))) ?_ u v
        intro a c s hs
        obtain ⟨k,hk⟩ := Finite.surjective_of_injective (latin.2 (cell j c)) s
        refine .inr ⟨k,?_,hk⟩
        rcases k with ⟨l,z⟩ | z
        · by_cases hl : l = 0
          · subst l
            exact (hs (T.low z c) ((grid_cross 0 j hj.symm z c).symm.trans hk)).elim
          exact pos l j hl hj z c
        · exact given _ _ (mask_sat j hj c (.inr z)).2
      exact pos i j hi hj u v
    · exact given _ _ (mask_sat j hj v (.inr u)).2
  have splitX (x : X m b t) : (∃ u, x = emb 0 u) ∨ ∃ i u, i ≠ 0 ∧ x = cell i u := by
    rcases x with ⟨i,u⟩ | u
    · by_cases h : i = 0
      · subst i; exact .inl ⟨.inl u,rfl⟩
      exact .inr ⟨i,u,h,rfl⟩
    · exact .inl ⟨.inr u,rfl⟩
  intro x y
  rcases splitX x with ⟨u,rfl⟩ | ⟨i,u,h,rfl⟩
  · rcases splitX y with ⟨v,rfl⟩ | ⟨j,v,h,rfl⟩
    · refine fill_block close V.fill (emb 0) (emb 0) (emb 0) (core_action V)
        (fun a c h => given _ _ ((core_mask T a c).mpr h)) ?_ u v
      intro a c s hs
      obtain ⟨l,hl⟩ := Finite.surjective_of_injective (latin.1 (emb 0 a)) s
      rcases splitX l with ⟨w,rfl⟩ | ⟨j,w,h,rfl⟩
      · exact (hs (T.R a w) ((core_action V a w).symm.trans hl)).elim
      · exact .inl ⟨_,col j h _ w,hl⟩
    · exact col j h _ v
  · exact row i h u _
end Propagation

/- Private replacements in a Latin subsquare survive in the ambient square. -/

private theorem pin_rows {α β : Type} [Finite α] {L M : Op α} {G H : Op β}
    {e : α → β} (he : Function.Injective e) (hG : ∀ x, Function.Injective (G x))
    (hL : ∀ a, Function.Injective (L a)) (hM : ∀ a, Function.Injective (M a))
    (hg : ∀ a b, G (e a) (e b) = e (L a b))
    (inside : ∀ a b, H (e a) (e b) = e (M a b))
    (outside : ∀ x y, ((¬∃ a, e a = x) ∨ (¬∃ b, e b = y)) → H x y = G x y) :
    ∀ x, Function.Injective (H x) := by
  intro x y z h
  by_cases hx : ∃ a, e a = x
  · obtain ⟨a, rfl⟩ := hx
    have disjoint (b : α) (w : β) (hw : ¬∃ c, e c = w) : H (e a) (e b) ≠ H (e a) w := by
      intro hw'
      obtain ⟨c, hc⟩ := Finite.surjective_of_injective (hL a) (M a b)
      apply hw
      refine ⟨c, hG (e a) ?_⟩
      rw [hg, hc, ← inside, hw', outside _ _ (Or.inr hw)]
    by_cases hy : ∃ b, e b = y
    · obtain ⟨b, rfl⟩ := hy
      by_cases hz : ∃ c, e c = z
      · obtain ⟨c, rfl⟩ := hz
        rw [inside, inside] at h
        exact congrArg e (hM a (he h))
      · exact (disjoint b z hz h).elim
    · by_cases hz : ∃ c, e c = z
      · obtain ⟨c, rfl⟩ := hz
        exact (disjoint c y hy h.symm).elim
      · rw [outside _ _ (Or.inr hy), outside _ _ (Or.inr hz)] at h
        exact hG _ h
  · rw [outside _ y (Or.inl hx), outside _ z (Or.inl hx)] at h
    exact hG _ h

theorem pin_emb {α β : Type} [Finite α] {L : Op α} {C : Mask α} {G : Op β} {P : Mask β}
    (hG : Latin G) (hL : Latin L) (e : α → β) (he : Function.Injective e)
    (hg : ∀ i j, G (e i) (e j) = e (L i j)) (hc : ∀ i j, P (e i) (e j) → C i j)
    {i j : α} (h : Pin L C i j) : Pin G P (e i) (e j) := by
  obtain ⟨M, hM, diff, same⟩ := h
  let H : Op β := Function.extend e
    (fun a => Function.extend e (fun b => e (M a b)) (G (e a))) G
  have inside (a b : α) : H (e a) (e b) = e (M a b) := by
    unfold H
    rw [he.extend_apply, he.extend_apply]
  have outside (x y : β) (hout : (¬∃ a, e a = x) ∨ (¬∃ b, e b = y)) :
      H x y = G x y := by
    unfold H
    by_cases hx : ∃ a, e a = x
    · obtain ⟨a, rfl⟩ := hx
      rw [he.extend_apply, Function.extend_apply' _ _ _ (hout.resolve_left
        (not_not_intro ⟨a, rfl⟩))]
    · rw [Function.extend_apply' _ _ _ hx]
  refine ⟨H, ⟨pin_rows he hG.1 hL.1 hM.1 hg inside outside, ?_⟩, ?_, ?_⟩
  · exact pin_rows (G := fun y x => G x y) (H := fun y x => H x y)
      (L := fun b a => L a b) (M := fun b a => M a b) he hG.2 hL.2 hM.2
      (fun b a => hg a b) (fun b a => inside a b) (fun y x ho => outside x y ho.symm)
  · rw [inside, hg]
    exact fun eq => diff (he eq)
  · intro x y hp hn
    by_cases hx : ∃ a, e a = x
    · obtain ⟨a, rfl⟩ := hx
      by_cases hy : ∃ b, e b = y
      · obtain ⟨b, rfl⟩ := hy
        rw [inside, hg, same a b (hc _ _ hp)
          (hn.imp (fun H eq => H (congrArg e eq)) (fun H eq => H (congrArg e eq)))]
      · exact outside _ _ (Or.inr hy)
    · exact outside _ _ (Or.inl hx)

/- The switch on a private intercalate is a private replacement. -/
theorem pin_inter {α : Type} {L : Op α} {C : Mask α} (hL : Latin L)
    {i j : α} (h : Inter L C i j) : Pin L C i j := by
  classical
  obtain ⟨k,l,hk,hl,hkl,hkj,ckj,cil,ckl⟩ := h
  let M : Op α := fun x y => if x = i ∨ x = k then L x (Equiv.swap j l y) else L x y
  have col (x y : α) : M x y = if y = j ∨ y = l then L (Equiv.swap i k x) y else L x y := by
    by_cases hx : x = i ∨ x = k
    · by_cases hy : y = j ∨ y = l
      · unfold M
        rw [if_pos hx, if_pos hy]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hkl, hkj]
      · unfold M
        rw [if_pos hx, if_neg hy, Equiv.swap_apply_of_ne_of_ne
          (fun e => hy (Or.inl e)) (fun e => hy (Or.inr e))]
    · unfold M
      rw [if_neg hx, Equiv.swap_apply_of_ne_of_ne
        (fun e => hx (Or.inl e)) (fun e => hx (Or.inr e))]
      split <;> rfl
  refine ⟨M, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y z e
    unfold M at e
    split at e
    · exact (Equiv.swap j l).injective (hL.1 _ e)
    · exact hL.1 _ e
  · intro y x z e
    change M x y = M z y at e
    rw [col, col] at e
    split at e
    · exact (Equiv.swap i k).injective (hL.2 y e)
    · exact hL.2 y e
  · unfold M
    rw [if_pos (Or.inl rfl), Equiv.swap_apply_left]
    exact fun e => hl (hL.1 i e)
  · intro x y hc hn
    by_cases hx : x = i ∨ x = k
    · have hy : y ≠ j ∧ y ≠ l := by
        rcases hx with rfl | rfl
        · exact ⟨hn.resolve_left (not_not_intro rfl), fun e => cil (e ▸ hc)⟩
        · exact ⟨fun e => ckj (e ▸ hc), fun e => ckl (e ▸ hc)⟩
      unfold M
      rw [if_pos hx, Equiv.swap_apply_of_ne_of_ne hy.1 hy.2]
    · exact if_neg hx

/-! ## Cross-block intercalates and the complementary three-block embedding -/

section Trades

variable {T : Tile b t}

private theorem low_part (V : Valid T) (u v : Fin b) :
    ∃ w z, (bit u v → w ≠ u ∧ z ≠ v) ∧ T.low w z = T.low u v ∧
      T.low w v = T.low u z ∧ ¬bit w v ∧ ¬bit u z ∧ ¬bit w z := by
  by_cases h : bit u v
  · obtain ⟨w,z,hw,hz,rest⟩ := V.inter u v h
    exact ⟨w,z,fun _ => ⟨hw,hz⟩,rest⟩
  · exact ⟨u,v,fun e => (h e).elim,rfl,rfl,h,h,h⟩

private theorem high_part (hp : ∃ r : ℕ, m+1=2^r) (i j : Fin m) (h : i ≠ j) :
    ∃ k l, (bit i j → k ≠ i ∧ l ≠ j) ∧ k≠j ∧ i≠l ∧ k≠l ∧
      hh k l = hh i j ∧ hh k j = hh i l ∧ ¬bit k j ∧ ¬bit i l ∧ ¬bit k l := by
  by_cases e : bit i j
  · obtain ⟨k,l,hk,hl,rest⟩ := hi_inter hp i j h e
    exact ⟨k,l,fun _ => ⟨hk,hl⟩,rest⟩
  · exact ⟨i,j,fun he => (e he).elim,h,h,h,rfl,rfl,e,e,e⟩

variable [NeZero m]

private theorem cross_pin (V : Valid T) (hp : ∃ r : ℕ, m+1=2^r)
    (i j : Fin m) (hij : i ≠ j) (u v : Fin b) (clue : mask T (cell i u) (cell j v)) :
    Pin (grid T) (mask T) (cell i u) (cell j v) := by
  obtain ⟨k,l,high,hkj,hil,hkl,e₁,e₂,h₁,h₂,h₃⟩ := high_part hp i j hij
  obtain ⟨w,z,low,e₃,e₄,h₄,h₅,h₆⟩ := low_part V u v
  have ne : (k ≠ i ∨ w ≠ u) ∧ (l ≠ j ∨ z ≠ v) := by
    rcases (mask_cross i j hij u v).mp clue with h | h
    · exact ⟨.inl (high h).1, .inl (high h).2⟩
    · exact ⟨.inr (low h).1, .inr (low h).2⟩
  apply pin_inter (grid_latin V hp)
  refine ⟨cell k w,cell l z,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    have p := Prod.mk.inj (Sum.inl.inj e)
    exact ne.1.elim (· p.1) (· p.2)
  · intro e
    have p := Prod.mk.inj (Sum.inl.inj e)
    exact ne.2.elim (· p.1) (· p.2)
  · rw [grid_cross k l hkl,grid_cross i j hij,e₁,e₃]
  · rw [grid_cross k j hkj,grid_cross i l hil,e₂,e₄]
  · exact fun e => ((mask_cross k j hkj w v).mp e).elim h₁ h₄
  · exact fun e => ((mask_cross i l hil u z).mp e).elim h₂ h₅
  · exact fun e => ((mask_cross k l hkl w z).mp e).elim h₃ h₆

/-- The blocks labelled 0, i and its complement reproduce the three-block model. -/
private structure Frame (m : ℕ) [NeZero m] where
  f : Fin 3 → Fin m
  inj : Function.Injective f
  zero : f 0 = 0
  prod : ∀ a c, a ≠ c → hh (f a) (f c) = f (hh a c)
  bits : ∀ a c, bit (f a) (f c) ↔ bit a c

private theorem frame_exists (hp : ∃ r : ℕ, m+1=2^r) (i : Fin m) (hi : i ≠ 0) :
    ∃ F : Frame m, F.f 1 = i := by
  obtain ⟨k,hk,hki,h₀₁,h₀₂,h₁₂,hbit⟩ := hi_partner hp i hi
  let f : Fin 3 → Fin m := fun x => if x = 0 then 0 else if x = 1 then i else k
  have three : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have f0 : f 0 = 0 := rfl
  have f1 : f 1 = i := rfl
  have f2 : f 2 = k := rfl
  refine ⟨⟨f,?_,f0,?_,?_⟩,f1⟩
  · intro a c
    rcases three a with rfl | rfl | rfl <;> rcases three c with rfl | rfl | rfl <;>
      simp [f0,f1,f2,hk,hk.symm,hi,hi.symm,hki,hki.symm]
  · intro a c ne
    have p : hh 0 (1 : Fin 3) = 2 := by decide
    have q : hh 0 (2 : Fin 3) = 1 := by decide
    have r : hh 1 (2 : Fin 3) = 0 := by decide
    have s : hh 1 (0 : Fin 3) = 2 := by decide
    have t' : hh 2 (0 : Fin 3) = 1 := by decide
    have u : hh 2 (1 : Fin 3) = 0 := by decide
    rcases three a with rfl | rfl | rfl <;> rcases three c with rfl | rfl | rfl <;>
      first | exact (ne rfl).elim
            | simp only [p,q,r,s,t',u,f0,f1,f2,h₀₁,h₀₂,h₁₂,
                hh_comm hp i 0,hh_comm hp k 0,hh_comm hp k i]
  · intro a c
    have iv : i.val ≠ 0 := fun e => hi (Fin.ext e)
    have kv : k.val ≠ 0 := fun e => hk (Fin.ext e)
    have hki' : ¬bit k i := by rwa [bit, Nat.and_comm, ← bit]
    rcases three a with rfl | rfl | rfl <;> rcases three c with rfl | rfl | rfl <;>
      simp only [f0,f1,f2, hbit, hki'] <;>
      first | decide | simp [bit,iv,kv]

private def Frame.up (F : Frame m) : X 3 b t → X m b t
  | .inl (a,u) => cell (F.f a) u
  | .inr u => .inr u

private theorem Frame.injective (F : Frame m) :
    Function.Injective (F.up (b:=b) (t:=t)) := by
  rintro (⟨a,u⟩ | u) (⟨c,v⟩ | v) e <;> simp [up,cell,F.inj.eq_iff] at e ⊢ <;> exact e

private theorem Frame.emb (F : Frame m) (i : Fin 3) (u : I b t) :
    F.up (Repair.emb i u) = Repair.emb (F.f i) u := by
  cases u <;> rfl

private theorem Frame.iszero (F : Frame m) (a : Fin 3) :
    (F.f a).val = 0 ↔ a.val = 0 := by
  change (F.f a).val = (0 : Fin m).val ↔ a.val = (0 : Fin 3).val
  rw [← Fin.ext_iff, ← Fin.ext_iff, ← F.zero, F.inj.eq_iff]

private theorem Frame.respects (F : Frame m) (T : Tile b t) (x y : X 3 b t) :
    mask T (F.up x) (F.up y) → mask T x y := by
  rcases x with ⟨a,u⟩ | u <;> rcases y with ⟨c,v⟩ | v <;>
    simp only [up,cell,mask,F.bits,F.iszero] <;> exact id

private theorem Frame.action (F : Frame m) (T : Tile b t) (x y : X 3 b t) :
    grid T (F.up x) (F.up y) = F.up (grid T x y) := by
  have loc (a : Fin 3) : localOp T (F.f a) = localOp T a := by
    simp only [localOp,F.iszero]
  rcases x with ⟨a,u⟩ | u <;> rcases y with ⟨c,v⟩ | v
  · by_cases e : a = c
    · subst c
      change grid T (cell (F.f a) u) (cell (F.f a) v) = _
      simp only [grid,if_true,loc,F.emb]
    · rw [grid_cross a c e,show F.up (.inl (a,u)) = cell (F.f a) u from rfl,
        show F.up (.inl (c,v)) = cell (F.f c) v from rfl,
        grid_cross _ _ (F.inj.ne e), F.prod _ _ e]
      rfl
  · change Repair.emb (F.f a) (localOp T (F.f a) (.inl u) (.inr v)) = _
    rw [loc,grid,F.emb]
  · change Repair.emb (F.f c) (localOp T (F.f c) (.inr u) (.inl v)) = _
    rw [loc,grid,F.emb]
  · change Repair.emb 0 (T.R (.inr u) (.inr v)) = _
    rw [grid,F.emb,F.zero]

private theorem diag_pin (V : Valid T) (hp : ∃ r : ℕ, m+1=2^r) (i : Fin m)
    (u v : I b t) (h : mask T (emb i u) (emb i v)) :
    Pin (grid T) (mask T) (emb i u) (emb i v) := by
  have core (a c : I b t) (e : T.C a c) :
      Pin (grid T) (mask T) (emb (0 : Fin m) a) (emb 0 c) :=
    pin_emb (grid_latin V hp) V.core (emb 0) (emb_inj 0) (core_action V)
      (fun x y => (core_mask T x y).mp) (V.pins a c e)
  by_cases hi : i = 0
  · subst i; exact core u v ((core_mask T u v).mp h)
  by_cases full : (∃ a, u = .inl a) ∨ (∃ a, v = .inl a)
  · obtain ⟨F,rfl⟩ := frame_exists hp i hi
    have small := grid_latin (m:=3) V ⟨2,rfl⟩
    have lift := pin_emb (grid_latin V hp) small F.up F.injective (F.action T)
      (F.respects T) (V.localPins small u v full)
    rwa [F.emb,F.emb] at lift
  · cases u with
    | inl a => exact (full (.inl ⟨a,rfl⟩)).elim
    | inr a =>
      cases v with
      | inl c => exact (full (.inr ⟨c,rfl⟩)).elim
      | inr c => exact core (.inr a) (.inr c) h

theorem grid_pins (V : Valid T) (hp : ∃ r : ℕ, m+1=2^r) :
    ∀ i j, mask T i j → Pin (grid (m:=m) T) (mask T) i j := by
  rintro (⟨i,u⟩ | u) (⟨j,v⟩ | v) h
  · by_cases e : i = j
    · subst j; exact diag_pin V hp i (.inl u) (.inl v) h
    exact cross_pin V hp i j e u v h
  · exact diag_pin V hp i (.inl u) (.inr v) h
  · exact diag_pin V hp j (.inr u) (.inl v) h
  · exact diag_pin V hp 0 (.inr u) (.inr v) h

end Trades

/-! ## Return to Fin n and count the change on the core -/

section Transport

open Finset

private def written {α : Type} {n : ℕ} (e : α ≃ Fin n) (L : Op α) : Square n :=
  Matrix.of fun i j => e (L (e.symm i) (e.symm j))

private theorem written_eq {α : Type} {n : ℕ} (e : α ≃ Fin n) (L : Op α) (i j : α) :
    written e L (e i) (e j) = e (L i j) := by
  simp [written]

private theorem written_latin {α : Type} {n : ℕ} (e : α ≃ Fin n) {L : Op α}
    (hl : Latin L) : IsLatin (written e L) := by
  constructor
  · intro i
    apply Finite.injective_iff_bijective.mp
    intro j k h
    exact e.symm.injective (hl.1 (e.symm i) (e.injective h))
  · intro j
    apply Finite.injective_iff_bijective.mp
    intro i k h
    exact e.symm.injective (hl.2 (e.symm j) (e.injective h))

/-- Transport a forcing proof and one second completion per clue to the matrix statement. -/
private theorem plus_of_pins {α : Type} [Fintype α] {n : ℕ} (e : α ≃ Fin n)
    (L : Op α) (C : Mask α) [DecidablePred fun p : α × α => C p.1 p.2]
    (hsize : (univ.filter fun p : α × α => C p.1 p.2).card = f n + 1)
    (hl : Latin L) (hf : Fills L C) (hp : ∀ i j, C i j → Pin L C i j) : Plus n := by
  let S := univ.filter fun p : α × α => C p.1 p.2
  let V := S.image (Equiv.prodCongr e e)
  have inV (i j : α) : (e i, e j) ∈ V ↔ C i j := by
    change Equiv.prodCongr e e (i,j) ∈ V ↔ _
    constructor
    · intro h
      obtain ⟨p,hp,he⟩ := mem_image.mp h
      have eq := (Equiv.prodCongr e e).injective he
      subst p
      exact (mem_filter.mp hp).2
    · intro h
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨written e L, V, ⟨written_latin e hl, ?_, ?_⟩, ?_⟩
  · intro M hM agree
    have h : ∀ i j, M (e i) (e j) = e (L i j) := by
      apply hf (fun i j => M (e i) (e j) = e (L i j))
      · intro i j hij
        exact (agree (e i, e j) ((inV i j).mpr hij)).trans (written_eq e L i j)
      · intro i j force
        by_contra ne
        have bad : e.symm (M (e i) (e j)) ≠ L i j :=
          fun he => ne (e.apply_symm_apply _ |>.symm.trans (congrArg e he))
        rcases force _ bad with ⟨l, h1, h2⟩ | ⟨k, h1, h2⟩
        · have he : M (e i) (e l) = M (e i) (e j) :=
            h1.trans ((congrArg e h2).trans (e.apply_symm_apply _))
          have eq : l = j := e.injective ((hM.1 (e i)).1 he)
          exact ne (eq ▸ h1)
        · have he : M (e k) (e j) = M (e i) (e j) :=
            h1.trans ((congrArg e h2).trans (e.apply_symm_apply _))
          have eq : k = i := e.injective ((hM.2 (e j)).1 he)
          exact ne (eq ▸ h1)
    apply Matrix.ext
    intro x y
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    exact (h i j).trans (written_eq e L i j).symm
  · intro D less det
    obtain ⟨⟨x,y⟩, given, gone⟩ := exists_of_ssubset less
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    obtain ⟨M, hM, hdiff, agree⟩ := hp a b ((inV a b).mp given)
    have hsame : written e M = written e L := by
      apply det _ (written_latin e hM)
      rintro ⟨x,y⟩ hxy
      obtain ⟨i,rfl⟩ := e.surjective x
      obtain ⟨j,rfl⟩ := e.surjective y
      have other : i ≠ a ∨ j ≠ b := by
        by_cases hi : i = a
        · right
          exact fun hj => gone (hi ▸ hj ▸ hxy)
        · exact Or.inl hi
      have he := agree i j ((inV i j).mp (less.1 hxy)) other
      exact (written_eq e M i j).trans ((congrArg e he).trans (written_eq e L i j).symm)
    apply hdiff
    apply e.injective
    rw [← written_eq e M, ← written_eq e L, hsame]
  · exact (card_image_of_injective S (Equiv.prodCongr e e).injective).trans hsize

/-- Reindex the original count, keeping the exact natural-number AND predicate. -/
private theorem count_bits {α : Type} [Fintype α] {n : ℕ} (e : α ≃ Fin n) :
    (univ.filter fun p : α × α => (e p.1).val &&& (e p.2).val ≠ 0).card = f n := by
  unfold f bitAndCount
  refine card_bij (fun p _ => ((e p.1).val, (e p.2).val)) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (e p.1).isLt,mem_range.mpr (e p.2).isLt⟩, (mem_filter.mp hp).2⟩
  · intro p _ q _ he
    exact Prod.ext (e.injective (Fin.ext (congrArg Prod.fst he)))
      (e.injective (Fin.ext (congrArg Prod.snd he)))
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy,hbit⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    let i : Fin n := ⟨x,mem_range.mp hx⟩
    let j : Fin n := ⟨y,mem_range.mp hy⟩
    refine ⟨(e.symm i,e.symm j),mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simp only [e.apply_symm_apply]
      exact hbit
    · simp [i,j]

private theorem count_core {α β : Type} [Fintype α] [Fintype β]
    (ι : α → β) (hi : Function.Injective ι)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred (Set.range ι)] (he : ∀ x, Q (ι x) ↔ P x) :
    ((univ.filter Q).filter (Set.range ι)).card = (univ.filter P).card := by
  symm
  refine card_bij (fun x _ => ι x) ?_ (fun _ _ _ _ eq => hi eq) ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (he x).mpr (mem_filter.mp hx).2⟩,
      ⟨x,rfl⟩⟩
  · intro y hy
    obtain ⟨hq,x,rfl⟩ := mem_filter.mp hy
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(he x).mp (mem_filter.mp hq).2⟩,rfl⟩

private theorem count_replace {α β : Type} [Fintype α] [Fintype β]
    (ι : α → β) (hi : Function.Injective ι)
    (P₀ P₁ : α → Prop) (Q₀ Q₁ : β → Prop)
    [DecidablePred P₀] [DecidablePred P₁] [DecidablePred Q₀] [DecidablePred Q₁]
    (e₀ : ∀ x, Q₀ (ι x) ↔ P₀ x) (e₁ : ∀ x, Q₁ (ι x) ↔ P₁ x)
    (away : ∀ y, y ∉ Set.range ι → (Q₀ y ↔ Q₁ y))
    (delta : (univ.filter P₁).card = (univ.filter P₀).card + 1) :
    (univ.filter Q₁).card = (univ.filter Q₀).card + 1 := by
  classical
  let _ : DecidablePred (Set.range ι) := fun _ => Classical.propDecidable _
  have h₀ := card_filter_add_card_filter_not (s:=univ.filter Q₀) (Set.range ι)
  have h₁ := card_filter_add_card_filter_not (s:=univ.filter Q₁) (Set.range ι)
  rw [count_core ι hi P₀ Q₀ e₀] at h₀
  rw [count_core ι hi P₁ Q₁ e₁] at h₁
  have outside : (univ.filter Q₀).filter (fun y => ¬ Set.range ι y) =
                 (univ.filter Q₁).filter (fun y => ¬ Set.range ι y) := by
    ext y
    by_cases hy : Set.range ι y
    · simp only [mem_filter, hy, not_true_eq_false, and_false]
    · simp only [mem_filter, away y hy]
  rw [outside] at h₀
  omega

private def numberX (m b t : ℕ) : X m b t ≃ Fin (b*m+t) :=
  (Equiv.sumCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm m b))) (Equiv.refl _)).trans
    finSumFinEquiv

private theorem number_block (i : Fin m) (u : Fin b) :
    (numberX m b t (.inl (i,u))).val = u.val + b*i.val := rfl

private theorem number_tail (u : Fin t) :
    (numberX m b t (.inr u)).val = u.val + b*m := by
  change b*m + u.val = _
  rw [Nat.add_comm]

private theorem count_and_parts (hb : ∃ s : ℕ, b=2^s)
    {u v : ℕ} (hu : u < b) (hv : v < b) (i j : ℕ) :
    (u + b*i) &&& (v + b*j) ≠ 0 ↔ i &&& j ≠ 0 ∨ u &&& v ≠ 0 := by
  obtain ⟨s,rfl⟩ := hb
  have h : 0 < 2^s := Nat.pow_pos (by decide)
  have hd : ((u + 2^s*i) &&& (v + 2^s*j)) / 2^s = i &&& j := by
    rw [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ h, Nat.add_mul_div_left _ _ h,
        Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv, Nat.zero_add, Nat.zero_add]
  have hm : ((u + 2^s*i) &&& (v + 2^s*j)) % 2^s = u &&& v := by
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  have he := Nat.div_add_mod ((u + 2^s*i) &&& (v + 2^s*j)) (2^s)
  rw [hd,hm] at he
  rw [← he, ne_eq, Nat.add_eq_zero_iff, Nat.mul_eq_zero, or_iff_right h.ne']
  exact not_and_or

private theorem count_and_max (hp : ∃ r : ℕ, m+1=2^r) (i : Fin m) :
    i.val &&& m = i.val := by
  obtain ⟨r,hr⟩ := hp
  have he : m = 2^r-1 := by omega
  exact (congrArg (fun j => i.val &&& j) he).trans
    ((Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt (by omega)))

private def inCore [NeZero m] : I b t × I b t → X m b t × X m b t :=
  Prod.map (emb 0) (emb 0)

private theorem inCore_inj [NeZero m] : Function.Injective (inCore (m:=m) (b:=b) (t:=t)) := by
  exact (emb_inj 0).prodMap (emb_inj 0)

private theorem count_core_bit [NeZero m] (hb : ∃ s : ℕ, b=2^s) (ht : t < b)
    (u v : I b t) :
    (numberX m b t (emb 0 u)).val &&& (numberX m b t (emb 0 v)).val ≠ 0 ↔
    (finSumFinEquiv u).val &&& (finSumFinEquiv v).val ≠ 0 := by
  have small (p : Fin b) : (finSumFinEquiv (.inl p : I b t)).val = p.val+b*0 := by
    rw [Nat.mul_zero,Nat.add_zero]
    rfl
  have big (p : Fin t) : (finSumFinEquiv (.inr p : I b t)).val = p.val+b*1 := by
    change b + p.val = _
    rw [Nat.mul_one,Nat.add_comm]
  rcases u with u|u <;> rcases v with v|v
  · simp only [emb,number_block,Fin.val_zero,Nat.mul_zero,Nat.add_zero,small]
  · rw [emb,emb,number_block,number_tail,small,big,
      count_and_parts hb u.isLt (v.isLt.trans ht),
      count_and_parts hb (u:=u.val) (v:=v.val) u.isLt (v.isLt.trans ht) 0 1]
    simp
  · rw [emb,emb,number_tail,number_block,big,small,
      count_and_parts hb (u.isLt.trans ht) v.isLt,
      count_and_parts hb (u:=u.val) (v:=v.val) (u.isLt.trans ht) v.isLt 1 0]
    simp
  · rw [emb,emb,number_tail,number_tail,big,big,
      count_and_parts hb (u.isLt.trans ht) (v.isLt.trans ht),
      count_and_parts hb (u.isLt.trans ht) (v.isLt.trans ht)]
    simp [NeZero.ne m]

private theorem count_away [NeZero m] (T : Tile b t)
    (hp : ∃ r : ℕ, m+1=2^r) (hb : ∃ s : ℕ, b=2^s) (ht : t < b)
    (x y : X m b t) (outside : (x,y) ∉ Set.range inCore) :
    (numberX m b t x).val &&& (numberX m b t y).val ≠ 0 ↔ mask T x y := by
  rcases x with ⟨i,u⟩|u <;> rcases y with ⟨j,v⟩|v
  · have h : ¬(i.val = 0 ∧ j.val = 0) := by
      rintro ⟨hi,hj⟩
      have ei : i = 0 := Fin.ext hi
      have ej : j = 0 := Fin.ext hj
      subst i j
      exact outside ⟨(.inl u,.inl v),rfl⟩
    rw [mask,if_neg h,number_block,number_block]
    exact count_and_parts hb u.isLt v.isLt _ _
  · have h : i.val ≠ 0 := by
      intro hi
      have ei : i = 0 := Fin.ext hi
      subst i
      exact outside ⟨(.inl u,.inr v),rfl⟩
    rw [mask,if_neg h,number_block,number_tail,count_and_parts hb u.isLt (v.isLt.trans ht),
        count_and_max hp]
    exact iff_true_intro (Or.inl h)
  · have h : j.val ≠ 0 := by
      intro hj
      have ej : j = 0 := Fin.ext hj
      subst j
      exact outside ⟨(.inr u,.inl v),rfl⟩
    rw [mask,if_neg h,number_tail,number_block,count_and_parts hb (u.isLt.trans ht) v.isLt,
        Nat.and_comm m, count_and_max hp]
    exact iff_true_intro (Or.inl h)
  · exact (outside ⟨(.inr u,.inr v),rfl⟩).elim

/-- Outside the central block pair the mask is unchanged. Inside, it gains one clue. -/
theorem transport [NeZero m] (T : Tile b t)
    [DecidablePred fun p : I b t × I b t => T.C p.1 p.2]
    (hp : ∃ r : ℕ, m+1=2^r) (hb : ∃ s : ℕ, b=2^s) (ht : t < b)
    (hc : (univ.filter fun p : I b t × I b t => T.C p.1 p.2).card = f (b+t) + 1)
    (hl : Latin (grid (m:=m) T)) (hf : Fills (grid (m:=m) T) (mask T))
    (hpins : ∀ i j, mask T i j → Pin (grid (m:=m) T) (mask T) i j) : Plus (b*m+t) := by
  classical
  apply plus_of_pins (numberX m b t) _ _ _ hl hf hpins
  rw [← count_bits (numberX m b t)]
  refine count_replace inCore inCore_inj
    (fun p : I b t × I b t => (finSumFinEquiv p.1).val &&& (finSumFinEquiv p.2).val ≠ 0)
    (fun p : I b t × I b t => T.C p.1 p.2) _ _ ?_ ?_ ?_ ?_
  · intro x
    exact count_core_bit hb ht x.1 x.2
  · rintro ⟨u|u,v|v⟩ <;> simp [inCore,emb,mask]
  · intro y hy
    exact count_away T hp hb ht y.1 y.2 hy
  · rw [count_bits (finSumFinEquiv : I b t ≃ Fin (b+t))]
    exact hc

end Transport

/-! ## Finite certificates

The rank tables give a legal forcing order.
Each edit 0xijvrc puts v at (i,j) and sends its old value to (i,c)
and (r,j). Checking these two destinations suffices for both Latin laws. -/

section FiniteRepair
namespace Cert

variable {α : Type}

theorem fillsByRank {L : Op α} {C : Mask α} (rank : α → α → ℕ)
    (h : ∀ i j, C i j ∨
      (∀ s, s ≠ L i j →
        (∃ l, rank i l < rank i j ∧ L i l = s) ∨
        (∃ k, rank k j < rank i j ∧ L k j = s))) : Fills L C := by
  intro K base step
  have go : ∀ n : ℕ, ∀ i j, rank i j = n → K i j := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i j hn
      subst n
      rcases h i j with h₁ | h₂
      · exact base i j h₁
      apply step
      intro s hs
      rcases h₂ s hs with ⟨l, lt, he⟩ | ⟨k, lt, he⟩
      · exact .inl ⟨l, ih _ lt i l rfl, he⟩
      · exact .inr ⟨k, ih _ lt k j rfl, he⟩
  exact fun i j => go (rank i j) i j rfl

theorem latinByCheck {L : Op α}
    (h : ∀ i j k, (L i j = L i k → j = k) ∧ (L j i = L k i → j = k)) : Latin L :=
  ⟨fun i _ _ => (h i _ _).1, fun j _ _ => (h j _ _).2⟩

variable [DecidableEq α]

def edit (L : Op α) (read : ℕ → α) (changes : List ℕ) (i j : α) : α :=
  match changes.find? (fun x => decide (read (x / 65536) = i ∧ read (x / 4096 % 16) = j)) with
  | some x => read (x / 256 % 16)
  | none => L i j

theorem pinByCheck [Finite α] {L : Op α} {C : Mask α} {i j : α} (latin : Latin L)
    (read : ℕ → α) (changes : List ℕ)
    (h : let M := edit L read changes
         M i j ≠ L i j ∧ ∀ x ∈ changes,
           let u := read (x / 65536)
           let v := read (x / 4096 % 16)
           M u (read (x % 16)) = L u v ∧ M (read (x / 16 % 16)) v = L u v ∧
             (C u v → u = i ∧ v = j)) :
    Pin L C i j := by
  let M := edit L read changes
  have motion (u v : α) (hm : M u v ≠ L u v) :
      (∃ w, M u w = L u v) ∧ (∃ w, M w v = L u v) ∧ (C u v → u = i ∧ v = j) := by
    unfold M edit at hm
    split at hm
    · rename_i x hx
      have hx' := List.find?_some hx
      have eq : read (x / 65536) = u ∧ read (x / 4096 % 16) = v := of_decide_eq_true hx'
      obtain ⟨eq₁, eq₂⟩ := eq
      subst u v
      have move := h.2 x (List.mem_of_find?_eq_some hx)
      exact ⟨⟨_, move.1⟩, ⟨_, move.2.1⟩, move.2.2⟩
    · exact False.elim (hm rfl)
  refine ⟨M, ⟨?_, ?_⟩, h.1, ?_⟩
  · intro u
    apply Finite.injective_iff_surjective.mpr
    intro z
    obtain ⟨v, rfl⟩ := Finite.injective_iff_surjective.mp (latin.1 u) z
    by_cases eq : M u v = L u v
    · exact ⟨v, eq⟩
    · exact (motion u v eq).1
  · intro v
    apply Finite.injective_iff_surjective.mpr
    intro z
    obtain ⟨u, rfl⟩ := Finite.injective_iff_surjective.mp (latin.2 v) z
    by_cases eq : M u v = L u v
    · exact ⟨u, eq⟩
    · exact (motion u v eq).2.1
  · intro u v hc hne
    by_contra hn
    obtain ⟨h₁, h₂⟩ := (motion u v hn).2.2 hc
    exact hne.elim (· h₁) (· h₂)

theorem pinsByCheck [Finite α] {L : Op α} {C : Mask α} (latin : Latin L)
    (read : ℕ → α) {β : Type} {Q : Mask β} {e : β → α}
    (edits : β → β → List ℕ)
    (h : ∀ i j, Q i j →
       let changes := edits i j
       let M := edit L read changes
       M (e i) (e j) ≠ L (e i) (e j) ∧ ∀ x ∈ changes,
         let u := read (x / 65536)
         let v := read (x / 4096 % 16)
         M u (read (x % 16)) = L u v ∧ M (read (x / 16 % 16)) v = L u v ∧
           (C u v → u = e i ∧ v = e j)) :
    ∀ i j, Q i j → Pin L C (e i) (e j) :=
  fun i j hij => pinByCheck latin read (edits i j) (h i j hij)

def idx : I b t → ℕ
  | .inl x => x.val
  | .inr x => b+x.val

def readI (b t : ℕ) [NeZero t] (x : ℕ) : I b t :=
  if hx : x < b then .inl ⟨x, hx⟩
  else .inr ⟨(x-b)%t, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne t))⟩

def readX (b t : ℕ) [NeZero b] [NeZero t] (x : ℕ) : X 3 b t :=
  if hx : x / b < 3 then .inl (⟨x/b, hx⟩, ⟨x%b, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne b))⟩)
  else .inr ⟨(x-3*b)%t, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne t))⟩

def table [NeZero t] (rows : List (List ℕ)) (i j : I b t) : I b t :=
  readI b t ((rows.getD (idx i) []).getD (idx j) 0)

def mark (rows : List ℕ) (i j : I b t) : Prop := (rows.getD (idx i) 0).testBit (idx j) = true

def coreRank (rows : List (List ℕ)) (i j : I b t) : ℕ :=
  (rows.getD (idx i) []).getD (idx j) 0

def xorLow (i j : Fin b) : Fin b :=
  ⟨(i.val ^^^ j.val) % b, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

end Cert
open Cert

local instance certBit : DecidableRel (@bit b) :=
  fun i j => inferInstanceAs (Decidable (i.val &&& j.val ≠ 0))

local instance certMask {T : Tile b t} [DecidableRel T.C] :
    DecidableRel (mask (m:=m) T) := by
  rintro (⟨i,u⟩ | u) (⟨j,v⟩ | v) <;> unfold mask <;> infer_instance

namespace Cert

/-- A route is a cyclic shift of the (row, column, complemented symbol)
triple and a shared XOR difference. The bottom-right t by t entries are
unused: all three roles there belong to the tail. -/
abbrev RouteTable := List (List (ℕ × ℕ))

def route (S : RouteTable) (u v : I b t) : ℕ × ℕ :=
  ((S.getD (idx u) []).getD (idx v) (0,0))

private def unpack (T : Tile b t) (u v : I b t) (k : ℕ) : ℕ × ℕ × ℕ :=
  let w := idx (T.D u v)
  let z := if w < b then w ^^^ (b-1) else w
  if k = 0 then (idx u, idx v, z)
  else if k = 1 then (idx v, z, idx u) else (z, idx u, idx v)

private def pack (B i j v r c : ℕ) : ℕ :=
  let w := if v < 3*B then v ^^^ (B-1) else v
  i*65536 + j*4096 + w*256 + r*16 + c

/-- Undo the role shift on one edge of the two-row cycle. In the shifted
coordinates, the old cell (a,u,s) receives symbol y. The old symbol s
moves to (x,u) in its column and to (a,p) in its row. -/
private def edge (B k a x u p s y : ℕ) : ℕ :=
  if k = 0 then pack B a u y x p
  else if k = 1 then pack B s a p y x
  else pack B u s x p y

private def pair (B k a x u prev next s y : ℕ) : List ℕ :=
  [edge B k a x u prev s y, edge B k x a u next y s]

/-- Generate the 4- or 6-cell trade on the local three full blocks and tail.
All of its edits, including the destinations of the displaced symbols,
are checked against the actual grid by `pinsByCheck`. -/
def cycleEdits (T : Tile b t) (S : RouteTable) (i j : I b t) : List ℕ :=
  let (k,d) := route S i j
  let (a,u,c) := unpack T i j k
  let x := a ^^^ d
  let v := u ^^^ d
  let other := 2*b + ((b-1) ^^^ x ^^^ u)
  let mk := pair b k (b+a) x
  if b ≤ c then
    let s := 2*b+c
    mk (b+u) v v s other ++ mk v (b+u) (b+u) other s
  else
    let z := c ^^^ d
    let w := 2*b + ((b-1) ^^^ x ^^^ c)
    mk (b+u) w v (b+c) other ++ mk v (b+u) w other z ++ mk w v (b+u) z (b+c)

end Cert

/-- Deficit 1. The core mask is given as one bitset per row. -/
def tile1 : Tile 2 1 := ⟨xorLow,
  table [[0,2,1],[2,1,0],[1,0,2]],
  table [[0,2,1],[2,1,0],[1,0,2]],
  mark [0,4,6]⟩

instance certRel1 : DecidableRel tile1.C := by
  intro i j
  unfold tile1 mark
  infer_instance
instance certPred1 : DecidablePred (fun p : I 2 1 × I 2 1 => tile1.C p.1 p.2) :=
  fun p => certRel1 p.1 p.2

theorem hc1 : (Finset.univ.filter fun p : I 2 1 × I 2 1 =>
    tile1.C p.1 p.2).card = f (2+1) + 1 := by decide +kernel

private def coreEdits1 (i j : I 2 1) : List ℕ :=
  (([
    [[],[],[]],
    [[],[],[0x00212,0x01110,0x02011,0x10001,0x11202,0x12100]],
    [[],[0x00221,0x01010,0x10101,0x11220,0x20011,0x21100],
     [0x01112,0x02221,0x10121,0x11200,0x20212,
     0x22100]]] : List (List (List ℕ))).getD (idx i) []).getD (idx j) []

/- 8 shift/difference pairs; the final tail square is padding. -/
def routes1 : RouteTable :=
  [[(0,0),(0,0),(2,0)],
  [(0,0),(2,0),(2,1)],
  [(1,0),(1,1),(0,0)]]

private theorem certLatin1 : Latin tile1.R := by
  apply latinByCheck
  decide +kernel

theorem valid1 : Valid tile1 where
  low := by apply latinByCheck; decide +kernel
  fillLow := by
    apply fillsByRank (fun i j => 4 - (i.val + j.val))
    decide +kernel
  inter := by unfold Inter; decide +kernel
  core := certLatin1
  sat := by apply latinByCheck; decide +kernel
  tail := by decide +kernel
  fill := by
    apply fillsByRank (coreRank [
    [3,2,1],
    [5,4,0],
    [6,0,0]])
    decide +kernel
  pins := by
    apply pinsByCheck certLatin1 (readI 2 1) (e:=id) (Q:=tile1.C) coreEdits1
    decide +kernel
  localPins := by
    intro latin
    apply pinsByCheck latin (readX 2 1) (e:=emb 1) (cycleEdits tile1 routes1)
    decide +kernel

/-- Deficit 2. The core mask is given as one bitset per row. -/
def tile2 : Tile 4 2 := ⟨xorLow,
  table [[0,2,5,4,3,1],[4,3,1,5,2,0],[5,4,2,1,0,3],[3,5,4,0,1,2],[1,0,3,2,4,5],[2,1,0,3,5,4]],
  table [[0,2,5,4,3,1],[4,3,1,5,2,0],[5,4,2,0,1,3],[3,5,4,1,0,2],[1,0,3,2,4,5],[2,1,0,3,5,4]],
  mark [0,56,16,62,58,52]⟩

instance certRel2 : DecidableRel tile2.C := by
  intro i j
  unfold tile2 mark
  infer_instance
instance certPred2 : DecidablePred (fun p : I 4 2 × I 4 2 => tile2.C p.1 p.2) :=
  fun p => certRel2 p.1 p.2

theorem hc2 : (Finset.univ.filter fun p : I 4 2 × I 4 2 =>
    tile2.C p.1 p.2).card = f (4+2) + 1 := by decide +kernel

private def coreEdits2 (i j : I 4 2) : List ℕ :=
  (([
    [[],[],[],[],[],[]],
    [[],[],[],[0x01422,0x02223,0x03511,0x10523,0x13400,0x20412,0x21200,0x22501],
     [0x01424,0x03321,0x04213,0x11154,0x12221,0x14302,0x21203,0x22111,0x23452,0x51313,0x53101],
     [0x00515,0x01122,0x02220,0x05021,0x10021,0x11455,0x15300,0x20402,0x21210,0x22501,0x23355,0x25113,
     0x51303,0x53121]],
    [[],[],[],[],[0x00524,0x01422,0x02220,0x03121,0x04025,0x05323,0x20002,0x21203,0x22501,0x23405,
     0x24300,0x25104],[]],
    [[],[0x01552,0x02221,0x11132,0x12341,0x20232,0x22500,0x30541,0x31300,0x40352,0x42110,0x50121,0x51210],
     [0x10132,0x12440,0x30442,0x32310,0x40312,0x42130],
     [0x00233,0x01450,0x03021,0x21103,0x23451,0x30053,0x33300,0x50301,0x51223,0x53130],
     [0x04135,0x05324,0x11152,0x12341,0x23355,0x25103,0x30144,0x34300,0x40332,0x42110,0x51313,0x53121],
     [0x01455,0x03121,0x05223,0x11122,0x12341,0x21303,0x23405,0x25131,0x30245,0x35300,0x40352,0x42110,
     0x50131,0x51210]],
    [[],[0x00241,0x01050,0x11142,0x12341,0x40052,0x41300,0x42111,0x50101,0x51210],[],
     [0x01423,0x03221,0x11152,0x12321,0x21203,0x22141,0x23452,0x42213,0x43302,0x51313,0x53141],
     [0x03124,0x04445,0x05323,0x10141,0x11422,0x12340,0x21313,0x23405,0x25101,0x40412,0x42114,0x44300],
     [0x01452,0x02225,0x03121,0x05523,0x11122,0x12341,0x20242,0x21303,0x22500,0x23405,0x25141,0x40552,
     0x42115,0x45300,0x50121,0x51210]],
    [[],[],[0x00552,0x02020,0x20202,0x22550,0x50022,0x52200],[],
     [0x01152,0x02224,0x04555,0x05321,0x20252,0x22500,0x23355,0x25103,0x50521,0x51203,0x53124,0x54300],
     [0x03125,0x05453,0x21153,0x23401,0x51425,
     0x55101]]] : List (List (List ℕ))).getD (idx i) []).getD (idx j) []

/- 32 shift/difference pairs; the final tail square is padding. -/
def routes2 : RouteTable :=
  [[(0,0),(0,0),(0,0),(0,0),(2,0),(2,0)],
  [(0,0),(2,0),(0,0),(0,1),(2,1),(2,1)],
  [(0,0),(0,0),(2,0),(0,2),(2,2),(2,0)],
  [(0,0),(0,1),(0,2),(2,2),(2,3),(2,1)],
  [(1,0),(1,1),(1,0),(1,1),(0,0),(0,0)],
  [(1,0),(1,0),(1,2),(1,0),(0,0),(0,0)]]

private theorem certLatin2 : Latin tile2.R := by
  apply latinByCheck
  decide +kernel

theorem valid2 : Valid tile2 where
  low := by apply latinByCheck; decide +kernel
  fillLow := by
    apply fillsByRank (fun i j => 8 - (i.val + j.val))
    decide +kernel
  inter := by unfold Inter; decide +kernel
  core := certLatin2
  sat := by apply latinByCheck; decide +kernel
  tail := by decide +kernel
  fill := by
    apply fillsByRank (coreRank [
    [6,4,5,3,1,2],
    [14,17,16,0,0,0],
    [11,9,10,8,0,7],
    [12,0,0,0,0,0],
    [13,0,15,0,0,0],
    [18,19,0,20,0,0]])
    decide +kernel
  pins := by
    apply pinsByCheck certLatin2 (readI 4 2) (e:=id) (Q:=tile2.C) coreEdits2
    decide +kernel
  localPins := by
    intro latin
    apply pinsByCheck latin (readX 4 2) (e:=emb 1) (cycleEdits tile2 routes2)
    decide +kernel

/-- Deficit 3. The core mask is given as one bitset per row. -/
def tile3 : Tile 4 1 := ⟨xorLow,
  table [[2,3,4,0,1],[3,1,2,4,0],[4,2,0,1,3],[0,4,1,3,2],[1,0,3,2,4]],
  table [[2,3,4,0,1],[3,1,2,4,0],[4,2,0,1,3],[0,4,1,3,2],[1,0,3,2,4]],
  mark [0,24,8,22,26]⟩

instance certRel3 : DecidableRel tile3.C := by
  intro i j
  unfold tile3 mark
  infer_instance
instance certPred3 : DecidablePred (fun p : I 4 1 × I 4 1 => tile3.C p.1 p.2) :=
  fun p => certRel3 p.1 p.2

theorem hc3 : (Finset.univ.filter fun p : I 4 1 × I 4 1 =>
    tile3.C p.1 p.2).card = f (4+1) + 1 := by decide +kernel

private def coreEdits3 (i j : I 4 1) : List ℕ :=
  (([
    [[],[],[],[],[]],
    [[],[],[],[0x00012,0x02213,0x03430,0x10233,0x12400,0x13302,0x30303,0x33010],
     [0x00412,0x01113,0x02220,0x03334,0x04011,0x10231,0x11304,0x12000,0x14102,0x20002,0x22410,0x30323,
     0x33000]],
    [[],[],[],[0x00421,0x01224,0x02020,0x03122,0x04323,0x20202,0x21300,0x22403,0x23004,0x24101],[]],
    [[],[0x01433,0x02021,0x03332,0x20032,0x22400,0x30423,0x31300,0x33001],
     [0x00412,0x02220,0x10242,0x12300,0x20002,0x22430,0x30122,0x32040,0x40332,0x42110],[],
     [0x00031,0x01223,0x03330,0x21304,0x24231,0x30203,0x33004,0x34320]],
    [[],[0x00412,0x01043,0x02220,0x03331,0x10232,0x12300,0x20002,0x22440,0x30323,0x33000,0x41302,0x42011],
     [],[0x00013,0x03230,0x10232,0x12340,0x30303,0x33040,0x42213,0x43302],
     [0x01113,0x02024,0x03332,0x04441,0x10131,0x11300,0x20042,0x22400,0x30323,0x33000,0x40414,
     0x44100]]] : List (List (List ℕ))).getD (idx i) []).getD (idx j) []

/- 24 shift/difference pairs; the final tail square is padding. -/
def routes3 : RouteTable :=
  [[(0,0),(0,0),(0,0),(0,0),(2,0)],
  [(0,0),(2,0),(1,0),(0,1),(2,1)],
  [(0,0),(0,0),(0,2),(0,2),(2,0)],
  [(1,0),(0,1),(0,2),(2,0),(2,1)],
  [(1,0),(1,1),(1,0),(1,1),(0,0)]]

private theorem certLatin3 : Latin tile3.R := by
  apply latinByCheck
  decide +kernel

theorem valid3 : Valid tile3 where
  low := by apply latinByCheck; decide +kernel
  fillLow := by
    apply fillsByRank (fun i j => 8 - (i.val + j.val))
    decide +kernel
  inter := by unfold Inter; decide +kernel
  core := certLatin3
  sat := by apply latinByCheck; decide +kernel
  tail := by decide +kernel
  fill := by
    apply fillsByRank (coreRank [
    [10,4,11,5,2],
    [12,6,13,0,0],
    [9,3,14,0,1],
    [8,0,0,7,0],
    [15,0,16,0,0]])
    decide +kernel
  pins := by
    apply pinsByCheck certLatin3 (readI 4 1) (e:=id) (Q:=tile3.C) coreEdits3
    decide +kernel
  localPins := by
    intro latin
    apply pinsByCheck latin (readX 4 1) (e:=emb 1) (cycleEdits tile3 routes3)
    decide +kernel

end FiniteRepair

/-! ## The uniform lifting theorem and the three specializations -/

/-- A kernel with one extra clue produces one extra clue at every positive height. -/
theorem repair_family (T : Tile b t)
    [DecidablePred fun p : I b t × I b t => T.C p.1 p.2]
    (V : Valid T) (hb : ∃ s : ℕ, b = 2^s) (ht : t < b)
    (hc : (Finset.univ.filter fun p : I b t × I b t => T.C p.1 p.2).card = f (b+t) + 1)
    (r : ℕ) (hr : 1 ≤ r) : Plus (b * (2^r - 1) + t) := by
  have pos : 1 < 2^r := Nat.one_lt_pow (by omega) (by decide)
  let m := 2^r - 1
  have : NeZero m := ⟨by unfold m; omega⟩
  have hp : ∃ a : ℕ, m+1 = 2^a := ⟨r,by unfold m; omega⟩
  exact transport (m:=m) T hp hb ht hc (grid_latin V hp) (grid_fills V hp) (grid_pins V hp)

/-- Order 2^k - 1, including the three-element kernel at k = 2. -/
theorem minus_one (k : ℕ) (hk : 2 ≤ k) : Plus (2^k - 1) := by
  have size : 2^k - 1 = 2 * (2^(k-1) - 1) + 1 := by
    have p : 1 < 2^(k-1) := Nat.one_lt_pow (by omega) (by decide)
    have e : 2^k = 2^(k-1)*2 := by
      rw [← Nat.pow_succ, show (k-1).succ = k by omega]
    omega
  rw [size]
  exact repair_family tile1 valid1 ⟨1,rfl⟩ (by decide) hc1 (k-1) (by omega)

private theorem size_four (k : ℕ) (hk : 3 ≤ k) :
    2^k = 4 * (2^(k-2) - 1) + 4 := by
  have p : 1 < 2^(k-2) := Nat.one_lt_pow (by omega) (by decide)
  have e : 2^k = 2^(k-2)*4 := by
    rw [show 4 = 2^2 by rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega : 2 ≤ k)]
  omega

/-- Order 2^k - 2. The core and satellite differ by one intercalate. -/
theorem minus_two (k : ℕ) (hk : 3 ≤ k) : Plus (2^k - 2) := by
  rw [show 2^k - 2 = 4 * (2^(k-2) - 1) + 2 by have := size_four k hk; omega]
  exact repair_family tile2 valid2 ⟨2,rfl⟩ (by decide) hc2 (k-2) (by omega)

/-- Order 2^k - 3. The two local squares coincide. -/
theorem minus_three (k : ℕ) (hk : 3 ≤ k) : Plus (2^k - 3) := by
  rw [show 2^k - 3 = 4 * (2^(k-2) - 1) + 1 by have := size_four k hk; omega]
  exact repair_family tile3 valid3 ⟨2,rfl⟩ (by decide) hc3 (k-2) (by omega)


end A080572.Repair

/- Shared pivot construction. Import this module instead of the original gluing file.
   Entry points: Pivot.goalAt for n >= 30 and Pivot.goal23/25/26/27/28.
   Packed hints are untrusted. See scripts/export_pivot_compact.py. -/
section
open Function
-- Shared-pivot blocks. Role indices 0,1,2 designate row, column, symbol.
namespace A080572.Pivot
abbrev Tri (α:Type):=Fin 3→α
abbrev Rel (α:Type):=Tri α→Prop
variable {α:Type}
def Has (D:Rel α) (i j:Fin 3) (x y:α):Prop:=
  ∃ p,D p∧p i=x∧p j=y
def Sep (D:Rel α):Prop:=
  ∀ p,D p→∀ q,D q→∀ i j:Fin 3,i≠j→p i=q i→p j=q j→p=q
noncomputable def deg (D:Rel α) (i:Fin 3) (x:α):ℕ:=
  Nat.card {p:Tri α // D p∧p i=x}
def Allows (D M:Rel α):Prop:=
  ∀ p,M p→∀ i j:Fin 3,i≠j→p i=p j∨Has D i j (p i) (p j)
structure Good (D M:Rel α):Prop where
  sep:Sep M
  allow:Allows D M
  deg:∀ i x,deg M i x=deg D i x
def LocalUnique (D:Rel α):Prop:=
  ∀ M,Good D M→∀ p,M p→D p
def plus (D:Rel α) (p:Tri α):Rel α:=fun q=>D q∨q=p
structure Transfer [Zero α] [DecidableEq α] (D M:Rel α) (x:α) (t:Fin 3):Prop where
  sep:Sep M
  allow:Allows D M
  no00:∀ p,M p→∀ i j:Fin 3,i≠j→p i=0→p j≠0
  deg:∀ i y,deg M i y+(if i=t∧y=0 then 1 else 0) =
      deg D i y+(if i=t∧y=x then 1 else 0)
structure Latin (Q:α→α→α):Prop where
  row:∀ x,Injective (Q x)
  col:∀ y,Injective (fun x=>Q x y)
  idem:∀ x,Q x x=x
def Edge (Q:α→α→α) (p:Tri α):Prop:=
  Q (p 0) (p 1)=p 2∧p 0≠p 1
-- Missing tail transfers (label,role). All other blocks are complete.
def bad (s:ℕ):List (ℕ × Fin 3):=
  if s=5 then [(2,0),(4,1),(4,2)] else []
def cap (s:ℕ):=if s=5 then 12 else if s=8 then 26 else 3*s+(if s=7 then 0 else 11)
structure BlockOK {s:ℕ} (Q:Fin (s+1)→Fin (s+1)→Fin (s+1))
    (D:Rel (Fin (s+1))):Prop where
  latin:Latin Q
  sub:∀ p,D p→Edge Q p
  card:Nat.card {p // D p}≤cap s
  pin:∀ p,Edge Q p→¬D p→∃ M,Good (plus D p) M∧¬M p
  move:∀ x,x≠0→∀ t,(x.val,t) ∉ bad s→∃ M,Transfer D M x t
-- Row-major low digits first. The square uses four bits per entry,
-- the extra-hole mask one bit per cell.
-- BEGIN tables
def qCode:ℕ→ℕ
  | 5=>0x531024142503203451410235054312325140
  | 7=>0x7203154656204371035176242714506365423107146702354035671231762450
  | 8=>0x853120746278604531306852174410587623682741305741263058164035287035476812527318460
  | 9=>0x9241068753586327410925704196384026391587378452096163051478920917683425163890527484597320167192856340
  | 10=>0xa291460537809632a17854568432910a72147803956a345861a079247a90582136752a13486096802a7539411036947a2858a70592641393157864a20
  | 11=>0xb1053a9876426a248017539b569ba481072332489506ba7149b673a0215873a916b248052417685ba039983a026415b78570b12a396410834b7592a6076259438b1aab5127396480
  | 12=>0xc0784256a19b39b1634a82570c54a023b179c68b7c95a0316482124c863a9705b48b1c792305a6352b796c08a416a849025cb1370367a1894cb25ac521840b367981036bc75429a26950c7b8a314793ab514628c0
  | 13=>0xd8625907ac1b346c243198d05a7b51bd7a4362089c9d0a65cb384127a4109db5c3278643c6b850217da9ca5b12748d96030539a7261bdc482bd7043c5a8961b078c6d194a352198cd0624735ba764183ad09b2c532954b8a76c01d87a32c19b564d0
  | _=>0
def eCode:ℕ→ℕ
  | 5=>0x2828b8170
  | 7=>0x301403ea85529006
  | 8=>0x858ac0d2468612813048
  | 9=>0x2406156209059a21924aa2034
  | 10=>0x9205008441605882c2426310a38228
  | 11=>0x31250cce688243580218b00006a60221310
  | 12=>0xc463808058160228c02403aa0288290891602c2098
  | 13=>0x104a980443384000aa08c01451103a082280095c000305220
  | _=>0
-- END tables
def q (s:ℕ) (i j:Fin (s+1)):Fin (s+1):=
  Fin.ofNat (s+1) ((qCode s >>> (4*(i.val*(s+1)+j.val))) % 16)
def holes (s:ℕ) (i j:Fin (s+1)):Prop:=
  (eCode s >>> (i.val*(s+1)+j.val)) % 2=1
def E (s:ℕ):Rel (Fin (s+1)):=
  fun p=>holes s (p 0) (p 1)∧q s (p 0) (p 1)=p 2
def extQ (s:ℕ):Square (s+2):=Matrix.of fun i j=>
  Fin.lastCases j (fun x=>Fin.lastCases x.castSucc
    (fun y=>if x=y then Fin.last (s+1) else (q s x y).castSucc) j) i
def given (s:ℕ) (i j:Fin (s+2)):Prop:=
  Fin.lastCases (j=Fin.last (s+1)) (fun x=>Fin.lastCases False
    (fun y=>x≠y∧¬ holes s x y) j) i
def UniqueAt (s:ℕ):Prop:=
  ∀ M:Square (s+2),IsLatin M→(∀ i j,given s i j→M i j=extQ s i j)→M=extQ s
end A080572.Pivot
namespace A080572.Pivot
variable {A:Type}
structure Atlas (A I:Type) [Zero A] where
  size:I→ℕ
  emb:∀ i,Fin (size i+1)→A
  inj:∀ i,Injective (emb i)
  atZero:∀ i,emb i 0=0
  apart:∀ i j x y,emb i x=emb j y→emb i x≠0→i=j
  cover:∀ a,a≠0→∃ i x,emb i x=a
  Q:A→A→A
  latin:Latin Q
  inside:∀ i x y,Q (emb i x) (emb i y)=emb i (q (size i) x y)
end A080572.Pivot

-- Completion and uniqueness by counting the three pivot-pair projections.
namespace A080572.Pivot
noncomputable def num {α:Type} (P:α→Prop):=Nat.card {x // P x}
variable {A B:Type}
lemma numE {P:A→Prop} {Q:B→Prop} (f:A→B)
    (hf:Injective f) (h:∀ a,P a→Q (f a))
    (e:∀ b,Q b→∃ a,P a∧f a=b):num P=num Q:=by
  apply Nat.card_eq_of_bijective (fun a:{a // P a}=> (⟨f a,h a a.property⟩:{b // Q b}))
  exact ⟨fun _ _ eq=>Subtype.ext (hf (congrArg Subtype.val eq)),fun b=>by
    obtain ⟨a,ha,he⟩:=e b b.property
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩⟩
lemma numEq {P Q:A→Prop} (h:∀ a,P a↔Q a):num P=num Q:=by
  rw [show P=Q from funext fun a=>propext (h a)]
lemma numUnion [Finite A] {P Q:A→Prop} (h:∀ x,P x→Q x→False) :
    num (fun x=>P x∨Q x)=num P+num Q:=by
  unfold num
  rw [← Nat.card_sum]
  symm
  apply Nat.card_eq_of_bijective (fun s:{x // P x} ⊕ {x // Q x}=>
    (s.elim (fun x=> ⟨x.val,Or.inl x.property⟩) (fun x=> ⟨x.val,Or.inr x.property⟩) :
      {x // P x∨Q x}))
  constructor
  · rintro (⟨x,hx⟩|⟨x,hx⟩) (⟨y,hy⟩|⟨y,hy⟩) he <;>
      have eq:x=y:=congrArg Subtype.val he <;> subst y
    · rfl
    · exact (h x hx hy).elim
    · exact (h x hy hx).elim
    · rfl
  · rintro ⟨x,hx|hx⟩
    · exact ⟨.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨.inr ⟨x,hx⟩,rfl⟩
lemma numOne {P:A→Prop}:num P=1↔∃! x,P x:=by
  rw [num,Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨h,⟨x⟩⟩
    exact ⟨x,x.property,fun y hy=>congrArg Subtype.val (h.elim (⟨y,hy⟩:Subtype P) x)⟩
  · rintro ⟨x,hx,u⟩
    exact ⟨⟨fun y z=>Subtype.ext ((u _ y.property).trans (u _ z.property).symm)⟩,⟨⟨x,hx⟩⟩⟩
lemma numNil {P:A→Prop} (h:∀ x,¬P x):num P=0:=by
  have:IsEmpty {x // P x}:= ⟨fun a=>h a a.property⟩
  simp [num]
lemma numAll [Finite A] (P:A→Prop) :
    num P+num (fun x=> ¬P x)=Nat.card A:=by
  classical
  exact (Nat.card_sum.symm.trans (Nat.card_congr (Equiv.sumCompl P)))
lemma numSub [Finite A] {P Q:A→Prop} (inc:∀ x,P x→Q x)
    (eq:num P=num Q):∀ x,Q x→P x:=by
  let f:Subtype P→Subtype Q:=fun a=> ⟨a.val,inc _ a.property⟩
  have sur:= ((Nat.bijective_iff_injective_and_card f).2
    ⟨fun _ _ h=>Subtype.ext (congrArg (@Subtype.val A Q) h),eq⟩).2
  intro x hx
  obtain ⟨⟨y,hy⟩,h⟩:=sur ⟨x,hx⟩
  have e:y=x:=congrArg Subtype.val h
  exact e ▸ hy
variable {D M:Rel A}
lemma degHas (h:Sep D) {i j:Fin 3} (ne:i≠j) (x:A) :
    deg D i x=num (Has D i j x):=by
  apply Nat.card_eq_of_bijective (fun p:{p // D p∧p i=x}=>
    (⟨p.val j,p.val,p.property.1,p.property.2,rfl⟩:{y // Has D i j x y}))
  refine ⟨fun a b he=>Subtype.ext (h _ a.property.1 _ b.property.1 i j ne
    (a.property.2.trans b.property.2.symm) (congrArg Subtype.val he)),?_⟩
  rintro ⟨y,p,hp,hi,hj⟩
  exact ⟨⟨p,hp,hi⟩,Subtype.ext hj⟩
lemma degPlus [Finite A] [DecidableEq A] {p:Tri A} (h:¬ D p) (i:Fin 3) (x:A) :
    deg (plus D p) i x=deg D i x+if p i=x then 1 else 0:=by
  change num (fun q=> (D q∨q=p)∧q i=x) =
    num (fun q=>D q∧q i=x)+_
  rw [numEq (Q:=fun q=> (D q∧q i=x)∨(q=p∧q i=x))
    (fun _=>or_and_right),numUnion (by rintro _ ⟨a,_⟩ ⟨rfl,_⟩; exact h a)]
  split
  · rename_i eq
    rw [(numOne (P:=fun q=>q=p∧q i=x)).mpr ⟨p,⟨rfl,eq⟩,fun _ e=>e.1⟩]
  · rename_i eq
    rw [numNil (P:=fun q=>q=p∧q i=x) (by rintro _ ⟨rfl,hh⟩; exact eq hh)]
lemma numAdd [Finite A] {D:A→Prop} {p:A} (h:¬ D p) :
    num (fun x=>D x∨x=p)=num D+1:=by
  rw [numUnion (by rintro _ a rfl; exact h a),(numOne (P:=fun x=>x=p)).mpr
    ⟨p,rfl,fun _ e=>e⟩]
lemma degSum [Fintype A] (D:Rel A) (i:Fin 3) :
    ∑ x,deg D i x=num D:=by
  let f:Subtype D→A:=fun p=>p.val i
  rw [← show Nat.card ((x:A) × {p:Subtype D // f p=x})=num D from
    Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro x _
  exact Nat.card_congr {
    toFun:=fun p=> ⟨⟨p.val,p.property.1⟩,p.property.2⟩
    invFun:=fun p=> ⟨p.val.val,p.val.property,p.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
def vec (x y z:A):Tri A:= ![x,y,z]
@[simp] theorem vec0 (x y z:A):vec x y z 0=x:=rfl
@[simp] theorem vec1 (x y z:A):vec x y z 1=y:=rfl
@[simp] theorem vec2 (x y z:A):vec x y z 2=z:=rfl
@[simp] theorem vec_eta (p:Tri A):vec (p 0) (p 1) (p 2)=p:=by
  funext i; fin_cases i <;> rfl
def Board (L:A→A→A):Prop:=
  (∀ x,Injective (L x))∧(∀ y,Injective (fun x=>L x y))
def Gr (L:A→A→A):Rel A:=fun p=>L (p 0) (p 1)=p 2
lemma tri_eq {p q:Tri A} (a:p 0=q 0) (b:p 1=q 1) (c:p 2=q 2) :
    p=q:=by rw [← vec_eta p,← vec_eta q,a,b,c]
lemma cases3 (i j:Fin 3) (h:i≠j) :
    i=0∧j=1∨i=0∧j=2∨i=1∧j=2 ∨
    i=1∧j=0∨i=2∧j=0∨i=2∧j=1:=by
  fin_cases i <;> fin_cases j <;> simp_all
lemma boardSep {L:A→A→A} (h:Board L):Sep (Gr L):=by
  intro p hp q hq i j ne a b
  unfold Gr at hp hq
  rcases cases3 i j ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact tri_eq a b (by rw [← hp,← hq,a,b])
  · exact tri_eq a (h.1 _ (by rw [← a] at hq; rw [hp,hq,b])) b
  · exact tri_eq (h.2 _ (by rw [← a] at hq; dsimp; rw [hp,hq,b])) a b
  · exact tri_eq b a (by rw [← hp,← hq,a,b])
  · exact tri_eq b (h.1 _ (by rw [← b] at hq; rw [hp,hq,a])) a
  · exact tri_eq (h.2 _ (by rw [← b] at hq; dsimp; rw [hp,hq,a])) b a
lemma boardHas [Finite A] {L:A→A→A} (h:Board L)
    (i j:Fin 3) (ne:i≠j) (x y:A):∃! p,Gr L p∧p i=x∧p j=y:=by
  have ex:Has (Gr L) i j x y:=by
    rcases cases3 i j ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨vec x y (L x y),rfl,rfl,rfl⟩
    · obtain ⟨z,hz⟩:=Finite.surjective_of_injective (h.1 x) y
      exact ⟨vec x z y,hz,rfl,rfl⟩
    · obtain ⟨z,hz⟩:=Finite.surjective_of_injective (h.2 x) y
      exact ⟨vec z x y,hz,rfl,rfl⟩
    · exact ⟨vec y x (L y x),rfl,rfl,rfl⟩
    · obtain ⟨z,hz⟩:=Finite.surjective_of_injective (h.1 y) x
      exact ⟨vec y z x,hz,rfl,rfl⟩
    · obtain ⟨z,hz⟩:=Finite.surjective_of_injective (h.2 y) x
      exact ⟨vec z y x,hz,rfl,rfl⟩
  obtain ⟨p,hp,a,b⟩:=ex
  exact ⟨p,⟨hp,a,b⟩,fun _ hq=>boardSep h _ hq.1 p hp i j ne
    (hq.2.1.trans a.symm) (hq.2.2.trans b.symm)⟩
end A080572.Pivot
namespace A080572.Pivot
open Classical
variable {A:Type}
def Inner (L:Option A→Option A→Option A):Rel A:=
  fun p=>L (some (p 0)) (some (p 1))=some (p 2)
def Thin (P:Rel A):Prop:=
  ∀ i j:Fin 3,i≠j→∀ x,∃! y,¬Has P i j x y
lemma sepInner {L:Option A→Option A→Option A} (h:Board L):Sep (Inner L):=by
  intro p hp q hq i j ne a b
  have e:=boardSep h (some ∘ p) hp (some ∘ q) hq i j ne
    (congrArg some a) (congrArg some b)
  exact funext fun k=>Option.some.inj (congrFun e k)
lemma third (i j:Fin 3) (h:i≠j) :
    ∃ k,i≠k∧j≠k∧∀ l,l=i∨l=j∨l=k:=by
  revert i j
  decide
lemma thinInner [Finite A] {L:Option A→Option A→Option A} (h:Board L)
    (z:L none none=none):Thin (Inner L):=by
  intro i j ne x
  obtain ⟨k,ik,jk,all⟩:=third i j ne
  obtain ⟨p,⟨hp,hi,hk⟩,up⟩:=boardHas h i k ik (some x) none
  cases hj:p j with
  | none=>
    have eq:=boardSep h p hp (fun _=>none) z j k jk hj hk
    rw [eq] at hi
    contradiction
  | some y=>
    refine ⟨y,?_,?_⟩
    · rintro ⟨q,hq,qi,qj⟩
      have eq:=boardSep h p hp (some ∘ q) hq i j ne
        (hi.trans (congrArg some qi.symm)) (hj.trans (congrArg some qj.symm))
      rw [eq] at hk
      contradiction
    · intro v no
      obtain ⟨q,⟨hq,qi,qj⟩,_⟩:=boardHas h i j ne (some x) (some v)
      cases qk:q k with
      | none=>
        have eq:=up q ⟨hq,qi,qk⟩
        exact Option.some.inj (qj.symm.trans ((congrFun eq j).trans hj))
      | some w=>
        let r:Tri A:=fun l=> (q l).getD x
        have eq:some ∘ r=q:=by
          funext l
          rcases all l with rfl|rfl|rfl <;> simp [r,qi,qj,qk]
        apply False.elim
        apply no
        refine ⟨r,?_,by simp [r,qi],by simp [r,qj]⟩
        change Gr L (some ∘ r)
        rwa [eq]
lemma thin_iff [Finite A] {P:Rel A} (s:Sep P) :
    Thin P↔∀ i x,deg P i x+1=Nat.card A:=by
  constructor
  · intro h i x
    obtain ⟨j,ne⟩:∃ j:Fin 3,i≠j:=by revert i; decide
    rw [degHas s ne,← numOne.mpr (h i j ne x)]
    exact numAll _
  · intro h i j ne x
    apply numOne.mp
    have a:=h i x
    rw [degHas s ne] at a
    have b:=numAll (Has P i j x)
    omega
lemma has01 {P:Rel A} {x y:A}:Has P 0 1 x y↔∃ z,P (vec x y z):=by
  constructor
  · rintro ⟨p,h,rfl,rfl⟩
    exact ⟨p 2,by rw [vec_eta]; exact h⟩
  · rintro ⟨z,h⟩
    exact ⟨_,h,rfl,rfl⟩
lemma has02 {P:Rel A} {x z:A}:Has P 0 2 x z↔∃ y,P (vec x y z):=by
  constructor
  · rintro ⟨p,h,rfl,rfl⟩
    exact ⟨p 1,by rw [vec_eta]; exact h⟩
  · rintro ⟨y,h⟩
    exact ⟨_,h,rfl,rfl⟩
lemma has12 {P:Rel A} {y z:A}:Has P 1 2 y z↔∃ x,P (vec x y z):=by
  constructor
  · rintro ⟨p,h,rfl,rfl⟩
    exact ⟨p 0,by rw [vec_eta]; exact h⟩
  · rintro ⟨x,h⟩
    exact ⟨_,h,rfl,rfl⟩
lemma hasRev {P:Rel A} {i j:Fin 3} {x y:A} :
    Has P j i y x↔Has P i j x y:=by
  constructor <;> rintro ⟨p,h,a,b⟩ <;> exact ⟨_,h,b,a⟩
def pad (P:Rel A):Option A→Option A→Option A→Prop
  | some x,some y,some z=>P (vec x y z)
  | none,some y,some z=> ¬Has P 1 2 y z
  | some x,none,some z=> ¬Has P 0 2 x z
  | some x,some y,none=> ¬Has P 0 1 x y
  | none,none,none=>True
  | _,_,_=>False
lemma optSome (P:Option A→Prop) (h:¬ P none) (e:∃! x,P (some x)):∃! x,P x:=by
  obtain ⟨x,hx,u⟩:=e
  exact ⟨some x,hx,fun y hy=>by cases y with
    | none=>contradiction
    | some v=>exact congrArg some (u v hy)⟩
lemma optFull (P:Option A→Prop) (h:P none↔¬∃ x,P (some x))
    (u:∀ x y,P (some x)→P (some y)→x=y):∃! x,P x:=by
  by_cases e:∃ x,P (some x)
  · obtain ⟨x,hx⟩:=e
    exact optSome P (fun hn=>h.mp hn ⟨x,hx⟩) ⟨x,hx,fun y hy=>u y x hy hx⟩
  · refine ⟨none,h.mpr e,?_⟩
    rintro (_|y) hy
    · rfl
    · exact (e ⟨y,hy⟩).elim
lemma realize {P:Rel A} (s:Sep P) (h:Thin P) :
    ∃ L:Option A→Option A→Option A,Board L∧L none none=none∧Inner L=P:=by
  have f (x y):∃! z,pad P x y z:=by
    cases x <;> cases y
    · exact ⟨none,trivial,fun z hz=>by cases z <;> simp_all only [pad]⟩
    · rename_i y
      exact optSome _ (by simp [pad]) (h 1 2 (by decide) y)
    · rename_i x
      exact optSome _ (by simp [pad]) (h 0 2 (by decide) x)
    · rename_i x y
      apply optFull
      · simp only [pad,has01]
      · intro z w hz hw
        exact congrFun (s (vec x y z) hz (vec x y w) hw 0 1 (by decide) rfl rfl) 2
  have r (x z):∃! y,pad P x y z:=by
    cases x <;> cases z
    · exact ⟨none,trivial,fun y hy=>by cases y <;> simp_all only [pad]⟩
    · rename_i z
      apply optSome _ (by simp [pad])
      simpa only [pad,hasRev (i:=2) (j:=1)] using h 2 1 (by decide) z
    · rename_i x
      exact optSome _ (by simp [pad]) (h 0 1 (by decide) x)
    · rename_i x z
      apply optFull
      · simp only [pad,has02]
      · intro y w hy hw
        exact congrFun (s (vec x y z) hy (vec x w z) hw 0 2 (by decide) rfl rfl) 1
  have c (y z):∃! x,pad P x y z:=by
    cases y <;> cases z
    · exact ⟨none,trivial,fun x hx=>by cases x <;> simp_all only [pad]⟩
    · rename_i z
      apply optSome _ (by simp [pad])
      simpa only [pad,hasRev (i:=2) (j:=0)] using h 2 0 (by decide) z
    · rename_i y
      apply optSome _ (by simp [pad])
      simpa only [pad,hasRev (i:=1) (j:=0)] using h 1 0 (by decide) y
    · rename_i y z
      apply optFull
      · simp only [pad,has12]
      · intro x w hx hw
        exact congrFun (s (vec x y z) hx (vec w y z) hw 1 2 (by decide) rfl rfl) 0
  choose L hl using fun x y=> (f x y).exists
  refine ⟨L,⟨?_,?_⟩,(f none none).unique (hl _ _) trivial,?_⟩
  · intro x a b e
    exact (r x (L x b)).unique (e ▸ hl x a) (hl x b)
  · intro y a b e
    change L a y=L b y at e
    exact (c y (L b y)).unique (e ▸ hl a y) (hl b y)
  · funext p
    apply propext
    change L (some (p 0)) (some (p 1))=some (p 2)↔_
    have hp:pad P (some (p 0)) (some (p 1)) (some (p 2))↔P p:=by simp [pad]
    exact ⟨fun e=>hp.mp (e ▸ hl _ _),fun z=> (f _ _).unique (hl _ _) (hp.mpr z)⟩
end A080572.Pivot
namespace A080572.Pivot
variable {A:Type} [Finite A] {Q:A→A→A}
omit [Finite A] in
lemma Latin.board (h:Latin Q):Board Q:= ⟨h.row,h.col⟩
omit [Finite A] in
lemma Latin.sep (h:Latin Q):Sep (Edge Q):=
  fun p hp q hq=>boardSep h.board p hp.1 q hq.1
omit [Finite A] in
lemma Latin.ne (h:Latin Q) {p} (hp:Edge Q p) {i j:Fin 3}
    (ne:i≠j):p i≠p j:=by
  intro e
  have eq:=boardSep h.board p hp.1 (fun _=>p j) (h.idem _) i j ne e rfl
  exact hp.2 ((congrFun eq 0).trans (congrFun eq 1).symm)
lemma Latin.thin (h:Latin Q):Thin (Edge Q):=by
  intro i j ne x
  refine ⟨x,?_,?_⟩
  · rintro ⟨p,hp,a,b⟩
    exact h.ne hp ne (a.trans b.symm)
  · intro y no
    obtain ⟨p,⟨hp,hi,hj⟩,_⟩:=boardHas h.board i j ne x y
    by_contra yn
    apply no
    refine ⟨p,⟨hp,?_⟩,hi,hj⟩
    intro e
    have e':=boardSep h.board p hp (fun _=>p 1) (h.idem _) 0 1 (by decide) e rfl
    exact yn (hj.symm.trans ((congrFun e' j).trans ((congrFun e' i).symm.trans hi)))
lemma degJoin {P R:Rel A} (d:∀ p,P p→R p→False)
    (i:Fin 3) (x:A) :
    deg (fun p=>P p∨R p) i x=deg P i x+deg R i x:=by
  change num (fun p=> (P p∨R p)∧p i=x)=num (fun p=>P p∧p i=x) +
    num (fun p=>R p∧p i=x)
  rw [numEq (Q:=fun p=>P p∧p i=x∨R p∧p i=x)
    (fun _=>or_and_right)]
  exact numUnion (fun p a b=>d p a.1 b.1)
def Fixed (Q:A→A→A) (D:Rel A):Rel A:=fun p=>Edge Q p∧¬D p
omit [Finite A] in
lemma fixed_split {D:Rel A} (hs:∀ p,D p→Edge Q p) :
    Edge Q=fun p=>Fixed Q D p∨D p:=by
  funext p
  exact propext ⟨fun h=>or_iff_not_imp_right.mpr (fun hd=> ⟨h,hd⟩),
    fun h=>h.elim And.left (hs p)⟩
omit [Finite A] in
lemma goodSelf (h:Latin Q) {D:Rel A} (hs:∀ p,D p→Edge Q p):Good D D:=
  ⟨fun p hp q hq=>h.sep _ (hs p hp) _ (hs q hq),
   fun p hp _ _ _=>Or.inr ⟨p,hp,rfl,rfl⟩,fun _ _=>rfl⟩
lemma completion (h:Latin Q) (D:Rel A) (hs:∀ p,D p→Edge Q p)
    (M:Rel A) (hm:Good D M) :
    ∃ L:Option A→Option A→Option A,Board L∧L none none=none ∧
      ∀ p,Inner L p↔(Edge Q p∧¬D p)∨M p:=by
  have clash (p q) (hp:Fixed Q D p) (hq:M q) (i j:Fin 3)
      (ne:i≠j) (a:p i=q i) (b:p j=q j):False:=by
    rcases hm.allow q hq i j ne with e|⟨z,hz,e1,e2⟩
    · exact h.ne hp.1 ne (a.trans (e.trans b.symm))
    · have ez:=h.sep p hp.1 z (hs _ hz) i j ne (a.trans e1.symm) (b.trans e2.symm)
      exact hp.2 (ez.symm ▸ hz)
  let P:Rel A:=fun p=>Fixed Q D p∨M p
  have sp:Sep P:=by
    rintro p (hp|hp) q (hq|hq) i j ne a b
    · exact h.sep p hp.1 q hq.1 i j ne a b
    · exact (clash p q hp hq i j ne a b).elim
    · exact (clash q p hq hp i j ne a.symm b.symm).elim
    · exact hm.sep p hp q hq i j ne a b
  have th:Thin P:=by
    apply (thin_iff sp).mpr
    intro i x
    have orig:= (thin_iff h.sep).mp h.thin i x
    rw [fixed_split hs,degJoin (P:=Fixed Q D) (R:=D) (fun _ a b=>a.2 b)] at orig
    unfold P
    rw [degJoin (P:=Fixed Q D) (R:=M)
      (fun p hp hq=>clash p p hp hq 0 1 (by decide) rfl rfl),hm.deg]
    exact orig
  obtain ⟨L,hl,corner,eq⟩:=realize sp th
  exact ⟨L,hl,corner,fun p=>Iff.of_eq (congrFun eq p)⟩
lemma decompose (h:Latin Q) (D:Rel A) (hs:∀ p,D p→Edge Q p)
    (L:Option A→Option A→Option A) (hb:Board L) (hc:L none none=none)
    (ha:∀ p,Edge Q p→¬D p→Inner L p) :
    ∃ M,Good D M∧∀ p,Inner L p↔Fixed Q D p∨M p:=by
  let M:Rel A:=fun p=>Inner L p∧¬ Fixed Q D p
  have eq:Inner L=fun p=>Fixed Q D p∨M p:=by
    funext p
    exact propext ⟨fun hp=>or_iff_not_imp_left.mpr (fun hn=> ⟨hp,hn⟩),
      fun hp=>hp.elim (fun hf=>ha _ hf.1 hf.2) And.left⟩
  refine ⟨M,⟨fun p hp z hz=>sepInner hb p hp.1 z hz.1,?_,?_⟩,
    fun p=>Iff.of_eq (congrFun eq p)⟩
  · intro p hp i j ne
    by_cases e:p i=p j
    · exact Or.inl e
    obtain ⟨y,_,u⟩:=h.thin i j ne (p i)
    have ex:Has (Edge Q) i j (p i) (p j):=by
      by_contra hn
      have h0:¬Has (Edge Q) i j (p i) (p i):=by
        rintro ⟨z,hz,a,b⟩
        exact h.ne hz ne (a.trans b.symm)
      exact e ((u _ h0).trans (u _ hn).symm)
    obtain ⟨z,hz,a,b⟩:=ex
    right
    by_cases hd:D z
    · exact ⟨z,hd,a,b⟩
    have ez:=sepInner hb z (ha z hz hd) p hp.1 i j ne a b
    subst z
    exact (hp.2 ⟨hz,hd⟩).elim
  · intro i x
    have orig:= (thin_iff h.sep).mp h.thin i x
    have new:= (thin_iff (sepInner hb)).mp (thinInner hb hc) i x
    rw [fixed_split hs,degJoin (P:=Fixed Q D) (R:=D) (fun _ a b=>a.2 b)] at orig
    rw [eq,degJoin (P:=Fixed Q D) (R:=M) (fun _ a b=>b.2 a)] at new
    omega
lemma detInner (h:Latin Q) {D:Rel A} (hs:∀ p,D p→Edge Q p)
    (u:LocalUnique D) (L:Option A→Option A→Option A) (hb:Board L)
    (hc:L none none=none) (ha:∀ p,Edge Q p→¬ D p→Inner L p)
    (p:Tri A):Inner L p↔Edge Q p:=by
  obtain ⟨M,hm,he⟩:=decompose h D hs L hb hc ha
  have sub:=u M hm
  have sup:∀ z,D z→M z:=by
    intro z hz
    have hd:num (fun w=>M w∧w 0=z 0)=num (fun w=>D w∧w 0=z 0):=hm.deg _ _
    exact (numSub (P:=fun w=>M w∧w 0=z 0) (Q:=fun w=>D w∧w 0=z 0)
      (fun w hw=> ⟨sub w hw.1,hw.2⟩) hd z ⟨hz,rfl⟩).1
  have md:M=D:=funext fun z=>propext ⟨sub z,sup z⟩
  rw [he,md]
  exact Iff.of_eq (congrFun (fixed_split hs).symm p)
lemma atNone {f g:Option A→Option A} (a:Injective f)
    (b:Injective g) (h:∀ x,f (some x)=g (some x)):f none=g none:=by
  obtain ⟨_|x,e⟩:=Finite.surjective_of_injective a (g none)
  · exact e
  · exact False.elim (Option.some_ne_none x (b ((h x).symm.trans e)))
lemma innerExt (L R:Option A→Option A→Option A)
    (hl:Board L) (cl:L none none=none) (hr:Board R) (cr:R none none=none)
    (eq:∀ p,Inner L p↔Inner R p):L=R:=by
  have mid (x y:A):L (some x) (some y)=R (some x) (some y):=by
    have h (z:A):L (some x) (some y)=some z↔R (some x) (some y)=some z:=
      eq (vec x y z)
    cases a:L (some x) (some y) with
    | some z=>exact ((h z).mp a).symm
    | none=>
      cases b:R (some x) (some y) with
      | none=>rfl
      | some z=>exact a.symm.trans ((h z).mpr b)
  funext x y
  cases x <;> cases y
  · exact cl.trans cr.symm
  · exact atNone (hl.2 _) (hr.2 _) (fun x=>mid x _)
  · exact atNone (hl.1 _) (hr.1 _) (mid _)
  · exact mid _ _
end A080572.Pivot
namespace A080572.Pivot
namespace Bridge
def idx (n:ℕ):Fin (n+1) ≃ Option (Fin n) where
  toFun:=Fin.lastCases (motive:=fun _=>Option (Fin n)) none some
  invFun:=fun x=>x.elim (Fin.last n) Fin.castSucc
  left_inv:=by
    intro i
    cases i using Fin.lastCases <;> simp
  right_inv:=by
    intro i
    cases i <;> simp
@[simp] theorem idx_cast {n:ℕ} (x:Fin n):idx n x.castSucc=some x:=by
  simp [idx]
@[simp] theorem idx_last (n:ℕ):idx n (Fin.last n)=none:=by
  simp [idx]
variable {s:ℕ}
def table (L:Option (Fin (s+1))→Option (Fin (s+1))→Option (Fin (s+1))) :
    Square (s+2):=
  Matrix.of fun x y=> (idx (s+1)).symm (L (idx (s+1) x) (idx (s+1) y))
lemma latin {L:Option (Fin (s+1))→Option (Fin (s+1))→Option (Fin (s+1))}
    (h:Board L):IsLatin (table L):=by
  constructor
  · intro x
    apply (Fintype.bijective_iff_injective_and_card _).2
    exact ⟨fun _ _ he=> (idx (s+1)).injective
      (h.1 (idx (s+1) x) ((idx (s+1)).symm.injective he)),rfl⟩
  · intro y
    apply (Fintype.bijective_iff_injective_and_card _).2
    exact ⟨fun _ _ he=> (idx (s+1)).injective
      (h.2 (idx (s+1) y) ((idx (s+1)).symm.injective he)),rfl⟩
lemma inner_value {L:Option (Fin (s+1))→Option (Fin (s+1))→Option (Fin (s+1))}
    {p:Tri (Fin (s+1))} (h:Inner L p) :
    table L (p 0).castSucc (p 1).castSucc=(p 2).castSucc:=by
  change (idx (s+1)).symm (L (idx (s+1) (p 0).castSucc) (idx (s+1) (p 1).castSucc))=_
  unfold Inner at h
  rw [idx_cast,idx_cast,h,← idx_cast (p 2),Equiv.symm_apply_apply]
lemma same_given {L:Option (Fin (s+1))→Option (Fin (s+1))→Option (Fin (s+1))}
    (h0:L none none=none)
    (h:∀ p,Edge (q s) p→¬ E s p→Inner L p) :
    ∀ i j,given s i j→table L i j=extQ s i j:=by
  intro i j
  cases i using Fin.lastCases with
  | last=>
    intro hj
    simp only [given,Fin.lastCases_last] at hj
    subst j
    simp only [table,extQ,Matrix.of_apply,idx_last,h0,Fin.lastCases_last]
    rfl
  | cast i=>
    cases j using Fin.lastCases with
    | last=>simp [given]
    | cast j=>
      intro hij
      simp only [given,Fin.lastCases_castSucc] at hij
      have he:Inner L (vec i j (q s i j)):=
        h _ ⟨rfl,hij.1⟩ (fun p=>hij.2 p.1)
      simp only [extQ,Matrix.of_apply,Fin.lastCases_castSucc,if_neg hij.1]
      exact inner_value he
end Bridge
lemma bridge (s:ℕ) (h:BlockOK (q s) (E s)) (hu:UniqueAt s)
    (hc:∀ D:Rel (Fin (s+1)),(∀ p,D p→Edge (q s) p) →
      ∀ M:Rel (Fin (s+1)),Good D M →
        ∃ L:Option (Fin (s+1))→Option (Fin (s+1))→Option (Fin (s+1)),
          Board L∧L none none=none ∧
            ∀ p,Inner L p↔(Edge (q s) p∧¬D p)∨M p) :
    LocalUnique (E s):=by
  intro M hm p hp
  obtain ⟨L,hL,h0,hiff⟩:=hc (E s) h.sub M hm
  have eq:Bridge.table L=extQ s:=hu _ (Bridge.latin hL)
    (Bridge.same_given h0 (fun r ht hn=> (hiff r).2 (.inl ⟨ht,hn⟩)))
  have cell:=Bridge.inner_value ((hiff p).2 (.inr hp))
  rw [eq] at cell
  simp only [extQ,Matrix.of_apply,Fin.lastCases_castSucc] at cell
  split at cell
  next=>exact (Fin.castSucc_ne_last _ cell.symm).elim
  next hne=>
    have sym:q s (p 0) (p 1)=p 2:=Fin.castSucc_inj.mp cell
    obtain ⟨w,hw,hx,hy⟩:= (hm.allow p hp 0 1 (by decide)).resolve_left hne
    have e:w=p:=tri_eq hx hy (hw.2.symm.trans (by rw [hx,hy,sym]))
    rwa [← e]
end A080572.Pivot
namespace A080572.Pivot
variable {A I:Type} [Zero A]
namespace Atlas
variable (B:Atlas A I)
abbrev Fam:= ∀ i:I,Rel (Fin (B.size i+1))
def rels:B.Fam:=fun i=>E (B.size i)
def lift (i:I) (p:Tri (Fin (B.size i+1))):Tri A:=B.emb i ∘ p
def join (D:B.Fam):Rel A:=fun p=> ∃ i q,D i q∧B.lift i q=p
def away (D:B.Fam):Prop:= ∀ i p,D i p→p≠fun _=>0
def clean (D:B.Fam):Prop:=
  ∀ i p,D i p→∀ r s:Fin 3,r≠s→p r=0→p s≠0
def AllPos:Prop:= ∀ i,BlockOK (q (B.size i)) (B.rels i)
lemma embZero {i:I} {x:Fin (B.size i+1)}:B.emb i x=0↔x=0:=
  ⟨fun e=>B.inj i (e.trans (B.atZero i).symm),fun h=>h.symm ▸ B.atZero i⟩
lemma liftInj (i:I):Injective (B.lift i):=
  fun _ _ e=>funext fun r=>B.inj i (congrFun e r)
lemma cleanAway {D:B.Fam} (c:B.clean D):B.away D:=by
  rintro i _ h rfl
  exact c i _ h 0 1 (by decide) rfl rfl
lemma locSub (h:B.AllPos):∀ p,B.join B.rels p→Edge B.Q p:=by
  rintro _ ⟨i,p,hp,rfl⟩
  obtain ⟨a,b⟩:= (h i).sub _ hp
  refine ⟨(B.inside i _ _).trans (congrArg (B.emb i) a),fun e=>b (B.inj i e)⟩
lemma locSep (h:B.AllPos) (i:I):Sep (B.rels i):=by
  intro p hp z hz
  exact boardSep (L:=q (B.size i)) ⟨(h i).latin.row,(h i).latin.col⟩ p
    ((h i).sub _ hp).1 z ((h i).sub _ hz).1
lemma locClean (h:B.AllPos):B.clean B.rels:=by
  intro i p hp r s ne a b
  obtain ⟨e,d⟩:= (h i).sub _ hp
  have z:= (h i).latin
  have he:p=fun _=>0:=boardSep (L:=q (B.size i)) ⟨z.row,z.col⟩
    p e (fun _=>0) (z.idem 0) r s ne a b
  exact d ((congrFun he 0).trans (congrFun he 1).symm)
lemma joinSep {D:B.Fam} (c:B.clean D) (s:∀ i,Sep (D i)):Sep (B.join D):=by
  rintro _ ⟨i,p,hp,rfl⟩ _ ⟨j,z,hz,rfl⟩ a b ne e f
  have hij:i=j:=by
    by_cases h:B.emb i (p a)=0
    · exact B.apart i j _ _ f (fun hh=>c i p hp a b ne (B.embZero.mp h) (B.embZero.mp hh))
    · exact B.apart i j _ _ e h
  subst j
  exact congrArg (B.lift i) (s i p hp z hz a b ne (B.inj i e) (B.inj i f))
lemma joinOk {D M:B.Fam} (h:∀ i,Allows (D i) (M i)) :
    Allows (B.join D) (B.join M):=by
  rintro _ ⟨i,p,hp,rfl⟩ a b ne
  rcases h i p hp a b ne with e | ⟨z,hz,ha,hb⟩
  · exact Or.inl (congrArg (B.emb i) e)
  · exact Or.inr ⟨_,⟨i,z,hz,rfl⟩,congrArg (B.emb i) ha,congrArg (B.emb i) hb⟩
lemma joinDeg {D:B.Fam} (_c:B.away D) (r:Fin 3) (i:I)
    (x:Fin (B.size i+1)) (hx:x≠0) :
    deg (B.join D) r (B.emb i x)=deg (D i) r x:=by
  symm
  apply numE (P:=fun p=>D i p∧p r=x)
    (Q:=fun p=>B.join D p∧p r=B.emb i x) (B.lift i) (B.liftInj i)
  · exact fun p hp=> ⟨⟨i,p,hp.1,rfl⟩,congrArg (B.emb i) hp.2⟩
  · rintro _ ⟨⟨j,p,hp,rfl⟩,he⟩
    have hij:=B.apart i j x (p r) he.symm (fun e=>hx (B.embZero.mp e))
    subst j
    exact ⟨p,⟨hp,B.inj i he⟩,rfl⟩
lemma liftNe {D:B.Fam} (c:B.away D) (i:I) {p} (hp:D i p) :
    B.lift i p≠fun _=>0:=by
  intro e
  exact c i p hp (funext fun r=>B.embZero.mp (congrFun e r))
lemma joinNum [Fintype I] {D:B.Fam} (c:B.away D) :
    num (B.join D)=∑ i,num (D i):=by
  unfold num
  rw [← Nat.card_sigma]
  symm
  apply Nat.card_eq_of_bijective
    (fun x:(i:I) × {p // D i p}=>
      (⟨B.lift x.1 x.2.val,x.1,x.2.val,x.2.property,rfl⟩:{p // B.join D p}))
  constructor
  · rintro ⟨i,p,hp⟩ ⟨j,z,hz⟩ he
    have e:B.lift i p=B.lift j z:=congrArg (@Subtype.val _ (B.join D)) he
    have ij:i=j:=by
      by_contra ne
      apply B.liftNe c i hp
      funext r
      by_contra h
      exact ne (B.apart i j (p r) (z r) (congrFun e r) h)
    subst j
    have:=B.liftInj i e
    subst z
    rfl
  · rintro ⟨_,i,z,hz,rfl⟩
    exact ⟨⟨i,z,hz⟩,rfl⟩
lemma joinZero [Fintype I] {D:B.Fam} (c:B.away D) (r:Fin 3) :
    deg (B.join D) r 0=∑ i,deg (D i) r 0:=by
  let T:B.Fam:=fun i p=>D i p∧p r=0
  have et:B.away T:=fun i p hp=>c i p hp.1
  change num (fun p=>B.join D p∧p r=0)=∑ i,num (T i)
  rw [← B.joinNum et]
  apply numEq
  rintro p
  constructor
  · rintro ⟨⟨i,z,hz,rfl⟩,e⟩
    exact ⟨i,z,⟨hz,B.embZero.mp e⟩,rfl⟩
  · rintro ⟨i,z,⟨hz,e⟩,rfl⟩
    exact ⟨⟨i,z,hz,rfl⟩,B.embZero.mpr e⟩
end Atlas
end A080572.Pivot
namespace A080572.Pivot
open Classical
namespace Atlas
variable {A I:Type} [Zero A] (B:Atlas A I)
variable {M:Rel A}
def part (M:Rel A):B.Fam:=
  fun i p=>M (B.lift i p)∧p≠(fun _=>0)
lemma awayPart (M:Rel A):B.away (B.part M):=fun _ _ h=>h.2
lemma partSep (hm:Good (B.join B.rels) M) (i:I):Sep (B.part M i):=by
  intro p hp z hz r t ne e f
  exact B.liftInj i (hm.sep _ hp.1 _ hz.1 r t ne (congrArg (B.emb i) e) (congrArg (B.emb i) f))
lemma partOk (hm:Good (B.join B.rels) M) (i:I) :
    Allows (B.rels i) (B.part M i):=by
  intro p hp r t ne
  rcases hm.allow _ hp.1 r t ne with eq|⟨_,⟨j,z,hz,rfl⟩,a,b⟩
  · exact Or.inl (B.inj i eq)
  by_cases ij:i=j
  · subst j
    exact Or.inr ⟨z,hz,B.inj i a,B.inj i b⟩
  have e (x y) (h:B.emb j x=B.emb i y):y=0:=by
    apply B.embZero.mp
    by_contra bad
    exact ij (B.apart i j y x h.symm bad)
  exact Or.inl ((e (z r) (p r) a).trans (e (z t) (p t) b).symm)
lemma partJoin (hm:Good (B.join B.rels) M) :
    B.join (B.part M)=fun p=>M p∧p≠(fun _=>0):=by
  funext p
  apply propext
  constructor
  · rintro ⟨i,z,hz,rfl⟩
    exact ⟨hz.1,B.liftNe (B.awayPart M) i hz⟩
  · rintro ⟨hp,ne⟩
    have non:∃ r,p r≠0:=by
      by_contra! hn
      exact ne (funext hn)
    obtain ⟨r,hr⟩:=non
    obtain ⟨i,x,hx⟩:=B.cover _ hr
    have pre (t:Fin 3):∃ y,B.emb i y=p t:=by
      by_cases eq:p r=p t
      · exact ⟨x,hx.trans eq⟩
      obtain ⟨_,⟨j,z,_,rfl⟩,a,b⟩:=
        (hm.allow p hp r t (fun e=>eq (congrArg p e))).resolve_left eq
      have ij:=B.apart i j x (z r) (hx.trans a.symm) (hx.symm ▸ hr)
      subst j
      exact ⟨z t,b⟩
    choose z hz using pre
    have e:B.lift i z=p:=funext hz
    refine ⟨i,z,⟨e.symm ▸ hp,?_⟩,e⟩
    intro h
    exact hr ((hz r).symm.trans (B.embZero.mpr (congrFun h r)))
lemma partDeg (h:B.AllPos) (hm:Good (B.join B.rels) M)
    (i:I) (r:Fin 3) (x:Fin (B.size i+1)) (hx:x≠0) :
    deg (B.part M i) r x=deg (B.rels i) r x:=by
  rw [← B.joinDeg (B.awayPart M) r i x hx,← B.joinDeg (B.cleanAway (B.locClean h)) r i x hx,
    ← hm.deg,B.partJoin hm]
  apply numEq
  intro p
  exact ⟨fun a=> ⟨a.1.1,a.2⟩,fun a=> ⟨⟨a.1,fun eq=>
    hx (B.embZero.mp (a.2.symm.trans (congrFun eq r)))⟩,a.2⟩⟩
lemma balance (h:B.AllPos) (hm:Good (B.join B.rels) M) (i:I) (r:Fin 3) :
    deg (B.part M i) r 0+num (B.rels i) =
      deg (B.rels i) r 0+num (B.part M i):=by
  have e:=Finset.sum_congr (s₁:=Finset.univ.erase (0:Fin (B.size i+1)))
    rfl (f:=deg (B.part M i) r) (g:=deg (B.rels i) r)
    (fun x hx=>B.partDeg h hm i r x (Finset.mem_erase.mp hx).1)
  have d (T:Rel (Fin (B.size i+1))) :
      (∑ x ∈ Finset.univ.erase (0:Fin (B.size i+1)),deg T r x)+deg T r 0=num T:=by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _),degSum]
  rw [← d (B.rels i),← d (B.part M i),e]
  ac_rfl
lemma pivotBound (h:B.AllPos) (hm:Good (B.join B.rels) M) (i:I) (r t:Fin 3) (ne:r≠t) :
    deg (B.part M i) r 0≤deg (B.rels i) r 0+1 ∧
    (deg (B.rels i) r 0 < deg (B.part M i) r 0→Has (B.part M i) r t 0 0):=by
  rw [degHas (B.partSep hm i) ne,degHas (B.locSep h i) ne]
  let P:=Has (B.part M i) r t 0
  let Q:=Has (B.rels i) r t 0
  have sub (x) (hx:P x):Q x∨x=0:=by
    obtain ⟨p,hp,a,b⟩:=hx
    subst x
    rcases B.partOk hm i p hp r t ne with f|w
    · exact Or.inr (f.symm.trans a)
    · exact Or.inl (by unfold Q; rwa [← a])
  have no:¬ Q 0:=by
    rintro ⟨p,hp,a,b⟩
    exact B.locClean h i p hp r t ne a b
  have le:num P≤num (fun x=>Q x∨x=0):=
    Nat.card_le_card_of_injective (fun x:Subtype P=>
      (⟨x.val,sub x x.property⟩:{x // Q x∨x=0}))
      (fun _ _ he=>Subtype.ext (congrArg (@Subtype.val _ (fun x=>Q x∨x=0)) he))
  rw [numAdd no] at le
  refine ⟨le,fun gt=> ?_⟩
  have eq:num P=num (fun x=>Q x∨x=0):=by
    rw [numAdd no]
    exact le.antisymm gt
  exact numSub sub eq 0 (Or.inr rfl)
lemma repairNeg (h:B.AllPos) (u:∀ i,LocalUnique (B.rels i))
    (hm:Good (B.join B.rels) M) (i:I)
    (deficit:num (B.part M i)+1=num (B.rels i))
    (no:∀ r t,r≠t→¬ Has (B.part M i) r t 0 0):False:=by
  let z:Tri (Fin (B.size i+1)):=fun _=>0
  have sep:Sep (plus (B.part M i) z):=by
    rintro p (hp|rfl) w (hw|rfl) r t ne a b
    · exact B.partSep hm i p hp w hw r t ne a b
    · exact (no r t ne ⟨p,hp,a,b⟩).elim
    · exact (no r t ne ⟨w,hw,a.symm,b.symm⟩).elim
    · rfl
  have hg:Good (B.rels i) (plus (B.part M i) z):=by
    refine ⟨sep,?_,?_⟩
    · rintro p (hp|rfl) r t ne
      · exact B.partOk hm i p hp r t ne
      · exact Or.inl rfl
    · intro r x
      rw [degPlus (p:=z) (D:=B.part M i) (fun hz=>hz.2 rfl)]
      by_cases hx:x=0
      · subst x
        rw [if_pos (show z r=0 from rfl)]
        have:=B.balance h hm i r
        omega
      · rw [if_neg (show z r≠x from Ne.symm hx),Nat.add_zero,B.partDeg h hm i r x hx]
  exact B.cleanAway (B.locClean h) i z (u i _ hg z (Or.inr rfl)) rfl
lemma takeAll (h:B.AllPos) (hm:Good (B.join B.rels) M)
    (i:I) (gt:num (B.rels i) < num (B.part M i))
    (r t:Fin 3) (ne:r≠t):Has (B.part M i) r t 0 0:=by
  apply (B.pivotBound h hm i r t ne).2
  have:=B.balance h hm i r
  omega
def EmptyPivot (B:Atlas A I) (M:Rel A) (i:I):Prop:=
  ∀ r t,r≠t→¬Has (B.part M i) r t 0 0
lemma atMost (h:B.AllPos) (hm:Good (B.join B.rels) M) (i:I)
    (e:B.EmptyPivot M i):num (B.part M i)≤num (B.rels i):=
  Nat.le_of_not_lt fun gt=>e 0 1 (by decide) (B.takeAll h hm i gt 0 1 (by decide))
lemma numCap (h:B.AllPos) (hm:Good (B.join B.rels) M) (i:I) :
    num (B.part M i)≤num (B.rels i)+1:=by
  have:=B.balance h hm i 0
  have cap:= (B.pivotBound h hm i 0 1 (by decide)).1
  omega
lemma fullEmpty (hm:Good (B.join B.rels) M) (z:M (fun _=>0)) (i:I) :
    B.EmptyPivot M i:=by
  rintro r t ne ⟨p,hp,a,b⟩
  exact B.liftNe (B.awayPart M) i hp (hm.sep _ hp.1 _ z r t ne
    (B.embZero.mpr a) (B.embZero.mpr b))
lemma otherEmpty (h:B.AllPos) (hm:Good (B.join B.rels) M)
    (i:I) (gt:num (B.rels i) < num (B.part M i))
    (j:I) (ne:j≠i):B.EmptyPivot M j:=by
  rintro r t rt ⟨p,hp,a,b⟩
  obtain ⟨q,hq,c,d⟩:=B.takeAll h hm i gt r t rt
  have e:B.lift j p=B.lift i q:=hm.sep _ hp.1 _ hq.1 r t rt
    ((B.embZero.mpr a).trans (B.embZero.mpr c).symm)
    ((B.embZero.mpr b).trans (B.embZero.mpr d).symm)
  apply B.liftNe (B.awayPart M) j hp
  funext k
  by_contra hn
  exact ne (B.apart j i (p k) (q k) (congrFun e k) hn)
lemma noDeficit (h:B.AllPos) (u:∀ i,LocalUnique (B.rels i))
    (hm:Good (B.join B.rels) M) (S:Finset I)
    (e:∀ i ∈ S,B.EmptyPivot M i) :
    (∑ i ∈ S,num (B.part M i))+1≠∑ i ∈ S,num (B.rels i):=by
  intro hs
  have le (i) (hi:i ∈ S):=B.atMost h hm i (e i hi)
  have all (i) (hi:i ∈ S):num (B.part M i)=num (B.rels i):=by
    have sub:=Finset.sum_le_sum (s:=S.erase i)
      (fun j hj=>le j (Finset.mem_of_mem_erase hj))
    rw [← Finset.sum_erase_add _ _ hi,← Finset.sum_erase_add S (fun j=>num (B.rels j)) hi] at hs
    have bad:=B.repairNeg h u hm i
    have lt:=le i hi
    by_contra ne
    refine bad ?_ (e i hi)
    omega
  have he:=Finset.sum_congr (s₁:=S) rfl all
  rw [he] at hs
  omega
lemma uniqueJoin [Fintype I] [Fintype A] (h:B.AllPos)
    (u:∀ i,LocalUnique (B.rels i)):LocalUnique (B.join B.rels):=by
  intro M hm
  have count:num M=num (B.join B.rels):=by
    rw [← degSum M 0,← degSum (B.join B.rels) 0]
    exact Finset.sum_congr rfl fun x _=>hm.deg 0 x
  rw [B.joinNum (B.cleanAway (B.locClean h))] at count
  have nz:¬ M (fun _=>0):=by
    intro z
    apply B.noDeficit h u hm Finset.univ (fun i _=>B.fullEmpty hm z i)
    rw [← B.joinNum (B.awayPart M),← count]
    let o:Tri A:=fun _=>0
    rw [← numAdd (D:=B.join (B.part M)) (p:=o)
      (by rw [B.partJoin hm]; exact fun hz=>hz.2 rfl)]
    rw [B.partJoin hm]
    apply numEq
    intro p
    change (M p∧p≠o∨p=o)↔M p
    exact ⟨fun e=>e.elim And.left (fun hpo=>hpo.symm ▸ z),
      fun hp=>or_iff_not_imp_right.mpr (fun ne=> ⟨hp,ne⟩)⟩
  have eq:M=B.join (B.part M):=by
    rw [B.partJoin hm]
    funext p
    exact propext ⟨fun hp=> ⟨hp,fun he=>nz (he ▸ hp)⟩,And.left⟩
  have sum:= (B.joinNum (B.awayPart M)).symm.trans ((congrArg num eq).symm.trans count)
  have le (i):num (B.part M i)≤num (B.rels i):=by
    by_contra! gt
    have ub:=B.numCap h hm i
    apply B.noDeficit h u hm (Finset.univ.erase i)
      (fun j hj=>B.otherEmpty h hm i gt j (Finset.mem_erase.mp hj).1)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun j=>num (B.rels j)) (Finset.mem_univ i)] at sum
    omega
  intro p hp
  obtain ⟨i,z,hz,rfl⟩:=show B.join (B.part M) p from eq ▸ hp
  have se:num (B.part M i)=num (B.rels i):=by
    have sub:=Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _=>le j)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun j=>num (B.rels j)) (Finset.mem_univ i)] at sum
    have:=le i
    omega
  refine ⟨i,z,u i _ ⟨B.partSep hm i,B.partOk hm i,?_⟩ z hz,rfl⟩
  intro r x
  by_cases hx:x=0
  · subst x
    have:=B.balance h hm i r
    omega
  · exact B.partDeg h hm i r x hx
end Atlas
end A080572.Pivot

-- Only external triples using an unavailable role transfer incur a loss.
namespace A080572.Pivot.Atlas
namespace Move
open Classical
variable {A I:Type} [Zero A] (B:Atlas A I)
def piece (i:I) (D:Rel (Fin (B.size i+1))):Rel A:=
  fun p=> ∃ q,D q∧B.lift i q=p
def other (i:I):Rel A:=
  fun p=> ∃ j,j≠i∧∃ q,B.rels j q∧B.lift j q=p
private lemma other_old {i:I} {p:Tri A} (h:other B i p) :
    B.join B.rels p:=by
  obtain ⟨j,_,q,hq,e⟩:=h
  exact ⟨j,q,hq,e⟩
private lemma apart_pair (h:B.AllPos) {i:I}
    {D:Rel (Fin (B.size i+1))} {p u:Tri A}
    (hp:other B i p) (hu:piece B i D u)
    {r t:Fin 3} (hne:r≠t) (hr:p r=u r) (ht:p t=u t):False:=by
  obtain ⟨j,hj,q,hq,rfl⟩:=hp
  obtain ⟨v,_,rfl⟩:=hu
  have z:∀ l,B.emb j (q l)=B.emb i (v l)→q l=0:=by
    intro l eq
    apply (B.embZero).mp
    by_contra hn
    exact hj (B.apart j i _ _ eq hn)
  exact B.locClean h j q hq r t hne (z r hr) (z t ht)
private lemma piece_deg [Finite A] (h:B.AllPos) {i:I}
    (D:Rel (Fin (B.size i+1))) (r:Fin 3) (x:A) :
    deg (fun p=>other B i p∨piece B i D p) r x =
    deg (other B i) r x+deg (piece B i D) r x:=by
  change num (fun p=> (other B i p∨piece B i D p)∧p r=x) =
    num (fun p=>other B i p∧p r=x)+num (fun p=>piece B i D p∧p r=x)
  rw [numEq (Q:=fun p=> (other B i p∧p r=x)∨(piece B i D p∧p r=x))
    (fun _=>or_and_right)]
  apply numUnion
  intro p a b
  exact apart_pair B h a.1 b.1 (r:=0) (t:=1) (by decide) rfl rfl
private lemma piece_eq {i:I} {D M:Rel (Fin (B.size i+1))}
    (hg:Good D M) (r:Fin 3) (x:A) :
    deg (piece B i M) r x=deg (piece B i D) r x:=by
  have rep (P:Rel (Fin (B.size i+1))) :
      deg (piece B i P) r x=num (fun p=>P p∧B.emb i (p r)=x):=by
    symm
    apply numE (B.lift i) (B.liftInj i)
    · exact fun p hp=> ⟨⟨p,hp.1,rfl⟩,hp.2⟩
    · rintro _ ⟨⟨p,hp,rfl⟩,he⟩
      exact ⟨p,⟨hp,he⟩,rfl⟩
  rw [rep,rep]
  by_cases ins:∃ y,B.emb i y=x
  · obtain ⟨y,rfl⟩:=ins
    simp only [(B.inj i).eq_iff]
    exact hg.deg r y
  · have empty (P:Rel (Fin (B.size i+1))) :
        num (fun p=>P p∧B.emb i (p r)=x)=0:=
      numNil (fun p hp=>ins ⟨p r,hp.2⟩)
    rw [empty,empty]
lemma within [Finite A] (h:B.AllPos) (i:I) (p:Tri (Fin (B.size i+1)))
    (hp:Edge B.Q (B.lift i p)) (hn:¬ B.join B.rels (B.lift i p)) :
    ∃ M,Good (plus (B.join B.rels) (B.lift i p)) M∧¬ M (B.lift i p):=by
  have he:Edge (q (B.size i)) p:=by
    refine ⟨B.inj i ?_,fun e=>hp.2 (congrArg (B.emb i) e)⟩
    rw [← B.inside i]
    exact hp.1
  obtain ⟨M,hg,hpM⟩:= (h i).pin p he (fun e=>hn ⟨i,p,e,rfl⟩)
  let U:=plus (B.join B.rels) (B.lift i p)
  have old:∀ q,(plus (B.rels i) p) q→U (B.lift i q):=by
    rintro q (hq|rfl)
    · exact Or.inl ⟨i,q,hq,rfl⟩
    · exact Or.inr rfl
  have eu:U=fun v=>other B i v∨piece B i (plus (B.rels i) p) v:=by
    funext v
    apply propext
    constructor
    · rintro (⟨j,q,hq,rfl⟩|rfl)
      · by_cases eq:j=i
        · subst j
          exact Or.inr ⟨q,Or.inl hq,rfl⟩
        · exact Or.inl ⟨j,eq,q,hq,rfl⟩
      · exact Or.inr ⟨p,Or.inr rfl,rfl⟩
    · rintro (hv|⟨q,hq,rfl⟩)
      · exact Or.inl (other_old B hv)
      · exact old q hq
  refine ⟨fun v=>other B i v∨piece B i M v,⟨?_,?_,?_⟩,?_⟩
  · intro a ha b hb r t ne er et
    rcases ha with ua | va <;> rcases hb with ub | vb
    · exact B.joinSep (B.locClean h) (B.locSep h) a (other_old B ua) b (other_old B ub) r t ne er et
    · exact (apart_pair B h ua vb ne er et).elim
    · exact (apart_pair B h ub va ne er.symm et.symm).elim
    · obtain ⟨x,hx,rfl⟩:=va
      obtain ⟨y,hy,rfl⟩:=vb
      exact congrArg (B.lift i) (hg.sep x hx y hy r t ne (B.inj i er) (B.inj i et))
  · rintro a (ha|⟨v,hv,rfl⟩) r t ne
    · exact Or.inr ⟨a,Or.inl (other_old B ha),rfl,rfl⟩
    · rcases hg.allow v hv r t ne with eq|⟨u,hu,er,et⟩
      · exact Or.inl (congrArg (B.emb i) eq)
      · exact Or.inr ⟨_,old u hu,congrArg (B.emb i) er,congrArg (B.emb i) et⟩
  · intro r a
    change _=deg U r a
    rw [eu,piece_deg B h,piece_deg B h,piece_eq B hg]
  · rintro (ha|⟨u,hu,eq⟩)
    · exact hn (other_old B ha)
    · exact hpM (B.liftInj i eq ▸ hu)
def internal (p:Tri A):Prop:= ∃ i q,B.lift i q=p
private lemma same_chart (h:B.AllPos) {p:Tri A} (hp:Edge B.Q p)
    {r t:Fin 3} (ne:r≠t) (i:I) {x y:Fin (B.size i+1)}
    (hx:B.emb i x=p r) (hy:B.emb i y=p t):internal B p:=by
  obtain ⟨u,⟨hu,ur,ut⟩,_⟩:=boardHas ⟨(h i).latin.row,(h i).latin.col⟩ r t ne x y
  have e:Gr B.Q (B.lift i u):=by
    change B.Q (B.emb i (u 0)) (B.emb i (u 1))=B.emb i (u 2)
    rw [B.inside,show _=u 2 from hu]
  exact ⟨i,u,boardSep ⟨B.latin.row,B.latin.col⟩ _ e _ hp.1 r t ne
    ((congrArg (B.emb i) ur).trans hx) ((congrArg (B.emb i) ut).trans hy)⟩
private lemma outer_ne (h:B.AllPos) {p:Tri A} (hp:Edge B.Q p)
    (e:¬ internal B p) (r:Fin 3):p r≠0:=by
  intro z
  obtain ⟨t,nt⟩:∃ t:Fin 3,p t≠0:=by
    by_cases h0:p 0=0
    · exact ⟨1,fun h1=>hp.2 (h0.trans h1.symm)⟩
    · exact ⟨0,h0⟩
  obtain ⟨i,x,hx⟩:=B.cover _ nt
  exact e (same_chart B h hp (show r≠t from fun a=>nt (a ▸ z)) i
    ((B.atZero i).trans z.symm) hx)
def loss (p:Tri A):Prop:=
  Edge B.Q p∧¬ internal B p ∧
  ∃ i x r,B.emb i x=p r∧(x.val,r) ∈ bad (B.size i)
lemma noLoss (ok:∀ i,bad (B.size i)=[]) :
    num (loss B)=0:=by
  apply numNil
  rintro p ⟨_,_,i,x,t,_,ht⟩
  rw [ok] at ht
  contradiction
lemma lossBound [Fintype A] (h:B.AllPos) (a:I)
    (ex:∀ i,i≠a→bad (B.size i)=[]) :
    num (loss B)≤3*(Fintype.card A - (B.size a+1)):=by
  classical
  let V (x:A):= ∃ y,B.emb a y=x
  have cnt:Nat.card (Subtype V)=B.size a+1:=by
    have e:Bijective (fun x=> (⟨B.emb a x,x,rfl⟩:Subtype V)):=by
      constructor
      · exact fun _ _ eq=>B.inj a (congrArg (@Subtype.val _ V) eq)
      · rintro ⟨_,x,rfl⟩
        exact ⟨x,rfl⟩
    simpa using (Nat.card_eq_of_bijective _ e).symm
  let R:= {p // loss B p}
  have key (p:R):∃ t x,B.emb a x=p.val t∧(x.val,t) ∈ bad (B.size a):=by
    obtain ⟨i,x,t,ht,hx⟩:=p.property.2.2
    by_cases eq:i=a
    · subst i; exact ⟨_,_,ht,hx⟩
    rw [ex i eq] at hx
    contradiction
  choose t x hx using key
  let k (t:Fin 3):Fin 3:=if t=0 then 1 else 0
  have ne (t:Fin 3):t≠k t:=by unfold k; split <;> omega
  have no (p:R):¬V (p.val (k (t p))):=by
    rintro ⟨y,hy⟩
    exact p.property.2.1 (same_chart B h p.property.1 (ne _) a (hx p).1 hy)
  let f (p:R):Fin 3 × {v // ¬V v}:= (t p,⟨_,no p⟩)
  have inj:Injective f:=by
    intro p q he
    have ht:t p=t q:=congrArg Prod.fst he
    have hk:p.val (k (t p))=q.val (k (t q)):=
      congrArg (fun u:Fin 3 × {v // ¬V v}=>u.2.val) he
    have h1:= (hx p).2
    have h2:= (hx q).2
    rw [← ht] at h2 hk
    have eq:x p=x q:=by
      apply Fin.ext
      unfold bad at h1 h2
      split at h1 <;> rename_i c <;> simp [c] at h1 h2; grind
    apply Subtype.ext
    apply B.latin.sep p.val p.property.1 q.val q.property.1 _ _ (ne (t p)) _ hk
    rw [← (hx p).1,eq,(hx q).1,ht]
  have e:=Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin 3),Fintype.card_fin,
    Nat.card_eq_fintype_card (α:={v // ¬ V v}),Fintype.card_subtype_compl V] at e
  rw [Nat.card_eq_fintype_card] at cnt
  rw [cnt] at e
  exact e
variable [DecidableEq A]
private lemma one_move (h:B.AllPos) (p:Tri A) (hp:Edge B.Q p)
    (e:¬ internal B p) (safe:¬loss B p) (i:I) :
    ∃ M:Rel (Fin (B.size i+1)),
      Sep M∧Allows (B.rels i) M ∧
      (∀ u,M u→∀ r t:Fin 3,r≠t→u r=0→u t≠0) ∧
      (∀ r,deg M r 0+(if ∃ x,B.emb i x=p r then 1 else 0) =
        deg (B.rels i) r 0) ∧
      (∀ r y,y≠0→deg M r y=deg (B.rels i) r y +
        if p r=B.emb i y then 1 else 0):=by
  by_cases chosen:∃ t x,B.emb i x=p t
  · obtain ⟨t,x,hx⟩:=chosen
    have xt:x≠0:=fun eq=>outer_ne B h hp e t (hx.symm.trans (B.embZero.mpr eq))
    have one (r) (y) (hy:B.emb i y=p r):r=t:=by
      by_contra ne
      exact e (same_chart B h hp ne i hy hx)
    obtain ⟨M,hm⟩:= (h i).move x xt t (fun b=>safe ⟨hp,e,i,x,t,hx,b⟩)
    refine ⟨M,hm.sep,hm.allow,hm.no00,?_,?_⟩
    · intro r
      have iff:(∃ y,B.emb i y=p r)↔r=t:=
        ⟨fun ⟨y,hy⟩=>one r y hy,fun eq=> ⟨x,by rw [hx,eq]⟩⟩
      simpa [iff,Ne.symm xt] using hm.deg r 0
    · intro r y hy
      have iff:(p r=B.emb i y)↔(r=t∧y=x):=by
        constructor
        · intro z
          have eq:=one r y z.symm
          exact ⟨eq,B.inj i (by rw [← z,eq,hx])⟩
        · rintro ⟨rfl,rfl⟩
          exact hx.symm
      simpa [iff,hy] using hm.deg r y
  · refine ⟨B.rels i,B.locSep h i,?_,B.locClean h i,?_,?_⟩
    · exact fun q hq _ _ _=>Or.inr ⟨q,hq,rfl,rfl⟩
    · intro r
      have hn:¬ ∃ y,B.emb i y=p r:=fun v=>chosen ⟨r,v⟩
      simp [hn]
    · intro r y _
      have hn:p r≠B.emb i y:=fun eq=>chosen ⟨r,y,eq.symm⟩
      simp [hn]
private lemma owner_count [Fintype I] (p:Tri A) (r:Fin 3) (hr:p r≠0) :
    (∑ i,if ∃ x,B.emb i x=p r then 1 else 0:ℕ)=1:=by
  obtain ⟨i,x,hx⟩:=B.cover _ hr
  have iff (j:I):(∃ y,B.emb j y=p r)↔j=i:=by
    constructor
    · rintro ⟨y,hy⟩
      exact B.apart j i y x (hy.trans hx.symm) (fun z=>hr (hy.symm.trans z))
    · rintro rfl
      exact ⟨x,hx⟩
  simp [iff]
omit [DecidableEq A] in
private lemma clean_join {D:B.Fam} (c:B.clean D) :
    ∀ u,B.join D u→∀ r t:Fin 3,r≠t→u r=0→u t≠0:=by
  rintro _ ⟨i,q,hq,rfl⟩ r t ne er et
  exact c i q hq r t ne (B.embZero.mp er) (B.embZero.mp et)
lemma across [Fintype I] [Fintype A] (h:B.AllPos) (p:Tri A)
    (hp:Edge B.Q p) (hn:¬ B.join B.rels p) (e:¬ internal B p) (safe:¬ loss B p) :
    ∃ M,Good (plus (B.join B.rels) p) M∧¬ M p:=by
  choose D hd using one_move B h p hp e safe
  have cleanD:B.clean D:=fun i=> (hd i).2.2.1
  have nc:=clean_join B cleanD
  let z:Tri A:=fun _=>0
  have hz:¬ B.join D z:=fun a=>nc z a 0 1 (by decide) rfl rfl
  have ne:=outer_ne B h hp e
  refine ⟨plus (B.join D) z,⟨?_,?_,?_⟩,?_⟩
  · rintro a (ha|rfl) b (hb|rfl) r t nt er et
    · exact B.joinSep cleanD (fun i=> (hd i).1) a ha b hb r t nt er et
    · exact (nc a ha r t nt er et).elim
    · exact (nc b hb r t nt er.symm et.symm).elim
    · rfl
  · rintro a (ha|rfl) r t nt
    · rcases B.joinOk (D:=B.rels) (M:=D) (fun i=> (hd i).2.1) a ha r t nt with
        hrt|⟨u,hu,ur,ut⟩
      · exact Or.inl hrt
      · exact Or.inr ⟨u,Or.inl hu,ur,ut⟩
    · exact Or.inl rfl
  · intro r a
    rw [degPlus hz,degPlus hn]
    by_cases eq:a=0
    · subst a
      rw [B.joinZero (B.cleanAway cleanD),B.joinZero (B.cleanAway (B.locClean h))]
      rw [if_pos (show z r=0 from rfl),if_neg (ne r),add_zero]
      refine (congrArg (fun u:ℕ=> (∑ i,deg (D i) r 0)+u)
        (owner_count B p r (ne r)).symm).trans ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _=> (hd i).2.2.2.1 r)
    · obtain ⟨i,x,hx⟩:=B.cover a eq
      have nx:x≠0:=fun w=>eq (hx.symm.trans (B.embZero.mpr w))
      rw [if_neg (show z r≠a from Ne.symm eq),add_zero,← hx,
        B.joinDeg (B.cleanAway cleanD) r i x nx,
        B.joinDeg (B.cleanAway (B.locClean h)) r i x nx]
      exact (hd i).2.2.2.2 r x nx
  · rintro (⟨i,v,_,hv⟩|he)
    · exact e ⟨i,v,hv⟩
    · exact ne 0 (congrFun he 0)
end Move
lemma movement {A I:Type} [Zero A] [Fintype I] [Fintype A] [DecidableEq A]
    (B:Atlas A I) (h:B.AllPos) :
    ∀ p,Edge B.Q p→¬ B.join B.rels p→¬Move.loss B p →
      ∃ M,Good (plus (B.join B.rels) p) M∧¬ M p:=by
  intro p hp hn safe
  by_cases e:Move.internal B p
  · obtain ⟨i,q,rfl⟩:=e
    exact Move.within B h i q hp hn
  · exact Move.across B h p hp hn e safe
end A080572.Pivot.Atlas

-- Transport all clues and the protected subset to the original matrix problem.
namespace A080572.Pivot
namespace Outcome
variable {A:Type} {Q:A→A→A} {S:Rel A} {n:ℕ}
def clues (Q:A→A→A) (S:Rel A) (p:Option A × Option A):Prop:=
  p=(none,none)∨∃ z,Edge Q z∧¬ S z∧(some (z 0),some (z 1))=p
lemma problem_count [Fintype A] (sub:∀ p,S p→Edge Q p) :
    (Fintype.card A+1) * (Fintype.card A+1) =
      num (clues Q S)+3 * Fintype.card A+num S:=by
  let G:Rel A:=fun p=>Edge Q p∧¬ S p
  have hsplit:num (Edge Q)=num G+num S:=by
    rw [← numUnion (P:=G) (Q:=S) (fun _ h e=>h.2 e)]
    apply numEq
    intro p
    exact ⟨fun h=> (Classical.em (S p)).elim Or.inr (fun k=>Or.inl ⟨h,k⟩),
      fun h=>h.elim (fun e=>e.1) (sub p)⟩
  have hall:num (Edge Q)+Fintype.card A=Fintype.card A * Fintype.card A:=by
    have h₁:num (fun x:A × A=>x.1≠x.2)=num (Edge Q):=by
      refine numE (fun x=>vec x.1 x.2 (Q x.1 x.2)) ?_ ?_ ?_
      · intro x y h
        exact Prod.ext (congrFun h 0) (congrFun h 1)
      · intro x h
        exact ⟨rfl,h⟩
      · intro p hp
        exact ⟨(p 0,p 1),hp.2,tri_eq rfl rfl hp.1⟩
    have h₂:num (fun x:A × A=> ¬ x.1≠x.2)=Fintype.card A:=by
      have h:=numE (P:=fun _:A=>True) (Q:=fun x:A × A=> ¬ x.1≠x.2)
        (fun x=> (x,x)) (fun _ _ h=>congrArg Prod.fst h)
        (fun _ _ h=>h rfl) (fun y h=> ⟨y.1,trivial,Prod.ext rfl (not_not.mp h)⟩)
      rw [← h,num,Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _=>trivial))
    have h:=numAll (fun x:A × A=>x.1≠x.2)
    rw [h₁,h₂] at h
    simpa [Nat.card_eq_fintype_card] using h
  let U:=fun p:Option A × Option A=>
    ∃ z,Edge Q z∧¬ S z∧(some (z 0),some (z 1))=p
  have hu:num G=num U:=by
    apply Nat.card_eq_of_bijective
      (fun a:Subtype G=>
        (⟨(some (a.val 0),some (a.val 1)),a.val,a.property.1,a.property.2,rfl⟩:Subtype U))
    constructor
    · intro a b h
      have e:(some (a.val 0),some (a.val 1)) =
          (some (b.val 0),some (b.val 1)):=congrArg Subtype.val h
      have e₀:=Option.some.inj (congrArg Prod.fst e)
      have e₁:=Option.some.inj (congrArg Prod.snd e)
      apply Subtype.ext
      apply tri_eq e₀ e₁
      rw [← a.property.1.1,← b.property.1.1,e₀,e₁]
    · rintro ⟨y,p,hp,hq,rfl⟩
      exact ⟨⟨p,hp,hq⟩,rfl⟩
  have hcl:num (clues Q S)=1+num G:=by
    rw [hu]
    change num (fun p=>p=(none,none)∨U p)=_
    rw [numUnion (by rintro _ rfl ⟨p,_,_,h⟩; cases h)]
    rw [(numOne (P:=fun p:Option A × Option A=>p=(none,none))).mpr
      ⟨(none,none),rfl,fun _ h=>h⟩]
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega
variable {L:Option A→Option A→Option A}
lemma corner [Fintype A] [DecidableEq A] [Nonempty A] (lat:Latin Q)
    (hl:Board L) (hz:L none none=none) (hi:∀ p,Inner L p↔Edge Q p) :
    ∃ R,Board R∧R none none≠L none none ∧
      ∀ p,Edge Q p→Inner R p:=by
  obtain ⟨x⟩:= (inferInstance:Nonempty A)
  have h₀:L (some x) (some x)=none:=by
    cases hv:L (some x) (some x) with
    | none=>rfl
    | some z=>exact ((hi (vec x x z)).mp hv).2 rfl |>.elim
  have h₁:L (some x) none=some x:=by
    obtain ⟨y,hy⟩:=Finite.surjective_of_injective (hl.1 (some x)) (some x)
    cases y with
    | none=>exact hy
    | some y=>
      have hp:= (hi (vec x y x)).mp hy
      exact (hp.2 (lat.row x ((lat.idem x).trans hp.1.symm))).elim
  have h₂:L none (some x)=some x:=by
    obtain ⟨y,hy⟩:=Finite.surjective_of_injective (hl.2 (some x)) (some x)
    cases y with
    | none=>exact hy
    | some y=>
      have hp:= (hi (vec y x x)).mp hy
      exact (hp.2 (lat.col x (hp.1.trans (lat.idem x).symm))).elim
  let R:=fun i j=>if i=none∨i=some x then L i (Equiv.swap none (some x) j) else L i j
  refine ⟨R,⟨?_,?_⟩,?_,?_⟩
  · intro i
    by_cases h:i=none∨i=some x
    · simpa [R,h,Function.comp_def] using (hl.1 i).comp (Equiv.swap none (some x)).injective
    · simpa [R,h] using hl.1 i
  · intro j
    by_cases h:j=none∨j=some x
    · have e:(fun i=>R i j)=(fun i=>L i j) ∘ Equiv.swap none (some x):=by
        funext i
        by_cases g:i=none∨i=some x
        · rcases g with rfl|rfl <;> rcases h with rfl|rfl <;> simp [R,hz,h₀,h₁,h₂]
        · obtain ⟨a,b⟩:=not_or.mp g
          simp [R,a,b,Equiv.swap_apply_of_ne_of_ne a b]
      rw [e]
      exact (hl.2 j).comp (Equiv.swap none (some x)).injective
    · obtain ⟨a,b⟩:=not_or.mp h
      simpa [R,Equiv.swap_apply_of_ne_of_ne a b] using hl.2 j
  · simp [R,hz,h₂]
  · intro p h
    have hp:= (hi p).mpr h
    unfold Inner at hp ⊢
    by_cases a:p 0=x
    · have b:some (p 1)≠some x:=fun e=>h.2 (a.trans (Option.some.inj e).symm)
      simpa [R,Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none (p 1)) b] using hp
    · simpa [R,a] using hp
variable {B:Type}
def rename (e:B ≃ Fin n) (L:B→B→B):Square n:=
  Matrix.of fun x y=>e (L (e.symm x) (e.symm y))
lemma latinRename (e:B ≃ Fin n) {L:B→B→B} (h:Board L) :
    IsLatin (rename e L):=by
  constructor
  · intro x
    apply Finite.injective_iff_bijective.mp
    exact e.injective.comp ((h.1 (e.symm x)).comp e.symm.injective)
  · intro y
    apply Finite.injective_iff_bijective.mp
    exact e.injective.comp ((h.2 (e.symm y)).comp e.symm.injective)
lemma move {A:Type} [Fintype A] (D:Rel A) (place:Tri A→B × B) (e:B ≃ Fin n) (K:B × B→Prop)
    (L:B→B→B) (hl:Board L)
    (unique:∀ R,Board R→(∀ x y,K (x,y)→R x y=L x y)→R=L)
    (priv:∀ x y,K (x,y)→(∀ p,place p=(x,y)→¬D p)→∃ R,Board R∧R x y≠L x y ∧
      ∀ a b,K (a,b)→(a,b)≠(x,y)→R a b=L a b) :
    ∃ Z:ProtectedSet n,num K≤Z.P.card+num D:=by
  classical
  let C:=Finset.univ.filter (fun p:Fin n × Fin n=>K (e.symm p.1,e.symm p.2))
  have mem:∀ i j,(i,j) ∈ C↔K (e.symm i,e.symm j):=by
    intro i j; simp [C]
  let P:= (Finset.univ:Finset (Subtype D)).image (fun p:Subtype D=> (e.prodCongr e) (place p.val))
  refine ⟨⟨rename e L,C,C \ P,latinRename e hl,?_,Finset.sdiff_subset,?_⟩,?_⟩
  · intro M hm ag
    let R:=fun x y=>e.symm (M (e x) (e y))
    have hr:Board R:=
      ⟨fun x=>e.symm.injective.comp (((hm.1 (e x)).1).comp e.injective),
       fun y=>e.symm.injective.comp (((hm.2 (e y)).1).comp e.injective)⟩
    have he:R=L:=by
      apply unique R hr
      intro x y h
      have hw:=ag (e x,e y) ((mem _ _).mpr (by simpa using h))
      change M (e x) (e y)=e (L (e.symm (e x)) (e.symm (e y))) at hw
      simp only [Equiv.symm_apply_apply] at hw
      simp [R,hw]
    apply Matrix.ext
    intro i j
    change M i j=e (L _ _)
    rw [← he]
    simp [R]
  · rintro ⟨i,j⟩ hx
    obtain ⟨hc,hp⟩:=Finset.mem_sdiff.mp hx
    obtain ⟨R,hr,hne,ha⟩:=priv _ _ ((mem i j).mp hc) (by
      intro p he hd
      exact hp (Finset.mem_image.mpr ⟨⟨p,hd⟩,Finset.mem_univ _,by simp [he]⟩))
    refine ⟨rename e R,latinRename e hr,?_,?_⟩
    · exact fun he=>hne (e.injective (congrArg (fun m:Square n=>m i j) he))
    · rintro ⟨a,b⟩ hd hn
      apply congrArg e
      refine ha _ _ ((mem a b).mp hd) ?_
      exact fun eq=>hn (Prod.ext (e.symm.injective (congrArg Prod.fst eq))
        (e.symm.injective (congrArg Prod.snd eq)))
  · change num K≤(C \ P).card+num D
    let f:=e.prodCongr e
    have h:num K=num (fun p=>p ∈ C):=by
      apply numE f f.injective
      · rintro ⟨x,y⟩ he
        change (e x,e y) ∈ C
        rw [mem]
        simpa using he
      · rintro ⟨i,j⟩ h
        refine ⟨(e.symm i,e.symm j),(mem i j).mp h,?_⟩
        exact Prod.ext (e.apply_symm_apply i) (e.apply_symm_apply j)
    have b:P.card≤num D:=by
      unfold num
      rw [Nat.card_eq_fintype_card,← Finset.card_univ]
      exact Finset.card_image_le
    rw [h]
    change Nat.card ↥C≤_
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    have j:=Finset.card_le_card (show C ⊆ (C \ P) ∪ P from by
      intro z hz
      by_cases h:z ∈ P <;> simp [h,hz])
    exact j.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left b _))
end Outcome
lemma outcome {A:Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {Q:A→A→A} {S:Rel A} {n:ℕ} (size:Fintype.card A+1=n)
    (latin:Latin Q) (sub:∀ p,S p→Edge Q p) (D:Rel A) (un:LocalUnique S)
    (pin:∀ p,Edge Q p→¬ S p→¬D p→∃ M,Good (plus S p) M∧¬ M p) :
    ∃ Z:ProtectedSet n,n*n≤Z.P.card+num D+3*Fintype.card A+num S:=by
  classical
  obtain ⟨L,hl,hz,hr⟩:=completion latin S sub S (goodSelf latin sub)
  have hi:∀ p,Inner L p↔Edge Q p:=by
    intro p
    rw [hr]
    exact ⟨fun h=>h.elim And.left (sub p),
      fun h=> (Classical.em (S p)).elim Or.inr (fun k=>Or.inl ⟨h,k⟩)⟩
  let e:Option A ≃ Fin n:=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_option,size])
  have uniq:∀ R,Board R→(∀ x y,Outcome.clues Q S (x,y)→R x y=L x y) →
      R=L:=by
    intro R hR hag
    have z:= (hag none none (Or.inl rfl)).trans hz
    have hkeep:∀ p,Edge Q p→¬ S p→Inner R p:=by
      intro p ht hn
      exact (hag (some (p 0)) (some (p 1)) (Or.inr ⟨p,ht,hn,rfl⟩)).trans ((hi p).mpr ht)
    exact innerExt R L hR z hl hz fun p=> (detInner latin sub un R hR z hkeep p).trans (hi p).symm
  let pos (p:Tri A):= (some (p 0),some (p 1))
  have priv:∀ x y,Outcome.clues Q S (x,y)→(∀ p,pos p=(x,y)→¬D p)→∃ R,Board R∧R x y≠L x y ∧
      ∀ a b,Outcome.clues Q S (a,b)→(a,b)≠(x,y)→R a b=L a b:=by
    intro x y h safe
    rcases h with hxy|⟨p,ht,hn,hp⟩
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj hxy
      obtain ⟨R,hR,hn,hkeep⟩:=Outcome.corner latin hl hz hi
      refine ⟨R,hR,hn,?_⟩
      intro a b ha hab
      rcases ha with ha|⟨p,ht,_,hp⟩
      · exact (hab ha).elim
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj hp
      exact (hkeep p ht).trans ((hi p).mpr ht).symm
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj hp
      obtain ⟨M,hM,hm⟩:=pin p ht hn (safe p rfl)
      have hplus:∀ z,plus S p z→Edge Q z:=by
        rintro z (hs|rfl)
        · exact sub _ hs
        · exact ht
      obtain ⟨R,hR,hz',hRin⟩:=completion latin _ hplus M hM
      refine ⟨R,hR,?_,?_⟩
      · intro hEq
        have hp':Inner R p:=hEq.trans ((hi p).mpr ht)
        rcases (hRin p).mp hp' with h|h
        · exact h.2 (.inr rfl)
        · exact hm h
      · intro a b ha hab
        rcases ha with ha|⟨z,hz0,hz1,hh⟩
        · obtain ⟨rfl,rfl⟩:=Prod.mk.inj ha
          exact hz'.trans hz.symm
        obtain ⟨rfl,rfl⟩:=Prod.mk.inj hh
        have hne:¬ plus S p z:=by
          rintro (hs|rfl)
          · exact hz1 hs
          · exact hab rfl
        exact ((hRin z).mpr (.inl ⟨hz0,hne⟩)).trans ((hi z).mpr hz0).symm
  obtain ⟨Z,k⟩:=Outcome.move D pos e (Outcome.clues Q S) L hl uniq priv
  have c:=Outcome.problem_count sub
  rw [size] at c
  exact ⟨Z,by omega⟩
end A080572.Pivot

-- Off-group squares and the equal-group case (including the XOR square of order 8).
namespace A080572.Pivot
abbrev GX (g t s:ℕ):= (Fin g × Fin s) ⊕ Fin t
def grp {g t s:ℕ}:GX g t s→Option (Fin g)
  | .inl x=>some x.1
  | .inr _=>none
namespace Frame
structure Pack (X I:Type) where
  op:X→X→X
  row:∀ x,Injective (op x)
  col:∀ y,Injective (fun x=>op x y)
  v:I→X→X
  vc:∀ i,Injective (v i)
  vs:∀ i,Injective (fun x=>op x (v i x))
  sep:∀ x,Injective (fun i=>v i x)
variable {X I Y:Type}
def transport (K:Pack X I) (e:Y ≃ X):Pack Y I where
  op x y:=e.symm (K.op (e x) (e y))
  row x:=fun _ _ h=>e.injective (K.row _ (e.symm.injective h))
  col y:=fun _ _ h=>e.injective (K.col _ (e.symm.injective h))
  v i x:=e.symm (K.v i (e x))
  vc i:=fun _ _ h=>e.injective (K.vc i (e.symm.injective h))
  vs i:=by
    intro a b h
    simp only [Equiv.apply_symm_apply] at h
    exact e.injective (K.vs i (e.symm.injective h))
  sep x:=fun _ _ h=>K.sep _ (e.symm.injective h)
def oddPack (g:ℕ) (hg:3≤g) (ho:g % 2=1):Pack (Fin g) (Fin 3):=by
  letI:NeZero g:= ⟨by omega⟩
  let d:=fun i:Fin 3=>Fin.castLE hg i
  refine ⟨(·+·),fun _ _ _ h=>add_left_cancel h,fun _ _ _ h=>add_right_cancel h,
    fun i x=>x+d i,fun _ _ _ h=>add_right_cancel h,?_,?_⟩
  · intro i a b h
    change a+(a+d i)=b+(b+d i) at h
    rw [← add_assoc,← add_assoc] at h
    have he:=congrArg Fin.val (add_right_cancel h)
    rw [Fin.val_add_eq_ite,Fin.val_add_eq_ite] at he
    apply Fin.ext
    split at he <;> split at he <;> omega
  · intro x i j h
    exact Fin.ext (congrArg (fun x:Fin g=>x.val) (show d i=d j from add_left_cancel h))
def code (i:Fin 3):Bool × Bool:= (decide (i=1),decide (i=2))
lemma code_inj:Injective code:=by
  unfold Injective
  decide
def fourPack:Pack (Bool × Bool) (Fin 3) where
  op x y:= (x.1 ^^ y.1,x.2 ^^ y.2)
  row:=by unfold Injective; decide
  col:=by unfold Injective; decide
  v i x:= (x.2 ^^ (code i).1,x.1 ^^ x.2 ^^ (code i).2)
  vc:=by unfold Injective; decide
  vs:=by unfold Injective; decide
  sep:=by unfold Injective; decide
def bit (p:Bool):Fin 3:=if p then 1 else 0
lemma bit_inj:Injective bit:=by
  unfold Injective
  decide
def liftCol (K:Pack X (Fin 3)) (i:Fin 3) (x:X × Bool):X × Bool:=
  (K.v (bit (x.2 ^^ (code i).1)) x.1,x.2 ^^ (code i).1 ^^ (code i).2)
def liftOp [DecidableEq X] (K:Pack X (Fin 3)) (x y:X × Bool):X × Bool:=
  (K.op x.1 y.1,x.2 ^^ y.2 ^^ decide (y.1=K.v 1 x.1))
lemma liftSym [DecidableEq X] (K:Pack X (Fin 3)) (i:Fin 3) (x:X × Bool) :
    (liftOp K x (liftCol K i x)).2=(x.2 ^^ (code i).2):=by
  have hc (p:Bool):decide (K.v (bit p) x.1=K.v 1 x.1)=p:=by
    cases p
    · exact decide_eq_false (fun h=> (by decide:(0:Fin 3)≠1) (K.sep x.1 h))
    · exact decide_eq_true rfl
  change (x.2 ^^ (x.2 ^^ (code i).1 ^^ (code i).2) ^^
    decide (K.v (bit (x.2 ^^ (code i).1)) x.1=K.v 1 x.1))=_
  rw [hc]
  exact (by decide:∀ a b c:Bool,(a ^^ (a ^^ b ^^ c) ^^ (a ^^ b))=(a ^^ c))
    x.2 (code i).1 (code i).2
def doublePack [DecidableEq X] (K:Pack X (Fin 3)):Pack (X × Bool) (Fin 3) where
  op:=liftOp K
  row:=by
    intro x a b h
    have h₁:a.1=b.1:=K.row x.1 (congrArg Prod.fst h)
    have h₂:=congrArg Prod.snd h
    simp only [liftOp,h₁,Bool.xor_left_inj,Bool.xor_right_inj] at h₂
    exact Prod.ext h₁ h₂
  col:=by
    intro x a b h
    have h₁:a.1=b.1:=K.col x.1 (congrArg Prod.fst h)
    have h₂:=congrArg Prod.snd h
    simp only [liftOp,h₁,Bool.xor_left_inj] at h₂
    exact Prod.ext h₁ h₂
  v:=liftCol K
  vc:=by
    intro i a b h
    have h₂:=congrArg Prod.snd h
    simp only [liftCol,Bool.xor_left_inj] at h₂
    have h₁:=congrArg Prod.fst h
    simp only [liftCol,h₂] at h₁
    exact Prod.ext (K.vc _ h₁) h₂
  vs:=by
    intro i a b h
    have h₂:a.2=b.2:=by
      have hh:=congrArg Prod.snd h
      rw [liftSym,liftSym] at hh
      exact Bool.xor_left_inj.mp hh
    have h₁:=congrArg Prod.fst h
    simp only [liftOp,liftCol,h₂] at h₁
    exact Prod.ext (K.vs _ h₁) h₂
  sep:=by
    intro x i j h
    have h₁:(code i).1=(code j).1:=
      Bool.xor_right_inj.mp (bit_inj (K.sep x.1 (congrArg Prod.fst h)))
    have h₂:=congrArg Prod.snd h
    simp only [liftCol,h₁,Bool.xor_right_inj] at h₂
    exact code_inj (Prod.ext h₁ h₂)
lemma packExists (g:ℕ) (hg:3≤g):Nonempty (Pack (Fin g) (Fin 3)):=by
  induction g using Nat.strong_induction_on with
  | h g ih=>
    by_cases ho:g % 2=1
    · exact ⟨oddPack g hg ho⟩
    by_cases h4:g=4
    · subst g
      exact ⟨transport fourPack (Fintype.equivOfCardEq (by simp))⟩
    obtain ⟨K⟩:=ih (g / 2) (by omega) (by omega)
    exact ⟨transport (doublePack K) (Fintype.equivOfCardEq (by simp; omega))⟩
noncomputable def perm [Finite X] (f:X→X) (hf:Injective f):X ≃ X:=
  Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩
noncomputable def colMap [Finite X] (K:Pack X I) (i:I):X ≃ X:=
  perm (K.v i) (K.vc i)
noncomputable def symMap [Finite X] (K:Pack X I) (i:I):X ≃ X:=
  perm (fun x=>K.op x (K.v i x)) (K.vs i)
lemma col_cancel [Finite X] (K:Pack X I) (i:I) (x:X) :
    K.v i ((colMap K i).symm x)=x:=
  (colMap K i).apply_symm_apply _
noncomputable def normalize [Finite X] (K:Pack X (Fin 3)):Pack X (Fin 3) where
  op x y:= (symMap K 0).symm (K.op x (K.v 0 y))
  row x:=fun _ _ h=>K.vc 0 (K.row x ((symMap K 0).symm.injective h))
  col y:=fun _ _ h=>K.col (K.v 0 y) ((symMap K 0).symm.injective h)
  v i x:= (colMap K 0).symm (K.v i x)
  vc i:=fun _ _ h=>K.vc i ((colMap K 0).symm.injective h)
  vs i:=by
    intro x y h
    simp only [col_cancel] at h
    exact K.vs i ((symMap K 0).symm.injective h)
  sep x:=fun _ _ h=>K.sep x ((colMap K 0).symm.injective h)
lemma norm_diag [Finite X] (K:Pack X (Fin 3)) (x:X) :
    (normalize K).op x x=x:=
  (symMap K 0).symm_apply_apply _
lemma norm_zero [Finite X] (K:Pack X (Fin 3)) (x:X) :
    (normalize K).v 0 x=x:=
  (colMap K 0).symm_apply_apply _
variable {g t:ℕ}
def high (ht:t≤13) (i:Fin t):Fin 3:= ⟨i.val / 7+1,by omega⟩
def low (i:Fin t):Fin 7:= ⟨i.val % 7,by omega⟩
lemma mulFour:Injective (fun x:Fin 7=>4 * x):=by
  unfold Injective
  decide
def timesSeven (K:Pack (Fin g) (Fin 3)) (ht:t≤13) :
    Pack (Fin g × Fin 7) (Fin t) where
  op x y:= (K.op x.1 y.1,4 * (x.2+y.2))
  row x:=fun _ _ h=>Prod.ext (K.row x.1 (congrArg Prod.fst h))
    (add_left_cancel (mulFour (congrArg Prod.snd h)))
  col y:=fun _ _ h=>Prod.ext (K.col y.1 (congrArg Prod.fst h))
    (add_right_cancel (mulFour (congrArg Prod.snd h)))
  v i x:= (K.v (high ht i) x.1,x.2+low i)
  vc i:=fun _ _ h=>Prod.ext (K.vc (high ht i) (congrArg Prod.fst h))
    (add_right_cancel (congrArg Prod.snd h))
  vs i:=by
    intro x y h
    refine Prod.ext (K.vs (high ht i) (congrArg Prod.fst h)) ?_
    have e:x.2+(x.2+low i)=y.2+(y.2+low i):=mulFour (congrArg Prod.snd h)
    rw [← add_assoc,← add_assoc] at e
    have hd:∀ a b:Fin 7,a+a=b+b→a=b:=by decide
    exact hd _ _ (add_right_cancel e)
  sep x:=by
    intro i j h
    have e₁:high ht i=high ht j:=K.sep x.1 (congrArg Prod.fst h)
    have e₂:low i=low j:=add_left_cancel
      (show x.2+low i=x.2+low j from congrArg Prod.snd h)
    have a:i.val / 7+1=j.val / 7+1:=congrArg Fin.val e₁
    have b:i.val % 7=j.val % 7:=congrArg Fin.val e₂
    apply Fin.ext
    omega
lemma different (K:Pack (Fin g) (Fin 3)) (ht:t≤13) (w:Fin t)
    (x:Fin g × Fin 7) :
    ((timesSeven (normalize K) ht).v w x).1≠x.1:=by
  intro e
  have eq:high ht w=0:= (normalize K).sep x.1 (e.trans (norm_zero K x.1).symm)
  have bad:w.val / 7+1=0:=congrArg Fin.val eq
  omega
noncomputable def mark (K:Pack X I) (x y:X):X ⊕ I:=by
  classical
  exact if h:∃ i,K.v i x=y then .inr (Classical.choose h) else .inl (K.op x y)
lemma mark_right (K:Pack X I) {x y:X} {i:I} (h:mark K x y=.inr i) :
    K.v i x=y:=by
  unfold mark at h
  split at h
  next he=>
    rw [← Sum.inr.inj h]
    exact Classical.choose_spec he
  next=>contradiction
lemma mark_left (K:Pack X I) {x y z:X} (h:mark K x y=.inl z) :
    K.op x y=z∧∀ i,K.v i x≠y:=by
  unfold mark at h
  split at h
  next=>contradiction
  next he=>exact ⟨Sum.inl.inj h,fun i e=>he ⟨i,e⟩⟩
lemma left_inj (K:Pack X I) (x:X):Injective (mark K x):=by
  intro y z h
  cases e:mark K x y with
  | inl u=>exact K.row x ((mark_left K e).1.trans (mark_left K (h.symm.trans e)).1.symm)
  | inr i=>exact (mark_right K e).symm.trans (mark_right K (h.symm.trans e))
lemma right_inj (K:Pack X I) (x:X) :
    Injective (fun y=>mark K y x):=by
  intro y z h
  cases e:mark K y x with
  | inl u=>exact K.col x ((mark_left K e).1.trans (mark_left K (h.symm.trans e)).1.symm)
  | inr i=>exact K.vc i ((mark_right K e).trans (mark_right K (h.symm.trans e)).symm)
lemma row_excl (K:Pack X I) (x y:X) (i:I) :
    mark K x y≠.inl (K.op x (K.v i x)):=by
  intro e
  obtain ⟨h,m⟩:=mark_left K e
  exact m i (K.row x h.symm)
variable [Finite X]
lemma col_excl (K:Pack X I) (x y:X) (i:I) :
    mark K y x≠.inl (K.op ((colMap K i).symm x) x):=by
  intro e
  obtain ⟨h,m⟩:=mark_left K e
  exact m i ((congrArg (K.v i) (K.col x h)).trans (col_cancel K i x))
lemma inv_inj (K:Pack X I) (x:X) :
    Injective (fun i=> (colMap K i).symm x):=by
  intro i j h
  apply K.sep ((colMap K i).symm x)
  exact (col_cancel K i x).trans
    ((col_cancel K j x).symm.trans (congrArg (K.v j) h.symm))
noncomputable def extend (K:Pack X I):X ⊕ I→X ⊕ I→X ⊕ I
  | .inl x,.inl y=>mark K x y
  | .inl x,.inr i=> .inl (K.op x (K.v i x))
  | .inr i,.inl y=> .inl (K.op ((colMap K i).symm y) y)
  | .inr i,.inr _=> .inr i
lemma old_row (K:Pack X I) (x:X):Injective (extend K (.inl x)):=by
  intro y z h
  cases y <;> cases z
  · exact congrArg Sum.inl (left_inj K x h)
  · exact (row_excl K x _ _ h).elim
  · exact (row_excl K x _ _ h.symm).elim
  · exact congrArg Sum.inr (K.sep x (K.row x (Sum.inl.inj h)))
lemma old_col (K:Pack X I) (x:X) :
    Injective (fun y=>extend K y (.inl x)):=by
  intro y z h
  cases y <;> cases z
  · exact congrArg Sum.inl (right_inj K x h)
  · exact (col_excl K x _ _ h).elim
  · exact (col_excl K x _ _ h.symm).elim
  · exact congrArg Sum.inr (inv_inj K x (K.col x (Sum.inl.inj h)))
lemma new_row (K:Pack X I) (i:I) (x y:X)
    (h:extend K (.inr i) (.inl x)=extend K (.inr i) (.inl y)):x=y:=by
  have hh:K.op ((colMap K i).symm x) x=K.op ((colMap K i).symm y) y:=
    Sum.inl.inj h
  have he:(colMap K i).symm x=(colMap K i).symm y:=by
    apply K.vs i
    simp only [col_cancel]
    exact hh
  exact (colMap K i).symm.injective he
end Frame
lemma cross_exists (g t:ℕ) (hg:3≤g) (ht:t≤13) :
    ∃ f:GX g t 7→GX g t 7→GX g t 7,
      (∀ x y,grp x≠grp y→ grp (f x y)≠grp x∧grp (f x y)≠grp y) ∧
      (∀ x y z,grp x≠grp y→ grp x≠grp z→f x y=f x z→y=z) ∧
      (∀ x y z,grp y≠grp x→ grp z≠grp x→f y x=f z x→y=z):=by
  obtain ⟨K⟩:=Frame.packExists g hg
  let V:=Frame.timesSeven (Frame.normalize K) ht
  have hv (w:Fin t) (x:Fin g × Fin 7):(V.v w x).1≠x.1:=
    Frame.different K ht w x
  have avoid (x y:Fin g × Fin 7) (h:x.1≠y.1) :
      (V.op x y).1≠x.1∧(V.op x y).1≠y.1:=by
    constructor
    · intro e
      exact h ((Frame.normalize K).row x.1 (e.trans (Frame.norm_diag K x.1).symm)).symm
    · intro e
      exact h ((Frame.normalize K).col y.1 (e.trans (Frame.norm_diag K y.1).symm))
  refine ⟨Frame.extend V,?_,?_,?_⟩
  · intro x y h
    cases x with
    | inl x=>
      cases y with
      | inl y=>
        have hxy:x.1≠y.1:=fun e=>h (congrArg some e)
        change grp (Frame.mark V x y)≠some x.1∧grp (Frame.mark V x y)≠some y.1
        cases hm:Frame.mark V x y with
        | inr _=>simp [grp]
        | inl z=>
          rw [← (Frame.mark_left V hm).1]
          simpa only [grp,ne_eq,Option.some.injEq] using avoid x y hxy
      | inr i=>
        exact ⟨fun e=> (avoid x (V.v i x) (hv i x).symm).1 (Option.some.inj e),
          by simp [Frame.extend,grp]⟩
    | inr i=>
      cases y with
      | inr _=>exact (h rfl).elim
      | inl y=>
        have hn:((Frame.colMap V i).symm y).1≠y.1:=by
          have hx:=hv i ((Frame.colMap V i).symm y)
          rw [Frame.col_cancel] at hx
          exact hx.symm
        exact ⟨by simp [Frame.extend,grp],fun e=> (avoid _ y hn).2 (Option.some.inj e)⟩
  · intro x y z h₁ h₂ h
    cases x with
    | inl x=>exact Frame.old_row V x h
    | inr i=>
      cases y with
      | inr _=>exact (h₁ rfl).elim
      | inl y=>
        cases z with
        | inr _=>exact (h₂ rfl).elim
        | inl z=>exact congrArg Sum.inl (Frame.new_row V i y z h)
  · intro x y z h₁ h₂ h
    cases x with
    | inl x=>exact Frame.old_col V x h
    | inr i=>
      cases y with
      | inr _=>exact (h₁ rfl).elim
      | inl y=>
        cases z with
        | inr _=>exact (h₂ rfl).elim
        | inl z=>exact congrArg Sum.inl (V.vs i (Sum.inl.inj h))
end A080572.Pivot
namespace A080572.Pivot
namespace Concrete
variable {g t s:ℕ}
abbrev Space (g t s:ℕ):=Option (GX g t s)
def size (t s:ℕ):Option (Fin g)→ℕ
  | none=>t
  | some _=>s
def point (t s:ℕ):(i:Option (Fin g))→Fin (size t s i)→GX g t s
  | none,x=> .inr x
  | some a,x=> .inl (a,x)
def emb (t s:ℕ) (i:Option (Fin g)):Fin (size t s i+1)→Space g t s:=
  Fin.cases (motive:=fun _=>Space g t s) none fun x=>some (point t s i x)
lemma emb_zero (t s:ℕ) (i:Option (Fin g)):emb t s i 0=none:=by
  simp only [emb,Fin.cases_zero]
lemma point_inj (t s:ℕ) (i:Option (Fin g)):Injective (point t s i):=by
  cases i with
  | none=>exact fun _ _ h=>Sum.inr.inj h
  | some a=>exact fun _ _ h=>congrArg Prod.snd (Sum.inl.inj h)
lemma inj (t s:ℕ) (i:Option (Fin g)):Injective (emb t s i):=by
  intro x y h
  cases x using Fin.cases <;> cases y using Fin.cases <;>
    simp only [emb,Fin.cases_zero,Fin.cases_succ] at h
  · rfl
  · contradiction
  · contradiction
  · exact congrArg Fin.succ (point_inj t s i (Option.some.inj h))
lemma group_of_emb {a:GX g t s} {i:Option (Fin g)} {x:Fin (size t s i+1)}
    (h:emb t s i x=some a):grp a=i:=by
  cases x using Fin.cases with
  | zero=>rw [emb_zero] at h; contradiction
  | succ x=>
    simp only [emb,Fin.cases_succ] at h
    rw [← Option.some.inj h]
    cases i <;> rfl
lemma apart (t s:ℕ) {i j:Option (Fin g)}
    {x:Fin (size t s i+1)} {y:Fin (size t s j+1)}
    (h:emb t s i x=emb t s j y) (hn:emb t s i x≠none):i=j:=by
  cases hx:emb t s i x with
  | none=>exact (hn hx).elim
  | some a=>exact (group_of_emb hx).symm.trans (group_of_emb (h.symm.trans hx))
lemma emb_succ (t s:ℕ) (i:Option (Fin g)) (x:Fin (size t s i)) :
    emb t s i x.succ=some (point t s i x):=by
  simp only [emb,Fin.cases_succ]
lemma cover (a:GX g t s):∃ x,emb t s (grp a) x=some a:=by
  cases a with
  | inl z=>exact ⟨z.2.succ,emb_succ t s (some z.1) z.2⟩
  | inr z=>exact ⟨z.succ,emb_succ t s none z⟩
lemma classify (x y:Space g t s) :
    (∃ i u v,x=emb t s i u∧y=emb t s i v) ∨
      (∃ a b,x=some a∧y=some b∧grp a≠grp b):=by
  cases x with
  | none=>
    cases y with
    | none=>exact .inl ⟨none,0,0,(emb_zero _ _ _).symm,(emb_zero _ _ _).symm⟩
    | some b=>
      obtain ⟨v,hv⟩:=cover b
      exact .inl ⟨grp b,0,v,(emb_zero _ _ _).symm,hv.symm⟩
  | some a=>
    obtain ⟨u,hu⟩:=cover a
    cases y with
    | none=>exact .inl ⟨grp a,u,0,hu.symm,(emb_zero _ _ _).symm⟩
    | some b=>
      by_cases h:grp a=grp b
      · have hc:∃ v,emb t s (grp a) v=some b:=by rw [h]; exact cover b
        obtain ⟨v,hv⟩:=hc
        exact .inl ⟨grp a,u,v,hu.symm,hv.symm⟩
      · exact .inr ⟨a,b,rfl,rfl,h⟩
abbrev Ops (g t s:ℕ):=
  ∀ i:Option (Fin g),Fin (size t s i+1)→Fin (size t s i+1)→Fin (size t s i+1)
def Fits (K:Ops g t s) (f:GX g t s→GX g t s→GX g t s) (x y z:Space g t s):Prop:=
  (∀ i u v,x=emb t s i u→y=emb t s i v→z=emb t s i (K i u v)) ∧
  (∀ a b,x=some a→y=some b→ grp a≠grp b→z=some (f a b))
lemma split_zero {i j:Option (Fin g)}
    {x:Fin (size t s i+1)} {y:Fin (size t s j+1)}
    (hne:i≠j) (h:emb t s i x=emb t s j y):x=0:=by
  apply inj t s i
  rw [emb_zero]
  exact Classical.byContradiction fun hn=>hne (apart t s h hn)
lemma value (K:Ops g t s) (f:GX g t s→GX g t s→GX g t s) (hz:∀ i,K i 0 0=0)
    (x y:Space g t s):∃ z,Fits K f x y z:=by
  rcases classify x y with ⟨i,u,v,rfl,rfl⟩ | ⟨a,b,rfl,rfl,hd⟩
  · refine ⟨emb t s i (K i u v),?_,?_⟩
    · intro j u' v' h₁ h₂
      by_cases hij:i=j
      · subst j
        rw [inj t s i h₁,inj t s i h₂]
      · rw [split_zero hij h₁,split_zero hij h₂,split_zero (Ne.symm hij) h₁.symm,
          split_zero (Ne.symm hij) h₂.symm,
          hz,hz,emb_zero,emb_zero]
    · intro a b h₁ h₂ hd
      exact (hd ((group_of_emb h₁).trans (group_of_emb h₂).symm)).elim
  · refine ⟨some (f a b),?_,?_⟩
    · intro i u v h₁ h₂
      exact (hd ((group_of_emb h₁.symm).trans (group_of_emb h₂.symm).symm)).elim
    · intro c d h₁ h₂ _
      rw [Option.some.inj h₁,Option.some.inj h₂]
lemma cancel (K:Ops g t s) (f:GX g t s→GX g t s→GX g t s)
    (Q:Space g t s→Space g t s→Space g t s)
    (h:∀ x y,Fits K f x y (Q x y)) (hz:∀ i,K i 0 0=0)
    (hk:∀ i u,Injective (K i u))
    (ha:∀ a b,grp a≠grp b→ grp (f a b)≠grp a)
    (hf:∀ a b c,grp a≠grp b→ grp a≠grp c→f a b=f a c→b=c) :
    ∀ x,Injective (Q x):=by
  intro x y z e
  rcases classify x y with ⟨i,u,v,rfl,rfl⟩ | ⟨a,b,rfl,rfl,hd⟩
  · rcases classify (emb t s i u) z with ⟨j,u',v',hx,rfl⟩ | ⟨a,b,hx,rfl,hd⟩
    · rw [(h _ _).1 i u v rfl rfl,(h _ _).1 j u' v' hx rfl] at e
      by_cases hij:i=j
      · subst j
        rw [← inj t s i hx] at e
        exact congrArg (emb t s i) (hk i u (inj t s i e))
      · have hv:v=0:=by
          have hh:=split_zero hij e
          rw [split_zero hij hx] at hh
          exact hk i 0 (hh.trans (hz i).symm)
        have hv':v'=0:=by
          have hh:=split_zero (Ne.symm hij) e.symm
          rw [split_zero (Ne.symm hij) hx.symm] at hh
          exact hk j 0 (hh.trans (hz j).symm)
        rw [hv,hv',emb_zero,emb_zero]
    · rw [(h _ _).1 i u v rfl rfl,(h _ _).2 a b hx rfl hd] at e
      exact (ha a b hd ((group_of_emb e).trans (group_of_emb hx).symm)).elim
  · rcases classify (some a) z with ⟨i,u,v,hx,rfl⟩ | ⟨a',c,hx,rfl,hd'⟩
    · rw [(h _ _).2 a b rfl rfl hd,(h _ _).1 i u v hx rfl] at e
      exact (ha a b hd ((group_of_emb e.symm).trans (group_of_emb hx.symm).symm)).elim
    · have he:=Option.some.inj hx
      subst a'
      rw [(h _ _).2 a b rfl rfl hd,(h _ _).2 a c rfl rfl hd'] at e
      exact congrArg some (hf a b c hd hd' (Option.some.inj e))
lemma paste (K:Ops g t s) (f:GX g t s→GX g t s→GX g t s)
    (hk:∀ i,Latin (K i))
    (ha:∀ a b,grp a≠grp b→ grp (f a b)≠grp a∧grp (f a b)≠grp b)
    (hr:∀ a b c,grp a≠grp b→ grp a≠grp c→f a b=f a c→b=c)
    (hc:∀ a b c,grp b≠grp a→ grp c≠grp a→f b a=f c a→b=c) :
    ∃ Q,Latin Q∧∀ i u v,Q (emb t s i u) (emb t s i v)=emb t s i (K i u v):=by
  have hz:∀ i,K i 0 0=0:=fun i=> (hk i).idem 0
  let Q:=fun x y=>Classical.choose (value K f hz x y)
  have h:∀ x y,Fits K f x y (Q x y):=
    fun x y=>Classical.choose_spec (value K f hz x y)
  have ins:∀ i u v,Q (emb t s i u) (emb t s i v)=emb t s i (K i u v):=
    fun i u v=> (h _ _).1 i u v rfl rfl
  refine ⟨Q,⟨cancel K f Q h hz (fun i=> (hk i).row) (fun a b e=> (ha a b e).1) hr,
    ?_,?_⟩,ins⟩
  · refine cancel (fun i x y=>K i y x) (fun a b=>f b a) (fun a b=>Q b a) ?_
      hz (fun i=> (hk i).col) (fun a b e=> (ha b a e.symm).2)
      (fun a b c h₁ h₂=>hc a b c h₁.symm h₂.symm)
    intro x y
    exact ⟨fun i u v hx hy=> (h y x).1 i v u hy hx,
      fun a b hx hy hne=> (h y x).2 b a hy hx hne.symm⟩
  · intro x
    rcases classify x x with ⟨i,u,v,hx,_⟩ | ⟨a,b,hx,hy,hne⟩
    · rw [hx,ins,(hk i).idem]
    · exact (hne (congrArg grp (Option.some.inj (hx.symm.trans hy)))).elim
end Concrete
private lemma buildAtlas (g t s:ℕ) (h7:Latin (q s)) (hq:Latin (q t))
    (f:GX g t s→GX g t s→GX g t s)
    (ha:∀ x y,grp x≠grp y→ grp (f x y)≠grp x∧grp (f x y)≠grp y)
    (hr:∀ x y z,grp x≠grp y→ grp x≠grp z→f x y=f x z→y=z)
    (hc:∀ x y z,grp y≠grp x→ grp z≠grp x→f y x=f z x→y=z) :
    ∃ (A:Type) (_:Fintype A) (_:Zero A),∃ B:Atlas A (Option (Fin g)),
      Fintype.card A=s*g+t+1∧B.size none=t∧∀ i,B.size (some i)=s:=by
  let K:Concrete.Ops g t s:=fun i=>q (Concrete.size t s i)
  have hk:∀ i,Latin (K i):=by
    intro i
    cases i with
    | none=>exact hq
    | some _=>exact h7
  obtain ⟨Q,hL,hQ⟩:=Concrete.paste K f hk ha hr hc
  let:Zero (Concrete.Space g t s):= ⟨none⟩
  let B:Atlas (Concrete.Space g t s) (Option (Fin g)):=
    { size:=Concrete.size t s
      emb:=Concrete.emb t s
      inj:=Concrete.inj t s
      atZero:=Concrete.emb_zero t s
      apart:=fun _ _ _ _=>Concrete.apart t s
      cover:=by
        intro x hx
        cases x with
        | none=>exact (hx rfl).elim
        | some a=>exact ⟨grp a,Concrete.cover a⟩
      Q:=Q
      latin:=hL
      inside:=hQ }
  refine ⟨Concrete.Space g t s,inferInstance,inferInstance,B,?_,rfl,fun _=>rfl⟩
  simp only [Concrete.Space,GX,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Nat.mul_comm g s]
lemma concrete (g t:ℕ) (hg:3≤g) (ht:t≤13)
    (h7:Latin (q 7)) (hq:Latin (q t)) :
    ∃ (A:Type) (_:Fintype A) (_:Zero A),∃ B:Atlas A (Option (Fin g)),
      Fintype.card A=7*g+t+1∧B.size none=t∧∀ i,B.size (some i)=7:=by
  obtain ⟨f,ha,hr,hc⟩:=cross_exists g t hg ht
  exact buildAtlas g t 7 h7 hq f ha hr hc
private def low3 {s:ℕ}:GX 2 s s→Fin s
  | .inl p=>p.2
  | .inr x=>x
private def join3 {s:ℕ}:Option (Fin 2)→Fin s→GX 2 s s
  | some a,x=> .inl (a,x)
  | none,x=> .inr x
private def high3:Option (Fin 2)→Option (Fin 2)→Option (Fin 2)
  | some a,some b=>if a=b then some a else none
  | some a,none | none,some a=>some (a+1)
  | none,none=>none
lemma triple (s:ℕ) (hs:s=7∨s=8) (h:Latin (q s)) :
    ∃ (A:Type) (_:Fintype A) (_:Zero A),∃ B:Atlas A (Option (Fin 2)),
      Fintype.card A=3*s+1∧∀ i,B.size i=s:=by
  have hlo:∃ o:Fin s→Fin s→Fin s,
      (∀ a b c,o a b=o a c→b=c)∧(∀ a b c,o b a=o c a→b=c):=by
    rcases hs with rfl|rfl
    · exact ⟨(·+·),by decide⟩
    · exact ⟨fun a b=>Fin.ofNat 8 (a.val ^^^ b.val),by decide⟩
  obtain ⟨o,hr,hc⟩:=hlo
  have hhi:(∀ a b,a≠b→high3 a b≠a∧high3 a b≠b) ∧
      (∀ a b c,high3 a b=high3 a c→b=c) ∧
      (∀ a b c,high3 b a=high3 c a→b=c):=by decide
  let f (x y:GX 2 s s):=join3 (high3 (grp x) (grp y)) (o (low3 x) (low3 y))
  have hi (a b:GX 2 s s) (u:grp a=grp b) (v:low3 a=low3 b):a=b:=by
    cases a <;> cases b <;> simp_all only [grp,low3,Option.some.injEq,reduceCtorEq]
    · exact congrArg Sum.inl (Prod.ext u v)
  have jg (i:Option (Fin 2)) (x:Fin s):grp (join3 i x)=i:=by cases i <;> rfl
  have jl (i:Option (Fin 2)) (x:Fin s):low3 (join3 i x)=x:=by cases i <;> rfl
  have ha:∀ x y,grp x≠grp y→ grp (f x y)≠grp x∧grp (f x y)≠grp y:=by
    intro x y e
    simp only [f,jg]
    exact hhi.1 _ _ e
  have r:∀ x y z,grp x≠grp y→ grp x≠grp z→f x y=f x z→y=z:=by
    intro x y z _ _ e
    apply hi
    · exact hhi.2.1 (grp x) _ _ (by simpa only [f,jg] using congrArg grp e)
    · exact hr (low3 x) _ _ (by simpa only [f,jl] using congrArg low3 e)
  have c:∀ x y z,grp y≠grp x→ grp z≠grp x→f y x=f z x→y=z:=by
    intro x y z _ _ e
    apply hi
    · exact hhi.2.2 (grp x) _ _ (by simpa only [f,jg] using congrArg grp e)
    · exact hc (low3 x) _ _ (by simpa only [f,jl] using congrArg low3 e)
  obtain ⟨A,inst,z,B,card,h0,h1⟩:=buildAtlas 2 s s h h f ha r c
  exact ⟨A,inst,z,B,by omega,fun i=>by cases i with
    | none=>exact h0
    | some a=>exact h1 a⟩
end A080572.Pivot

-- Mixed radix: first choose the vacancy,then ranks among still available symbols.
namespace A080572.Pivot
namespace PC
variable {β:Type}
def weight (f:β→ℕ):List β→ℕ
  | []=>0
  | a :: l=> (1 <<< (8 * f a))+weight f l
def flags (f:β→ℕ):List β→ℕ
  | []=>0
  | a :: l=> (1 <<< (8 * f a)) ||| flags f l
def slot (n k:ℕ):ℕ:= (n >>> (8*k)) % (2^8)
def hits (f:β→ℕ) (l:List β) (k:ℕ):List β:=
  l.filter fun p=>decide (f p=k)
lemma decomp (f:β→ℕ) (l:List β) (k:ℕ) :
    ∃ a b,weight f l=a+2^(8*k) * ((hits f l k).length+256*b) ∧
      256*a≤l.length * 2^(8*k):=by
  induction l with
  | nil=>exact ⟨0,0,by simp [weight,hits]⟩
  | cons p l ih=>
    obtain ⟨a,b,he,ha⟩:=ih
    simp only [weight,Nat.one_shiftLeft,he,List.length_cons]
    rcases lt_trichotomy (f p) k with h | h | h
    · refine ⟨2^(8*f p)+a,b,?_,?_⟩
      · simp [hits,h.ne,Nat.add_assoc]
      · have hb:256 * 2^(8*f p)≤2^(8*k):=by
          change 2^8 * _≤_
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.add_comm (l.length * _)]
        exact Nat.add_le_add hb ha
    · refine ⟨a,b,?_,?_⟩
      · simp [hits,h]
        ring
      · rw [Nat.add_mul]
        exact ha.trans (Nat.le_add_right _ _)
    · obtain ⟨d,hd⟩:∃ d,8 * f p=8*k+8+d:=
        ⟨8*f p - (8*k+8),by omega⟩
      refine ⟨a,2^d+b,?_,?_⟩
      · simp only [hits,List.filter_cons,decide_eq_true_eq,if_neg h.ne',hd,pow_add]
        ring
      · rw [Nat.add_mul]
        exact ha.trans (Nat.le_add_right _ _)
lemma slot_weight (f:β→ℕ) {l:List β} (hl:l.length < 256) (k:ℕ) :
    slot (weight f l) k=(hits f l k).length:=by
  obtain ⟨a,b,he,ha⟩:=decomp f l k
  have hu:0 < 2^(8*k):=Nat.two_pow_pos _
  have hb:a < 2^(8*k):=by
    have hd:=ha.trans_lt (Nat.mul_lt_mul_of_pos_right hl hu)
    exact Nat.lt_of_mul_lt_mul_left hd
  have hc:(hits f l k).length < 256:=
    (List.length_filter_le _ l).trans_lt hl
  unfold slot
  rw [he,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ hu,Nat.div_eq_of_lt hb,
      Nat.zero_add]
  change (_+256 * b) % 256=_
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
lemma slot_flags (f:β→ℕ) (l:List β) (k:ℕ) :
    slot (flags f l) k=if (hits f l k).length=0 then 0 else 1:=by
  induction l with
  | nil=>simp [flags,slot,hits]
  | cons p l ih=>
    have hx:slot (1 <<< (8 * f p)) k=(hits f [p] k).length:=by
      simpa only [weight,Nat.add_zero] using
        (slot_weight f (l:= [p]) (by simp) k)
    have hdis (x y:ℕ):slot (x ||| y) k=slot x k ||| slot y k:=by
      unfold slot
      rw [Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]
    rw [flags,hdis,hx,ih]
    have hl:(hits f (p :: l) k).length =
        (hits f l k).length+if f p=k then 1 else 0:=by
      by_cases h:f p=k <;> simp [hits,h]
    rw [hl]
    by_cases ht:(hits f l k).length=0
    · rw [ht]
      by_cases h:f p=k <;> simp [hits,h]
    · by_cases h:f p=k
      · rw [if_neg ht,if_pos h]
        simp [hits,h]
      · rw [if_neg ht,if_neg h,Nat.add_zero,if_neg ht]
        simp [hits,h]
def projects (f:β→ℕ) (l d:List β):Bool:=
  let w:=weight f l
  w &&& flags f d == w
lemma projects_spec {f:β→ℕ} {l d:List β} (hl:l.length < 256)
    (ok:projects f l d=true) {p:β} (hp:p ∈ l) :
    (hits f l (f p)).length=1∧∃ q ∈ d,f q=f p:=by
  have he:weight f l &&& flags f d=weight f l:=eq_of_beq ok
  have hu:slot (weight f l) (f p)≤ slot (flags f d) (f p):=by
    conv=>lhs; rw [← he]
    unfold slot
    rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
    exact Nat.and_le_right
  rw [slot_weight f hl,slot_flags] at hu
  have hpos:0 < (hits f l (f p)).length:=
    List.length_pos_of_mem (show p ∈ hits f l (f p) by simp [hits,hp])
  split at hu
  · omega
  · refine ⟨by omega,?_⟩
    have hne:hits f d (f p)≠[]:=by
      intro hz
      simp [hz] at *
    obtain ⟨q,hq⟩:=List.exists_mem_of_ne_nil _ hne
    exact ⟨q,by simpa [hits] using hq⟩
lemma projects_inj {f:β→ℕ} {l d:List β} (hl:l.length < 256)
    (ok:projects f l d=true) {p q:β} (hp:p ∈ l) (hq:q ∈ l)
    (eq:f p=f q):p=q:=by
  obtain ⟨z,hz⟩:=List.length_eq_one_iff.mp (projects_spec hl ok hp).1
  have hw:p ∈ hits f l (f p):=by simp [hits,hp]
  have hv:q ∈ hits f l (f p):=by simp [hits,hq,eq]
  rw [hz,List.mem_singleton] at hw hv
  exact hw.trans hv.symm
lemma projects_nodup {f:β→ℕ} {l d:List β} (hl:l.length < 256)
    (ok:projects f l d=true):l.Nodup:=by
  classical
  apply List.nodup_iff_count_le_one.mpr
  intro p
  by_cases h:p ∈ l
  · have he:= (projects_spec hl ok h).1
    rw [← he,hits,← List.countP_eq_length_filter,List.count_eq_countP]
    apply List.countP_mono_left
    intro q _ eq
    exact decide_eq_true (congrArg f (eq_of_beq eq))
  · simp [List.count_eq_zero_of_not_mem h]
variable {s:ℕ}
abbrev V (s:ℕ):=Fin (s+1)
abbrev T (s:ℕ):=Tri (V s)
def rel (l:List (T s)):Rel (V s):=fun p=>p ∈ l
def key (i j:Fin 3) (p:T s):ℕ:= (s+1) * (p i).val+(p j).val
lemma key_eq (i j:Fin 3) (p q:T s) (h:key i j p=key i j q) :
    p i=q i∧p j=q j:=by
  have h₁:=congrArg (· / (s+1)) h
  have h₂:=congrArg (· % (s+1)) h
  simp only [key,Nat.mul_add_div (Nat.succ_pos s),Nat.div_eq_of_lt (p j).isLt,
    Nat.div_eq_of_lt (q j).isLt,Nat.add_zero] at h₁
  simp only [key,Nat.mul_add_mod,Nat.mod_eq_of_lt (p j).isLt,
    Nat.mod_eq_of_lt (q j).isLt] at h₂
  exact ⟨Fin.ext h₁,Fin.ext h₂⟩
def valAt (i:Fin 3) (p:T s):= (p i).val
lemma card_rel (l:List (T s)) (hn:l.Nodup) :
    Nat.card {p // rel l p}=l.length:=by
  classical
  have he:{p // rel l p} ≃ ↥l.toFinset:=
    Equiv.subtypeEquivRight (fun p=>by simp [rel])
  rw [Nat.card_congr he,Nat.card_eq_fintype_card,Fintype.card_coe,
    List.toFinset_card_of_nodup hn]
lemma deg_rel {l:List (T s)} (hn:l.Nodup) (i:Fin 3) (x:V s) :
    deg (rel l) i x=(hits (valAt i) l x.val).length:=by
  have he:{p // rel l p∧p i=x} ≃ {p // rel (hits (valAt i) l x.val) p}:=
    Equiv.subtypeEquivRight (fun p=>by
      constructor
      · rintro ⟨hm,hh⟩
        exact List.mem_filter.mpr ⟨hm,decide_eq_true (congrArg Fin.val hh)⟩
      · intro hm
        obtain ⟨hl,hh⟩:=List.mem_filter.mp hm
        exact ⟨hl,Fin.ext (of_decide_eq_true hh)⟩)
  unfold deg
  rw [Nat.card_congr he]
  exact card_rel _ (hn.filter _)
def diag (s:ℕ) (strict:Bool):List (T s):=
  ((List.finRange (s+1)).filter fun x=> !strict || x.val != 0).map fun x=>fun _=>x
def scan (l d:List (T s)):Bool:=
  decide (l.length < 255) && projects (key 0 1) l d &&
    projects (key 0 2) l d && projects (key 1 2) l d
lemma scan_spec {l d:List (T s)} (ok:scan l d=true) :
    l.length < 255∧l.Nodup∧Sep (rel l) ∧
    ∀ p,rel l p→∀ i j:Fin 3,i≠j→Has (rel d) i j (p i) (p j):=by
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hl,ha⟩,hb⟩,hc⟩:=ok
  have hlen:l.length < 256:=by omega
  have hp:∀ i j:Fin 3,i < j→projects (key i j) l d=true:=by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact ha | exact hb | exact hc | exact False.elim (by revert hij; decide)
  refine ⟨hl,projects_nodup hlen ha,?_,?_⟩
  · intro p h₁ q h₂ i j hij hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact projects_inj hlen (hp i j h) h₁ h₂ (by simp [key,hi,hj])
    · exact projects_inj hlen (hp j i h) h₁ h₂ (by simp [key,hi,hj])
  · intro p h₁ i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨q,hq,he⟩:= (projects_spec hlen (hp i j h) h₁).2
      exact ⟨q,hq,key_eq i j q p he⟩
    · obtain ⟨q,hq,he⟩:= (projects_spec hlen (hp j i h) h₁).2
      exact ⟨q,hq,(key_eq j i q p he).symm⟩
lemma scan_allowed {l d:List (T s)} {b:Bool}
    (ok:scan l (d ++ diag s b)=true):Allows (rel d) (rel l):=by
  intro p hp i j hij
  obtain ⟨q,hq,hi,hj⟩:= (scan_spec ok).2.2.2 p hp i j hij
  rcases List.mem_append.mp hq with h | h
  · exact .inr ⟨q,h,hi,hj⟩
  · obtain ⟨x,_,rfl⟩:=List.mem_map.mp h
    exact .inl (hi.symm.trans hj)
lemma scan_no00 {l d:List (T s)} (ok:scan l (d ++ diag s true)=true)
    (hd:∀ p,rel d p→Edge (q s) p) (hq:Latin (q s)) :
    ∀ p,rel l p→∀ i j:Fin 3,i≠j→p i=0→p j≠0:=by
  intro p hp i j hij hi hj
  obtain ⟨e,he,hi',hj'⟩:= (scan_spec ok).2.2.2 p hp i j hij
  rw [hi] at hi'
  rw [hj] at hj'
  rcases List.mem_append.mp he with h | h
  · obtain ⟨h₁,h₂⟩:=hd e h
    have h₃:e 0≠e 2:=fun eq=>h₂ (hq.row (e 0) ((hq.idem _).trans (eq.trans h₁.symm)))
    have h₄:e 1≠e 2:=fun eq=>h₂ (hq.col (e 1) (h₁.trans (eq.symm.trans (hq.idem _).symm)))
    have hp':=hi'.trans hj'.symm
    fin_cases i <;> fin_cases j <;>
      first | exact hij rfl | exact h₂ hp' | exact h₂ hp'.symm
            | exact h₃ hp' | exact h₃ hp'.symm | exact h₄ hp' | exact h₄ hp'.symm
  · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
    change x=0 at hi'
    simp [hi'] at hx
def totals (l d:List (T s)):Bool:=
  decide (∀ i:Fin 3,weight (valAt i) l=weight (valAt i) d)
def pinOK (d l:List (T s)) (p:T s):Bool:=
  scan l ((p :: d) ++ diag s false) && totals l (p :: d) &&
    l.all (fun z=>z 0 != p 0 || z 1 != p 1 || z 2 != p 2)
lemma pin_sound {d l:List (T s)} {p:T s}
    (nd:d.Nodup) (ld:d.length < 255) (hp:¬rel d p)
    (ok:pinOK d l p=true) :
    Good (plus (rel d) p) (rel l)∧¬rel l p:=by
  simp only [pinOK,totals,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hs,hw⟩,hx⟩:=ok
  have hd:plus (rel d) p=rel (p :: d):=by
    funext z
    simp [plus,rel,or_comm]
  rw [hd]
  obtain ⟨ll,nl,hsep,_⟩:=scan_spec hs
  refine ⟨⟨hsep,scan_allowed hs,?_⟩,?_⟩
  · intro i x
    rw [deg_rel nl,deg_rel (List.nodup_cons.mpr ⟨hp,nd⟩),
      ← slot_weight _ (show l.length < 256 by omega),hw,
      slot_weight _ (show (p :: d).length < 256 by simp; omega)]
  · intro hh
    simpa using hx p hh
def bump (i t:Fin 3) (x:V s) (l:List (T s)):List (T s):=
  if i=t then (fun _=>x) :: l else l
lemma bump_slot {l:List (T s)} (hl:l.length < 255) (hn:l.Nodup)
    (i t:Fin 3) (x y:V s) :
    slot (weight (valAt i) (bump i t x l)) y.val =
      deg (rel l) i y+(if i=t∧y=x then 1 else 0):=by
  have hlen:(bump i t x l).length < 256:=by
    unfold bump
    split
    · rw [List.length_cons]
      omega
    · omega
  rw [slot_weight _ hlen,deg_rel hn]
  by_cases hi:i=t
  · by_cases hy:y=x
    · subst y
      simp [bump,hi,hits,valAt]
    · have hy':x.val≠y.val:=fun hv=>hy (Fin.ext hv.symm)
      simp [bump,hi,hits,valAt,hy',hy]
  · simp [bump,hi]
def moveOK (d l:List (T s)) (x:V s) (t:Fin 3):Bool:=
  scan l (d ++ diag s true) && decide (∀ i:Fin 3,
    weight (valAt i) (bump i t 0 l)=weight (valAt i) (bump i t x d))
lemma move_sound {d l:List (T s)} {x:V s} {t:Fin 3}
    (nd:d.Nodup) (ld:d.length < 255) (hq:Latin (q s))
    (hd:∀ p,rel d p→Edge (q s) p) (ok:moveOK d l x t=true) :
    Transfer (rel d) (rel l) x t:=by
  simp only [moveOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hs,hw⟩:=ok
  obtain ⟨ll,nl,hsep,_⟩:=scan_spec hs
  refine ⟨hsep,scan_allowed hs,scan_no00 hs hd hq,?_⟩
  intro i y
  rw [← bump_slot ll nl,← bump_slot ld nd,hw]
def point (s:ℕ) (i j:V s):T s:=
  fun t=>if t=0 then i else if t=1 then j else q s i j
local instance (s:ℕ) (i j:V s):Decidable (holes s i j):=by
  unfold holes
  infer_instance
def data (s:ℕ):List (T s):=
  (List.finRange (s+1)).flatMap fun i=>
    ((List.finRange (s+1)).filter fun j=>decide (holes s i j)).map (point s i)
lemma point_eq (p:T s) (h:q s (p 0) (p 1)=p 2) :
    point s (p 0) (p 1)=p:=by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact h
lemma data_rel (s:ℕ):rel (data s)=E s:=by
  funext p
  apply propext
  simp only [rel,data,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,
    List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,h,rfl⟩
    exact ⟨h,rfl⟩
  · intro h
    exact ⟨p 0,p 1,h.1,point_eq p h.2⟩
def latinOK (s:ℕ):Bool:=
  decide (∀ i j k:V s,q s i j=q s i k→j=k) &&
  decide (∀ i j k:V s,q s j i=q s k i→j=k) &&
  decide (∀ i:V s,q s i i=i) &&
  decide (∀ i:V s,¬ holes s i i)
def dataOK (s:ℕ):Bool:=
  let d:=data s
  decide (d.length < 255∧d.length≤cap s) &&
    projects (key 0 1) d d
def fill (b:Fin 3):List (T s)→List (V s)→ℕ→ℕ→List (T s) × ℕ × ℕ
  | [],_,c,w=> ([],c,w)
  | p::ps,zs,c,w=>
    let bit:=fun z:V s=>8*((s+1)*(p b).val+z.val)
    let opts:=zs.filter fun z=> (c >>> bit z) % 2 == 1
    let z:=opts.getD (w % opts.length) 0
    let tail:=fill b ps (zs.erase z) (c ^^^ (1 <<< bit z)) (w / opts.length)
    ((fun i=>if i=2 then z else p i) :: tail.1,tail.2)
def readRows (a b:Fin 3) (d:List (T s)):List (V s)→ℕ→ℕ→List (T s)
  | [],_,_=> []
  | x::xs,c,w=>
    let r:=d.filter fun p=>p a == x
    let row:=fill b (r.eraseIdx (w % r.length)) (r.map (· 2)) c (w / r.length)
    row.1 ++ readRows a b d xs row.2.1 row.2.2
def unpack (d:List (T s)) (flip:Bool) (k idx code:ℕ):=
  let a:Fin 3:=if flip then 1 else 0
  let b:Fin 3:=if flip then 0 else 1
  let u:=d ++ diag s false
  readRows a b u (List.finRange (s+1)) (flags (key b 2) u)
    ((code >>> (k*idx)) % (1 <<< k))
def active (s:ℕ):List (T s):=
  (List.finRange (s+1)).flatMap fun i=>
    ((List.finRange (s+1)).filter fun j=>decide (i≠j∧¬holes s i j)).map (point s i)
def pinsOK (s k P:ℕ):Bool:=
  (active s).zipIdx.all fun h=>
    pinOK (data s) (unpack (h.1 :: data s) false k h.2 P) h.1
def movesOK (s k M:ℕ):Bool:=
  decide (∀ x:V s,x≠0→∀ t:Fin 3,(x.val,t) ∉ bad s →
    moveOK (data s) (unpack (data s) (t == 0) k ((x.val - 1)*3+t.val) M) x t=true)
lemma sound (s a b P M:ℕ) (hq:latinOK s=true)
    (he:dataOK s=true) (hp:pinsOK s a P=true) (hm:movesOK s b M=true) :
    BlockOK (q s) (E s):=by
  simp only [latinOK,Bool.and_eq_true,decide_eq_true_eq] at hq
  obtain ⟨⟨⟨hr,hc⟩,hi⟩,he0⟩:=hq
  have hlat:Latin (q s):=
    ⟨fun x _ _=>hr x _ _,fun y _ _=>hc y _ _,hi⟩
  simp only [dataOK,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hd,hsize⟩,hcheck⟩:=he
  have hn:=projects_nodup (show (data s).length < 256 by omega) hcheck
  have heq:∀ p,E s p→Edge (q s) p:=by
    intro p ep
    exact ⟨ep.2,fun h=>he0 _ (h ▸ ep.1:holes s (p 0) (p 0))⟩
  refine ⟨hlat,heq,?_,?_,?_⟩
  · rw [← data_rel,card_rel _ hn]
    exact hsize
  · intro p et en
    have ho:¬holes s (p 0) (p 1):=fun h=>en ⟨h,et.1⟩
    have hact:p ∈ active s:=by
      simp only [active,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,
        List.mem_filter,decide_eq_true_eq]
      exact ⟨p 0,p 1,⟨et.2,ho⟩,point_eq p et.1⟩
    rw [← List.zipIdx_map_fst 0 (active s)] at hact
    obtain ⟨⟨v,u⟩,hz,hv⟩:=List.mem_map.mp hact
    change v=p at hv
    subst v
    have htest:=List.all_eq_true.mp hp (p,u) hz
    rw [← data_rel] at en ⊢
    exact ⟨_,pin_sound hn hd en htest⟩
  · intro x hx t hbad
    rw [← data_rel] at heq ⊢
    exact ⟨_,move_sound hn hd hlat heq ((of_decide_eq_true hm) x hx t hbad)⟩
end PC
-- BEGIN pos
set_option maxHeartbeats 8000000 in
lemma pos_5:BlockOK (q 5) (E 5):=
  PC.sound 5 19 14
    0x79078385c81342094ddd8ed81c47130ce32b7c2bd30626f0c49a32a545f0c0359f21dec05f50d52d8c827
    0xf6bbde03af00000001be4677302037f188da4500010e5c6e0291
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
lemma pos_7:BlockOK (q 7) (E 7):=
  PC.sound 7 28 25
    0x9f33770590a29005fe07105567c0c89762095749e0499dab00511d9032842d0e74a1d048c5a20a4ca1903ca38527b7c190e2d3ae21c417e088c3e80501e97094d8f90279c6b0cb2d2704fa960045b12678096102a01a891e2c4300b0cf660763349878cf3f0e7124901478ad2e0540e94c156622a3da504b7e57
    0x121f0415c7e703171383bba5cefb21a0914ad061961c0b707c51c824092aa659aa8b07c0edc1ba7c006814607b3a28073d330cd71a3f2a7f1203ad03997966168ce
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
lemma pos_8:BlockOK (q 8) (E 8):=
  PC.sound 8 31 32
    0x7a7e789306678db0c3d57346fd0192c26eba2387627c6602083aba025263dc54f5d3b01c96cd203c2db44372c3748443f7ec0a6baf420e42b5ec5744bc08847de71841fcaac2a270ea812726d9013026a1059c4ba3036664561ca621086f3839c031dec63098acadc002e5f242b604de0ffce3e4181159f4341004b405263789088e19914476d96119ad3f0ac84a48095ec828140b3e08095fe9fc007c30c0c089df814fa4a0e51bd2bd071a9efe748d5d5f
    0xa3c9ca014ff4e30013f87301e280d3025074e3001df573014fa4940098804005a2cc3305ed9387164f30151261002300ecc1f81dc08feb256720238f793df105634c1d03a2b033028f667f0034749b0b69b5a30051ec4e03f901fd07687123
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
lemma pos_9:BlockOK (q 9) (E 9):=
  PC.sound 9 36 32
    0x25077c0f17b321500d68516d0204b67ec0abbcbe0e097423d74041ac7bd9080f9685c00ecaafe308a9d88a8040e887fe14e3a9be801105a7982d939ccd5850422c1925f3868bd16c9b17bd07d48a0d507dffb7df0652b59be004cf0afe01371383c0043d6742013858e0a00441d8c708014e4ac00cd2e4fa0520ec5dc0aa2165810a53a15ee18aeec4190902db7041516bdff60ba17f29d0ec7d64a813cc2876c0630c14a819e549a361eeff905609113ed552f10000250722d444801448cdd422e381aec032b10f8004faf4f061eab885a1149ed3620dedc0a75908270e4581370dfab10d9b835b027a500f8f36f9613a80136f35ce148c387bb0ff0a1d93011c89770
    0x98d180f0394c28f2a1b0bab028840ef0916cfeb0db31b3b052b36c7041f02bb00abafb22a8c700f20e2eac7a90b4ec805bc197f0d17be5b075d78cd0507261f0e1f47ab0b629b32021607e30f8c0ac7025ec1eb0293f887022116071f6da9c8021d572b09b2baeb6c92a938
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
lemma pos_10:BlockOK (q 10) (E 10):=
  PC.sound 10 41 37
    0x63f4039003682335d0c03d89b33b400a49a85010211751b7f016cf55790c1ac3edab42000a0465fa05c558440c01f549f03a800274d36c40c1b59daf80250fa0768805e2a62160001e064c220030f6e07a00c2b96399800c9df0b280272ab9444002a51aaf9002043358100f2d2f79e009c6c57f40137a8ca480012750682b067b48aa9201c9b8af67209c02cc43903433a05d1803abe36ee8112db11bba1e3cf8370801d4c53368007fbfa93b8b2e9b627140059e0535e07bc99cc9183b3f07f6cc05d5341aa60477306218042109c5080005e916fc8009bae81720166a5cb5e015261c80cc785aaacbe0038c94130c019a89789000192802910028226e324682bda6be603e3a813ec09db90f4b1811360cb1200dd50103420145bfc5e9242dfbbe78824ff67a18c03fc4418c60e75efb5c402c30db688016ccbe8d8c06052b97f0051c4dca7603ed63ec0c00513cc0318083f2af4240d5db460f20044830a70b94e7899dfc13559471280136bf7d480272711b8900e773958900c74b2cda202d80ef5e4
    0xd4d1d066053ab2a43a66b106d98dd3c4650c0b1c123663b8c0d93323f0f06598f77a8ea0c483f13ca60e4593df3084f4ced18d9178a0cc04d7ffd260a6df2c231bd8912f187e879650c7e14afee60158acfa317b5d7da183747ffe8c2ec83a25610b9d84430fb2d43d18a5994860c355c3a1062774a192348183b05591f8780fcc08852732647e5442eb
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
lemma pos_11:BlockOK (q 11) (E 11):=
  PC.sound 11 45 42
    0x1db1ccb26c27f5d5625c10c2b6fa00c30086b89f97500857beec8a012326c70269002919a7c000f45bb84bd50214c8b2e48219780976f24106b7c9a5ca015099711590014ebfc12cc6c6d01e2b4002c94627334810562ca7818128db28718401347d06b811850d2f27820572470a8614066dbf83b0217d555ecf040597881a25484ba345f6bdc392da0c14c20759d390169023dfbd29131bd6d8f15614710e27c74c2637fc9d9200143bd256016557b7055c9a82f7845074ea023550c216614e8619f296819fcdd4dd9829b67eae3e82fd07692f1406f55277430177a73b504840685343b93c04ef89cf0510a793b791710407084d395830904a3b722100abe9b4e61c79bdf35d33e5630189f5041b6515d5f307291356c8504dae29088283d6a477b55027e4c4f71cc1713636874004b940aa8b493ef77268c04519b7b17f2c11f6cdf770410e47cd776d8070526ba72472d3bbdd6c0057c823bd1a0e546ed7a2483ba98814f798ee1ace516219efc41d17405c4c44d72a80a2568818d81363831af1009b14e2242125bbab4dac284d8e4f479180de254a89d202bfa3f0ac60035d4e349001b5c692b8a4092522ed8c030d3f69858d0585ce7bb3f07a7daacedb82801ad2a8880ec9ebe0bc904634e9fed68019dbbbb60ec08684f1e861d6e79069c800fd8a41c5e0059b2c23ee8f004e39f8343dc7742bda0
    0x3e004296b0005f738bdc654bccb6e70bdc8bfb4bc0f1ac6a2cf0992b5eed8c012fd59fe703d65978b3c28edd7bb6307c0b05c06c27319cc44f0684830e4fc985d87de6b06de1c9160c1476e4a36302c9fb3d8bc252ff6423b0215143a7ec0dec86f00f030334c293c1aee266cd70122313936c3427fafdb7e54316eeb5c0ad9ea659b01e23618c2c1635f26d87032bdf58e3c052af481670166d34092c8fb1bd22db0098fde0c5c0cdb058bb3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
lemma pos_12:BlockOK (q 12) (E 12):=
  PC.sound 12 47 42
    0xb1c17189100ebbfc7f2a001dd08736e0007cbbac3de8005fead05a4000321255ab9400c9a3aa82a00927cc9babd0127d6b962d8002df74e3520011615ee224004a0afe285b0002297be769009c9734def06c6a99856f6074289163f3d002de3b43a5a014cfd489c60001712af706c003a788e5688003fc8fbdb9029d871a01e401ecdb879184009e10d2cbc011c01829b203a4cd64647706ea9e237e2600e34f51d01004aa9144bace06f0539218da0296de46a0a4005535e0dc80008e0e0b1820015c18008f400574aa89f34042119962b4002d1b6f4a89007097e58eda0091d9dae6a400cce1d4cae8012b8fa84e50020d32423423a5b2e4d7c8041b1189d28402fcc7584560048f742e765402909d367cac07c05aa1fe4804203f400320a939b1cb3b003921bea37282fcb74ae594051051ccb280096c87149e4000b16db7a6e414410547c08003b0c605091010e042a79e801ece7be4968930b73a65dc076ab131c3201807ae27bde004fca0e838ccd3f2837b897013a8f4596a8005bffdb62343cd11e77b9e001c92129e0500f4545a8e2201131e8f336004b64006b4400b0adf8366c0025f2676a630076100b47a612d9a29a688001cfd98145100b2a469eab00b89f32ba8a005eca57cbfc801895285be402ce135e0ba100052fc984d4008ecb9e75280135b800f20f1747bb4c1f80126bf21df6002adb96f904008d75152d82800ed590eb0a2453d80f427a000f230c21a000f70aa87bc0035237de4dd01bd0f858b6200c64b04f2c8040455dadf0032d43f14fa1001948a60e30387c143c2b6016f1c9d0d5001cfd98be87a01be7121b3ca70c6b227fb705360bcc51530f281b4412a700c2e871cf38058a225f3ac031cb5918df20148911faa4a
    0x184060a288c1d30513ddb534901eaf7860907985ab659aa5f674c2bb5842c1843989198f0c7082471ea302deb18f31826a2066c93661cfe73b8c417a8e15860d293b8de4f83951ffa732ddad7206a19403dc2a7b03a3970a08c0a115779ae0c921154f4c0e8e48ea0b1422641dd78224e6c91ab0b1516d83cccc2272625e0d71ef3090c03a3972a1301df04ae34c42aaa3329b15cfa959eec13bd9290100f474f2478c0e8f50ddc30ed7a304eb01796590813447655c6a6c2e0de72c5a
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
lemma pos_13:BlockOK (q 13) (E 13):=
  PC.sound 13 50 48
    0x2238e8fa94082ebcb38d2ee206c041439644c001efd85acea01ead29f7927c02761d93999363dcf3622cfa802df1f4b6a0a05c76a19a96481f1b1ffdd192097304f232f682e955b45645209fd2ef464748037a9f53524b13ff47129f149e116d5f6d1920233608fa940808170c1b4c500bab008f576481ebf19261a5a0f251c416bfa9259ea3560b7202bba431779240ab871de6c520b21be18e102800f719c6130243691d261b14826816f45645208e13e71a5f880dc8675e9fe202fe695fcb9802883860208db0b793d408926ca19537cb7de2217f1fa93114859660ddd045205ad791e9315c017e99ef530203ed433b910b40f53d2d650987c70fa374c9680163f851ec2d0399912e6102c8f43b2eb4c9b0bc83b516914bf270df4b6bca00b23360ecc14436135685c53017fd15cb992c84e400e0359227c87c1e5af2806e2f445a7e2010ac5656249424d837bbc9571ed5b42699228524e4d14cc5200bfe054d61a8607d6fbdd1ea0ad36c19a5f880f62b75a50da09778a5eba22c1b984071d24b00b6f9ccc0c0887e0527c166201e9224b6a1a805aee093006a003cb6f955c88059c7397a190005b6bc6cb9811a8ccb8904ab01b98280b992caa5b0814e48f003fbd8ff91481f7d1baae49808322e61798a421e0e7ca732ac1e659a20d1481637f386aee2052db6e3c2440322cda8aa65b0761b41f002601f2d399664521c1abc8b4b23c084de7d1bb184730cde855148041b4ac5e5e25ef00c5680604001f97ecc8cb00bf6547791486e828dee4faa000bcbb8a232c02fe17d5e4520a5c7139d2f284d86c88278c9001e01067612c178ca7bdcc980019de383e4084232b914b8920117cc11be23c00eed67575024a313cb3494082b23e71ce20a01559b6c4eb80084d97d7e2080800b7db285680751e014c38011e8a1657e94c782e9eee1ea5c82c76f0d9d2814112a4c6e19001db038090a0766fc19ef78101281b6136588099f9a6412500723b6cae7b481f97e67ff440049f1c073df88a5bf2aa3bb8208c6503c34d4c079a1d96045a078f92581f50c0e5773508fe205a1693fdf94403d0ab60677205f059057fe28042cc07193b1a00f2771a180c0582efd2542613fdac65bf2980874d39cedf801c9113e0dee00f659c27e92b0a3cd30e6e1a4d72cc1321b06
    0x3614dca88db900a683ba4933574a50ad4130e3cdd7e889b048777106463050799d4ba3302d4fac9adeb129562bac89b05454d17803339d7f349091302539343a19309cda1310e131cb586b848530482e77f1e6307754d85ddb3395bbea3049b00990504e85b1e24d457fc4f97b50e8559131ca0d51fdc9b021c5130adb302f8fcea8beb1b2bb85ad1d30e54ace7f823055a8c5eecdb0241497f2e63028125411d3315d46b85640b555db4f9911307758c05ddb39a83750ac91314ac79bd48cb03bac6041db30bb7a5534c531cde405dd4530539c0fdca1338fd9d24848b429a30cad7d300874ca32593
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
-- END pos
end A080572.Pivot

-- Parallel propagation and bit-packed binary refutations.
namespace A080572.Pivot
namespace Ref
variable {n:ℕ} {M:Square n} {u v g:ℕ}
def at3 (i j k:Fin n):=4096*i.val+64*j.val+k.val
def spread (d v:ℕ):ℕ→ℕ
  | 0=>v
  | k+1=>let x:=spread d v k; x ||| (x <<< (2^k*d))
def near (v d:ℕ):=
  let x:=spread d v 5
  (x <<< d) ||| (x >>> (32*d))
def halo (v:ℕ):=near v 1 ||| near v 64 ||| near v 4096
def cut (v b:ℕ):=v ^^^ (v &&& b)
lemma spread_spec (d v k p:ℕ) :
    (spread d v k).testBit p=true ↔
    ∃ q t,v.testBit q=true∧t < 2^k∧q+t*d=p:=by
  induction k generalizing p with
  | zero=>
    simp only [spread,pow_zero,Nat.lt_one_iff]
    exact ⟨fun h=> ⟨p,0,h,rfl,by simp⟩,
      by rintro ⟨q,_,h,rfl,rfl⟩; simpa using h⟩
  | succ k ih=>
    simp only [spread,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,ih,pow_succ]
    constructor
    · rintro (⟨q,t,h,b,e⟩|⟨b,q,t,h,c,e⟩)
      · exact ⟨q,t,h,by omega,e⟩
      · refine ⟨q,t+2^k,h,by omega,?_⟩
        rw [Nat.add_mul]
        omega
    · rintro ⟨q,t,h,b,rfl⟩
      by_cases c:t < 2^k
      · exact Or.inl ⟨q,t,h,c,rfl⟩
      obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt c)
      rw [Nat.add_mul]
      exact Or.inr ⟨by omega,q,s,h,by omega,by omega⟩
def Gap (d p q:ℕ):Prop:=
  ∃ t < 32,q+t*d+d=p∨q+t*d=32*d+p
lemma near_spec (v d p:ℕ) :
    (near v d).testBit p=true↔∃ q,v.testBit q=true∧Gap d p q:=by
  simp only [near,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,spread_spec]
  change (_∧∃ q t,_∧t < 32∧_)∨(∃ q t,_∧t < 32∧_)↔_
  constructor
  · rintro (⟨b,q,t,h,c,e⟩|⟨q,t,h,c,e⟩)
    · exact ⟨q,h,t,c,Or.inl (by omega)⟩
    · exact ⟨q,h,t,c,Or.inr e⟩
  · rintro ⟨q,h,t,c,e|e⟩
    · exact Or.inl ⟨by omega,q,t,h,c,by omega⟩
    · exact Or.inr ⟨q,t,h,c,e⟩
lemma cut_spec (v b p:ℕ) :
    (cut v b).testBit p=true↔v.testBit p=true∧¬ b.testBit p=true:=by
  rw [cut,Nat.testBit_xor,Nat.testBit_and]
  cases v.testBit p <;> cases b.testBit p <;> decide
lemma one_spec (p q:ℕ):(1 <<< p:ℕ).testBit q=true↔p=q:=by
  simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]
def HasBit (M:Square n) (p:ℕ):= ∃ i j,at3 i j (M i j)=p
def Inside (M:Square n) (v:ℕ):= ∀ i j,v.testBit (at3 i j (M i j))=true
def Chosen (M:Square n) (v:ℕ):= ∀ p,v.testBit p=true→HasBit M p
def Valid (n v:ℕ):= ∀ p,v.testBit p=true→∃ i j k:Fin n,at3 i j k=p
lemma kill (hn:n≤31) (h:IsLatin M) (hv:Inside M v) (hu:Chosen M u) :
    Inside M (cut v (halo u)):=by
  intro x y
  refine (cut_spec ..).mpr ⟨hv x y,?_⟩
  simp only [halo,Nat.testBit_or,Bool.or_eq_true,near_spec]
  rintro ((⟨p,hp,e⟩|⟨p,hp,e⟩)|⟨p,hp,e⟩) <;>
    obtain ⟨i,j,rfl⟩:=hu p hp <;> obtain ⟨t,ht,he⟩:=e <;> unfold at3 at he
  · have a:i=x:=by omega
    have b:j=y:=by omega
    subst i; subst j
    omega
  · have e:i=x:=by omega
    subst i
    have b:j=y:= (h.1 x).1 (by omega)
    subst j
    omega
  · have e:j=y:=by omega
    subst j
    have a:i=x:= (h.2 y).1 (by dsimp; omega)
    subst i
    omega
def locked (g v:ℕ):=cut g (near v 1 &&& near v 64 &&& near v 4096)
lemma force (hn:n≤31) (h:IsLatin M) (hv:Inside M v) (hg:Valid n g) :
    Chosen M (locked g v):=by
  intro p hp
  obtain ⟨hbit,no⟩:= (cut_spec ..).mp hp
  obtain ⟨i,j,k,rfl⟩:=hg p hbit
  by_cases e:M i j=k
  · exact ⟨i,j,by rw [e]⟩
  exfalso
  apply no
  simp only [Nat.testBit_and,Bool.and_eq_true,near_spec]
  obtain ⟨y,hy⟩:= (h.1 i).2 k
  obtain ⟨x,hx⟩:= (h.2 j).2 k
  change M x j=k at hx
  have nx:x≠i:=by rintro rfl; contradiction
  have ny:y≠j:=by rintro rfl; contradiction
  refine ⟨⟨⟨_,hv i j,?_⟩,⟨_,hv i y,?_⟩⟩,⟨_,hv x j,?_⟩⟩
  · unfold Gap at3
    rcases lt_or_gt_of_ne e with a|a
    · exact ⟨k.val-(M i j).val-1,by omega,Or.inl (by omega)⟩
    · exact ⟨32+k.val-(M i j).val,by omega,Or.inr (by omega)⟩
  · rw [hy]
    unfold Gap at3
    rcases lt_or_gt_of_ne ny with a|a
    · exact ⟨j.val-y.val-1,by omega,Or.inl (by omega)⟩
    · exact ⟨32+j.val-y.val,by omega,Or.inr (by omega)⟩
  · rw [hx]
    unfold Gap at3
    rcases lt_or_gt_of_ne nx with a|a
    · exact ⟨i.val-x.val-1,by omega,Or.inl (by omega)⟩
    · exact ⟨32+i.val-x.val,by omega,Or.inr (by omega)⟩
def shrink (g:ℕ):ℕ→ℕ→ℕ
  | 0,v=>v
  | a+1,v=>shrink g a (cut v (halo (locked g v)))
lemma shrink_ok (hn:n≤31) (h:IsLatin M) (hg:Valid n g)
    (hv:Inside M v) (a:ℕ):Inside M (shrink g a v):=by
  induction a generalizing v with
  | zero=>exact hv
  | succ a ih=>exact ih (kill hn h hv (force hn h hv hg))
def replay (g goal:ℕ):ℕ→ℕ→ℕ→ℕ
  | 0,_,_=>0
  | k+1,w,v=>
    let s:=shrink g (w % 64) v
    if w % 128 < 64 then
      if (s ||| goal) == goal then w >>> 7 else 0
    else
      let b:=1 <<< ((w >>> 7) % 131072)
      let u:=replay g goal k (w  >>> 24) (cut s (halo b))
      if u == 0 then 0 else replay g goal k u (cut s b)
lemma replay_ok (hn:n≤31) (h:IsLatin M) (hg:Valid n g)
    (hv:Inside M v) (w k:ℕ) (ok:replay g u k w v≠0):Inside M u:=by
  induction k generalizing v w with
  | zero=>exact (ok rfl).elim
  | succ k ih=>
    have d:=shrink_ok hn h hg hv (w % 64)
    rw [replay] at ok
    dsimp only at ok
    split at ok
    · split at ok
      · rename_i eq
        intro x y
        have e:=congrArg (fun a:ℕ=>a.testBit (at3 x y (M x y))) (eq_of_beq eq)
        simpa [d x y] using e.symm
      · contradiction
    · split at ok
      · contradiction
      rename_i ne
      simp only [beq_iff_eq] at ne
      by_cases z:HasBit M ((w >>> 7) % 131072)
      · apply ih _ _ ne
        exact kill hn h d (fun a ha=> (one_spec _ _).mp ha ▸ z)
      · apply ih _ _ ok
        intro i j
        apply (cut_spec ..).mpr
        exact ⟨d i j,fun hp=>z ⟨i,j,((one_spec ..).mp hp).symm⟩⟩
def gather (f:Fin n→ℕ):=
  (List.finRange n).foldr (fun i a=>f i ||| a) 0
lemma gathered (f:Fin n→ℕ) (p:ℕ) :
    (gather f).testBit p=true↔∃ i,(f i).testBit p=true:=by
  have aux (xs:List (Fin n)) :
      (xs.foldr (fun i a=>f i ||| a) 0).testBit p=true ↔
        ∃ i ∈ xs,(f i).testBit p=true:=by
    induction xs <;> simp_all [or_and_right,exists_or]
  simp [gather,aux]
def grid (n:ℕ):=gather fun i:Fin n=>gather fun j:Fin n=>
  (2^n-1) <<< (4096*i.val+64*j.val)
lemma grid_spec (n p:ℕ) :
    (grid n).testBit p=true↔∃ i j k:Fin n,at3 i j k=p:=by
  simp only [grid,gathered,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq,at3]
  constructor
  · rintro ⟨i,j,a,b⟩
    exact ⟨i,j,⟨_,b⟩,by dsimp; omega⟩
  · rintro ⟨i,j,k,rfl⟩
    exact ⟨i,j,by omega,by omega⟩
def table (L:Square n) (keep:Fin n→Fin n→Bool):=
  gather fun i=>gather fun j=>if keep i j then 1 <<< at3 i j (L i j) else 0
lemma table_sub (L:Square n) (f:Fin n→Fin n→Bool)
    (hf:∀ i j,f i j=true→M i j=L i j):Chosen M (table L f):=by
  intro p hp
  simp only [table,gathered] at hp
  obtain ⟨i,j,e⟩:=hp
  split at e
  · rename_i h
    exact ⟨i,j,by rw [hf i j h]; exact (one_spec ..).mp e⟩
  · simp at e
def clue (s:ℕ) (i j:Fin (s+2)):Bool:=
  if i.val == s+1 then j.val == s+1 else
  j.val < s+1 && i.val != j.val &&
    ((eCode s >>> (i.val*(s+1)+j.val)) % 2 != 1)
lemma clue_sound (s:ℕ) (i j:Fin (s+2)) :
    clue s i j=true→ given s i j:=by
  induction i using Fin.lastCases with
  | last=>simp [clue,given,Fin.ext_iff]
  | cast i=>
    induction j using Fin.lastCases with
    | last=>simp [clue,given,Nat.ne_of_lt i.isLt]
    | cast j=>
      simp [clue,given,holes,Nat.ne_of_lt i.isLt,j.isLt,Fin.ext_iff]
def run (L:Square n) (keep:Fin n→Fin n→Bool) (k w:ℕ):=
  let g:=grid n
  replay g (table L (fun _ _=>true)) k w (cut g (halo (table L keep)))
lemma correct (L:Square n) (keep:Fin n→Fin n→Bool) (k w:ℕ)
    (hs:n≤31) (hc:run L keep k w≠0) (N:Square n)
    (h:IsLatin N) (hn:∀ i j,keep i j=true→N i j=L i j):N=L:=by
  have inc:Inside N (grid n):=fun i j=> (grid_spec _ _).mpr ⟨i,j,N i j,rfl⟩
  have sub:=table_sub L keep hn
  have ok:=replay_ok (M:=N) (g:=grid n) hs h
    (fun p=> (grid_spec _ p).mp) (kill hs h inc sub) w k hc
  have out:=table_sub (M:=L) L (fun _ _=>true) (fun _ _ _=>rfl)
  apply Matrix.ext
  intro i j
  obtain ⟨x,y,e⟩:=out _ (ok i j)
  unfold at3 at e
  have a:x=i:=by omega
  have b:y=j:=by omega
  subst x
  subst y
  omega
lemma checked (s k w:ℕ) (hs:s≤29)
    (hc:run (extQ s) (clue s) k w≠0):UniqueAt s:=
  fun N h hn=>correct _ _ _ _ (by omega) hc N h (fun i j e=>hn i j (clue_sound s i j e))
end Ref
namespace Extra
variable {n:ℕ}
def addr (i j:Fin n):ℕ:=i.val * n+j.val
def clue (T:ℕ) (i j:Fin n):Prop:=T.testBit (addr i j)=true
def clues (n T:ℕ):Finset (Fin n × Fin n):=
  Finset.univ.filter fun p=>T.testBit (addr p.1 p.2)=true
def sq (n:ℕ) [NeZero n] (L:ℕ):Square n:=Matrix.of fun i j=>
  ⟨((L >>> (5 * addr i j)) % 32) % n,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
lemma verified (L:Square n) (T k w:ℕ) (hs:n≤31)
    (hc:Ref.run L (fun i j=>T.testBit (addr i j)) k w≠0):Determines L (clues n T):=by
  intro N h hn
  exact Ref.correct _ _ _ _ hs hc N h (fun i j e=>hn (i,j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
-- BEGIN ref
def l25:=0x13089405a0c32a4e4bd9907cab86c5d44d10229c8b30c0a0b9af9ded2ab211c2c8e2a8264092301ecfbe230a4aac6cc0b2b066484e41214fc3653a5ed1ac1c74003150d2411965ade14b371373d9221d261342352d05052727e196bc1d58a92601c5722d0508d90ab68e9c7127d823524882c00759858752359b1f2bd9a50110b488ef504668b276955aea62f0314e30816a4c882436b1731f0a4ed8ba1413a460114d822e71b5617735f4930461ad043942055932a618e8be176cea312c862a80809d35849d76e22cb4e8f745b0655f6be253a0022190a63a12a5d654be2d36360e7c462080a44a0e65a98fbb612ad271b61c4280221a9663a1309e2547b63675597080a4188e65a928bbacfad1988b67280864280284a9663d31374a366c2ecabca4188205a928399acac5d0c4a937dec63a12a58022190afbc676c52b2641cd4a0e65a862080a4c56569de2f751b0629663a124280221d9afc5e70732b1a48e65a928080a418a56851ac74eafbc7084a9663886428031832af74af8b51b35a928398a418820
def c25:=0x1fffd67fffbb37ffeb5ffff5affffdc3fffdbb7fffd9fffea63fffd70fffdf2ffec003fffbebffffa1fe07f0e3effc1d93f8d9fbfccbedffe5daff9c0010c270bc303590c365ccc33fb5e79eca9e7
def l27:=0xd60d6249148384a033a12aea6fb4697ce07a51587584444a0c0cbe30b3695bcb137048f428c72a56203070ab6d376a92be7115019348c4b394c12224d83a98b4735d5dec18451200ea315684bf576e653c55d6a40c55a83540860624e4bbb2f8c31ab4e926950249c2e3006a22d8d9d3578e6187d6d21290102cd46248719671b671a95ded83aa03988b4153908d82562f3955ed753518590b200c21b0b73a921d65f87522d85a559a4c538d8a0111210571c56f0b39edccf545a4e3280243311650ab4d465784dd87b724101882a46152cd83da4ea3eb7cce0d8e8e14988a6216200cb0a5b136e6b2d45cfbdab48e350bb9af9e6422848048d4b618e8be33ab52b08ca6f6b82049444619071ad4ecc24fbb678d46b6a2c4a1a500614273130e8be0d956d3a67575046c59c82024a835616735faccb178d26861c462a824581239b5d89423a7d2d7ae52642d8a3802410cbab4e998df157424f69d020142b20ccc52637966b6c3e906ba7a29009188cb629013c1f56e9d38df38a4ac01ac24325072a982ccf17a4ace8574d8bcca2202011d235958fa6ad3c664d8ba17a8d653a98849804106516c2f9a5a6fae9d821d8640c25509205d257aba6f6ead9c422c499475946240480
def c27:=0x1ffff96ffff769ffff95afffe717ffffb67fffb95fffedf8ffff297fffdfebfff7f1fffff7affec001fffb3abfffbfc8377fc000000017b4df6f751cf9ee737eb5acf1f66fcf5efaa9f6575b4fc9f5ebfb5d7dfcef3bbcfddfd6fbb
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma unique25:Determines (sq 25 l25) (clues 25 c25):=
  verified (sq 25 l25) c25 16 0x10a2d66b11431583e1892a2ac30c538e8624510e423296520841044d08a55579622829d145d4a461040d31d08b700c841c34c76236096210513700c882642230c5d484a1109869c4c086c12340d082182b49621070981188931d086181e04621cc34e089800841095291841e811f083848829440f42508426003108203c08c4590ea41b067c30a15a0af28248752287c12c4117810d841ec51f045d033e1079808c2a869420c16212f103bc162088782a410f810d821e8231083d023e15835208a12d057861035023e106682bc598e8411300109120d18572d882145dc03216033e0840f10d2881e84a10c4487521079808c1101e21312241a3042e033e10cb96742a86bc2 (by decide) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma unique27:Determines (sq 27 l27) (clues 27 c27):=
  verified (sq 27 l27) c27 26 0x8710408a8a152193104182021870e50838e0185822d631104405886b430ba1d7861262ad044e0a361097107c114e256821025096a3dcb5a08cc0ab421b2011821026885a414b04c426847c10a26c0a9128125043877107c113709a860f412d041e885a109a18ac1119156821ac0a9043b895a10969674110d08f821f02ad0c407c84cc210e20f89201185509884184c4442109a12b4112e2168223051b0c304d0ab441793198426a331083dc26a085c90b4113828d822e222d083e055a1d815a24074e0880b91558d81d682101d095a2877089c3196056870016822c4cc96620bc146c1116056822b02ad0435c2660869847c10ce0938212a1310426075a148b5a08713a097862e03a70438b8049c21191558419a09f0454c23e148b5a08b1122d7913156822ea12908886a00941884d410d81d682102e886a48fa12b41176098823302ad085c074e089c04743900b437046c1102aa3a10c74024e084712b410d7099842a40230464005a0886967410e19e6331245ad082835a8d450c84d98a24a79d0451d05a0875aed42107556841c669f04510d5a08b5a67c114b512841440cd3e28a22aa420c94918225282d1082d44a18583608e5aecc30a1967a30830cd3e108224bc2129414821852945628d65a08e3a0b411431471b0d6bb30440751eac35ae8c45aac4a0b5098881f442d1ac2b10454c55a088c0eb43a02b41121b26331c45426218513808d862a80251245ad0456075a1080993168f6054821280ad0ae2ad04285800b420b91558631c61b0873413e0890d43158c1ea3ad09a5ad042069887c7a84a410e35a59d0b011b04305886b431b4315841e62ad083e854e08980e9c10d51d6822e2135084389520897046c10c1e01270b02ad0a402d04487d04bc21332908622a131044c445a085a18ac211729a8419c4a9084c8046089800b411351d68419a09f0ee5ad0470b900b42c0eb41162b22ad103b4b5a08ba02b41135094822dc4b504348b5a086c0eb427049c10a12222d08348b5e107c8aac1178156821ea1290444c55a10c6827c3a049410c2222210c3e4c5a20b916bc2b8ab44b10b4d100301869085821849c80a28440824218018588b300822442cc0210930e0c23845c0 (by decide) (by decide +kernel)
end Extra
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma unique_5:UniqueAt 5:=
  Ref.checked 5 3 0x21420420e288000040 (by decide) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma unique_7:UniqueAt 7:=
  Ref.checked 7 5 0x22030441628a0000430e3028a1803c240a040000041206440 (by decide) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma unique_8:UniqueAt 8:=
  Ref.checked 8 8 0x1142848820a19442210a14242870883c410a0420e3181804182861c31861a20848e24300644028844000c3c0 (by decide) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma unique_9:UniqueAt 9:=
  Ref.checked 9 11 0x8618243070c14209510000100238b0943070001070021850838620a0c4081021851028890620838c0434004c30e2405110c38c30e18912308484718086204080c2425110841150061090102850c3871045430c143092105412024c21842430e242881842423905413880c240a14018a34028a2c2101c48510c3c238e3c32105430000403003c00041c03864c0 (by decide) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma unique_10:UniqueAt 10:=
  Ref.checked 10 9 0x11c242040121c20a41048aa28a8482c8861c487180243841d418b0c70c42e02890a01842a1070818810d14820918506102860a1805c31900403085402082400000434045c140e24038e3c0 (by decide) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma unique_11:UniqueAt 11:=
  Ref.checked 11 12 0x10e206041210468a00008624290c2a18a101000010983830d60050841050061870020150c4850a43038a30611304248914588106283841d06050041050c00010838b161c20548604300004248e3c11826401861c33983c21c202841063891983431861c40c146187142800022289321870810418e1082090c38c30e1850c100a882050402a20b162543010c60990581810061870000010c88912282873806430805406044c00000400820c2141c50000209c71e10c226207162428402a28000210a0c1028042632032e18000228b48e3c33983c058014160a4c028a2c021054008a2405083c0 (by decide) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma unique_12:UniqueAt 12:=
  Ref.checked 12 18 0x10c20414c1a1a472a1080c100185105a472a01c71e1880820038b0851cb22134a2a1860a143000023060e1029403620400614211a0400000422161c058064348a1c340a6c028a2c03181c41a20508182848f0a14288a0210b40a54000e2c568a1c12161c41418588a02190b0e19cd1e01010a10452e02c91a08cc2a01cb220145162060e283841921440c114d80910180814a80514586204054063c4105209803242861c3881224648508a28b0522030102950ce5910c4860814a41310510b0e10819214228a2c240a54368e54038e3c1122038b0e10294a223a093200c90a01451611cb22010b0e10400218a10243050a20240108038b0c661508a60d00e38f00a28b0c287080243141c661508408102c3041804c310120084114b80b28180a28a8072c8846046805306842420b0c24208309249308229b0024010d04990141190c50810305870820020d14208311a58100a60d00e59100a28b002401085840c1c3842906c614114b8240820300c08900a28b00230f0885870c5060c280685105b061610820a18480218d0c104060e2050a39a2c201a3402983414880c121a0c220e6c028a2c32161c3181030041a48b21a24710242050e1c6493103041061a8a3602841e02093201cc121b0b2e01451620e142c30b0c1d408d04231b00a60d00a28b0c80a10520988245891924c429834358064028a2c269214110414010c64111a0400900403964405940c020214030c3400000406186401885c0 (by decide) (by decide +kernel)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma unique_13:UniqueAt 13:=
  Ref.checked 13 16 0x448a0c1430003a18052e18462a1867044420c2281802082841020462a2071842c4161438000218908c545162023150c4080a1830c21618820a180002230726128d360a8b02030806020d1202031e1861818308e0610a4063c01162440e1c20472212031e214e1a08c21618710104186298393142071041470a102071020828420201b044703018403014515106060a19a51d0823150830a48614330c3400806c338c2416886413087423182c4081439881e1850000443182c3101c28410621032a2040a118a88100001083b4a0a10b18d282842471c43618610285890e14208310819508000105218500070500029701a50500c40f01018f0545810441050c205000748141c587082041050c58a12230182b38182104180c2c280808d80b08880834482b20a862460b0e1428c23a28800a5c210a2cb84000084538386203870c2441050ca08d04208308e38f0dc39101858501611104c40f0820c163040b0a51458050468434618701469304201b084890e104886228186000080524082a2c086287071211c8841cc40f00c21700a50f0c28909c4420c2028402a18c03a18b121830c51618600074308e443141c28a18074200004001c14158474010414000a5c04046c3122838416208286620780b30186342071281c58a1050f60e4c151c04300a5c029204000004109c6c14104430e1060912000086a28a80620784244000023870a1830600a5c33085c31842c43103c46186411041415980c37020c06821c02823406161404063c01162400183c05186c0 (by decide) (by decide +kernel)
-- END ref
end A080572.Pivot

-- For 25 and 27 decode branch bits,then validate the resulting squares.
namespace A080572.Pivot.Extra
open Ref
variable {n:ℕ}
def build (g goal:ℕ):ℕ→ℕ→ℕ→ℕ
  | 0,_,_=>0
  | k+1,w,v=>
    let h:=locked g v
    let u:=cut v (halo h)
    if u != v then build g goal k w u else
    let d:=near (cut goal v) 1
    let r:=cut v h &&& d
    if r == 0 then v &&& (goal ||| d) else
    let a:=cut r (r-1)
    build g goal k (w >>> 1) (cut v (if w%2 == 0 then halo a else a))
def packet:ℕ→ℕ→ℕ
  | 0,w=> (w >>> 6) % (1 <<< (w%64))
  | j+1,w=>packet j (w >>> (6+w%64))
def checkPin (L:Square n) (T:ℕ) (W:List ℕ) (i j:Fin n):Bool:=
  let p:=1 <<< at3 i j (L i j)
  let g:=grid n
  let goal:=table L fun _ _=>true
  let given:=table L fun a b=>T.testBit (addr a b)
  let v:=build g goal 110 (packet j.val (W.getD i.val 0)) (cut (cut g (halo (cut given p))) p)
  v &&& g == v && g &&& (v ||| near v 1) == g && v &&& halo v == 0 &&
    v &&& given == cut given p
lemma complete {L:Square n} {T:ℕ} {W:List ℕ} {i j:Fin n} (hn:n≤31)
    (ht:T.testBit (addr i j)=true) (ok:checkPin L T W i j=true) :
    ∃ R:Square n,IsLatin R∧R≠L ∧
      ∀ a b,T.testBit (addr a b)=true→(a,b)≠(i,j)→R a b=L a b:=by
  unfold checkPin at ok
  extract_lets p g goal given v at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩:=ok
  have existsZ (a b:Fin n):∃ z:Fin n,v.testBit (at3 a b z)=true:=by
    let z:Fin n:= ⟨0,Nat.zero_lt_of_lt a.isLt⟩
    have e:g.testBit (at3 a b z)=true:= (grid_spec ..).mpr ⟨a,b,z,rfl⟩
    have eq:=congrArg (fun w:ℕ=>w.testBit (at3 a b z)) h₂
    simp only [Nat.testBit_and,Nat.testBit_or,e,Bool.true_and,Bool.or_eq_true,near_spec] at eq
    rcases eq with h|⟨q,h,⟨t,ht,hg⟩⟩
    · exact ⟨z,h⟩
    have hv:g.testBit q=true:=by
      have hh:=congrArg (fun w:ℕ=>w.testBit q) h₁
      simpa [h] using hh
    obtain ⟨x,y,s,rfl⟩:= (grid_spec ..).mp hv
    unfold at3 at hg
    have ha:x=a:=by omega
    have hb:y=b:=by omega
    exact ⟨s,by simpa [ha,hb] using h⟩
  let R:Square n:=Matrix.of fun a b=>Classical.choose (existsZ a b)
  have hv (a b:Fin n):v.testBit (at3 a b (R a b))=true:=
    Classical.choose_spec (existsZ a b)
  have excl (a b:Fin n):¬ (halo v).testBit (at3 a b (R a b))=true:=by
    intro h
    have hh:(v &&& halo v).testBit (at3 a b (R a b))=true:=by simp [hv,h]
    simp [h₃] at hh
  have shift {u d k:ℕ} {x y:Fin n} (neq:x≠y)
      (hx:v.testBit (u+d*x.val)=true) (hy:k=u+d*y.val) :
      (near v d).testBit k=true:=by
    rw [hy,near_spec]
    refine ⟨_,hx,?_⟩
    unfold Gap
    rcases lt_or_gt_of_ne neq with h|h
    · refine ⟨y.val-x.val-1,by omega,Or.inl ?_⟩
      have he:y.val=x.val+(y.val-x.val-1)+1:=by omega
      conv=>rhs; rw [he]
      ring
    · refine ⟨32+y.val-x.val,by omega,Or.inr ?_⟩
      have he:x.val+(32+y.val-x.val)=32+y.val:=by omega
      rw [Nat.add_assoc,Nat.mul_comm _ d,← Nat.mul_add,he]
      ring
  have diff (a b:Fin n) (z:Fin n) (h:v.testBit (at3 a b z)=true):R a b=z:=by
    by_contra ne
    have e:=shift (u:=4096*a.val+64*b.val) (k:=at3 a b (R a b)) (d:=1)
      (Ne.symm ne) (by simpa [at3] using h) (by simp [at3])
    exact excl a b (by simp [halo,e])
  have lat:IsLatin R:=by
    constructor
    · intro a
      apply Finite.injective_iff_bijective.mp
      intro x y hxy
      by_contra ne
      have hh:=shift (u:=4096*a.val+(R a y).val) (d:=64) (k:=at3 a y (R a y))
        ne (by simpa [at3,hxy,Nat.add_right_comm] using hv a x) (by unfold at3; omega)
      exact excl a y (by simp [halo,hh])
    · intro b
      apply Finite.injective_iff_bijective.mp
      intro x y hxy
      change R x b=R y b at hxy
      by_contra ne
      have hh:=shift (u:=64*b.val+(R y b).val) (d:=4096) (k:=at3 y b (R y b))
        ne (by rw [← hxy]; convert hv x b using 1; unfold at3; congr 1; omega)
        (by unfold at3; omega)
      exact excl y b (by simp [halo,hh])
  have ag (a b:Fin n) (ht':T.testBit (addr a b)=true) :
      v.testBit (at3 a b (L a b))=true↔at3 i j (L i j)≠at3 a b (L a b):=by
    have hh:given.testBit (at3 a b (L a b))=true:=
      (gathered ..).mpr ⟨a,(gathered ..).mpr ⟨b,by simp [ht']⟩⟩
    have e:=congrArg (fun w:ℕ=>w.testBit (at3 a b (L a b))) h₄
    have he:=congrArg (·=true) e
    simpa only [Nat.testBit_and,Bool.and_eq_true,hh,and_true,cut_spec,true_and,p,one_spec,
      eq_iff_iff] using he
  refine ⟨R,lat,?_,?_⟩
  · intro he
    have hw:=hv i j
    rw [he] at hw
    exact (ag i j ht).mp hw rfl
  · intro a b h ne
    apply diff _ _ _ ((ag a b h).mpr ?_)
    intro e
    unfold at3 at e
    exact ne (Prod.ext (show a=i by omega) (show b=j by omega))
def Row (L:Square n) (T P:ℕ) (W:List ℕ) (i:Fin n):Bool:=
  decide (∀ j,P.testBit (addr i j)=true →
    T.testBit (addr i j)=true∧checkPin L T W i j=true)
lemma conclude (L:Square n) (T P:ℕ) (W:List ℕ) (hn:n≤31)
    (lat:∀ i j k,(L i j=L i k→j=k)∧(L j i=L k i→j=k))
    (count:f n≤(clues n P).card) (hd:Determines L (clues n T))
    (ok:∀ i,Row L T P W i=true):GoalAt n:=by
  have h (i j:Fin n):= (of_decide_eq_true (ok i)) j
  have hl:IsLatin L:=by
    constructor
    · intro i
      exact Finite.injective_iff_bijective.mp fun j k=> (lat i j k).1
    · intro i
      exact Finite.injective_iff_bijective.mp fun j k=> (lat i j k).2
  apply ProtectedSet.goal ⟨L,clues n T,clues n P,hl,hd,?_,?_⟩ count
  · rintro ⟨i,j⟩ hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h i j (Finset.mem_filter.mp hp).2).1⟩
  · rintro ⟨i,j⟩ hp
    obtain ⟨ht,hw⟩:=h i j (Finset.mem_filter.mp hp).2
    obtain ⟨M,hm,ne,ag⟩:=complete hn ht hw
    exact ⟨M,hm,ne,fun p hq=>ag _ _ (Finset.mem_filter.mp hq).2⟩
-- BEGIN extra
def w25:List ℕ:= [
0x1b19543a3935f06801b6cbf52000350e067f954c0000000000000000000,
0x44913a4461ef9971cd37e1a1fb8c05582e7f29e067f93c0000000000000000000,
0x1864521c003c402748a729b73cb000f322548000000000000000000,
0x415430160703e04cc2380075ce84c0000000000000000000,
0x1ca667c5ad2000000341280f9ea7f620d000000000000000000,
0x0,
0x6885015c4791e8a481ad153533408203077fcb000000000000000000,
0x188c05a899fc723c046ef99738b029fe3bc5cc020be54c000000000000000000,
0x8330700082e3cabf2581d047ec5013f8b994a000000000000000000,
0x3b08a86be1206bc9a0a001e07000bdc752000000000000000000,
0x4e11271400006991c3ffe326d2b3c8033f97187000000000000000000,
0x1fce9db30373b53bc2cc219d6acff7ca000000000000000000000000000,
0x7fdc51f67300faf712a523efd3bd0896733bbfddd8dd97d2ffebd2037cfd0e28ad13ad6e8d0f1116072a2c000003288,
0x37f7fa74f82f540df4752f31bd2f7d9a7629f7ea605ed5ddf6f7f6d7a9fe71dfffffad6ffc8409a2017e6652373f93ffc885e8400b3f2a204249,
0xb7e27f0ee957480d179bf7e6489f7260bbf37480f68af06000000000000000000,
0x6fee14b6fe0bd5e0c1de4f43e75dc5b7edd0ffb9fabc77d775bf7fee9c89bfd77fb5bbf9ed7dcb9a05fe2fe0f9213717f3b3e96001a8703a5cc,
0x2ec8cfe0bd53fbc6a76afaf79afd2477b4f7b1bffff7640dfdf77f73fdfcd4ef67fd6ff5da3755cf99fc7d3d2c0a8a05435534dc46000000,
0x7adf3e7d33af1acdf9df3bf66637540b37e74bfaa7cb3fe102180cbd9fe9ff79966f577ee01250b000000b8e8ecce278000186cb,
0x357c9fc3f9fa43eff1fc3fffddd6deaf42bbd354ef49ddedfe37e91fa7f9addefe6d7a3a1b3a45097e4b0318fc3000f523df2ab48c,
0x76f99de0bf7f8eeee9bdf6e85fbf3ffdea8f70721defdea7f9c04f8605f3b51ebca02b72bbc802be41fc3b8381aee65ef2c0,
0x1def9d238bdc3818738fd7ae7b02bbffe47cffcd58b3ff52d9dfdd6edfffebd9fe7b5e073b54bf8843c4020d69163734000003204e949,
0xffb33ba0380d97be9efd8dfce5dfe99cf3cfffbf9203dee6f7bdb9b1ff0c847fe701ce401f1778e05adcc901c8cbdc3f45,
0xfe20000002ffe1fea4b9452dddabff7f763652bff368817fbe4688802454681cd4cfe0a066301547b2e943388,
0x1a563677a7a70687dd9c7ac07bef497169e97bfce97d5e91fdbcef8b040aa2360e00158da91400143ce200,
0x2f8bd0bfd3d53fbfdd4fdcaf90ea3ffd37a3f1fd979d3ee23fe5d4bd5ccbefce6bdf7e6a9a2479100745038c8818006bf1968952d0b]
def p25:=0x1fffd67fbfbb347f6b5f7ef5affffdc3ffedbb7fffd9ffdea63fdfd70fffdf2ffec0037bfbebffffa1fe07f0e3effc1d93f8d9fbfccbedffe5daff9c0010c270bc303590c365ccc33fb5e79eca9e7
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
lemma small25 (hd:Determines (sq 25 l25) (clues 25 c25)):GoalAt 25:=
  conclude _ _ p25 w25 (by decide) (by decide +kernel) (by decide +kernel) hd
    (by intro i; fin_cases i <;> decide +kernel)
def w27:List ℕ:= [
0x4b52c0f03bd2fe167c17109e649b8c95e201c5860110473718060903d12b1a040280f078180bc3c1,
0x1dc7cf48a200148d45a67fe394c0ff1712fff8e52f815002bf15087ba400a8600081e0903021a4e880558076830d,
0xb64ab13c7280be8a03e1c6fe02f882b6c4c2f3a0048a4dc61ce8305847963d2100012a266b17830207307,
0x29a4c2056a362c902201604058d2381178b2601ecd8f02920c946986f0a5e85b83e88079113f11c0691c0,
0x3ff009488b49b340b61207891fd83130220f2bda4408c60000221ae04c05e03c1000781c00390cc,
0x32ef48e66876408a00421c0c9707818324000003b3e3bbc63a04b623bcc681b62673960012140aa200,
0x2148bc31698190d1295edef46b08c06c3a58000198d5c79838198c05c35437b1fe180e8b03,
0x3cc96078919eb14071b629013e76848618001b726414109d18a000020ac4b03300d0603cb2a04,
0x3e6d10c3b0781c5d9d3ff8c52a7d312a0011847309fa1e78005ad8dbc2580061a53f5597e8dc38100c0a001287,
0x1fa064d1c0f1cab8e5a348401cb1340e06580001850504001a2709070ba18002a82aa10c,
0x1b6240d448a3c3e46aad0e03a3650ad7300cba58005b1ea316001684545f86e8200a13018082c2,
0x0,
0x17dccfc559a05ed4d8360ef8a07ec997a4c440838250e0f09f47000000000,
0x4bf246999159b1cfd4367ffef9b680f8bb49146e48f4ad774a7ff86bec6e2fd4edcfffd88bb77fda88907d45025fd64aa18082af39b65d887be2ebacc000c2,
0x30ff645a3c6da604ce7f55f8a040fc6fbd4f73fec0ddf9dddb133f1ea4049999ed500e1df5b0a800135d362d2bfd2681008b02be280,
0xf9dbaabd7bf47f29e8ffefffc5e195e5f991b8dddfb9ad3e7e84e3a96b7ff77b5c08fb7f5227280000000000000000000,
0x1dff5473b0ba7fe5fe7cee3bbeff7fff1f8af8db1ff27df23d7ffeca5dff9ab77dcfd19b3fbdebeffefeb5737ef76f77cfd3b173bee6c69dfc65ef7c48fcdbd1d94a022fb794f8b07de590039c3b480,
0x4f77fbeea19bcfeb600cf956abff537edf1fbfbfe9fdfffbd3dbd2ac414f3efb950b078ed27e7fb30763f729013127ffe08f309b822ae46c5bf6974e500001c4478c9,
0x7e91bff953edb26bf729e734abaf8baf5d4be577e0a8d77ffffddbbffbd62d6f9f5dcfbfff45adb9f57ff3a439fb9f5895d300afe56d68c23f88c9eb6fab318b83fca3c8de20164d340,
0x2ffffffdcfef7fd4dc6ffbe51d0344fef1756ff2ffdb351a687e6c2a313c49f57f9fb54bcee7fb73fffcfffce68effed87d432964fe17ff8b80056f7f4c0efc30002a4802079ff8157,
0x1dfd7ffb404df83d5e273360d3fd8f6e9b9bf30f661bdffff3fccadfadfe3dfffbdc57ef6c7e656ce4de100f1938fffc570254a6cc7f6eb117ffca5719954fe460ff380000,
0x1d537f57cac1f3f091d7d7fe2e5effe797d5fab23baf348fefffffbe1d7eefffd393a4be8f9659a9fbffffb592e9df9cffad55d340dffe52e6c67e57b3c003aecc02f3e380803d4a0d,
0xc7fd7b63fc7fefffe402fe3ff65c8949bbc5f47373f92b7e9ff13efaffef737ff9fd2ff6fb5dd89d727f8ac07235a1148d3ff35303788def1a05011fe94001142f93,
0xfcefc53ff87e7850e276773ac975e5e4dffef7ffdde981db5bffad01227e77e4e19e681df1b93ec6000d4fee9c5f8695f38d000027f8d0035666f9c9,
0x1f1e3af5bb36afd6e9ffd3ffc3ff7365726cfe545e77a9fcf2bffbdfe1bfe6f069d021affffdff86669ef5a7ff32eeecffe6fdfffd13e4ca549b340039596078ecd0221bf8afe0bcf035180,
0xffddbfefffead6ffb6bfd36f848a102c98cbb0349ff9b69739bba9d37dea011ed37faf2d4fa67f8bebf495300445bfa5d17c70114fdca58805ae2c0021f2a960c,
0x1cff37e3bddbfe6335dbfeffbfff55def3887fffecfef01d3c647b7ff94ffd7fbcdcbff7301d037d8feada8a6eb44cfe95ef6e92c87ff16ee3fcd0d000ad9206bad9186a581ecd36fc0c]
def p27:=0x1f7bf96fbef769ffff95aff76717bff7b67fffb95dffedf8efff297fffdfeb7ff7f1bffff7affec000dbfb3abdffbfc8377fc000000017b4df6f751cf9ee737eb5acf1f66fcf5efaa9f6575b4fc9f5ebfb5d7dfcef3bbcfddfd6fbb
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
lemma small27 (hd:Determines (sq 27 l27) (clues 27 c27)):GoalAt 27:=
  conclude _ _ p27 w27 (by decide) (by decide +kernel) (by decide +kernel) hd
    (by intro i; fin_cases i <;> decide +kernel)
-- END extra
end A080572.Pivot.Extra

-- Counting,large orders and finite specializations.
namespace A080572.Pivot
private lemma first_row {n:ℕ} (hn:0 < n):n≤n*n - f n:=by
  have h:f n≤(((Finset.range n).erase 0) ×ˢ (Finset.range n)).card:=by
    apply Finset.card_le_card
    rintro ⟨i,j⟩ hp
    obtain ⟨hij,hbit⟩:=Finset.mem_filter.mp hp
    obtain ⟨hi,hj⟩:=Finset.mem_product.mp hij
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_erase.mpr ⟨?_,hi⟩,hj⟩
    intro e
    change i=0 at e
    subst i
    simp at hbit
  rw [Finset.card_product,Finset.card_erase_of_mem (Finset.mem_range.mpr hn),
    Finset.card_range,Nat.sub_mul,one_mul] at h
  have aux:n≤n*n:=Nat.le_mul_of_pos_left n hn
  omega
private lemma holes_even (a:ℕ) :
    2*a*(2*a) - f (2*a)=3*(a*a - f a):=by
  rw [f_even,sq,Nat.mul_sub]
  rw [show 2*a*(2*a)=a*a+3*(a*a) by ring]
  omega
private lemma holes_odd {a:ℕ} (ha:0 < a) :
    (2*a+1)*(2*a+1) - f (2*a+1) =
    (a*a - f a)+2*((a+1)*(a+1) - f (a+1)):=by
  have h₀:=first_row ha
  have h₁:=first_row (Nat.succ_pos a)
  change a+1≤(a+1)*(a+1)-f (a+1) at h₁
  have hp:0 < a*a:=Nat.mul_pos ha ha
  rw [f_odd a ha,sq,Nat.mul_sub]
  rw [show (2*a+1)*(2*a+1)=2*(a*a)+2*((a+1)*(a+1)) - 1 by
    apply Eq.symm
    apply Nat.sub_eq_of_eq_add
    ring]
  omega
lemma holes_slope (k n:ℕ) (hn:2^k≤n) :
    3^k*n≤2^k*(n*n - f n):=by
  induction k generalizing n with
  | zero=>
    simpa using first_row (n:=n) (show 1≤n by simpa using hn)
  | succ k ih=>
    rw [pow_succ] at hn
    let a:=n / 2
    have ha:2^k≤a:=by unfold a; omega
    have hp:0 < a:=Nat.lt_of_lt_of_le (by exact Nat.pow_pos (by decide)) ha
    have h₀:=ih a ha
    have h₁:=ih (a+1) (Nat.le_succ_of_le ha)
    have par:n=2*a∨n=2*a+1:=by unfold a; omega
    rw [pow_succ,pow_succ]
    rcases par with he | he
    · rw [he,holes_even]
      calc
        _=6*(3^k*a):=by ring
        _≤6*(2^k*(a*a-f a)):=Nat.mul_le_mul_left _ h₀
        _=_:=by ring
    · rw [he,holes_odd hp]
      calc
        _≤2*(3^k*a+2*(3^k*(a+1))):=by
          rw [show 2*(3^k*a+2*(3^k*(a+1)))=3^k*3*(2*a+1)+3^k by ring]
          exact Nat.le_add_right _ _
        _≤2*(2^k*(a*a-f a)+2*(2^k*((a+1)*(a+1)-f (a+1)))):=by omega
        _=_:=by ring
def G (n:ℕ):=n*n - f n
lemma seven (n:ℕ) (h:32≤n):7*n≤G n:=by
  unfold G
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases first:n < 64
    · have hs:=holes_slope 5 n h
      norm_num at hs
      omega
    let a:=n / 2
    have ha:32≤a:=by unfold a; omega
    have l:=ih a (by unfold a; omega) ha
    have r:=ih (a+1) (by unfold a; omega) (by omega)
    rcases show n=2*a∨n=2*a+1 by unfold a; omega with hn|hn
    · rw [hn,holes_even]; omega
    · rw [hn,holes_odd (show 0 < a by omega)]; omega
lemma compare (n:ℕ) (h:30≤n):f n+6*n+2≤n*n:=by
  by_cases h32:32≤n
  · have bound:=seven n h32
    unfold G at bound
    omega
  have h1:f 1=0:=by decide +kernel
  have h2:=f_even 1
  have h3:=f_odd 1 (by decide)
  have h4:=f_even 2
  have h7:=f_odd 3 (by decide)
  have h8:=f_even 4
  have h15:=f_odd 7 (by decide)
  have h16:=f_even 8
  have h30:=f_even 15
  have h31:=f_odd 15 (by decide)
  norm_num at h2 h3 h4 h7 h8 h15 h16 h30 h31
  rcases show n=30∨n=31 by omega with rfl | rfl <;> omega
end A080572.Pivot
namespace A080572.Pivot
lemma certificates (s:ℕ) (lo:7≤ s) (hi:s≤13) :
    BlockOK (q s) (E s)∧UniqueAt s:=by
  rcases show s=7∨s=8∨s=9∨s=10∨s=11∨s=12∨s=13 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pos_7,unique_7⟩
  · exact ⟨pos_8,unique_8⟩
  · exact ⟨pos_9,unique_9⟩
  · exact ⟨pos_10,unique_10⟩
  · exact ⟨pos_11,unique_11⟩
  · exact ⟨pos_12,unique_12⟩
  · exact ⟨pos_13,unique_13⟩
lemma glued {A I:Type} [Zero A] [Fintype A] [Fintype I]
    (B:Atlas A I) {n:ℕ} (size:Fintype.card A+1=n)
    (valid:∀ i,BlockOK (q (B.size i)) (E (B.size i))∧UniqueAt (B.size i)) :
    ∃ Z:ProtectedSet n,
      n*n≤Z.P.card+num (Atlas.Move.loss B)+3*Fintype.card A+∑ i,cap (B.size i):=by
  classical
  have h:B.AllPos:=fun i=> (valid i).1
  have u:∀ i,LocalUnique (B.rels i):=fun i=>
    bridge _ (valid i).1 (valid i).2 (completion (valid i).1.latin)
  obtain ⟨Z,e⟩:=outcome size B.latin (B.locSub h) _ (B.uniqueJoin h u) (B.movement h)
  refine ⟨Z,e.trans (Nat.add_le_add_left ?_ _)⟩
  rw [B.joinNum (B.cleanAway (B.locClean h))]
  exact Finset.sum_le_sum fun i _=> (h i).card
lemma completeBlocks (g t n:ℕ) (hg:3≤g)
    (ok:BlockOK (q t) (E t)∧UniqueAt t) (ht:t≤13)
    (hn:n=7*g+t+2) :
    ∃ Z:ProtectedSet n,n*n≤Z.P.card+(if t=5 then 3*(7*g) else 0)
     +3*(7*g+t+1)+(cap t+g*21):=by
  classical
  obtain ⟨A,fa,za,B,card,tail,reg⟩:=concrete g t hg ht pos_7.latin ok.1.latin
  let:Fintype A:=fa
  let:Zero A:=za
  have val (i):BlockOK (q (B.size i)) (E (B.size i))∧UniqueAt (B.size i):=by
    cases i with
    | none=>rw [tail]; exact ok
    | some i=>rw [reg]; exact ⟨pos_7,unique_7⟩
  obtain ⟨Z,e⟩:=glued B (n:=n) (by omega) val
  have loss:num (Atlas.Move.loss B)≤ if t=5 then 3*(7*g) else 0:=by
    split
    · have h:=Atlas.Move.lossBound B (fun i=> (val i).1) none
        (by rintro (_|i) hi; exact (hi rfl).elim; rw [reg]; rfl)
      rw [tail,card] at h
      omega
    · rename_i ne
      rw [Atlas.Move.noLoss B (by
        rintro (_|i)
        · simp [tail,bad,ne]
        · rw [reg]; rfl)]
  rw [Fintype.sum_option,tail] at e
  simp only [reg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at e
  have c:cap 7=21:=rfl
  rw [c] at e
  exact ⟨Z,by omega⟩
lemma linear (n:ℕ) (hn:30≤n) :
    ∃ (L:Square n) (C:Finset (Fin n × Fin n)),
      IsCritical L C∧n*n≤C.card+6*n+2:=by
  let g:= (n-2)/7-1
  let t:=7+(n-2)%7
  have lo:7≤t:=by unfold t; omega
  have hi:t≤13:=by unfold t; omega
  have h:n=7*g+t+2:=by unfold t g; omega
  obtain ⟨Z,e⟩:=completeBlocks g t n (by omega) (certificates t lo hi) hi h
  obtain ⟨C,_,sub,hc⟩:=protected_subset Z.latin Z.det Z.sub Z.trades
  have:=Finset.card_le_card sub
  unfold cap at e
  split_ifs at e <;> exact ⟨_,C,hc,by omega⟩
theorem linear_bound (n:ℕ) (hn:30≤n) :
    ∃ (L:Square n) (C:Finset (Fin n × Fin n)),
      IsCritical L C∧n^2 - 6*n - 2≤C.card:=by
  obtain ⟨L,C,hc,h⟩:=linear n hn
  exact ⟨L,C,hc,by rw [sq]; omega⟩
theorem goalAt (n:ℕ) (hn:30≤n):A080572.GoalAt n:=by
  obtain ⟨L,C,hc,h⟩:=linear n hn
  have h':=Pivot.compare n hn
  exact ⟨L,C,hc,show A080572.f n≤C.card by omega⟩
lemma equalThree (s:ℕ) (hs:s=7∨s=8) :
    ∃ Z:ProtectedSet (3*s+2),(3*s+2)*(3*s+2)≤Z.P.card+3*(3*s+1)+3*cap s:=by
  have ok:=certificates s (by omega) (by omega)
  obtain ⟨A,fa,za,B,card,reg⟩:=triple s hs ok.1.latin
  let:Fintype A:=fa
  let:Zero A:=za
  obtain ⟨Z,e⟩:=glued B (n:=3*s+2) (by omega) (by intro i; rw [reg]; exact ok)
  rw [Atlas.Move.noLoss B (by intro i; rw [reg]; simp [bad,show s≠5 by omega]),card] at e
  simp only [reg,Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,smul_eq_mul] at e
  exact ⟨Z,by omega⟩
theorem goal23:GoalAt 23:=by
  obtain ⟨Z,e⟩:=equalThree 7 (.inl rfl)
  have h:400≤Z.P.card:=by change 529≤Z.P.card+66+63 at e; omega
  exact Z.goal ((by decide +kernel:f 23≤400).trans h)
theorem goal26:GoalAt 26:=by
  obtain ⟨Z,e⟩:=equalThree 8 (.inr rfl)
  have h:523≤Z.P.card:=by change 676≤Z.P.card+75+78 at e; omega
  exact Z.goal ((by decide +kernel:f 26≤523).trans h)
theorem goal28:GoalAt 28:=by
  obtain ⟨Z,e⟩:=completeBlocks 3 5 28 (by decide) ⟨pos_5,unique_5⟩ (by decide) rfl
  have h:565≤Z.P.card:=by norm_num [cap] at e; omega
  exact Z.goal ((by decide +kernel:f 28≤565).trans h)
theorem goal25:GoalAt 25:=Extra.small25 Extra.unique25
theorem goal27:GoalAt 27:=Extra.small27 Extra.unique27
end A080572.Pivot
end

/-!
# A080572 — the finite branch through 29

`A080572.Small.up_to_29` uses the original `A080572.GoalAt`. The imports
supply powers of two, clean doubling, and the three repaired families.
This file is independent of the large-order proof.

For the remaining cases, all data below are untrusted inputs to proved
checkers. Rows and columns are numbered from zero. In lN, five bits per
cell encode the symbols in row-major order, least significant field first.
In cN one bit per cell marks the determining set. Only f(N) private
trades are required, by `ProtectedSet.goal`. There is no external search
or solver call during checking.

The uniqueness checker stores forbidden triples in a single natural number.
A unit hint has three 5-bit indices and a 2-bit direction (position,
row-symbol or column-symbol). A split proves both alternatives. A dead
leaf checks an empty line. The live leaf checks every remaining triple
against the stated square. In particular a hint cannot discard a solution.
The private checker records the sources of the new value in both directions.

Instance origins:
* 9, 11, 17, 19, 21, 23, 25, 27 use the asymmetric odd construction.
* 18 and 22 use three relabelled small squares and a filled fourth block.
* 26 uses three groups of size eight with a common pivot.
* 28 uses three groups of size seven and a tail of size five. Three missing
  tail transfers are affordable: the checker proves the required subset
  directly, without assuming a complete transfer system for that tail.
-/

namespace A080572.Small

variable {n : ℕ}

def addr (i j : Fin n) : ℕ := i.val * n + j.val

def clue (T : ℕ) (i j : Fin n) : Prop := T.testBit (addr i j) = true

def clues (n T : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => T.testBit (addr p.1 p.2) = true

def sq (n : ℕ) [NeZero n] (L : ℕ) : Square n := Matrix.of fun i j =>
  ⟨((L >>> (5 * addr i j)) % 32) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

def Witness (L : Square n) (T : ℕ) (i j : Fin n) : Prop :=
  ∃ M : Square n, IsLatin M ∧ M i j ≠ L i j ∧
    ∀ a b, clue T a b → (a ≠ i ∨ b ≠ j) → M a b = L a b

/-! Exact cover replay. A bit denotes an impossible triple, ordered by
row, column and symbol. A line fixes two of the three coordinates. -/
namespace Unique

def field (n : ℕ) [NeZero n] (c : ℕ) : Fin n :=
  ⟨(c % 32) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

def key (i j z : Fin n) : ℕ := addr i j * n + z.val

def atom (i j z : Fin n) : ℕ := 1 <<< key i j z

def ray (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => ray d k ||| (1 <<< (d*k))

def line (a : ℕ) (i j z : Fin n) : ℕ :=
  if a == 0 then ray 1 n <<< (addr i j * n)
  else if a == 1 then ray n n <<< (i.val * n * n + z.val)
  else ray (n*n) n <<< (j.val * n + z.val)

def strike (i j z : Fin n) : ℕ :=
  (line 0 i j z ||| line 1 i j z ||| line 2 i j z) ^^^ atom i j z

def Allowed (M : Square n) (bad : ℕ) : Prop :=
  ∀ i j, bad.testBit (key i j (M i j)) = false

theorem key_eq (i j z u v w : Fin n) :
    key i j z = key u v w ↔ i = u ∧ j = v ∧ z = w := by
  constructor
  · intro e
    unfold key at e
    have hn := Nat.zero_lt_of_lt i.isLt
    rw [Nat.mul_comm (addr i j), Nat.mul_comm (addr u v)] at e
    have az := congrArg (· % n) e
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt, Nat.mod_eq_of_lt w.isLt] at az
    have ab := congrArg (· / n) e
    simp only [Nat.mul_add_div hn, Nat.div_eq_of_lt z.isLt, Nat.div_eq_of_lt w.isLt,
      Nat.add_zero] at ab
    unfold addr at ab
    rw [Nat.mul_comm i.val, Nat.mul_comm u.val] at ab
    refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext az⟩
    · simpa [Nat.mul_add_div hn,Nat.div_eq_of_lt j.isLt,Nat.div_eq_of_lt v.isLt] using
        congrArg (· / n) ab
    · simpa [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt v.isLt] using
        congrArg (· % n) ab
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem atom_iff (i j z u v w : Fin n) :
    (atom i j z).testBit (key u v w) = true ↔ i = u ∧ j = v ∧ z = w := by
  simp [atom,Nat.shiftLeft_eq,Nat.testBit_two_pow,key_eq]

theorem ray_iff (d h k : ℕ) : (ray d h).testBit k = true ↔ ∃ l < h, d*l = k := by
  induction h with
  | zero => simp [ray]
  | succ h ih =>
    rw [ray,Nat.testBit_or,Bool.or_eq_true,ih]
    simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro (⟨l,hl,e⟩|e)
      · exact ⟨l,by omega,e⟩
      · exact ⟨h,by omega,e⟩
    · rintro ⟨l,hl,e⟩
      by_cases t : l = h
      · subst l; exact Or.inr e
      exact Or.inl ⟨l,by omega,e⟩

theorem shifted (d h k : ℕ) :
    (ray d n <<< h).testBit k = true ↔ ∃ l : Fin n, h + d*l.val = k := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq, ray_iff]
  constructor
  · rintro ⟨_,l,hl,e⟩
    exact ⟨⟨l,hl⟩,by simp only; omega⟩
  · rintro ⟨l,hl⟩
    exact ⟨by omega,l.val,l.isLt,by omega⟩

theorem line0 (i j z u v w : Fin n) :
    (line 0 i j z).testBit (key u v w) = true ↔ i = u ∧ j = v := by
  simp only [line,beq_self_eq_true,if_true,shifted,Nat.one_mul]
  change (∃ l : Fin n, key i j l = key u v w) ↔ _
  simp [key_eq]

theorem line1 (i j z u v w : Fin n) :
    (line 1 i j z).testBit (key u v w) = true ↔ i = u ∧ z = w := by
  have he (l : Fin n) : i.val*n*n+z.val+n*l.val = key i l z := by
    simp only [key,addr,Nat.add_mul,Nat.mul_comm n l.val]; omega
  change (ray n n <<< (i.val*n*n+z.val)).testBit _ = true ↔ _
  rw [shifted]; simp [he,key_eq]

theorem line2 (i j z u v w : Fin n) :
    (line 2 i j z).testBit (key u v w) = true ↔ j = v ∧ z = w := by
  have he (l : Fin n) : j.val*n+z.val+n*n*l.val = key l j z := by
    simp only [key,addr,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (n*n) l.val]
    rw [← Nat.mul_assoc]
    omega
  change (ray (n*n) n <<< (j.val*n+z.val)).testBit _ = true ↔ _
  rw [shifted]; simp [he,key_eq]

theorem safe (M : Square n) (h : IsLatin M) (i j : Fin n) :
    Allowed M (strike i j (M i j)) := by
  intro u v
  have a : i = u ∧ M i j = M u v ↔ i = u ∧ j = v := by
    constructor
    · rintro ⟨rfl,e⟩; exact ⟨rfl,(h.1 _).1 e⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  have b : j = v ∧ M i j = M u v ↔ i = u ∧ j = v := by
    constructor
    · rintro ⟨rfl,e⟩; exact ⟨(h.2 _).1 e,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  rw [strike,Nat.testBit_xor]
  have he : (line 0 i j (M i j) ||| line 1 i j (M i j) ||| line 2 i j (M i j)).testBit
      (key u v (M u v)) = (atom i j (M i j)).testBit (key u v (M u v)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_or,Bool.or_eq_true,line0,line1,line2,atom_iff,a,b,or_self]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩
    · exact fun e => ⟨e.1,e.2.2⟩
  rw [he]; simp

theorem merge {M : Square n} {a b : ℕ} (h : Allowed M a) (g : Allowed M b) :
    Allowed M (a ||| b) := by
  intro i j
  rw [Nat.testBit_or,h,g]; rfl

/-- Occupancy of any line, including row-symbol and column-symbol lines. -/
theorem occupied (M : Square n) (h : IsLatin M) (a : ℕ) (i j z : Fin n) :
    ∃ u v, (line a i j z).testBit (key u v (M u v)) = true := by
  by_cases e : a = 0
  · subst a; exact ⟨i,j,(line0 _ _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩
  by_cases f : a = 1
  · subst a
    obtain ⟨v,hv⟩ := (h.1 i).2 z
    exact ⟨i,v,(line1 _ _ _ _ _ _).mpr ⟨rfl,hv.symm⟩⟩
  · obtain ⟨u,hu⟩ := (h.2 j).2 z
    have eq : line a i j z = line 2 i j z := by simp [line,e,f]
    rw [eq]
    exact ⟨u,j,(line2 _ _ _ _ _ _).mpr ⟨rfl,hu.symm⟩⟩

theorem covered {b l k : ℕ} (h : b &&& l = l) (hl : l.testBit k = true) :
    b.testBit k = true := by
  have e := congrArg (fun t => Nat.testBit t k) h
  simpa [hl] using e

theorem force {M : Square n} (h : IsLatin M) {bad : ℕ} (ok : Allowed M bad)
    (a : ℕ) (i j z : Fin n)
    (eq : (bad ||| atom i j z) &&& line a i j z = line a i j z) : M i j = z := by
  obtain ⟨u,v,hu⟩ := occupied M h a i j z
  have e := covered eq hu
  rw [Nat.testBit_or,ok,Bool.false_or,atom_iff] at e
  obtain ⟨rfl,rfl,he⟩ := e
  exact he.symm

variable [NeZero n]

def step (n : ℕ) [NeZero n] (c bad : ℕ) : ℕ :=
  let i := field n c
  let j := field n (c >>> 5)
  let z := field n (c >>> 10)
  let l := line ((c >>> 15) % 4) i j z
  if ((bad ||| atom i j z) &&& l) == l then bad ||| strike i j z else bad

theorem step_ok {M : Square n} (h : IsLatin M) (c bad : ℕ) (ok : Allowed M bad) :
    Allowed M (step n c bad) := by
  unfold step
  dsimp only
  split
  · rename_i eq
    have e := force h ok _ _ _ _ (eq_of_beq eq)
    apply merge ok
    rw [← e]; exact safe M h _ _
  · exact ok

def batch (n : ℕ) [NeZero n] (len : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ bad => bad)
    (fun _ recCall c bad => recCall (Nat.shiftRight c 17) (step n c bad)) len

theorem batch_ok {M : Square n} (h : IsLatin M) (len c bad : ℕ) (ok : Allowed M bad) :
    Allowed M (batch n len c bad) := by
  induction len generalizing c bad with
  | zero => exact ok
  | succ a ih => exact ih _ _ (step_ok h c bad ok)

def foldMask (n : ℕ) (F : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldl (fun x i => x ||| F i) 0

theorem foldMask_iff (F : Fin n → ℕ) (k : ℕ) :
    (foldMask n F).testBit k = true ↔ ∃ i, (F i).testBit k = true := by
  have aux (l : List (Fin n)) (b : ℕ) :
      (l.foldl (fun x i => x ||| F i) b).testBit k = true ↔
      b.testBit k = true ∨ ∃ i ∈ l, (F i).testBit k = true := by
    induction l generalizing b with
    | nil => simp
    | cons i l ih => simp [ih, Nat.testBit_or,or_assoc]
  simp [foldMask,aux]

def start (L : Square n) (T : ℕ) : ℕ :=
  foldMask n fun i => foldMask n fun j =>
    if T.testBit (addr i j) then strike i j (L i j) else 0

theorem started (L M : Square n) (h : IsLatin M) (T : ℕ)
    (agree : ∀ p ∈ clues n T, M p.1 p.2 = L p.1 p.2) : Allowed M (start L T) := by
  intro u v
  apply Bool.eq_false_iff.mpr
  intro ne
  rw [start, foldMask_iff] at ne
  obtain ⟨i,hi⟩ := ne
  rw [foldMask_iff] at hi
  obtain ⟨j,hj⟩ := hi
  split at hj
  · rename_i ht
    have eq : M i j = L i j := agree (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
    rw [← eq,safe M h i j u v] at hj
    contradiction
  · simp at hj

def truth (L : Square n) : ℕ :=
  foldMask n fun i => foldMask n fun j => atom i j (L i j)

def full (n : ℕ) : ℕ := (1 <<< (n*n*n)) - 1

theorem done {L M : Square n} {bad : ℕ} (ok : Allowed M bad)
    (he : (bad ||| truth L) = full n) : M = L := by
  apply Matrix.ext
  intro i j
  have lt : key i j (M i j) < n*n*n := by
    have l : addr i j < n*n := by
      have := Nat.mul_le_mul_right n i.isLt
      rw [Nat.succ_mul] at this
      unfold addr
      omega
    have := Nat.mul_le_mul_right n l
    rw [Nat.succ_mul] at this
    unfold key
    omega
  have f : (bad ||| truth L).testBit (key i j (M i j)) = true := by
    rw [he,full,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true lt
  rw [Nat.testBit_or,ok,Bool.false_or,truth,foldMask_iff] at f
  obtain ⟨x,hx⟩ := f
  rw [foldMask_iff] at hx
  obtain ⟨y,hy⟩ := hx
  obtain ⟨rfl,rfl,e⟩ := (atom_iff _ _ _ _ _ _).mp hy
  exact e.symm

inductive Trace where
  | solved
  | dead (c : ℕ)
  | units (len c : ℕ) (next : Trace)
  | split (c : ℕ) (yes no : Trace)

def verify (L : Square n) (bad : ℕ) : Trace → Bool
  | .solved => (bad ||| truth L) == full n
  | .dead c =>
    let l := line (c >>> 15) (field n c) (field n (c >>> 5)) (field n (c >>> 10))
    (bad &&& l) == l
  | .units len c next => verify L (batch n len c bad) next
  | .split c yes no =>
    let i := field n c
    let j := field n (c >>> 5)
    let z := field n (c >>> 10)
    verify L (bad ||| strike i j z) yes && verify L (bad ||| atom i j z) no

theorem replay {L M : Square n} (h : IsLatin M) (tr : Trace) {bad : ℕ}
    (ok : Allowed M bad) (check : verify L bad tr = true) : M = L := by
  induction tr generalizing bad with
  | solved => exact done ok (eq_of_beq check)
  | dead c =>
    obtain ⟨u,v,hu⟩ := occupied M h (c >>> 15) (field n c)
      (field n (c >>> 5)) (field n (c >>> 10))
    have hc := covered (eq_of_beq check) hu
    rw [ok] at hc
    contradiction
  | units len c next ih => exact ih (batch_ok h len c _ ok) check
  | split c yes no a b =>
    let i := field n c
    let j := field n (c >>> 5)
    let z := field n (c >>> 10)
    rw [verify,Bool.and_eq_true] at check
    by_cases eq : M i j = z
    · apply a _ check.1
      apply merge ok
      change Allowed M (strike i j z)
      rw [← eq]
      exact safe M h _ _
    · apply b _ check.2
      apply merge ok
      intro u v
      apply Bool.eq_false_iff.mpr
      intro ee
      obtain ⟨rfl,rfl,e⟩ := (atom_iff i j z u v _).mp ee
      exact eq e.symm

theorem determines (L : Square n) (T : ℕ) (tr : Trace)
    (h : verify L (start L T) tr = true) : Determines L (clues n T) := by
  intro M hm agree
  exact replay hm tr (started L M hm T agree) h
end Unique

/-! A trade is streamed as quadruples (i,j,k,l) of five-bit indices, least
significant field first. The new symbol at (i,j) must be L k j = L i l.
P records changed positions, B and D the original positions whose values
have already been placed in a changed cell in their row and column. -/

private def pinBit (i j : Fin n) : ℕ := 1 <<< addr i j

private theorem pin_addr {i j x y : Fin n} :
    addr i j = addr x y ↔ i = x ∧ j = y := by
  have hn := Nat.zero_lt_of_lt i.isLt
  constructor
  · intro e
    unfold addr at e
    rw [Nat.mul_comm i.val, Nat.mul_comm x.val] at e
    constructor
    · apply Fin.ext
      simpa [Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt y.isLt]
        using congrArg (· / n) e
    · apply Fin.ext
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt y.isLt]
        using congrArg (· % n) e
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem pin_bit (i j x y : Fin n) :
    clue (pinBit i j) x y ↔ i = x ∧ j = y := by
  simp [clue,pinBit,Nat.shiftLeft_eq,Nat.testBit_two_pow,pin_addr]

private theorem pin_add (p : ℕ) (i j x y : Fin n) :
    clue (p ||| pinBit i j) x y ↔ clue p x y ∨ (i = x ∧ j = y) := by
  unfold clue
  rw [Nat.testBit_or, Bool.or_eq_true]
  exact or_congr_right (pin_bit i j x y)

private def PinInv (L M : Square n) (P B D : ℕ) : Prop :=
  (∀ x y, clue P x y ↔ M x y ≠ L x y) ∧
  (∀ x l, clue B x l → ∃ y, clue P x y ∧ M x y = L x l) ∧
  (∀ k y, clue D k y → ∃ x, clue P x y ∧ M x y = L k y)

private theorem pin_step {L M : Square n} {P B D : ℕ} (h : PinInv L M P B D)
    (i j k l : Fin n) (fresh : ¬clue P i j)
    (same : L i l = L k j) (diff : L i l ≠ L i j) :
    ∃ N, PinInv L N (P ||| pinBit i j) (B ||| pinBit i l) (D ||| pinBit k j) := by
  let N : Square n := Matrix.of fun x y => if i = x ∧ j = y then L i l else M x y
  have now : N i j = L i l := by simp [N]
  have changed : clue (P ||| pinBit i j) i j := (pin_add _ _ _ _ _).mpr (Or.inr ⟨rfl,rfl⟩)
  have old (x y : Fin n) (hxy : clue P x y) : N x y = M x y := by
    have hne : ¬(i = x ∧ j = y) := by
      rintro ⟨rfl,rfl⟩
      exact fresh hxy
    exact if_neg hne
  refine ⟨N, ?_, ?_, ?_⟩
  · intro x y
    rw [pin_add, h.1]
    by_cases hxy : i = x ∧ j = y
    · obtain ⟨rfl,rfl⟩ := hxy
      simp [now,diff]
    · simp [N,hxy]
  · intro x v hv
    rcases (pin_add _ _ _ _ _).mp hv with prev | ⟨rfl,rfl⟩
    · obtain ⟨y,hy,e⟩ := h.2.1 _ _ prev
      exact ⟨y,(pin_add _ _ _ _ _).mpr (Or.inl hy),(old _ _ hy).trans e⟩
    · exact ⟨j,changed,now⟩
  · intro u y hu
    rcases (pin_add _ _ _ _ _).mp hu with prev | ⟨rfl,rfl⟩
    · obtain ⟨x,hx,e⟩ := h.2.2 _ _ prev
      exact ⟨x,(pin_add _ _ _ _ _).mpr (Or.inl hx),(old _ _ hx).trans e⟩
    · exact ⟨i,changed,now.trans same⟩

private theorem pin_done {L M : Square n} (hL : IsLatin L) {P T : ℕ}
    (h : PinInv L M P P P) (i j : Fin n) (only : P &&& T = pinBit i j) :
    Witness L T i j := by
  have both (x y : Fin n) : clue P x y ∧ clue T x y ↔ i = x ∧ j = y := by
    rw [← pin_bit, ← only]
    simp only [clue,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨M,⟨?_,?_⟩,(h.1 _ _).mp (((both i j).mpr ⟨rfl,rfl⟩).1),?_⟩
  · intro x
    apply Finite.surjective_iff_bijective.mp
    intro s
    obtain ⟨y,rfl⟩ := (hL.1 x).2 s
    by_cases hp : clue P x y
    · obtain ⟨z,_,he⟩ := h.2.1 x y hp
      exact ⟨z,he⟩
    · exact ⟨y,not_not.mp (fun hne => hp ((h.1 _ _).mpr hne))⟩
  · intro y
    apply Finite.surjective_iff_bijective.mp
    intro s
    obtain ⟨x,rfl⟩ := (hL.2 y).2 s
    by_cases hp : clue P x y
    · obtain ⟨z,_,he⟩ := h.2.2 x y hp
      exact ⟨z,he⟩
    · exact ⟨x,not_not.mp (fun hne => hp ((h.1 _ _).mpr hne))⟩
  · intro x y ht ne
    by_contra d
    obtain ⟨rfl,rfl⟩ := (both x y).mp ⟨(h.1 _ _).mpr d,ht⟩
    exact ne.elim (· rfl) (· rfl)

private def pinDigit (n : ℕ) [NeZero n] (u : ℕ) : Fin n :=
  ⟨u % 32 % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

private def scanPin (n L T goal len : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ p b d => (Nat.beq p b && Nat.beq p d && Nat.beq (Nat.land p T) goal))
    (fun _ recCall z p b d =>
      let i := Nat.mod (Nat.mod z 32) n
      let j := Nat.mod (Nat.mod (Nat.shiftRight z 5) 32) n
      let k := Nat.mod (Nat.mod (Nat.shiftRight z 10) 32) n
      let l := Nat.mod (Nat.mod (Nat.shiftRight z 15) 32) n
      let a := Nat.add (Nat.mul i n) j
      let q := Nat.add (Nat.mul i n) l
      let r := Nat.add (Nat.mul k n) j
      let v := Nat.mod (Nat.shiftRight L (Nat.mul 5 q)) 32
      let w := Nat.mod (Nat.shiftRight L (Nat.mul 5 r)) 32
      let u := Nat.mod (Nat.shiftRight L (Nat.mul 5 a)) 32
      let c := Nat.shiftLeft 1 a
      Nat.beq (Nat.land p c) 0 && Nat.beq (Nat.mod v n) (Nat.mod w n) && !(Nat.beq (Nat.mod v n) (Nat.mod u n)) &&
        recCall (Nat.shiftRight z 20) (Nat.lor p c) (Nat.lor b (Nat.shiftLeft 1 q)) (Nat.lor d (Nat.shiftLeft 1 r))) len
def pinOK (n : ℕ) [NeZero n] (L T : ℕ) (i j : Fin n) (len code : ℕ) : Bool :=
  scanPin n L T (1 <<< addr i j) len code 0 0 0

private theorem scanPin_sound [NeZero n] {L : ℕ} (hL : IsLatin (sq n L)) (T : ℕ)
    (i j : Fin n) (len code P B D : ℕ) (M : Square n) (inv : PinInv (sq n L) M P B D)
    (h : scanPin n L T (pinBit i j) len code P B D = true) :
    Witness (sq n L) T i j := by
  induction len generalizing code P B D M with
  | zero =>
    change (Nat.beq P B && Nat.beq P D && Nat.beq (P &&& T) (pinBit i j)) = true at h
    simp only [Bool.and_eq_true,Nat.beq_eq] at h
    obtain ⟨⟨rfl,rfl⟩,last⟩ := h
    exact pin_done hL inv _ _ last
  | succ a ih =>
    let x := pinDigit n code
    let y := pinDigit n (code >>> 5)
    let k := pinDigit n (code >>> 10)
    let l := pinDigit n (code >>> 15)
    change (Nat.beq (P &&& pinBit x y) 0 &&
      Nat.beq ((sq n L) x l).val ((sq n L) k y).val &&
      !(Nat.beq ((sq n L) x l).val ((sq n L) x y).val) &&
      scanPin n L T (pinBit i j) a (code >>> 20)
        (P ||| pinBit x y) (B ||| pinBit x l) (D ||| pinBit k y)) = true at h
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Nat.beq_eq] at h
    obtain ⟨⟨⟨empty,eq⟩,ne⟩,rest⟩ := h
    have fresh : ¬clue P x y := by
      intro present
      have hc : clue (pinBit x y) x y := (pin_bit x y x y).mpr ⟨rfl,rfl⟩
      have hit : clue (P &&& pinBit x y) x y := by
        rw [clue,Nat.testBit_and,Bool.and_eq_true]
        exact ⟨present,hc⟩
      simp [empty,clue] at hit
    obtain ⟨N,hn⟩ := pin_step inv x y k l fresh (Fin.ext eq)
      (fun e => ne (Eq.mpr Nat.beq_eq (congrArg Fin.val e)))
    exact ih _ _ _ _ N hn rest

theorem pin_sound [NeZero n] (L T : ℕ) (hL : IsLatin (sq n L))
    (i j : Fin n) (len code : ℕ) (h : pinOK n L T i j len code = true) :
    Witness (sq n L) T i j := by
  have init : PinInv (sq n L) (sq n L) 0 0 0 := by
    simp [PinInv, clue]
  exact scanPin_sound hL T i j len code 0 0 0 (sq n L) init h

section Check

variable [NeZero n]

private def allSymbols (line : Fin n → Fin n) :=
  Unique.foldMask n (fun i => 1 <<< (line i).val)

private theorem perm_of_mask (line : Fin n → Fin n)
    (h : allSymbols line = 2^n - 1) : Function.Bijective line := by
  apply Finite.surjective_iff_bijective.mp
  intro z
  have e : (allSymbols line).testBit z.val = true := by
    rw [h,Nat.testBit_two_pow_sub_one]; exact decide_eq_true z.isLt
  rw [allSymbols,Unique.foldMask_iff] at e
  obtain ⟨i,hi⟩ := e
  exact ⟨i,Fin.ext (by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using hi)⟩

private theorem checkLatin (L : Square n)
    (h : ∀ i, allSymbols (L i) = 2^n-1 ∧ allSymbols (fun j => L j i) = 2^n-1) :
    IsLatin L :=
  ⟨fun i => perm_of_mask _ (h i).1, fun i => perm_of_mask _ (h i).2⟩

private def Pins (L : Square n) (T P : ℕ) : Prop :=
  ∀ i j, clue P i j → Witness L T i j

omit [NeZero n] in
private theorem joinPins {L : Square n} {T A B : ℕ} (ha : Pins L T A) (hb : Pins L T B) :
    Pins L T (A ||| B) := by
  intro i j h
  rw [clue,Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (ha i j) (hb i j)

private abbrev Entry := ℕ × ℕ × ℕ × ℕ

private def active (n : ℕ) [NeZero n] : List Entry → ℕ
  | [] => 0
  | (i,j,_,_) :: tail => active n tail ||| pinBit (Unique.field n i) (Unique.field n j)

private def checkPins (n : ℕ) [NeZero n] (L T : ℕ) (W : List Entry) : Bool :=
  W.all (fun (i,j,k,c) => pinOK n L T (Unique.field n i) (Unique.field n j) k c)

private theorem certifyPins {L T : ℕ} (lat : IsLatin (sq n L))
    (W : List Entry) (checked : checkPins n L T W = true) :
    Pins (sq n L) T (active n W) := by
  induction W with
  | nil =>
    intro x y h
    simp [clue,active] at h
  | cons e W ih =>
    obtain ⟨i,j,k,c⟩ := e
    simp only [checkPins, List.all_cons, Bool.and_eq_true] at checked
    apply joinPins (ih checked.2)
    intro x y h
    obtain ⟨rfl,rfl⟩ := (pin_bit _ _ x y).mp h
    exact pin_sound L T lat _ _ k c checked.1

omit [NeZero n] in
private theorem finish {L : Square n} {T P : ℕ}
    (lat : IsLatin L) (det : Determines L (clues n T))
    (pins : Pins L T P) (subset : T &&& P = P)
    (size : f n ≤ (clues n P).card) : GoalAt n := by
  have sub : clues n P ⊆ clues n T := by
    intro p h
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, Unique.covered subset (Finset.mem_filter.mp h).2⟩
  refine ProtectedSet.goal ⟨L,clues n T,clues n P,lat,det,sub,?_⟩ size
  rintro ⟨i,j⟩ hp
  obtain ⟨M,hl,hn,ha⟩ := pins i j (Finset.mem_filter.mp hp).2
  refine ⟨M,hl,fun e => hn (by rw [e]),?_⟩
  rintro ⟨x,y⟩ hxy ne
  apply ha x y (Finset.mem_filter.mp hxy).2
  by_cases hx : x = i
  · exact Or.inr (fun hy => ne (Prod.ext hx hy))
  · exact Or.inl hx

end Check

/- The two clean seeds are the 6_sat and 10_sat entries of
   docs/a080572_certificates.json.  The order of the forced entries is
   packed row-major in six bits per cell, starting at 1 (0 for a clue). -/

private def seedRank (R : ℕ) (i j : Fin n) : ℕ := (R >>> (6 * addr i j)) % 64

private def seedClean (n : ℕ) [NeZero n] (L T R : ℕ)
    (hLat : ∀ i j k : Fin n,
      (sq n L i j = sq n L i k → j = k) ∧ (sq n L j i = sq n L k i → j = k))
    (hFill : ∀ i j : Fin n,
      (i,j) ∈ clues n T ∨ ∀ s : Fin n, s ≠ sq n L i j →
        (∃ l, seedRank R i l < seedRank R i j ∧ sq n L i l = s) ∨
        (∃ k, seedRank R k j < seedRank R i j ∧ sq n L k j = s))
    (hPriv : HasPrivate (sq n L) (clues n T)) : CleanCriticalSet n := by
  have l := Repair.Cert.latinByCheck (L := sq n L) hLat
  exact ⟨sq n L, clues n T, ⟨fun i => (l.1 i).bijective_of_finite,
    fun j => (l.2 j).bijective_of_finite⟩,
    Repair.Cert.fillsByRank (L := sq n L) (C := fun i j => (i,j) ∈ clues n T)
      (seedRank R) hFill, hPriv⟩

private def seedSix : CleanCriticalSet 6 := by
  refine seedClean 6
    1594688246906983626426877673705379465251816298612768
    36240412455
    521967785059587440860918839950523843946454966124017850232602624 ?_ ?_ ?_
  · decide +kernel
  · simp only [clues, Finset.mem_filter, Finset.mem_univ, true_and]
    decide +kernel
  · simp only [HasPrivate, clues, Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.val_inj]
    decide +kernel

private def seedTen : CleanCriticalSet 10 := by
  refine seedClean 10
    3406233723096634413421392493239359229190258692823827498462109127002240775245991885966367723136760487827606373512675838897009165101361115219305269280
    972479607608414168117755647279
    787681675628041555991276523228470163145599072457087720246486588281028957182105883896326072642108550953497325373682220485555932453822852226674006872556568821887328832492857720832 ?_ ?_ ?_
  · decide +kernel
  · simp only [clues, Finset.mem_filter, Finset.mem_univ, true_and]
    decide +kernel
  · simp only [HasPrivate, clues, Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.val_inj]
    decide +kernel

private theorem seedSix_bound : f 6 ≤ seedSix.C.card := by decide +kernel
private theorem seedTen_bound : f 10 ≤ seedTen.C.card := by decide +kernel

theorem small10 : GoalAt 10 := clean_family seedTen seedTen_bound 0
theorem small12 : GoalAt 12 := clean_family seedSix seedSix_bound 1
theorem small20 : GoalAt 20 := clean_family seedTen seedTen_bound 1
theorem small24 : GoalAt 24 := clean_family seedSix seedSix_bound 2

/-! ## Packed finite certificates -/

section Instances

/- Order 9. 41 given, 38 protected, 0 splits, 40 forced placements. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def l9 := 0x718820214c8014620988838404188a83984101868390a310408398a4218a8380221948839820188c8390a218028398a418820
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def c9 := 0x1defe7e345c0e76325400
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def t9 : Unique.Trace :=
 (.units 40 0x25405014200800000a500029041081c83105186208394420c2084006300018a0c850e3208194108018440e228811808401424061107098404e08020c030300c380e200802008520418821cc110708318039c02100
  .solved)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem lat9 : IsLatin (sq 9 l9) := by
  apply checkLatin
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem unique9 : Determines (sq 9 l9) (clues 9 c9) :=
  Unique.determines _ _ t9 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w9_0 : List Entry := [
  (1,1,4,0x21080010042008400),
  (1,3,4,0x10061180411046018440),
  (1,5,4,0x200a128081204a028480),
  (1,8,6,0x38101300e1400c130500404e0384c0),
  (2,2,4,0x42100020084010800),
  (2,3,4,0x8062180220886018820),
  (2,7,8,0x304e2200c238082300e1388c1208e0384c030880),
  (2,8,8,0x30102284c2400a2300e1388c128900404e0388a0),
  (3,1,4,0x8230880300c2208c02),
  (3,2,4,0x4431040300c4110c01),
  (3,3,4,0x631800300c6018c00),
  (3,6,4,0x204c33048320cc130c81),
  (3,7,10,0x284e3208a338883200c230ca228c82300e1388c130ce0384c0),
  (3,8,9,0x28103208a340083200c230ca228c8220d00408c030880),
  (4,6,12,0x208c4080a4000843002428004200c231082090c0010a0308802902021000),
  (4,7,10,0x204e41088438044200c231082300e1388c1110e0384c031040),
  (4,8,6,0x190852006520104414841910041460),
  (5,1,4,0x1025090050142409404),
  (5,5,6,0x280c5000a530005014c0314a029400),
  (5,8,11,0x181051106540045108842146419444200c23108211500408c031040),
  (6,3,4,0x9066190260986419824),
  (6,4,4,0x886208060188221802),
  (6,5,4,0x88a628826098a229822),
  (6,6,10,0x108c60104631006000842184411804200c231082218c030880),
  (6,7,12,0x104e601046380061088421844200c231082300e1388c1018e0384c031800),
  (7,2,8,0x984701827110070104611c2609c0601c4411804),
  (7,3,10,0x946701827198070104611c2609c06110651984511c6419444),
  (7,4,8,0xc87204070048520c050148321c0301c8121401),
  (7,5,4,0x8a72880701ca229c02),
  (7,6,4,0x88c73082709cc231c22),
  (7,7,6,0x84e7390270848421c2421ce139081),
  (7,8,12,0x810701827400070104611c2609c0600084218441180401d004108021000),
  (8,1,6,0x1c2809808018270a0070202609c06),
  (8,2,8,0x184811408018270a0070944611c260204511c05),
  (8,3,8,0x146819008190852006500084220041948022060),
  (8,4,6,0x10882000800084220040208021000),
  (8,6,4,0x8c830808020c232002),
  (8,7,12,0x4e838c0810c8520445208a3014832a003284c230ca2120e1388c131441)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w9_0_ok : Pins (sq 9 l9) c9 0xdefe3e245c0e76325400 :=
  certifyPins lat9 w9_0 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem small9 : GoalAt 9 := by
  have p : Pins (sq 9 l9) c9 0xdefe3e245c0e76325400 :=
    w9_0_ok
  exact finish lat9 unique9 p (by decide +kernel) (by decide +kernel)

/- Order 11. 64 given, 62 protected, 0 splits, 57 forced placements. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def l11 := 0x908082194ca3a06a080823152838865080875212620866081093a8a0208670a5062a8202086851ca6494c7425420106141cc552462080862a92838460208e84a8a6010411a928398a408c40
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def c11 := 0x1feaf0752d79ff9145d8b7d252ab000
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def t11 : Unique.Trace :=
 (.units 57 0x284a10148341c098e28270c128408852041105066285114510a0c24082202080420018c0062004200311224490a910a4a40a8a20c212900a50008c00c620a348702440901924000002008394414a01452042a050d024050a0381010424218a10830830043010200a0e700239409d0280608018748c518628e1
  .solved)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem lat11 : IsLatin (sq 11 l11) := by
  apply checkLatin
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem unique11 : Determines (sq 11 l11) (clues 11 c11) :=
  Unique.determines _ _ t11 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w11_0 : List Entry := [
  (1,1,4,0x424084040102109001),
  (1,2,10,0x8044108240846200022184020086119041108010844011020),
  (1,4,9,0x84620002218402180810086120001004802082008800),
  (1,6,4,0x30522484c230921488c1),
  (1,8,4,0x40121481014052048500),
  (1,10,4,0x38141500e138540504e0),
  (2,2,8,0x804410824090420002210002008401102008800),
  (2,4,8,0x804410824080822006219022188801086021040),
  (2,7,4,0x8e538805014e239402),
  (2,10,6,0x4014230102500c23094050900408c0),
  (3,1,6,0x823080030002208c0200c2008800),
  (3,2,4,0xc4410c040104311003),
  (3,3,6,0x4631880300c62184020086118c01),
  (3,4,4,0x20cc530c85214c331483),
  (3,5,6,0x28123488a328d22480a22892048ca0),
  (3,7,6,0x38923480e328d22480a228ce0388a0),
  (3,8,6,0x30903400c33010240cc230d00408c0),
  (3,10,6,0x30143508c33010240cc240d4050900),
  (4,3,4,0x64180040106019000),
  (4,4,6,0x100840804420024090802104011020),
  (4,6,4,0x30124480c431120490c0),
  (4,7,6,0x38524284e4484a429121490e1390a1),
  (4,8,4,0x28904408a429102410a2),
  (4,10,4,0x28144500a429140510a0),
  (5,3,6,0x1469194491140912465024451a405),
  (5,5,10,0x85294948921429210a50a4852a4252a524484a429121494a1),
  (5,9,4,0x125480050152049400),
  (6,1,4,0x18270980701c2609c06),
  (6,2,6,0x204a1180a01848128080284612006),
  (6,3,6,0x204a1180a118681a848020661a806),
  (6,4,4,0x1486214060188521805),
  (6,5,4,0x10a629006018a429804),
  (6,6,6,0xd294980900cc63240632523498c3),
  (6,7,4,0x4e638406018e139801),
  (6,8,4,0x906408060190241802),
  (6,9,6,0xd29498090252648c06019234a403),
  (6,10,4,0x146500060194051800),
  (7,2,6,0x1c491140901447124070244511c05),
  (7,3,6,0x11c691944902467194070244511c05),
  (7,4,6,0x9c892142909487224270a48521c25),
  (7,5,4,0xa72800701ca029c00),
  (7,7,10,0x2112949489084e7394270a48521c252a524484a429ce1390a1),
  (7,9,4,0x9274880701d2249c02),
  (7,10,6,0x3154751507414c741d4531d0551cc5),
  (8,1,4,0x142809408020250a005),
  (8,4,4,0x2089220090248822408),
  (8,6,4,0xc830008020c032000),
  (8,8,6,0x189294a0691890842468425224a102)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w11_0_ok : Pins (sq 11 l11) c11 0x152d79ff9145d8b7d252ab000 :=
  certifyPins lat11 w11_0 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w11_1 : List Entry := [
  (8,9,6,0x189294a0691a528488681a1224a462),
  (8,10,4,0x39548514e83a145520e5),
  (9,5,4,0x8a928809024a22a402),
  (9,6,4,0x200c930089224c032480),
  (9,7,4,0xe938009024e03a400),
  (9,10,6,0x48149101295004912540525204a440),
  (10,1,4,0x242a0a40a028290a809),
  (10,3,6,0x1206a0204a1a00a028681a84812808),
  (10,4,4,0x1148a2144a1288522845),
  (10,5,10,0x110aa0204a2840a004a82904812808120a42a844028a12a001),
  (10,6,4,0x8ca3080a028c232802),
  (10,7,8,0x104ea3904a190a828468120a42a8441a8e13a061),
  (10,8,4,0x10a4000a0290042800),
  (10,10,6,0x1014a5244a101294a8494a94052520)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w11_1_ok : Pins (sq 11 l11) c11 0x17ea706000000000000000000000000 :=
  certifyPins lat11 w11_1 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem small11 : GoalAt 11 := by
  have p : Pins (sq 11 l11) c11 0x17ea70752d79ff9145d8b7d252ab000 :=
    (joinPins w11_0_ok w11_1_ok)
  exact finish lat11 unique11 p (by decide +kernel) (by decide +kernel)

/- Order 17. 183 given, 176 protected, 0 splits, 106 forced placements. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def l17 := 0xf088e4018a35a928635d002023110a73356a4b99078469100a73110c5a9b07b8461a827010a9439707b1a31142b31007525107b9ac214e61b022039b07a12a594e40182d189907b9285a8e0310a21b8307b1aa5a126200a7188307b9ac5a9285b5095399078022190a63a96c425b07b820188a43992a5b9107b1a218026390a84a9707b9ac18820398a4639b07a12a590a6380221b5907b9285a8a439820189d07b1aa5a126390a2180307b9ac5a928398a418820
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def c17 := 0x1ffdefffe7ffe3ff45ffc0ffe77fe33fe55fe00fe7f763f1c5f5c0f0e7776333255540000
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def t17 : Unique.Trace :=
 (.units 46 0x16208210018c0286156a48b5a05a82ae6094a4041c21ee09078473802d601ef0108014c0a9c454a02a71913088942448022720d1806a94054812728931048c2244012d6055a82a5014e60a5205188284014e70263012940908046302210108408000
  (.units 60 0x12580d034601820081a54082b081183c8b20558e228795440ca18440e320419a2c8d1e36101b45090384c1e26901384850342c16150f0b8805e280a1c070b02c781e401012048d22458923cc920748b1a079d041080e038f41c824e180610d30e418384c3d2620a30f51482ca39441eb2106105a063d8320d18b4887b44ada4
  .solved))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem lat17 : IsLatin (sq 17 l17) := by
  apply checkLatin
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem unique17 : Determines (sq 17 l17) (clues 17 c17) :=
  Unique.determines _ _ t17 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w17_0 : List Entry := [
  (1,1,4,0x8400004200800100021),
  (1,3,4,0x18440104601804110061),
  (1,5,4,0x28480204a028081200a1),
  (1,7,4,0x384c0304e0380c1300e1),
  (1,9,4,0x48500405204810140121),
  (1,11,4,0x58540505605814150161),
  (1,13,4,0x68580605a068181601a1),
  (1,16,6,0x78201701e1801c170600805e0785c0),
  (2,2,4,0x10800008401000200042),
  (2,3,4,0x18820088601802208062),
  (2,6,4,0x30880208c030082200c2),
  (2,7,4,0x388a0288e0380a2280e2),
  (2,10,4,0x50900409405010240142),
  (2,11,4,0x58920489605812248162),
  (2,15,8,0x705e2601c278182701e1789c1609e0785c070980),
  (2,16,8,0x70202685c2801a2701e1789c168a00805e0789a0),
  (3,1,4,0x8c0200c220880300823),
  (3,2,4,0x10c0100c411040300443),
  (3,3,4,0x18c0000c601800300063),
  (3,5,4,0x28c8220ca228883208a3),
  (3,6,4,0x30c8120cc130483204c3),
  (3,7,4,0x38c8020ce038083200e3),
  (3,9,4,0x48d0240d224890340923),
  (3,10,4,0x50d0140d415050340543),
  (3,11,4,0x58d0040d605810340163),
  (3,14,4,0x70d8160dc170583605c3),
  (3,15,10,0x685e3609a378983601c270da268d82701e1789c170de0785c0),
  (3,16,8,0x60da44018468d0468203411a38110360e0081180),
  (4,4,4,0x21000010802000400084),
  (4,5,4,0x29020090a028024080a4),
  (4,6,4,0x31040110c030044100c4),
  (4,7,4,0x39060190e038064180e4),
  (4,14,4,0x71140511c070144501c4),
  (4,15,8,0x581e4481a46816478124491e0591a07916069120),
  (4,16,6,0x602044018480104412008118061100),
  (5,1,4,0x9404014240900501025),
  (5,3,4,0x19444114641904511065),
  (5,4,4,0x21401014812040500485),
  (5,5,4,0x29400014a028005000a5),
  (5,6,4,0x31441114c130445104c5),
  (5,7,4,0x39440114e038045100e5),
  (5,9,4,0x49504415244910541125),
  (5,13,6,0x415a668106401a569905419a069500),
  (5,14,4,0x71541515c170545505c5),
  (5,15,4,0x79540515e078145501e5),
  (6,2,4,0x11804018441100601046),
  (6,3,4,0x19824098641902609066),
  (6,4,4,0x21802018822080600886)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w17_0_ok : Pins (sq 17 l17) c17 0x71c5f5c0f0e7776333255540000 :=
  certifyPins lat17 w17_0 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w17_1 : List Entry := [
  (6,5,4,0x29822098a228826088a6),
  (6,6,4,0x31800018c030006000c6),
  (6,7,4,0x39820098e038026080e6),
  (6,11,4,0x59924499645912649166),
  (6,12,12,0x511864114660506405856010540184619445190441981615014158061100),
  (6,14,10,0x509c64114671106401846194451904601c271182619c070980),
  (6,15,4,0x79941519e178546505e6),
  (6,16,4,0x8194051a008014650206),
  (7,1,4,0x9c0601c260980701827),
  (7,2,4,0x11c0501c451140701447),
  (7,3,4,0x19c0401c641900701067),
  (7,4,4,0x21c0301c8320c0700c87),
  (7,5,4,0x29c0201ca228807008a7),
  (7,6,4,0x31c0101cc130407004c7),
  (7,7,4,0x39c0001ce038007000e7),
  (7,10,8,0x4994741927511074114651d2649d0641d4451904),
  (7,11,10,0x4956741927599074114651d2649d06511655994551d6459544),
  (7,12,10,0x4918741927609074114651d2649d06509846194441d8261902),
  (7,13,16,0x48da7681274954651d265116559945481a458d846156468924609a369183491a26992249da069120),
  (7,14,12,0x489c741927701074114651d2649d065098461944601c27118241dc071900),
  (7,15,6,0x485e7791274858461d2461de179181),
  (7,16,12,0x4820780927589a468164685c2491a271d22701e1789c159e00805e079160),
  (8,9,4,0x4a0200a1204802808128),
  (8,10,4,0x52040121405004810148),
  (8,11,4,0x5a0601a1605806818168),
  (8,12,8,0x610681a1846a06418d084118860da4411a36a103),
  (8,13,4,0x6a0a02a1a0680a8281a8),
  (8,14,11,0x70008021c04200000108409c84018462104601c2711827098061100),
  (8,15,13,0x78088221e06208021108405e84018462104601c271182701e1789c1785c070980),
  (8,16,12,0x800c832200720c0319084020841146521065098461944601c271182809c0),
  (9,1,4,0xa408024280a00902029),
  (9,3,4,0x1a448124681a04912069),
  (9,5,4,0x2a488224a82a089220a9),
  (9,8,4,0x42401025014040900509),
  (9,9,10,0x39d2931908320e9424e84a0c93a4c8419274a1074252649d06),
  (9,10,4,0x52441125415044910549),
  (9,11,4,0x5a440125605804910169),
  (9,12,4,0x62481225816048920589),
  (9,13,4,0x6a480225a068089201a9),
  (9,14,14,0x700c9325c0720c031908389c9320e9424e83a4c841146521065098461944601c271182),
  (9,16,4,0x824e03a600800e938209),
  (10,2,4,0x12808028481200a0204a),
  (10,3,4,0x1a8280a8681a02a0a06a),
  (10,7,8,0x324ea320e9228e8220ca3a8c93a4c83a08a32888),
  (10,8,4,0x42802029024080a0090a),
  (10,9,4,0x4a8220a9224882a0892a),
  (10,10,14,0x3194a29508320e9424e82a4ca3a8c9520aa3a8a8419274a1074954651d264294551d05),
  (10,11,4,0x5a8200a9605802a0816a)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w17_1_ok : Pins (sq 17 l17) c17 0x3e32fe55fe00fe7f763800000000000000000000000000 :=
  certifyPins lat17 w17_1 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w17_2 : List Entry := [
  (10,12,4,0x62882229826088a2098a),
  (10,14,4,0x72880229c07008a201ca),
  (10,15,4,0x7a8c1329e1784ca305ea),
  (10,16,16,0x800aa2aa00430a0001083020a220ca428c822cac228ab0208c2b08b2ac8a328882a00c2300882100),
  (11,1,4,0xac0a02c2a0a80b0282b),
  (11,2,4,0x12c0902c491240b0244b),
  (11,3,4,0x1ac0802c681a00b0206b),
  (11,6,4,0x32c8922cc93248b224cb),
  (11,7,10,0x2a4eb320e932ce8220ca3a8c93a4c8228ab32caa3a88b2ac8a),
  (11,8,18,0x4000b02d0042000001082a10b320e9424e82a4ca3a8c9228ab32caa1b08d1ac8c0348b2206d2346c3b0681ac08),
  (11,9,4,0x4ac0202d224880b0092b),
  (11,10,4,0x52c0102d415040b0054b),
  (11,11,16,0x2956b21108220ca428c8228ab32caa5a08b2ac8a328884114652106511655994542d645954451904),
  (11,12,26,0x60c0b02d8342c0318d082918b320e9424e82a4ca3a8c9228ab32caa1b08d1ac8c0348b2206d2346c3b068419274a1074954651d26511655994558d846156461d03),
  (11,13,4,0x6ac8222da26888b209ab),
  (11,14,4,0x72ca22adc2708ab289cb),
  (11,15,19,0x780ab2ade0430a000108285eb22cac0208c430882a00c230084018462104601c271182701e1789c1785c07098061100),
  (11,16,14,0x8008b22e0062080211082820b220ca428c8228ab32caa2ac8a32888401846210481180),
  (12,6,12,0x228cc220ca0b0c80a0ac030a80208c3308a328883202c2b0282a00c23008),
  (12,7,10,0x224ec320e9130e8220ca3a8c93a4c81288c3308a3a04c33048),
  (12,8,8,0x40c8c231034348318d082210c1b08d2206d43468),
  (12,10,10,0x5100c0314443004211082194c0208c43088411465210651904),
  (12,11,14,0x5904c1316453044319082156c220ca428c81288c3308a4114652106511655994559544),
  (12,12,10,0x2118c18d081b08d6348c2206d4346860da46b184411a36a103),
  (12,13,4,0x6b0200b1a06802c081ac),
  (12,14,15,0x700ac2b1c0430a000108209cc0208c430882a00c230084018462104601c2711827098061100),
  (12,15,18,0x7804c131e07304031908205ec220ca428c81288c3308a41146521065098461944601c271182701e1789c1785c0),
  (12,16,24,0x8006c1b2005a06018d082020c320e9424e82a4ca3a8c9228ab32caa1ac8c2b08b3b068589a468164411a36a103685c270da2701e1789c1805e079160),
  (13,1,4,0xb40c0342c0b00d0302d),
  (13,5,6,0x2a0cd034c8020ad334a83200d2b408),
  (13,7,16,0x1a4ed034e92a4ca3a8c9228ab32caa0248d1ac8c2b08b134891306d2346c2244d334493a40d23409),
  (13,8,4,0x43405035054140d0150d),
  (13,9,4,0x4b404035244900d0112d),
  (13,11,17,0x5906d1b5646a06418d081956d43468419274a1074954651d26511655994560da458d84411a36918361d03),
  (13,12,4,0x63401035816040d0058d),
  (13,13,20,0x18dad10908220ca428c81288c3308a1306d2346c6a04d1b44c3304841146521065098461944609a369183435a268d8261902),
  (13,14,4,0x73441135c17044d105cd),
  (13,16,19,0x8004d1360073040319081820d220ca428c81288c3308a1306d2346c1b44c41146521065098461944601c271182809c0),
  (14,3,4,0x1b82c0b86c1b02e0b06e),
  (14,4,4,0x2380a0388a2280e0288e),
  (14,5,4,0x2b82a0b8aa2a82e0a8ae),
  (14,6,10,0x128ce220ca238c80208c3308a328880304e2384c3300e1380c),
  (14,7,12,0x124ee320e9038e8220ca3a8c93a4c81288c3308a0304e2384c3a00e33808),
  (14,8,10,0x4100e0390443004211081210e0208c430880304e2384c1380c),
  (14,9,14,0x4980e03926438063190811d2e220ca428c81288c3308a0304e2384c419274a10749d06),
  (14,10,20,0x5144e139455344539d081194e320e9424e82a4ca3a8c9228ab32caa1ac8c2b08b1306d2346c1b84d419274a1074954651d26),
  (14,11,4,0x5b8240b9645902e0916e),
  (14,12,12,0x6000e0398063000211081118e0208c430880304e2384c1380c4018462104)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w17_2_ok : Pins (sq 17 l17) c17 0x7fe2f745fdc0ffe774000000000000000000000000000000000000000000000 :=
  certifyPins lat17 w17_2 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w17_3 : List Entry := [
  (14,13,18,0x6880e039a2638023190810dae220ca428c81288c3308a0304e2384c41146521065098461944609a36918368d82),
  (14,14,28,0x109ce085080a0ac030a80208c430881306d2346c0b44e1b84d7202e1b82c2b0282a00c2300840585601054018462104609a369183685c270da2439c170d81615014158061100),
  (14,15,4,0x7b841139e17844e105ee),
  (14,16,32,0x8002e0ba007b82039d081020e320e9424e82a4ca3a8c9228ab32caa1ac8c2b08b1306d2346c0b44e1b84d419274a1074954651d26511655994558d8461564609a369183685c270da2701e1789c1805e0),
  (15,2,8,0xb84f0304e03c4c0382f13c2e1300f0bc0e1380c),
  (15,3,10,0xb46f1306d13c6c0304e1b84d1b44c0382f13c2e1b80f0bc0e),
  (15,4,8,0x2c8f0248d0348b03c892240f22c0d23c0b23409),
  (15,5,4,0x2bc0a03caa2a80f028af),
  (15,6,4,0x33c2a0bcca3282f0a8cf),
  (15,7,6,0xa4ef23ce90a48c3b0893b02f23c2c),
  (15,8,14,0x4180f03d0643806319080a10f220ca428c81288c3308a0304e2384c0382f13c2e0bc0e),
  (15,9,20,0x4982f0bd264b82639d0809d2f320e9424e82a4ca3a8c9228ab32caa1ac8c2b08b1306d2346c0b44e1b84d13c2e419274a107),
  (15,10,4,0x53c0503d455140f0154f),
  (15,11,4,0x5bc0403d645900f0116f),
  (15,12,18,0x6080f03d8263802319080918f220ca428c81288c3308a0304e2384c0382f13c2e0bc0e41146521065098461944),
  (15,13,15,0x68c0f03da342c0318d0808daf12c8d0348b2206d434680b44e1b84d0382f13c2e23c0b6a103),
  (15,14,4,0x73c0103dc17040f005cf),
  (15,15,22,0x85ef001080208c430880304e2384c0382f13c2e7a00f0bc0e1380c230084018462104601c271182701e1789c143de0785c07098061100),
  (15,16,15,0x8000f03e0042000001080820f0208c430880304e2384c0382f13c2e0bc0e1380c2300882100),
  (16,1,6,0x3c300382f0402e0b8100c00f0bc0e),
  (16,2,8,0x38500b44e0404d0382f13c2e134100c00f13c0d),
  (16,3,8,0x1b08d0208c1b488034702206d240681b0102400c),
  (16,4,6,0x30900208c04088220102400c23008),
  (16,6,4,0x3400a040ca32810028d0),
  (16,7,12,0x24f0140e912c8d0348b0b44e2244d3b8490382f13c2e3ac100c00f23c0b),
  (16,8,15,0x40c100410342c0318d080211012c8d0348b2206d434680b44e1b84d0382f13c2e0c00f23c0b),
  (16,9,4,0x4c0a02c120480b028130),
  (16,10,4,0x54006041465181001950),
  (16,11,19,0x580100416042000001080157044008419274a1074954651d26511655994560da458d8468164411a36918361d0358d00),
  (16,12,4,0x64004041846101001190),
  (16,14,4,0x74002041c270810009d0),
  (16,15,4,0x7c001041e178410005f0)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w17_3_ok : Pins (sq 17 l17) c17 0xdfdefffe7800000000000000000000000000000000000000000000000000000000000000 :=
  certifyPins lat17 w17_3 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem small17 : GoalAt 17 := by
  have p : Pins (sq 17 l17) c17 0xdfdefffe7ffe2f745fdc0ffe777e32fe55fe00fe7f763f1c5f5c0f0e7776333255540000 :=
    (joinPins (joinPins w17_0_ok w17_1_ok) (joinPins w17_2_ok w17_3_ok))
  exact finish lat17 unique17 p (by decide +kernel) (by decide +kernel)

/- Order 18. 222 given, 195 protected, 21 splits, 385 forced placements. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def l18 := 0x5b5917a550720c511c83081f1835ca4b163020e2284868312b539f1680a20a0c71914f5a5916ba04184c0120a7639b08bd6a49c262910010daa73d6c8262511c61010c8725ea8362b6190020c223962b53130735e220d05398014c22e6ad8f504e401865408c509c0820c4c8b92f829ab38082184a6441cd5b22f4a861280e61208f545ae4ae0c2086831c202c52a7416d63c26410433940a5c18d745e941c05088c41a60f8ad8e5344430d0501c2e6a5f1531702a046200613b58b829e974403384a4408cb7b1496c22e
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def c18 := 0x67bcdea676df54f5573bbd800001ff997db576ecdf9ff007fdebff4fffde7ff1f7fdbdff75ffcdfff
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def t18 : Unique.Trace :=
 (.split 10798
 (.units 8 0x9d06c982d5418a9905f07304b96adca9ea
  (.split 13740
 (.units 6 0x15c5ec16c56e6298b14a92b629
  (.dead 49167))
 (.units 25 0xc5d15ed8ab8c58a58bdcc63152f4a97c60b1505eb7ab6b15b9ec22f5ec6ac8b582d8bdeb5d15ae7b16318bd495314a95316b52b62c
  (.split 8739
 (.units 8 0x50a328714424e052204940780c03c60d23
  (.split 3428
 (.units 7 0x56801c00820743138759c0b081561
  (.dead 37895))
 (.units 25 0x1a2806a40479c138e194706d38559c1bca11a106b085884244a0dc2051103898330c062406c22161c044015a007002081d3c4e1d64
  (.split 3344
 (.units 8 0x4a05a51242a181d0d1088851c001e00890
  (.split 42
 (.units 24 0x8388314430de206d0606871a818d210c906650733008d60c8b02460413040180cac0257830bd3058086e0c57033b911d8806c
  .solved)
 (.units 8 0xc57033b911d89c6c0016060bc39940c2a
  (.dead 38924))))
 (.units 1 0x1510
  (.split 44
 (.units 5 0x80f00c17801a839940c2a
  (.split 3310
 (.units 13 0x104c06460122c181614490664841a428d6046f0638021b8315c08ec
  (.dead 204))
 (.units 11 0x3144421a0c0d0e86080302092144c06648433019d808ee
  (.dead 273))))
 (.units 1 0x1002a
  (.split 3274
 (.units 4 0x4e868733038d410c9
  (.split 3345
 (.units 16 0xc57033b810dc186f0617812b030580c0c0a058322c08d614690636881c420a2210c
  (.dead 175))
 (.units 11 0x324011dc0cae0c57830bc01d8088c0256060b01a182111
  (.dead 240))))
 (.units 2 0x18d41cca
  (.split 2188
 (.units 15 0x23b8195c18af0617803b00958182c06260433028920cc90834851ac09160c90
  (.dead 240))
 (.units 14 0x20980c8c02458302c28920cc90834851ac08de186e0477033c000e10890
  (.dead 204))))))))))))
 (.units 1 0xa123
  (.split 3525
 (.units 5 0xa14610e38889423ca09c2
  (.split 6696
 (.units 9 0xd610ad0848841b4016200111878900c440e26
  (.dead 356))
 (.units 11 0x46841ac215670ad00380004061e0706f18079c1a8e9948
  (.dead 423))))
 (.units 1 0x21c5
  (.split 3557
 (.units 4 0x48d08479c244a01e3
  (.split 5664
 (.units 11 0x249c1ace1d6406c2014881b840a2203120788c2ac20e21
  (.dead 455))
 (.units 11 0x34a0328c214706c30661c1244052706e10271c1b4e95a0
  (.dead 328))))
 (.units 2 0x1c4a11e5
  (.split 6696
 (.units 12 0x6b08568424420da00b100088c3c48058406c3065181a902226
  (.dead 356))
 (.units 9 0xd610ad0848841b4016200111878900c440a28
  (.dead 356))))))))))))
 (.units 1 0xaa0e
  (.split 13740
 (.units 5 0x12db15ab72f6a54a92b629
  (.split 17868
 (.units 10 0x15460b18d5d16ac5315318ba0b5cf6298ad4c18ae2c
  (.dead 45072))
 (.units 12 0x56e62e8b14c18b9eb5315af82d8a54aa2a5ef52f4b97c6345d1
  (.dead 50188))))
 (.units 1 0x135a9
  (.split 9769
 (.units 4 0x98a8295314c16bd49
  (.split 12845
 (.units 17 0xbd6e5b172f8315b58c5cc60962e7b16ad8aa2c54f5318a97a54bdeb5f182f635741ab18c
  (.dead 49166))
 (.units 11 0x2b8c55b9ec22f60b72d8b95b58c5cc60962d5b16458b18d
  (.dead 50193))))
 (.units 2 0x17c52a549
  (.split 17868
 (.units 19 0x2c5415320b22d58c62f5317b1aba0d60962d5b15b58ba2c53062e7ad4c56be0b55152f7a98a54c631
  (.dead 48144))
 (.units 15 0x304b16ad8ba2c53062e7ad4c56be0b5ef52f4b97adeadac56e7ab8c57b6345d1
  (.dead 50188)))))))))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem lat18 : IsLatin (sq 18 l18) := by
  apply checkLatin
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem unique18 : Determines (sq 18 l18) (clues 18 c18) :=
  Unique.determines _ _ t18 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w18_0 : List Entry := [
  (0,0,4,0x20d8000d0360083400),
  (0,1,4,0x822a8802a0aa208a820),
  (0,3,4,0x1822c8806c1b2208b060),
  (0,4,4,0x2020b8008b22e0082c80),
  (0,5,4,0x2820c800ac2b200830a0),
  (0,7,4,0x3820e800ee3ba00838e0),
  (0,8,4,0x401ac6810c431a06b100),
  (0,9,14,0x8a14650e2650127499478022788e0780d204a22089e0089d4851a2889d2381e2348203),
  (0,10,20,0x8918650e2661d4688e075198760927802274994789e0050a20821408a1224922289d8461a2450d28481484820389d2381e23),
  (0,11,12,0x68d27481678022788e07581a769d6058e2089e0081da089d2381e2348203),
  (0,12,27,0x682077818760927581a770a2780de789167495c789e0081180605a06862070e2589de5789c570d224922289dc289d8459e246056489d2378223495e359da16962189d61),
  (0,14,18,0x8918650e2661d4688e075198760927802274994789e0071220809c070d22481c289d8461a244820389d2381e23),
  (0,15,6,0x88e078022779e2088de079e03801e3),
  (1,2,4,0x1062988449126218a441),
  (1,3,4,0x185b1684711c5a16c461),
  (1,5,4,0x2856c584ac2b1615b0a1),
  (1,8,4,0x4062c8850c432218b101),
  (1,9,12,0x88e07581a7802276856789e0081da068620482038052358d2149e2189d61),
  (1,10,14,0x89186622265198758627891676054789d8459e246056451a2889d485122189d615a141),
  (1,12,14,0x6820780587581a7612278916789e0081da06862089d8459e2460564591816022189d61),
  (1,14,23,0x8a14650e2672127499476856780227505c788e07581a76862089e0081da071a2289dc250d2889d4848a2889d2381e234820389d6172221589c1),
  (1,15,23,0x61d4650e26891866092749947705e78916758627689c751987785a770d224922289dc26056459e2489d8489d2349a2369de189d6178a2159da1),
  (1,16,12,0x685678022788e07581a76862089e0081da081e238860389d6180e2158201),
  (2,1,4,0x89cf7082f0bdc273c22),
  (2,3,4,0x18a2e8886e1ba228b862),
  (2,4,4,0x2092c4888c231224b082),
  (2,5,4,0x289cc708ac2b1c2730a2),
  (2,7,4,0x38a2c888ec3b2228b0e2),
  (2,10,24,0x721278894780de752227495c768207785a76862089e0081da089de570e25789c57214251e2289dc250d2889d4848a2889d23495e37822369621881a1),
  (2,11,23,0x8a14650e2672127499478096752227689c788e07581a76862089e0081da0705625822289dc250d2889d4848a2889d2381e234820389d6159a21),
  (2,12,22,0x6092780de76856770a27495c788e0758987785a789de570e25789c570d226062289dc249d8289d23495e381e2379e0389d616962159da1),
  (2,13,14,0x68d2780de77962788e07489a789de570e25789c5695c271da289d23495e381e2379e03),
  (2,15,24,0x88e0772127785a780227509e76a147495c789e0081da06862070e2589de5789c57a222715e289dc250d2848a2889d484820389d2381e23881a169621),
  (2,16,31,0x6222689186721276a14780de78916761227495c778a0751987581a76862089e0081da089de570e25789c58162289dc2702026056459e2489d8450d2889d4848a2889d23495e37822389d6159a21),
  (3,0,4,0xe2c88c0c032238b003),
  (3,1,4,0x8dea78c2a0a9e37a823),
  (3,3,4,0x18e2d88c6d1b6238b463),
  (3,5,4,0x28d2c48cac2b1234b0a3),
  (3,6,4,0x30d2a48cca329234a8c3),
  (3,7,4,0x38d2e48cee3b9234b8e3),
  (3,10,12,0x50e268a14688e075222780de778d4751a2889d4879e0381e2351de389943),
  (3,11,26,0x8a14650e26609274994750d678022788e0769187581a76862089e0081da08a122492226056459e2489d8450d2889d4848a2889d23811635a2234820389d6159a21),
  (3,12,22,0x60927695e78916758627495c770d87785a789de570e25789c570d224922289dc26056459e2489d8489d2360a234918389d616962159da1),
  (3,13,12,0x8918650e2661d465198768d2760da74994789d8461a2489d2349da369223),
  (3,14,20,0x61d4650e268918660927499478916770a2758dc75198770d224922289dc26056459e2489d8489d2370623489c389d6159a21),
  (4,3,4,0x1922b8906b1ae248ac64),
  (4,4,4,0x2122c8908c232248b084),
  (4,5,4,0x2918c610ac2b184630a4)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w18_0_ok : Pins (sq 18 l18) c18 0x381f3adbcba75cb0dfbb :=
  certifyPins lat18 w18_0 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w18_1 : List Entry := [
  (4,6,4,0x3116c590cc331645b0c4),
  (4,8,4,0x41190611104418464104),
  (4,9,16,0x8918650e2661d4688e075198781127612274994789e0081a2089d8460d24482244820389d2381e23),
  (4,10,12,0x89186622265198761227891675914789d8459e2451d646214451a2889d48),
  (4,13,16,0x8918650e2661d465198760927711a749947689c770d224922289dc289d8461da468a2489d2349a23),
  (4,14,22,0x61d4650e2689186609274994780de770a27791c788e075198789de579a2570d224922289dc271624609c489d8489d23495e381e2379e03),
  (4,15,27,0x6222689186609276a147491e78022788e0751987785a76862089e0081da089de579a258a12249222615e478e2489d8450d2889d4848a2889d2381e234820369621881a1),
  (4,16,20,0x8918650e2661d465120768d27785a780de74994789e0081da06862079a2589de5602048198489d2378223495e3881a169621),
  (5,0,4,0x15cc7140c031c573005),
  (5,2,4,0x1162c8944c132258b045),
  (5,3,4,0x19631894711c6258c465),
  (5,5,4,0x295ec794ac2b1e57b0a5),
  (5,6,4,0x315ea794ca329e57a8c5),
  (5,8,4,0x415d171511445c574505),
  (5,9,16,0x5952780de76856748e2788e07785a778d2589de54862589d23495e381e2379e0389d616962159da1),
  (5,10,19,0x50e268a14688e07721275222781547495c750de571945789c571a2289dc250d2848a2889d4879e0389d2381e23495e3),
  (5,11,12,0x695e78916758627785a789de578565592258956459e2489d616962159da1),
  (5,12,12,0x695e78916758627785a789de561e2579185605645958489d616962159da1),
  (5,13,17,0x50e268a14688e0768d27515a77962780de74994779da56a22589de551a2889d4879e0389d2381e23495e3),
  (5,16,17,0x7160768d27785a780de7495c789e0081da0686207820570e2589de581dc589d2378223495e3881a169621),
  (6,0,4,0x1a2d8980d036268b406),
  (6,1,4,0x9a2f8982f0be268bc26),
  (6,2,4,0x11a3189851146268c446),
  (6,3,4,0x19a29898691a6268a466),
  (6,4,4,0x21a2b8988b22e268ac86),
  (6,5,4,0x29a2c898ac2b2268b0a6),
  (6,6,4,0x31a2a898ca32a268a8c6),
  (6,7,4,0x39a2e898ee3ba268b8e6),
  (6,8,4,0x41a3089910442268c106),
  (6,9,12,0x88d264962688e077992748e2780de779a2589de579e0389d2381e23495e3),
  (6,11,21,0x58a268856688e0768d27785a75862780de771967495c770e2589de5789c571a2289dc279e0389d2381e23495e359da16962189d61),
  (6,13,4,0x69a27899a769e2689da6),
  (6,14,26,0x702268a146515c688e0772127785a752227695e749947819c789e0081da06862070e2589de5789c571a2289dc250d2848a2889d484820389d2381e23881a169621),
  (6,15,10,0x78626895e6785a7599e76856779a2589de559da16962189d61),
  (6,16,15,0x882068122661a0769187581a7802278916789e0081da06862089d8459e246056459a2189d61),
  (7,1,4,0x9d4c51c2c0b14753027),
  (7,2,4,0x11db169c51145a76c447),
  (7,3,4,0x19e2a89c6a1aa278a867),
  (7,4,4,0x21d8c61c8c2318763087),
  (7,5,4,0x29dac69cac2b1a76b0a7),
  (7,6,4,0x31e2c89ccc332278b0c7),
  (7,8,4,0x41d6c59d0c431675b107),
  (8,1,4,0xa22c8a02c0b2288b028),
  (8,3,4,0x1a12e4a06e1b9284b868),
  (8,5,4,0x2a14c520ac2b148530a8),
  (8,7,4,0x3a12c4a0ec3b1284b0e8),
  (8,8,4,0x42150521104414854108),
  (8,11,19,0x8a14650e2668d274994780de75222788e07785a789de579a2589d48505685962889d23495e381e2379e036a16159da1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w18_1_ok : Pins (sq 18 l18) c18 0x9aa005f9ebff4fdb5e740000000000000000000 :=
  certifyPins lat18 w18_1 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w18_2 : List Entry := [
  (8,12,6,0x52186622268a1468998851a2861948),
  (8,13,15,0x50e268a14688e0768d27821a7522274994789e0081a2051da86822889d484820389d2381e23),
  (8,14,12,0x8a14650e267212749947522278a1c750d2889d4871e2849dc889d2349a23),
  (8,15,19,0x891866222651987785a758627621e7891676a14779a2589de589d8459e246056479228515e889d4859da16962189d61),
  (8,16,17,0x891866222651987581a761227891676a1476a20081da089d8459e2460564502088062889d4859a2189d61),
  (9,0,26,0x1b1103b070438f00450c4244c2ac8c1446c3a40c1c0ec23cac2ac6f1b8af1b08b0406b2340b1c4490386912c090246d1b00d2bc6e1b0ee3b0ae141111b05143471),
  (9,1,21,0x1b11042c903b070230f02c10c3c08c0242c0bc6c42c0c1c0ec23cac1b02f2ac6f0b0af1b08b0406b2340b1bc290b4690246d1b00d),
  (9,4,10,0xa48c2bc2c23cac1b02f2ac6f0b0af1b08b2246b1ac8923c69),
  (9,5,4,0x2a46c1a4ac2b0691b0a9),
  (9,7,15,0x1a82c3b86c324ec2a8cc0b8ac1b02f0a46f33c2a0b06a1b0ca3a8691b8e92bc6e1b0ee3b0ae),
  (9,8,12,0x1b11042c903b070230f02250c3c08c4406c1c0ec1b08b2246b1c10942c69),
  (9,9,27,0x536308a55052e0c7358c8252c5be2c8b96c6414c4c5cc7462f8b16f5b1cf8b12a4c22a8b60b8262b529294ba298b14963a0d8b18d82e2d8b20e5b22e83d6e72a318bdd1),
  (9,11,20,0x5319063a308a55073a0c8418c5b92c6256c4c5cc7462f8b16f5b1cf8b12a4c22a53d695c1498b20e8292e4be2e72a318bdd1),
  (9,12,12,0x536308a5506a58c8a5ac5262c6414c53589631a96b2298b1498b18d6422d),
  (9,14,16,0x5319063a308a55052e0c8418c72dec6414c7a5cc7ba0b8262b8b1eb72e298b149531c98b20e8422e),
  (9,15,22,0x5319063a308a55052e0c8418c5b92c7ae2c4a5ec8b96c6414c8b12a4c22a7ba0b8262b8b1eb7aa2952de98b1498b20e8292e5b22e4b16e),
  (9,16,16,0x5319063a308a5505a60c8418c5262c8b96c6414c5c22f8b16f53a0983e298b1498b20e5b22e83d6e),
  (10,0,22,0x33049140691a8c93350c4244c3c08c0346c2280c1c0ec124cc1b08b2246b0410d4286d1b00d02c6a3340a1b0ca1b11042c903b070230f0),
  (10,2,12,0xa84c1a82c3286c124cc3444a1302a0b06a1b0ca344691a8c91b05112471),
  (10,4,27,0x344691a8c93350c2c44c4288c3b86c1c0ec124cc23cac2bc6e1b0ee3b0ae1b08b2246b1c50d4286d32c8a2406a1b0ca141111b051434711b1103b070438f02ac6f1b8af),
  (10,5,16,0x1b110424703350c4244c2b40c124cc028ac2b46a1b0ca330aa33049140691a8c90410d4286d1b00d),
  (10,7,20,0x1b11042c90238702c10c4244c3c08c128ec23cac2ac6f1b8af338ea3a4ca1b08b2246b33049140691a8c92bc6e1b0ee3b0ae),
  (10,8,16,0x1b1103b070438f03a90c4244c3286c1c0ec124cc3410a4386a1b0ca33049140691a8c93a46e1b0ee),
  (10,10,12,0x7292c8a5ac6c62c4c5cc8b12a5322a4a54a545a96a9498b1b172a316b1d1),
  (10,11,17,0x73a0c5b92c829ec7a96c4c5cc7462f8b16f5b1cf8b12a7ba2a5b1ea4bd6a8b20e8292e4be2e72a318bdd1),
  (10,12,19,0x8b59063a307b60c5a98c6362c829ec8b96c7c18a6392a4adea7c22b8b1eb63a0d8b18d82e2d8b20e8292e5b22e4b16e),
  (10,13,12,0x7292c8a5ac6c62c4c5cc8b12a4c5aa6a62a8a9a96b2298b1b172a316b1d1),
  (10,14,17,0x8b59063a3073a0c8418c5b92c4aa2c8b96c629cc8b12a7362a4b1ca8b18d6422d8b20e8292e5b22e4b16e),
  (10,16,16,0x6aa0c5b92c745ac83a2c8b96c4c5cc4ba0a8b12a8462a8b20e8292e5b22e4b16e8b1b172a316b1d1),
  (11,1,12,0x2ac8c1a82c0bc6c23cac1b08b23c2b0a86b1ac2a0b06a1b02f2ac6f0b0af),
  (11,2,19,0x1b11042c903b070230f00450c3ac4c1446c42c0c1c0ec0244b1408b2340b1c449140690246d1b00d141111b05143471),
  (11,5,17,0x1b11042c903b070230f02c10c4244c3c08c22c6c1c0ec12cac1b08b2c46b230ab1c449140691b05112471),
  (11,6,12,0x2ac8c1a82c0bc6c23cac1b08b3306b228cb33c2a0acca1b02f2ac6f0b0af),
  (11,7,17,0x1b11042c90238702c10c3c08c42c0c02cec23cac2ac6f1b8af1b08b0406b3b00b238eb2bc6e1b0ee3b0ae),
  (11,8,16,0xad0c3c08c2bc2c4406c1c0ec23cac2410b1b08b43c6b1b11042c903b070230f01b02f2ac6f0b0af),
  (11,9,24,0x7b60c7358c62d2c5be2c829ec8b96c4c5cc7462f8b16f5b1cf8b12a7ba2a4adea7a92b4b62b8b1eb63a0d8b18d82e2d8b20e5b22e83d6e72a318bdd1),
  (11,10,22,0x52e0c5b92c745ac7ae2c829ec8b96c6ad4c4c5cc8b12a7ba2a4adea7ba0b5462b8b1eb8314b8b20e8292e5b22e4b16e8b1b172a316b1d1),
  (11,11,31,0x536308a5507b60c7358c5b92c8a5ac5262c829ec4ad6c6414c6bdcc7462f8b16f5b1cf8b12a7ba2a4adea5aa2b8b1eb7bd6b545a96b2298b14963a0d8b18d82e2d8b20e8292e4be2e8b1b16c231),
  (11,12,24,0x7b60c8ad8c5b92c6362c829ec73d6c4c5cc7462f8b16f5b1cf8b12a7ba2a4adea7b58b6322b8b1eb63a0d8b18d82e2d8b20e8292e4be2e72a318bdd1),
  (11,13,23,0x8b59063a307b60c8418c5adac6362c72dec8b96c6bdcc7462f8b16f5b1cf7c5ab6be2b8b1eb63a0d8b18d82e2d8b20e5b22e83d6e8b1b16c231),
  (11,14,14,0x73a0c5b92c4aa2c8b96c82dcc8b12a7ba2a4adea729eb7b1cb8b20e8292e5b22e4b16e),
  (13,1,23,0x1c449140690450c4244c3b42c1446c2b40c1c0ec0b8ac2bc6e1b0ee3b0ae03c2d0b86d1b00d141111b051434711b1103b070438f01b02f0a46f),
  (13,2,24,0x450c1b44c3c08c1446c42c0c2b8ec23cac2bc6e1b0ee3b0ae1b08b0406b2340b0444d1306d1b00d141111b051434711b11042c90238702ac6f1b8af),
  (13,4,24,0x1b1103b070438f00450c2c44c1348c3b86c42c0c1c0ec23cac2ac6f1b8af1b08b0406b2340b02c8d2446d1b00d2bc6e1b0ee3b0ae141111b05143471),
  (13,5,14,0x2c10c3c08c22c6c1c0ec434ac1b08b0406b2340b2ac0d030ad1b11042c903b070230f0),
  (13,6,22,0x3350c3c08c2bc2c0346c42c0c1c0ec0b4cc23cac1b08b0406b2340b0410d33c6d1b00d430cd1b11042c903b070230f01b02f2ac6f0b0af),
  (13,7,31,0x344691a8c90450c2c44c3c08c1a82c3286c42c0c234ec124cc0b8ac2bc6e1b0ee3b0ae1b08b0406b2340b3ac6d1b00d038ed33c2a0b06a1b0ca141111b051434711b11042c90238701b02f0a46f),
  (13,9,19,0x536308a5507358c5352c8a5ac6c62c6414c4c5cc8b12a4c22a545a96b2298b1498b18d6292d4a62d8b1b172a316b1d1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w18_2_ok : Pins (sq 18 l18) c18 0xbd800001ff997db576ecdf000000000000000000000000000000000000000 :=
  certifyPins lat18 w18_2 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w18_3 : List Entry := [
  (13,10,6,0x8b59053630635505418d6422d8c14d),
  (13,11,17,0x536308a5507358c8a5ac5262c6414c6bdcc7356f5b1cf545a96b2298b1498b18d5c62d63d6d8b1b16c231),
  (13,13,19,0x8b59063a3073a0c8418c5b92c6362c8b96c4c5cc8b12a4c22a8b18d645ad6aa2d8b20e8292e5b22e4b16e735b16b1d1),
  (13,14,15,0x8b59063a3073a0c8418c6362c8b96c5b5cc5c22f8b16f8b18d73e2d631cd8b20e5b22e83d6e),
  (13,15,12,0x8b59063a307b60c8418c6362c8b5ec63a0d8b18d7b22d831ed8b20e8422e),
  (14,0,18,0x1b1103b070438f03350c4244c3b86c1c0ec124cc3246a1b0ca33049140691a8c90410d4380d0286e3b40e1b0ee),
  (14,1,12,0x2c10c4382c3b86c1c0ec0b8ac2b02e0c06e1b0ee3b0ae1b1103b070438f0),
  (14,2,20,0x1b1103b070438f03350c4244c3b86c1c0ec124cc3246a1b0ca33049140691a8c91c50d4286d3c44e1346e1b0ee1411143851),
  (14,4,6,0x3b890230f03b86c1c0ec1c08e2306e),
  (14,6,27,0x1b11042c90238703350c3c08c1a82c0346c42c0c2b8ec238cc0b8ac1b02f2ac6f0b0af33c2a0b06a1b0ca1b08b0406b2340b0410d4286d1b00d2bc6e1b0ee3a8ce33cae),
  (14,8,14,0x1c449140691390c4244c3b86c1c0ec3c10e4446e1b0ee1b051124711b1103b070438f0),
  (14,10,22,0x52e0c7292c8a5ac6c62c829ec7b94c4c5cc8b12a7ba2a4adea7ba0b8262b8b1eb545a96b2298b1498b20e52e2e8254e8b1b172a316b1d1),
  (14,12,12,0x8b59063a304b98c5b92c6362c8b96c8b18d6422d8c18e6312e5b22e4b16e),
  (14,13,26,0x8b59063a3052e0c8418c639ac5be2c8b96c7254c6bdcc7462f8b16f5b1cf8b60b8262b545a96b2298b14963a0d8b18d82e2d8b20e5a5ae6b62e83d6e8b1b16c231),
  (14,14,12,0x5319063a308a55073a0c8418c6414c539cc542298b1498b20e7262e831ce),
  (14,15,20,0x5319063a308a55052e0c8418c8a5ac7ae2c6b9ec6414c7ba0b8262b8b1eb545a96b2298b1498b20e7c62e82dee8b1b16c231),
  (15,0,23,0x1c449140690450c4244c2bc2c3b86c13c0c1c0ec0b8ac2bc6e1b0ee3b0ae0246d1b00d141111b051434711b1103b070438f01b02f0446f0b40f),
  (15,2,14,0x33c4c1a82c0bc6c124cc0c44f1b02f1286f33c2a0b06a1b0ca344691a8c91b05112471),
  (15,4,23,0x33049140691a8c93350c4244c03c8c1a82c0bc6c2b40c124cc23cac0410d4286d1b00d33c2a0b06a1b0ca1b110424702b08f1b02f2346f0b0af),
  (15,6,14,0x1a82c3286c2b8ec3bccc0b8ac1b02f3386f0a8cf33c2a0b06a1b0ca2bc6e1b0ee3b0ae),
  (15,7,12,0x2bc2c3b86c1c0ec0b8ac2bc6e1b0ee3b0ae3b0701bcf01b02f3c06f0b8ef),
  (15,8,12,0x3bd10438f02bc2c3b86c1c0ec0b8ac0c10f1b02f4306f2bc6e1b0ee3b0ae),
  (15,9,6,0x5be2c8b96c8b92f4b22f5bd2e4b16e),
  (15,10,27,0x52e0c5b92c8a5ac7ae2c829ec73d6c4bd4c6bdcc7462f8b16f5a54f545cf8b12a7ba2a4adea7ba0b8262b8b1eb545a96b2298b1498b20e8292e4be2e8b1b172a316b1d1),
  (15,12,20,0x5319063a308a55052e0c8418c5be2c8b96c6414c5b58f62e2f8b16f8b60b8262b542298b14963a0d83d8d8b20e5b22e83d6e),
  (15,13,12,0x73a0c83dac5be2c8b96c6bdcc731af6ba2f8b16f5b1cf8b20e5b22e83d6e),
  (15,15,18,0x5319063a308a55052e0c8418c5be2c8b96c6414c7a62f5adef8b16f7ba0b83deb542298b1498b20e5b22e83d6e),
  (15,16,14,0x8b59063a3063e0c8418c5be2c8b96c5ba0f8362f8b16f8b18d6422d8b20e5b22e83d6e),
  (16,0,20,0x33049140691a8c93350c4244c1a82c0346c0c00c124cc0410d4286d1b00d33c2a0b06a1b0ca1b11003c70434101b02f0a46f),
  (16,1,26,0x1c449140693350c4244c1402c3b86c1c0ec2a8cc0b8ac2bc6e1b0ee3b0ae1c50d4286d33c2a0b06a1b0ca141111b051434711b1103a8300c470438f01b02f0a46f),
  (16,2,12,0x1a450130903b070230f02404c3c08c1446c1c0ec1c449140691b05112471),
  (16,5,12,0x1b1102a870430b02c10c4244c124cc340ac3246a1b0ca33049140691a8c9),
  (16,6,22,0x3350c2ac8c1a82c0bc6c42c0c040cc23cac1b08b0406b2340b0410d4286d1b00d33c2a0b06a1b0ca1b11033470428d01b02f2ac6f0b0af),
  (16,9,10,0x8a9304c6306c12c745ac4c5cc8b12a4c22a8b1b172a316b1d1),
  (16,11,15,0x5a6308bd708a5ac5be2c5416c7254c6bdcc7462f8b16f5b1cf545a96b2298b1498b1b16c231),
  (16,13,21,0x8c5b06ae3073a0c5b92c7c1ac6c62c829ec8b96c4c5cc8b12a7ba2a4adea7c22b8b1eb8b20e8292e5b22e4b16e8b1b172a316b1d1),
  (16,14,4,0x7422c8c1cc732308b1d0),
  (16,15,26,0x8b5907be30629f07b60c8418c7292c6362c5c1ec8b96c4c5cc7462f8b16f5b1cf8b12a7ba2a4adea7c22b8b1eb63a0d8b18d82e2d8b20e5b22e83d6e72a318bdd1),
  (16,16,12,0x8ba1082a304c20c5b92c83a2c8b96c8b12a4c22a8b20e8292e5b22e4b16e),
  (17,0,12,0x1c449140690450c4244c1446c1c40c141111b05103071430111b11042470),
  (17,1,19,0x1c449140692c10c4244c3c08c1446c1c0ec23cac1b08b2246b1b05113c310ac711b11042c903b070230f02c42f0b0af),
  (17,4,19,0x2c44c3448c1a82c0bc6c124cc23cac1b02f2ac6f0b0af33c2a0b06a1b0ca1b08b2246b344691a8c91b05112c9122871),
  (17,5,15,0x1b1103b070438f02c10c4244c1446c1c0ec3c4ac1c449140693a46e1b0ee1b0512b871130b1),
  (17,6,6,0x1c44934469144c932451124711a4d1),
  (17,7,17,0x2c44c1a82c3286c124cc0b8ac1b02f0a46f33c2a0b06a1b0ca344691a8c92c4ee3b0ae1b0513bc71138f1),
  (17,9,23,0x5319063a308a55052e0c8418c7c52c8a5ac6c62c72dec6414c4c5cc7ba0b8262b8b1eb545a96b2298b1498b20e8422e731318b1b14ae316b1d1),
  (17,10,14,0x8a5ac5262c73d6c5c54c6bdcc7462f8b16f5b1cf545a96b2298b1498b1b153e316a551),
  (17,11,12,0x745ac5be2c8b96c6bdcc7462f8b16f5b1cf5b22e8c56e8b1b15ba316bd71)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w18_3_ok : Pins (sq 18 l18) c18 0x3bcdea676df54f5573b0000000000000000000000000000000000000000000000000000000000000 :=
  certifyPins lat18 w18_3 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w18_4 : List Entry := [
  (17,12,14,0x536308a5505458c8a5ac6c62c6414c545a96b2298b1498b18d6422d6b5918b1b162631),
  (17,15,23,0x8b59063a307b60c8418c745ac5be2c645ec8b96c6bdcc7462f8b16f5b1cf7c22b8b1eb63a0d8b18d82e2d8b20e5b22e83d6e8b1b17b6316adf1),
  (17,16,12,0x745ac5be2c8b96c6bdcc7462f8b16f5b1cf5c60e83d6e6ba118b1b183231)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w18_4_ok : Pins (sq 18 l18) c18 0x640000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  certifyPins lat18 w18_4 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem small18 : GoalAt 18 := by
  have p : Pins (sq 18 l18) c18 0x67bcdea676df54f5573bbd800001ff997db576ecdf9aa005f9ebff4fdb5e7781f3adbcba75cb0dfbb :=
    (joinPins (joinPins w18_0_ok w18_1_ok) (joinPins w18_2_ok (joinPins w18_3_ok w18_4_ok)))
  exact finish lat18 unique18 p (by decide +kernel) (by decide +kernel)

/- Order 19. 230 given, 216 protected, 18 splits, 449 forced placements. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def l19 := 0xa2990101c43239ac7a6128acc908064114e882e4a6ba2f6146b120e40980c73e324c14d09c8c11468019b283a2f5a540308f2404851ae2a4c1ae63d01010f030c458b12b7a9ae91d0329831010497b9aa93170180e6208ae4064a5c1917b52412025180cd3bd3192d8a8384428c0641c2f541ac72d328c1c97b5528b16718820214c87418d5c5327a80518826220ed5ba5163d4980404188a8399ea8b92b6c24c104061a0e42a5b28c1ea62dc310408398a4649f0525cb8b4862a0e0088728c16e6b1ea494883982018a2f5258e5b612320e4288600ad8d53e504ba28398a418820
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def c19 := 0x1fffb3ffd47ff5afffddffdabff697ee00ffde1ffcf3ffd97c5def8ff9aafe367d112fc0bd39d21630f19500000
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def t19 : Unique.Trace :=
 (.units 40 0x50042809d380ea0464e132601940ca9c4550422719141469c834601a32153088942448022029141849ca246112620941c29cc150802738131808c6048402000129408420425420315280a884044012310529028401
  (.split 17550
 (.units 13 0xacad56348b0b068563c312015110c85824408c12490d244881e288f
  (.split 17489
 (.units 23 0x10138701c40101e770e3c0696044ac1a66124308a1a486d14068942c88d6480b1e25913a8481438ca22648d0244892344d
  (.dead 80))
 (.units 6 0x701424091a649134490223051
  (.dead 202))))
 (.units 1 0x408e
  (.split 17553
 (.units 12 0x96160d2c08958acad5634900a888642c121a4609248881e288f
  (.split 9452
 (.units 6 0x701424091a64913287198490c
  (.dead 234))
 (.units 10 0x8020384e1e070d134889224091a6491328701524ea
  (.dead 80))))
 (.units 1 0x3491
  (.split 9234
 (.units 8 0x5285a93a948922c32220789230511e4492
  (.split 12369
 (.units 21 0x34101c07112b4689a444b1e058d0ac7862442a20050e32889a3481164868b1b490d634c92234cb026501b300c
  (.dead 176))
 (.units 11 0x1202c88d22c091a080e3c089dc3c0e9c27501426098b011
  (.dead 107))))
 (.units 1 0xa492
  (.split 17423
 (.units 25 0x30111a0810140709c3c4b1285911ac90163c0e1a268e028889224099a64ab1a4896034ac16160d0ac7862402a22190b0488918288f
  (.dead 81))
 (.units 4 0x54368a230891e280f
  (.split 17458
 (.units 7 0x2b2b558d22c1216160d0ac7862402a
  (.split 17617
 (.units 18 0x681a444912049102849d444ee1e760e3c08960490d2285894306958486b223612330719434c9
  (.dead 77))
 (.units 1 0x48d1
  (.split 17485
 (.units 8 0x1c05113246892240922088c144681a490d
  (.dead 202))
 (.units 1 0x344d
  (.split 12369
 (.units 16 0x1e0589028719424492264cd0249216250c2235921b08958b4b0a0084c030901a4411
  (.dead 75))
 (.units 29 0x458c1a56112c06820250c2436111ac9216450d24068e330881234c922654e02a48163cec12750e3c089dd3c0ea0060c044609840501c270f12c48924451
  (.split 9575
 (.units 34 0x7c4235611eb1114886440252022b01268053c045e414c20f700838845c61720099108c822d811ec30e5004a8c360021010e8188c0a352320a09150c7306358516d28d6888b4e4987
  (.dead 546))
 (.units 3 0x295194c88a587
  (.split 11653
 (.units 12 0x1ad11169c92ce456824c40a6106c4841c422f20a7808c80ae41
  (.dead 421))
 (.units 15 0x2a6a16a46be215ab08d89053c045e414c2107108b8c3d861d030b6948c0a3585
  (.split 17731
 (.units 26 0x5a5045a71ad111888840431821eb1094889340360020c00c8808a40256024b3915a09310398325118e7085c80464116c08f70072804141
  .solved)
 (.units 12 0x1720116806c00414022a0906045b104a2019111188c93063943
  (.dead 577))))))))))))))
 (.units 2 0x88242c32
  (.split 15598
 (.units 21 0x38502008113a8719444c91a048b1a488d6480b1a1589028805444319e08cc03060a23c4b12248d134889c380e
  (.dead 240))
 (.units 2 0x249d53cec
  (.split 13356
 (.units 18 0x90d64469160489124889a34ad1656112c06821405098260c04491a23c0e1a64913287015402a
  (.dead 108))
 (.units 2 0x27863342b
  (.split 12364
 (.units 16 0x24069142c4816486b22348b024682038f02028113b8781c384e1e2589124689a4451
  (.dead 269))
 (.units 13 0x1300c6028321ad921a48cc2016110a8801438ca1a649134490233051
  (.split 17486
 (.units 3 0xd03458122449
  (.dead 77))
 (.units 8 0x22568d1348892240916068d04071e0c4ee
  (.dead 176))))))))))))))))))))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem lat19 : IsLatin (sq 19 l19) := by
  apply checkLatin
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem unique19 : Determines (sq 19 l19) (clues 19 c19) :=
  Unique.determines _ _ t19 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w19_0 : List Entry := [
  (1,1,4,0x8400004200800100021),
  (1,3,4,0x18440104601804110061),
  (1,5,4,0x28480204a028081200a1),
  (1,8,6,0x38101300e1400c130500404e0384c0),
  (1,9,4,0x48588605284a18162121),
  (1,13,14,0x4858861d6858128581a76a1676024191da1501816814148640505a06a1806054092120),
  (1,14,4,0x70620885c070221881c1),
  (1,15,4,0x78644905e479241911e1),
  (1,16,17,0x4858861d68581285a1876016778644601e491d84602415820181181921615924078600491e08056092120),
  (2,2,4,0x10800008401000200042),
  (2,3,4,0x18820088601802208062),
  (2,7,8,0x304e2200c238082300e1388c1208e0384c030880),
  (2,8,8,0x30102284c2400a2300e1388c128900404e0388a0),
  (2,10,24,0x495a86918861d68581285a18760167609a56858578644601e491d84581c2521a2685627014260241595819216159240491e0509c0709607894092120),
  (2,15,21,0x601a8691885a18760167609a56858578644601e491d8458622891e2795a2685626024190a21595818896159240909e07a1a069d60),
  (2,18,12,0x609a5685858864258622901a2685626024190a21595818896168a40915a0),
  (3,1,4,0x8c0200c220880300823),
  (3,2,4,0x10c0100c411040300443),
  (3,3,4,0x18c0000c601800300063),
  (3,6,4,0x30c8120cc130483204c3),
  (3,7,10,0x284e3208a338883200c230ca228c82300e1388c130ce0384c0),
  (3,8,9,0x28103208a340083200c230ca228c8220d00408c030880),
  (3,11,12,0x48d6858128585835216360143602415018190d414864050d806054092120),
  (3,13,4,0x68d2248da268923489a3),
  (3,14,14,0x60dc470184609c37118360222581c270d82481628812248a20611c0889807096058920),
  (3,15,17,0x601a8691885a1876016778644601e491d84511e378543602415018190d415924060de07a1a09058069d60),
  (3,16,4,0x80d8660e068198361a03),
  (3,18,18,0x50643909836014360222581c270d824816288122602415018190d4188e4048a20509c090580709606054058920),
  (4,6,12,0x208c4080a4000843002428004200c231082090c0010a0308802902021000),
  (4,7,10,0x204e41088438044200c231082300e1388c1110e0384c031040),
  (4,8,6,0x190852006520104414841910041460),
  (4,9,12,0x601e4489c47018478124581c24816271122491e0611c0791807096058920),
  (4,10,23,0x601a869188601e45058478d4450a238a1836014360222581c270d824816288122501816114168e20491e0509c07a1a088980709606054058920),
  (4,11,10,0x5822488564586224816288122592218896148a208916058920),
  (4,13,6,0x68624889a4591a2685625922188961),
  (4,16,16,0x601a86918878a2488204601e482184586224816288122592218896169200491e07a1a08056058920),
  (5,1,4,0x9404014240900501025),
  (5,5,6,0x280c5000a530005014c0314a029400),
  (5,7,16,0x184e50048511065204453840518c8421464208a329083284c230ca2014e1388c1114813144121401),
  (5,8,11,0x181051106540045108842146419444200c23108211500408c031040),
  (5,9,10,0x60205489858012560222896028018248a2060a008158089520),
  (5,10,20,0x601a869188602055218580d4578a24601e48958449223895435012360222896028018268e2060a00491e07a1a08898080d20),
  (5,11,13,0x58185605655862248162881226024190a21595818896148640905806156058920),
  (5,14,19,0x4858861d68581285a1876016771606515c68014660205819c571d856024159581921614864051a00805605994092120),
  (5,15,18,0x71606809c660205811e578d85601e4799c47018449583601435012371a02811c260a00515e07918048d4080d20),
  (5,17,4,0x89584616248918561225),
  (5,18,18,0x71606601c680d86806456020591985495836014350123602415018190d417164051a00499c0905806054080d20),
  (6,3,4,0x19824098641902609066)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w19_0_ok : Pins (sq 19 l19) c19 0x2367d112fc0bd39d21630f19500000 :=
  certifyPins lat19 w19_0 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w19_1 : List Entry := [
  (6,4,4,0x21802018822080600886),
  (6,5,4,0x29822098a228826088a6),
  (6,6,10,0x108c60104631006000842184411804200c231082218c030880),
  (6,7,12,0x104e601046380061088421844200c231082300e1388c1018e0384c031800),
  (6,8,15,0x1010609446400261106519845080a40008421464198242800409900010a0410802902021000),
  (6,9,6,0x601c64818670126499c07198061920),
  (6,11,19,0x4858861d68581285a18760167591866096678644601e491d84586228a1626024190a218998159240491e07996092120),
  (6,13,24,0x4858861d6858128581a76a167601c671da66898650a238a1836014360222899c270d82602415018190d414864068e20509c0899a0719806054092120),
  (6,15,12,0x601a869188711e6601c67a186601e4799c470184699e0611c07a1a071980),
  (6,17,4,0x8998161a218858660626),
  (6,18,18,0x7064690206809c66022271a02581c280182481628812259a4190a21889617062060a00499c0889808056058920),
  (7,2,8,0x984701827110070104611c2609c0601c4411804),
  (7,3,10,0x946701827198070104611c2609c06110651984511c6419444),
  (7,4,8,0xc87204070048520c050148321c0301c8121401),
  (7,5,4,0x29c0201ca228807008a7),
  (7,6,4,0x31c2209cc230827088c7),
  (7,7,6,0x84e7390270848421c2421ce139081),
  (7,8,12,0x810701827400070104611c2609c0600084218441180401d004108021000),
  (7,9,15,0x495a869d284a1a768127609a5685855862289da2685626024190a2159581889614864092120),
  (7,10,4,0x51d8661d465198761947),
  (7,14,20,0x699c7715a771606601c680d866020581da568585495836014350123602415018190d414864051a0091dc0719806054080d20),
  (7,15,6,0x691e7789a778a2489de46922289da2),
  (7,16,26,0x495a86918861d685812869607581a780987601676020581da56858578644601e491d8461e02801826024159581921615924060a00491e07a1a06a1808056092120),
  (7,17,11,0x68a27581a7881876016781e226820289da260a00809a059d8069d60),
  (7,18,20,0x68647581a790d87601676020581da568585495836014350123602415018190d4151e4049600915a059d8069d606054080d20),
  (8,1,6,0x1c2809808018270a0070202609c06),
  (8,2,8,0x184811408018270a0070944611c260204511c05),
  (8,3,8,0x146819008190852006500084220041948022060),
  (8,4,6,0x10882000800084220040208021000),
  (8,6,4,0x32002020c230808008c8),
  (8,7,12,0x4e838c0810c8520445208a3014832a003284c230ca2120e1388c131441),
  (8,8,18,0x10841c08018270a0070944611c26110651984518c8421464208a329083284c230ca2300e1388c13a100404e0),
  (8,10,17,0x5098861d6858d48581a76a16750a238a18360143602226820289da28018268e2060a00809a050d808a140),
  (8,14,27,0x599c870568581a76a16771606809c66020581da5685856022271a02581c28018248162881226024190a215958188961486407062060a00821c0915a08898069d6058920),
  (8,15,23,0x681e8601a848588789685812850a238a1836014360222581c270d828a162602415018190d414864068e20721e0509c07a1a0889806054092120),
  (8,16,20,0x5960880168581a76a1676020581da568585495836014350123602415018190d41486405a200915a050d8069d606054080d20),
  (8,17,4,0x8a1836222388d8860e28),
  (8,18,10,0x482489018861d68581285a187601676224059d804a16092120),
  (9,1,4,0xa46c1a42c0b0691b029),
  (9,4,12,0x308f1248e0388c03c8902c4e0244b238492240f2300e23c0c1380b12c09),
  (9,5,10,0x30b0124ac040a9030512c4500404c12411130102c00c2c409),
  (9,7,6,0x30ee024ec038e93a40e3b80c3b009),
  (9,8,15,0x1a50d03509130ad0b4ac2a46d434690ac514444d0b44b03032148312ac2c1442b0a4121c809),
  (9,9,10,0x3998c00129030ee638ec3a40e4b809601c673186499c072520),
  (9,10,10,0x5040902541530010018c00d496240c531836014350d8060540),
  (9,11,4,0x5a4c132561584c930569),
  (9,12,10,0x6200902588634081a18c0318902d0d1b50b62c6c4306b4240d),
  (9,13,24,0x680c9325a0530c030d8c01da92a4cc030b0640ac2a410340094858861d6858128581a76a1675318360143602415018190d41486406a1806054092120)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w19_1_ok : Pins (sq 19 l19) c19 0x1fd97c5def8ff9aafc00000000000000000000000000000 :=
  certifyPins lat19 w19_1 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w19_2 : List Entry := [
  (9,14,9,0x70009025c0630000018c019c96240c601c67318671980),
  (9,15,15,0x780691a5e06b0601a18c011e90a46c030326482c0a4121c809601a869188601e47b1847a1a0),
  (9,16,4,0x82405026058140901609),
  (9,17,16,0x89009026248c0042958c00a29030b0640ac2a41060205831856022289602801828122060a0088980),
  (9,18,20,0x90049126405a44041d8c006491ad0c0310b62c6c4306b1a40b12c094858861d68581285a1876016760241931814a16092120),
  (10,2,24,0x1ad0c0310b130ad0b4ac0bc920308f4488c2a46d2346c4306b02c6902c4e1a84d0b44b0384a030322ac2c1c82b22c122240f1280e1380b13c0a1c809),
  (10,3,17,0x2d0d1b50b128d11c4cc030ca1286c4306b32c6a03051034504444d0404c33411130101400d3280c1c40a),
  (10,4,23,0x128d11c4cc030ca0308f0a88c33c8a0306d2346c0305102c4e3384c0244b044490282c2302a334112240f1280e1bc0d1440c1380b0b00a12c09),
  (10,5,20,0x224d12c4ca028c9030b01a8ac340aa13c910308f2c48c0306d2346c030512c4500404c33411130102240f1bc0d1440c34009),
  (10,8,4,0x428ec3a90c430ea3b10a),
  (10,10,14,0x2958c30d4a524ca028c9030b0640ac2a4103400960205831854a943501234960080d20),
  (10,11,20,0x580ca32960530c030d8c3216a628cc4858861d68581285a187601675318360143602415018190d414864059d806054092120),
  (10,12,8,0x6000a02980630000018c3318a628cc030ca3280c),
  (10,13,17,0x6882a0a9a2828220018c31daa628cc030ca3280c0b00a5b18861d68581a76a1676820260a00809a06a180),
  (10,14,4,0x728240a9c47102a091ca),
  (10,15,12,0x7802a0a9e0628200018c311ea628cc030ca3280c0b00a601e47b18479180),
  (10,16,30,0x808ca32a02730c230d8c3160a628cc601a8691885a18760167601c651d8670d466020583185601e4799c470184495836014350123811c260a00491e0509c07a1a07198069d605994080d20),
  (10,17,13,0x8880a02a22830020018c30a2a628cc030ca3280c60205831858960260a0081580),
  (10,18,29,0x9100a02a44730040018c3064a628cc030ca3280c4858861d68581285a18760167601c673186601e4799c491d84586228a1626024190a218998159240491e0611c0791807096092120),
  (11,4,10,0x2c910c48b0ac510244b0444922c311442b124112440b12c09),
  (11,5,13,0x2cac0b0ab0ac510244b0444903032148312ac2c1442b0a4120c80c2b00b12c09),
  (11,6,12,0xaccc1a8cb030ca3246b02c69030320282c3482a0a4123280c0b00a1c809),
  (11,7,19,0x1ad0c0310b22cec130eb0bc920308f4488c0a46c4306b02c690ac511c44b03032148313c42c22c122240f3bc0b1c809),
  (11,10,26,0x5010b42d406ad001a18c18d4b62c6c4306b601a86918871606601c680d866020583185601e4799c47018449583601435012351a00491e0611c07a1a07198080d20),
  (11,12,30,0x6140b02d85640052958c1b18b1ad0c0310b2b8f0030ee428ec040ea030b0640ac0a46c4306b02c69030513b8503c44e0404c03032148313c42c0a4120b811130101280e1440c3ac0a1c809),
  (11,13,18,0x6880b02da2830020018c19dab1ad0c0310b62c6c4306b42c0c5b18861d68581a76a1676820260a00809a06a180),
  (11,14,14,0x7100b02dc4730040018c199cb1ad0c0310b62c6c4306b42c0c601c673186611c071980),
  (11,15,28,0x7904b12de4740440018c191eb1ad0c0310b030b0640ac0a46c4306b02c690ac512c45003032148312ac2c1442b0a4121301042c0c0c00b1c809601c673186799c4611c071980),
  (11,17,13,0x8800b02e20630000018c18a2b1ad0c0310b62c6c4306b42c0c602228b18288980),
  (11,18,12,0x9006b1ae40924600858c1864b02c69030326482c0a4121c8096024193181),
  (12,9,8,0x4804c131208b0401098c6012c602228b18248a20),
  (12,10,21,0x5008c231407b0802118c60d4c71606809c66020583185601e4799c47018449583601435012371a02811c260a00491e050d8080d20),
  (12,11,10,0x5800c03160630000018c6216c5b18861d685a1876016759d80),
  (12,13,27,0x6802c0b1a0930200858c61dac5b18861d68581a76a16750a238a1836014360222581c270d824816288122602415018190d414864068e20509c088980709606054058920),
  (12,14,24,0x700cc331c0530c030d8c619cc4858861d68581285a18760167601c651d8670d465318360143586228a1626024190a218998148640709605994092120),
  (12,15,16,0x780ac2b1e0830a02958c611ec71606809c66020583185601e4799c47018471a02811c260a0079180),
  (12,16,21,0x8006c1b2006b0601a18c6160c601a869188602058318578a24601e4895845862248162881225922188961491e07a1a08056058920),
  (12,17,4,0x8b0e13b221884ec3862c),
  (12,18,21,0x900ec3b240730e03998c6064c71606601c680d866020583185495836014350123602415018190d4151a00499c0905806054080d20),
  (13,1,14,0x2d0d1b50b0a46c4306b02c69030324482d0282c0342a0a4120a80d1b40c0b00a1c809),
  (13,4,6,0xb4911448d22c4d0b44b22c311442b),
  (13,6,4,0x33449134c93244d124cd),
  (13,7,24,0x2d0d1b50b030ee438ed134ec128d11c4cc030ca0a46c4306b02c69030513c44e3384c030320282c3482a0a412334111280e3c40d3b80c0b00a1c809),
  (13,10,16,0x5004d13540640400018c40d4d02d0d6350c0310b03450130101400d42c0c4340b531836014350d80),
  (13,11,4,0x5b441135615844d1056d),
  (13,12,27,0x6180d03586638063998c4318d02d0d1b50b030ee638ec128d11c4cc030ca0a46c4306b02c69030513c44e3384c030320282c3482a0a412334111280e1440c0b00a1c809),
  (13,13,14,0x41dad0018c02d0d6350c0310b6b00d42c0c4340b581a76b18760167635a059d8069d60),
  (13,15,15,0x7900d035e4730040018c411ed02d0d6350c0310b42c0c4340b601c673186799c4611c071980)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w19_2_ok : Pins (sq 19 l19) c19 0x5e697ee00de9e1ff4f3e0000000000000000000000000000000000000000000000 :=
  certifyPins lat19 w19_2 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w19_3 : List Entry := [
  (13,16,13,0x8000d03600630000018c4160d02d0d6350c0310b42c0c4340b602058318581580),
  (13,18,15,0x9010d436405b10041d8c4064d6350c4858861d68581285a1876016760241931814a16092120),
  (14,1,4,0xb811038310c40e0442e),
  (14,3,27,0x2d0d1b50b2b8f0140ee030b0440ad0b4ac3ac6e0b86b030513b85002c4e0404c0244b0444903032148312ac2c1442b0a4120b811130101c00e2c80d1440c4340b12c09),
  (14,5,19,0x1ad0c0310b2b8f02a8ee040ea030b03c0ae438ac0a46c4306b02c69030322ac2c1c82b0a4123a8100c00b3ac0a1c809),
  (14,6,14,0x130ce238cc3308e0388c0305102c4e3384c0244b04449124112300e1440c1380b12c09),
  (14,8,20,0x3b50e2b90d2b8f0030ee340ec2a4cc030ca028c9030b0440ad0b4ac030320282c3482a0a4123a8104480e3b80c0b00a34009),
  (14,9,24,0x48c0e039234c0032958c3812e2b8f0140ee030b0640ac030513b85002c4e0404c0244b0444912411130101440c1380b12c0960205831854960080d20),
  (14,10,4,0x53881239415048e2054e),
  (14,11,14,0x5808e23960638800018c3a16e030ee638ec2300e3b80c5b18861d685a1876016759d80),
  (14,12,16,0x6040e03981648010858c3b18e030ee638ec0ac510244b0444903032148313c42c0a4121380b12c09),
  (14,15,13,0x780ee3b9e0730e03998c391ee638ec601c673186601e4799c470184611c079180),
  (14,16,12,0x8080e03a02830020018c3960e030ee638ec3b80c602058318560a0081580),
  (14,17,14,0x8888e23a22838820018c38a2e030ee638ec2300e3b80c60205831858960260a0081580),
  (14,18,11,0x9000e03a40630000018c3864e030ee638ec3b80c602419318190580),
  (15,1,4,0xbc9223c320c88f2482f),
  (15,2,21,0x1ad0c0310b130ad0b4ac0bc920308f4488c0306d2346c0ac512444f2bc4d0b44b03032148312ac2c1442b22c121480f1bc0d4340b),
  (15,3,23,0x128d11c4cc030ca0346f0306d0a46c13c6b02c690305102c4e3384c1c44b030320282c3482a0a412334111b80f1280e1bc0d1440c0b00a1c809),
  (15,5,18,0x2b8f0140ee2a4cc030ca028c9030b0240af33cac0308f3bc8e0388c3b8502404e130102a80f23c0c3240a34009),
  (15,6,17,0x1ad0c0310b228cf0bcca0bc920308f4488c0306d2346c030320282c3482a22c123300f1bc0d0c80c4340b),
  (15,7,12,0x238ef030ee1bcec0308f3bc8e0388c0306d2346c3b40f2300e1bc0d3b80c),
  (15,8,6,0x2350f13d0d13c914448f234514444d),
  (15,9,22,0x4888f23d224c88241d8c2012f1ad0c0310b0bc920a46c4306b02c69030326482c22c121a40b1c8095b18861d685a187601674a16058920),
  (15,10,11,0x5000f03d40630000018c20d4f0308f63c8c23c0c531836014350d80),
  (15,11,11,0x5a00f03d68634081a18c2216f0308f63c8c0306d2346c1bc0d5b188),
  (15,12,14,0x6148f23d85644852958c2318f030b0640ac13c91030512c4500404c24011130101440c),
  (15,14,15,0x7080f03dc2830020018c219cf0308f63c8c23c0c71606809c6602058318571a0260a0081580),
  (15,15,26,0x211ef1098c030b0640ac13c910308f2c48c030512c4500404c24011130107c40f23c0c602058318578a24601e4895846022289602801828122060a008bde079180),
  (15,16,13,0x8008f23e00638800018c2160f030ee638ec3bc8e2300e3b80c602058318581580),
  (15,18,13,0x9040f03e41530010018c2064f0308f63c8c23c0c531836014390d4150d8060540),
  (16,1,17,0x1ad0c0310b0bc920308f4488c0a46c4306b02c690303202c302402c1c82b22c120bc102240f0c00b1c809),
  (16,3,20,0x2d0d1b50b2a4cc030ca028c9030b0440ad0b4ac2ac700406b030320282c3482a0a4121ac102c80d3280c4340b0b00a34009),
  (16,4,16,0x13c91044900308f1c08c0306d2346c0ac510244b0444922c311442b234102240f1bc0d0c00b12c09),
  (16,6,4,0x340ec3c0cc330f03b0d0),
  (16,8,26,0x2b51002d0d1410c0310b030b0440ad0b4ac0bc920308f4488c2a46d2346c4306b02c69430500404c030322ac2c1c82b22c12130102240f1bc0d1b40c0c00b1c809),
  (16,9,9,0x4801004120630000018c28130030b0640ac2c00c4b180),
  (16,11,4,0x5c001041615841000570),
  (16,12,18,0x610100418463c042118c2b190030b0640ac13c910308f2c48c0ac510244b0444922c311442b2240f0c00b12c09),
  (16,13,19,0x69c10041a762c0741d8c29db01ad0c0310b030b0640ac0a46c4306b02c69030322ac2c1c82b0a4120c00b1c8096b187),
  (16,15,12,0x78050141e0640400018c291f0030b0640ac130102c00c601e47b18479180),
  (16,16,28,0x296100858c030b0640ac0ac510244b0444903032148312ac2c1442b0a412848100c00b12c0960205831855862248162881226024190a21595818896148640942008056058920),
  (16,17,25,0x88c10042236280330d8c28a302a4cc030ca028c9030b0640ac3240a340095b18861d68581a76a1678a183602226820289da28018268e2060a00809a088980),
  (16,18,27,0x900b02c240830a02958c28650640ac4858861d68581285a1876016771606601c651d86801466020583185586228a1626024190a218998151a00499c0709605994092120),
  (17,3,4,0x1c4cc3446c1b0d133071),
  (17,5,4,0x2c48c244ac2b091230b1),
  (17,7,4,0x3c42c0c4ec3b0310b0f1),
  (17,8,11,0x1351102d0d0450c0310b44051034504444d130101400d42c0c4340b),
  (17,9,21,0x4a01104528634081a18c1013102d0d1b50b62c6c4306b03051034504444d0404c130101400d1440c4858860241931814864092120)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w19_3_ok : Pins (sq 19 l19) c19 0x1d47bb5abbfdde7daa800000000000000000000000000000000000000000000000000000000000000000 :=
  certifyPins lat19 w19_3 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w19_4 : List Entry := [
  (17,10,18,0x50c91245434c4832958c10d51030b0640ac030512c4500404c24011130101440c6020583185501234960080d20),
  (17,11,4,0x5c481245615849120571),
  (17,12,4,0x64402045826081100991),
  (17,13,29,0x68091245a0638800018c11db12b8f0140ee030b0640ac0308f3bc8e2c48c0ac513b8502404e0244b0444922c311442b130102240f23c0c0c00b12c09581a76b1876016759d8069d60),
  (17,15,11,0x78011045e0630000018c111f1030516444c1440c601e47b18479180),
  (17,16,16,0x800310c60082c202958c11611030b0640ac0ac510244b044491442b2a4100c00b12c096020583185),
  (17,17,18,0x10a3141d8c02d0d6350c0310b8a451044494240d4340b12c09581a76b187601674c6228812249da069d6058920),
  (17,18,22,0x91051146449244441d8c106511ad0c0310b62c6c4306b044491a40b12c094858861d68581285a187601676024193181592404a16092120),
  (18,2,12,0x130ad0b4ac0c4520ac510484d0b44b03032148312ac2c1442b134122c80d),
  (18,3,10,0x1ad0c0310b024720486c4306b02c691b01242c0c1a40b1c809),
  (18,5,18,0x2b8f0030ee340ec2a4cc030ca028c90c0b2030b03c8ac030320282c3482a2b8123a8103a40e0c80c0b00a34009),
  (18,6,18,0xa8d2148cc030ca0305102c4e3384c0244b04449030320282c3482a34412124111280e0c80c1380b0b00a12c09),
  (18,7,18,0xb8f2048f0140ee030513b85002c4e0404c0244b044493ac32148311442b0b811130103a40e1440c0c00b12c09),
  (18,8,20,0xb51202d0d3490c0310b2a4cc030ca028c9030b0440ad0b4ac030320282c3482a428122a4102c80d42c0c4340b0b00a34009),
  (18,9,19,0x48092249207b0802118c081321ad0c0310b4488c0a46c4306b02c69030326482c22c121a40b1c809601e47b184491e0),
  (18,10,13,0x50c12049436280330d8c08d52628cc030ca030320282c3482a0c80c0b00a53183),
  (18,11,26,0x5881204962830020018c0a172030326482c0c80c4858861d68581285a18760167602058318558622896026024190a2159581889614864060a0059d808056092120),
  (18,12,14,0x618320c986644263998c0b192030ee638ec0ac510244b04449148313a40e1380b12c09),
  (18,13,13,0x68012049a0630000018c09db2030326482c0c80c581a76b1876016759d8069d60),
  (18,14,13,0x700320c9c0628200018c099d2628cc030ca3482a3280c0b00a601c67318671980),
  (18,15,17,0x79092249e4630842118c091f21ad0c0310b4488c0a46c4306b02c69030326482c22c121a40b1c8097b184),
  (18,16,20,0x8181204a068280630d8c09612628cc030ca030320282c3482a0c80c0b00a602058318549583601435012351a0048d4080d20),
  (18,17,23,0x890320ca248ac242958c08a32030b0640ac0ac510244b04449148311442b2a4100c00b12c0960205831856022289602801828122060a0088980),
  (18,18,26,0x86522118c1ad0c0310b930924488c0a46c4306b02c69030326482c22c121a40b1c8094858861d68581285a1876016764a4491d846024193181592404a16092120)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w19_4_ok : Pins (sq 19 l19) c19 0x1fffb3de00000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  certifyPins lat19 w19_4 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem small19 : GoalAt 19 := by
  have p : Pins (sq 19 l19) c19 0x1fffb3dfd47bb5abbfdde7daade697ee00de9e1ff4f3ffd97c5def8ff9aafe367d112fc0bd39d21630f19500000 :=
    (joinPins (joinPins w19_0_ok w19_1_ok) (joinPins w19_2_ok (joinPins w19_3_ok w19_4_ok)))
  exact finish lat19 unique19 p (by decide +kernel) (by decide +kernel)

/- Order 21. 291 given, 272 protected, 25 splits, 638 forced placements. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def l21 := 0xf11c602052541a935c9516c1cc34889120a101c6a7d26b8322d7202c118a700c897ae2d72a1494c29034e3111062ae0a746937b2441a50e080a611e117b28b92a6d1150624c674840d53a0c9456fa0ce6214104052263a716bd52a2ce0285223448343a4c7c2746ad45208e8324740064d82a6e5b22f018251a5023a893a357263dd08a503004e4308ab8b2547b5d35414b7468c6c27278022190a63a1329b5cc845ea5d0e629062081285d22a7ba6c8364848022190a63b9b264df45c60a290620812839a30551727cdcc698e848022190b37ae1153a4da306208128398a4a29eb8358e94e24298e8480221b1d39368b53e3008128398a4189ac84e515516f70864298e8480308d1ea5c9ac74d28398a418820
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def c21 := 0x1fffa5bfe007ffcf7ffe2dfff33fffd47ffa6bff97bffd9ffffc7fff87eb46220024087c8e0d72d4eec1f798b6be6ddd4fe7c9ff0b63d2f
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def t21 : Unique.Trace :=
 (.units 49 0xa0294e24a61a521528cc94474a8021485099084444253a11950846840242849d380e98274453a730d088684c74073a9199384c95264883223193a0a84855262a628540c29c814010a029541ca9c64480223491120880c44891a7289418494c14e70242014a4098c0
  (.split 18609
 (.units 24 0x224a0e0d068e8487018680f334585a48321a6911344785e2c4f1c96924b0519848cb18459223e819f4cd326388e04499582cab
  (.dead 212))
 (.split 15567
 (.units 11 0x143cc51e244f218850f2a891d550caa069af3c1a01ec08f
  (.split 18732
 (.units 16 0x224a0e0d068e848321a691222c61962ccd24680c1c090e34cd154280e4b451984cac
  (.dead 212))
 (.units 21 0x2ccd1c68912c498e248741a6a112507068488b18658b2ac91584ccc24690d0c8905e444e16279214251a0292c
  (.dead 206))))
 (.units 1 0xbc2f
  (.split 18580
 (.units 10 0x281a6c44e6258b13c889a838341a3a1124c811e308b
  (.split 11467
 (.units 15 0xd3389198292c2496ce334721c490a98650e04460e04871a668932b0795448ab
  (.dead 210))
 (.units 7 0x2d2b868662c2d24190d348595648cb
  (.split 12400
 (.units 21 0x28d11c08923c0901c390e24850f2a891584ccc1496124b4719a3cd014281213e581f2ccea809d433da1d530ca
  (.dead 241))
 (.units 14 0x51a238ce1667923a8a1943caa24565333162144c7118680f3c050a04870
  (.dead 241))))))
 (.units 1 0x4494
  (.split 19633
 (.units 10 0x98e634741c088c1c090e24ccc14960b2ac795448ac
  (.split 12427
 (.units 15 0xb13890a028f02479113c4895c34ce16668f34051a244d21a19120d071a848cb
  (.dead 79))
 (.units 6 0x281a6b10a18499023c6196488b
  (.split 18512
 (.units 13 0x50ca246a0e0d089a228d01e780a3c489e448329a690d2b8889c2c4f
  (.dead 207))
 (.units 7 0xf340919450ea2479113c651a22850
  (.dead 240))))))
 (.units 1 0x44b1
  (.split 12496
 (.units 8 0x5845ac42860e6347426388f3c050a04870
  (.split 11435
 (.units 8 0x247514328795448ac26660a34471a848cb
  (.dead 241))
 (.units 39 0x129cc702648111c68923506866383424194d348596644531a570b038909d44ce14998f44c721c490d1c96924b2519850f322790a3c491d550ca20499403c589e488fa067cf33699a6ac2d26560b32c795448ab
  (.split 14792
 (.units 22 0x7c0e2a2723239291894424e611b330b69973483de624d18e98c64024a0015300b78093c452629d11117005b8449c4
  (.dead 615))
 (.split 18983
 (.units 19 0xf7985cc451e216f01279484ca468525408d98464c83da49ce21268c74c729831514118a474444e21
  (.dead 614))
 (.split 10792
 (.units 19 0xf7985cc451e216f01279484cb468558b28c9907b4939c49d111268c74c7298323240d918948e4627
  (.dead 614))
 (.units 1 0x12a27
  (.split 18912
 (.units 24 0x1ae48b5a492ca3e64193291a14950cba881ce2327088c523a2227308da0464024a216714136247346498354c4309a083ca2a00
  (.dead 617))
 (.units 1 0x2de0
  (.split 14786
 (.units 21 0x2da624f29099473483d4419320f9988d0a49a31d3192a046cc2320125000a9808b8049c41731147889c424a22
  (.dead 486))
 (.units 1 0x139c4
  (.split 18944
 (.units 17 0x4a461b330f7985cc451e224f2909948cce51471f039251064c83da424d18e98c54c045c0
  (.dead 583))
 (.units 6 0x18c8ec68516e1127008cc02a00
  (.split 18978
 (.units 40 0x1734925a47a922d6825440d9207b5049471f03929186ccc2da618a2126907cc832611b40928056410d26768a40f79884ca316524f2b07a19cd0ba8622e40d7247450462914c4136247346498315318e988a3c44e21
  .solved)
 (.units 9 0x2a631cd1926907cc8326520f292788a4c43a22
  (.dead 615))))))))))))))))
 (.units 1 0xb070
  (.split 18575
 (.units 5 0x409320679403c589e308b
  (.split 12554
 (.units 27 0xe0d068e848321a6912340799a2c2d24868f44c902638112438d3344725a4cac24964a33251e2285016070e438909d44cea279543cea19530d3
  (.dead 212))
 (.units 4 0x9889d434da1d4b0ca
  (.split 15530
 (.units 30 0x7068347424190d348919a2ccb24558b2cc902638112438d3344725a4cac24964a33088a628f124780a140695c2c0e24275133a89e53cf39e680f434721c490a
  (.dead 212))
 (.units 11 0xf334585a490d1c96924b051984cac24658b2ac7a1448aa
  (.dead 208))))))
 (.units 2 0x281a6408f
  (.split 20682
 (.units 22 0x799a48d41c1a0b0b4906534d21a3a121c699a2392d2656124b2519928f194285114d695d44cea279543ce6196b10a
  (.dead 208))
 (.units 3 0x5404ea19ed0ea
  (.split 10449
 (.units 13 0x2cab18650f2a891584ccc24680f3c250a14453a2672a4b089e448f1
  (.dead 203))
 (.units 1 0xa8f1
  (.split 18604
 (.units 14 0x619448d11c089203c589e48509468331c4996634ae26660a4b059563caa
  (.dead 203))
 (.units 6 0x98e634741c08921c699a24cac
  (.split 14548
 (.units 15 0xa3309194310a2486cf33479e048f2a2694f2aa6966c44e9a672e43868644834
  (.dead 208))
 (.units 7 0xb32c61943cd01c96924b0519848d4
  (.dead 205)))))))))))))))))))))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem lat21 : IsLatin (sq 21 l21) := by
  apply checkLatin
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem unique21 : Determines (sq 21 l21) (clues 21 c21) :=
  Unique.determines _ _ t21 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w21_0 : List Entry := [
  (0,0,4,0xe73800701ce039c00),
  (0,1,4,0x80c73002709cc031c20),
  (0,2,4,0x100e938049124e03a440),
  (0,3,4,0x180c9300691a4c032460),
  (0,5,4,0x280c1300a1284c0304a0),
  (0,8,4,0x400e538105414e039500),
  (0,10,20,0x71a69989c989a8851e6871e48a0a28925c8981489026751a479a14792286a0a669a246726629a222881c2522609a1c071d40),
  (0,11,12,0x8826958a299a16972628589c888168726629a222881c258a609a1c072560),
  (0,12,4,0x60208801886220082180),
  (0,13,26,0x71a69989c989a8851e68a1a489862869e08901a88114881267506079a14792286a0a669a246506649a1a469d44726629a222881c28a26180a219a2016a5c0711a0),
  (0,17,4,0x882078022789e0081e20),
  (0,18,4,0x902679824791e6099e40),
  (0,20,4,0xa026598285a166099680),
  (1,0,4,0x46818408020611a001),
  (1,2,4,0x1042808448120210a041),
  (1,7,4,0x38480204e038081200e1),
  (1,8,4,0x404a828508420a12a101),
  (1,9,4,0x484c630526498c131921),
  (1,10,40,0x6226958d899a169716887966861e2869e08509e8891c8599a89a588a2568811488126750a27882079a147986866a666a0da67a285a02659a1e550664681c49a1a47054468a63611a39a18379e629a222895e251a81a1a619a20181d4180e60706009a1c0),
  (1,11,6,0x5056959d49506078254759e0182561),
  (1,12,33,0x6226998589716887966861e2869e08509e8a01c888da89a588811488126750a27882079a1477a285a02659a1e5506649a1a469d4468a63611a39a18379e629a222895e2626619a20180d8180e60706009a1c0),
  (1,13,12,0x69e08505a88114881267506079a147506649a1a469d4469e619a201811a1),
  (1,14,4,0x70600805c070201801c1),
  (1,15,24,0x6226958d899a169716888066860208589c89a588a25687a285a05e5681c470da468a63611a39a18372662991c2782619a201815e180e60706009a1c0),
  (1,18,25,0x71a6958a298a1c99a16989a887864872628a0608581e8925c88156892286a0a669a246586659a1e57a565726629a222881c29166181a419a201715e0789c0),
  (2,0,4,0x8a72880701ca229c02),
  (2,1,4,0x88c9308290a4c232422),
  (2,2,4,0x108a928849124a22a442),
  (2,3,4,0x188c130861184c230462),
  (2,4,4,0x208a128881204a228482),
  (2,7,4,0x388c5308e5394c2314e2),
  (2,8,4,0x408a528905414a229502),
  (2,9,4,0x488c73092749cc231d22),
  (2,10,4,0x509e878948521e27a142),
  (2,11,4,0x589c8709685a1c272162),
  (2,12,33,0x62269509899a16959d49716887966861e28509e8891c8599a89a588a25686a54888e6750a279a147681e67a1a67a285a02659a1e5681c470da468a63611a39a18379e629a222619e288d827a660715e09a1c0),
  (2,13,4,0x68a63989a368e6298da2),
  (2,16,9,0x89a88a0a2898686a0a6681a629a2228860282281a0a01),
  (2,18,10,0x89a8891a6898a48a0a2892286a0a669a2469226289a429a222),
  (2,20,6,0x98686a0a6699a82a066298a81a1a61),
  (3,0,4,0xd2448c040112349003),
  (3,1,4,0x8cc630c26098c331823),
  (3,3,4,0x18cc430c64190c331063),
  (3,4,4,0x20d2048c802012348083),
  (3,5,4,0x28cc230ca2288c3308a3),
  (3,7,4,0x38cc030ce0380c3300e3),
  (3,8,4,0x40d2648d064192349903),
  (3,10,26,0x71a69989c989a888066871e489862860208925c8a0d8851a4790d4792286a0a669a246502639a18361d43726629a222881c28a26180a219a20180e60706009a1c0)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w21_0_ok : Pins (sq 21 l21) c21 0x2ddd4fe7c9ff0b63d2f :=
  certifyPins lat21 w21_0 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w21_1 : List Entry := [
  (3,11,4,0x58d8960d695a58362563),
  (3,14,32,0x71a69989c989a8851e6871e489862860208925c8a0d88811489026751a479a14792286a0a669a24650dc470da469d4470663691c3611a39a183726629a222881c28a26180a219a20180e60706009a1c0),
  (3,15,31,0x882696062958d899a16989a8879668a1a48726286020890de8589c89a5888156892286a0a669a246586659a1e57a56579a63615e39a183726629a222881c28a26180a219a20180e60706009a1c0),
  (3,16,24,0x6226958d899a1699068860e68a1a4878e08699e8599a89a588815686a6669a246915e67a1a6586659a1e57a56581663606039a18382281a1a619a201),
  (3,17,13,0x71a6998e298a1c989a88a1a4872628925c8922866a6669a246a0da66a223899a3),
  (3,18,30,0x882696062958d899a169796687262860208699e8589c888da89a5888156878e46915e6586659a1e57a56568a6361a43921a39a183726629a222881c28a26180a219a20180e60706009a1c0),
  (3,20,26,0x6226958d899a16950e8860e6869e08599a89a588a25688114881267506079a147986866a666a0da6506649a1a469d4469a83a1e63611a39a18382281a1a619a201),
  (4,1,4,0x90c131021084c430424),
  (4,2,4,0x1106919049124641a444),
  (4,4,4,0x21061190812046418484),
  (4,5,4,0x290c5310a5294c4314a4),
  (4,7,4,0x390c7310e739cc431ce4),
  (4,11,21,0x512699a16959d4990688a1a4869e08599a8511688114850607825476a6669a246911a6506649a1a46a5645a14482281a1a619a201),
  (4,12,13,0x62269989c97118960e689a588625c470da468d8468a63611a39a18372662991c2),
  (4,15,31,0x6226958d899a1699068879668a1a4860208581e89a58881568792669a246915e6586659a1e57a56578e64999e4681c470da468a63611a39a18372662991c282281a1a619a20170600811e0789c0),
  (4,16,25,0x512699a16959d49796689862871208581e8891c8815685060782547586659a1e57a56570a6499e04821c4726629a222881c28a26180a219a201715e0789c0),
  (4,17,27,0x512699a16959d4989a887922869e08581e8a11a881568506078254798686a0a66586659a1e57a5658966472224681c49a1a472662991c282281a1a619a201715e0789c0),
  (4,18,4,0x911a669246919a469a44),
  (4,20,6,0x9928869268a11a86a284a22649a1a4),
  (5,0,4,0x14e839408020e53a005),
  (5,1,4,0x9506414260990541825),
  (5,2,4,0x114a829448120a52a045),
  (5,3,4,0x19504414641910541065),
  (5,9,4,0x494c031520480c530125),
  (5,10,32,0x51269989c97154989a887966871e4898628a0608509e8925c8811489026751a479a14792286a0a669a24651a659a1e579d45506649a54479e629a222701e2881c28a26180a219a2017a660715e09a1c0),
  (5,12,23,0x796689862869e08509e888da88114881267506079a14760a659a1e578d85506649a1a469d44611a36958379e629a222895e28a26180a219a201),
  (5,13,24,0x89a8879668a0a2869e08509e8995a88114881267506079a14798686a0a666a2659a1e5791a5506649a1a469d4479e629a222895e282281a1a619a201),
  (5,14,15,0x71a69989c971688a1a48925c8792669a246915e67a285719e5a21c570a64995c472662991c2),
  (5,16,4,0x8156859608821655a205),
  (5,17,4,0x895e279622889e578a25),
  (5,18,38,0x71a69606298a1c958d899a16989a8879668616487262869e08509e8925c8599a89a588a25688114881267506079a147922866a6669a246a0da690e6579a459a1e5506649a1a469d4468a63611a39a18379e629a222895e28a26180a219a201),
  (6,0,4,0x18270980701c2609c06),
  (6,2,4,0x1182909849124260a446),
  (6,4,4,0x21821098812042608486),
  (6,5,4,0x298c7318a729cc631ca6),
  (6,7,4,0x398c9318e93a4c6324e6),
  (6,10,35,0x6226958d899a169906887966871e48a0608509e8589c89a58881568619489026751a479a14750e669a24691d46586659a1e57a565681c470da468a63611a39a18379e62701e2991c282281a1a619a2017a660715e09a1c0),
  (6,11,6,0x699e8599a8799685a1e67a1a66a166),
  (6,12,35,0x71a6960629989c98998951e6871e4861e2869e08925c888da89a588811488126751a4792627882079a147602669a24690d86506649a1a469d4468a63611a39a183726629a222881c28a26180a219a20180e60706009a1c0),
  (6,14,33,0x882696062958d899a169796687262860208699e8891c8599a89a58881568709e6689c67a1a6586659a1e57a565681c470da468a63611a39a183726629a222895e2799c28a26180a219a20180e60706009a1c0),
  (6,16,10,0x9068880668a1a4899a08822669a2469060682281a1a619a201),
  (6,17,9,0x89a8881a28a06089868688666a222682281a1a619a201),
  (7,2,4,0x11ce839c48120e73a047),
  (7,3,4,0x19c0401c641900701067),
  (7,4,4,0x21ca829c88220a72a087),
  (7,8,4,0x41c2809d08420270a107),
  (7,11,34,0x8826960629989c958d8971d6951e6871e4861e2869e08925c888da89a58881148812675a2479262788207525679a147506649a1a469d4468a63611a39a183726629a222881c28a26180a219a20180e60706009a1c0),
  (7,12,28,0x71688806689862860208509e8891c879d88a1d486166750d879a1477a285a02659a1e5681c470da468a63611a39a18379e629a222895e28a26180a219a20180e60706009a1c0)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w21_1_ok : Pins (sq 21 l21) c21 0xc8e0d72d4eec1f798b6be4000000000000000000 :=
  certifyPins lat21 w21_1 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w21_2 : List Entry := [
  (7,13,4,0x69d4451da469147511a7),
  (7,14,32,0x716887966861e2869e08509e899dc888da8a0d8881148812677062788207501c79a1477a285a02659a1e5506649a1a469d4468a63611a39a18379e629a222895e28a26180a219a20180e60706009a1c0),
  (7,15,4,0x79e6299de278a67989e7),
  (7,20,33,0x882696062958d899a16959e88796687262860208509e8891c89a58881568a1d4852287a26679a147586659a1e57a565681c470da468a63611a39a18379e629a222895e28a26180a219a20180e60706009a1c0),
  (8,6,4,0x320a92a0c9324a82a4c8),
  (8,9,4,0x4a0070212749c0801d28),
  (9,0,4,0x24280a408020290a009),
  (9,4,4,0x224e83a488220e93a089),
  (9,8,4,0x424681a508420691a109),
  (9,9,4,0x4a4c432524490c931129),
  (9,13,14,0x69669999a971688699e8a01c87a5a8681e67a1a67a285a02659a1e57a660715e09a1c0),
  (9,15,4,0x7a5655a5e579569595e9),
  (9,16,31,0x51e098214971688796689862860208509e8891c8a0d8881148812679a6077a285a02659a1e550664681c470da49a54468a63611a39a18379e629a222895e28a26180a219a20180e60706009a1c0),
  (9,18,6,0x72249922298a1c98a64872628925c8),
  (9,20,8,0x5a28962269a21899a169626885a6689a588a2568),
  (10,0,4,0x28cf3280f03cca33c0a),
  (10,1,35,0x35334312d34d2c1350e4b90d148f30a8f234cea1c8d423cd33b8d21d0d0028cf02cce2cccc240cb0b0ca330b34acac34cab1ac9334c8f2bc8b340740d07334c702bc532384f34c4e4a83334c323c82a3bc131380f44c0e),
  (10,2,20,0x148f30a8f234cea0c4d43a8d33b8d2050d12c8ce14cca0b8b304cae3285334c4e3b84a348340503334c322b81334c111440e),
  (10,3,40,0x35334312d34d2c1a9131350e34d0d1b90a440f3028f1144f034cea238d423cd33b0d13b4d0028cf444ce0accd2cccc2d0cb440ca330b34acac34cab33c941509334c8f0a8740d07334c703c06a4c0531b85034c4e1cc342b4334d02d3bc1334c112440f),
  (10,4,32,0x1a9132cd0a148f30a8f234cea0c4d423cd33b8d21ccd11d0d0028cf2c8ce440ca428b304cae238aa0a89334c8f3bc8a344730407134c702bc532384f34c4e348340503334c323bc1334c111380f1440e),
  (10,9,26,0x1293334d2c3b12a0a8f24c8ea0c4d41c0d33b8d21ccd1130d02c8ce4d0cc0b8b304cae344730407134c704c0531b85034c4e348340503334c322b81334c111440e),
  (10,11,25,0x5a0ea3a96854ce839e733a56a9a8f35ce699a16990688a1a4869e08599a88114881267506079a1476a6669a246911a6506649a1a469d4482281a1a619a201),
  (10,12,39,0x624ea3a9898c8e91027338d8a0a8f20c4d43b8d2050d12c8ce0b8b304cae9b85334c4e348340503334c322b81334c111440e60629806687262860208891c89a588681c470da468a63611a39a1838ce629a2228a26180a219a20180e60706009a1c0),
  (10,13,31,0x6a10a429a86cd0841273391aa1a913148f30a8f234cea0c4d43a8d33b8d21ccd11d0d02c8ce440ca0b8b304cae344730407134c709b85334c4e348340503334c322b81334c111440e6ce649a1a4),
  (10,15,43,0x780ea3a9e09c8e010273395ea0a8f20c4d43b8d2050d12c8ce0b8b304cae9b85334c4e348340503334c322b81334c111440e6226958d899a1697966860208581e89a58881568586659a1e57a565681c470da468a63611a39a18372662991c284e619a20180e6070600789c0),
  (10,17,30,0x89cea3aa279cce739e7338a2a9a8f36226958d899a169716887966861e28581e8891c89a588a256888e677a285a02659a1e5681c470da468a63611a39a1838ce629a2227a660715e09a1c0),
  (10,18,32,0x920aa2aa48938a809a7339a4a1a9132cd0a148f30a8f234cea0c4d43a8d33b8d21ccd11d0d02c8ce440ca428b304cae344730407134c709b85334c4e348340503334c322b81334c111440e94e669a246),
  (10,19,30,0x988ca32a629c4c200a733ce6a9b13334d2c4c4f3028f134cea238d423cd33b0d1028cf02cce2cccc2d0cb330b34acac34cab33c941509334c8f2bc532384f34c4e3bc1334c111380f1440e),
  (10,20,31,0xa14ca32a859bcc5216733a28a035334312d34d2c1350e4b90d4c4f3028f134cea238d43b0d1028cf444ce4d0cc33c941509334c8f9b85334c4e3bc1334c112440f71688a01c8a026574e609a1c0),
  (11,0,4,0x2cce32c0e038cb3380b),
  (11,1,6,0xb4cf0accd0bccb32c2f33c2d3342b),
  (11,2,12,0x2b8d102cce144cb144b302cb134cab02c5334c4e2b84b2b81334c111440e),
  (11,3,6,0x1a8f02c0ea1a8ab3acaa3ac702c06b),
  (11,7,34,0x35334312d34d2c1a91334d0d3b50a440f332cf22c8f1144f02a8eb34cea3a8d33b8d23b0d13b4d002cce4c4cd2cccc3c8cb440ca144b31b0b14acac34cab344730407134c704c0531b85034c4e2b81334c111440e),
  (11,8,21,0x1a91334d0d2b50b32d0a1a8f02c0ea1c8d40d0d23b4d00accd428cb440ca428b334cab3acaa340740d07334c702b43334c324482d),
  (11,9,4,0x4acac2ad2c4b0ab2b12b),
  (11,10,36,0x524ab2ad499cca92a67329d4b9acb35126971688796689862860208509e8891c8a0d888114854e679a1477a285a02659a1e550664681c470da49a54468a63611a39a18379e629a222895e28a26180a219a20180e60706009a1c0),
  (11,11,18,0x48e732a56b9b13334d2c2acd32cccc5b0cb330b34acac34cab6226958d899a1695a6689a58862d6864e639a183),
  (11,12,13,0x60ccb32d839b0c348e7328d8b9b13334d2c2acd32cccc330b34acac34cab64e63),
  (11,13,4,0x6acc632da6698cb319ab),
  (11,14,4,0x72cc232dc2708cb309cb),
  (11,15,17,0x794cb32de59bcc521673295eb238d412ccf150ce9acb334cab33c941509334c8f2bc532384f34c4e7ce65),
  (11,16,13,0x820ab2ae089b0a8322732860b9b13334d2c4b0d32cccc4acac8066884e619a201),
  (11,17,12,0x884cb32e218ccc13227328a2b2acd39acb334cab88a68986288ce629a222),
  (11,18,34,0x91ccb32e47938c71027329a4b035334312d34d2c1350e4b90d4b0d302cce2cccc330b34acac34cab9b85334c4e2b81344c0e71a69989c989a8871e48a0a28925c892286a0a669a246726629a222881c274e609a1c0),
  (11,19,20,0x980cb32e609b8c0102732ce6b035334312d34d2c1350e4b90d4b0d302cce2cccc330b34acac34cab9b85334c4e2b81344c0e),
  (11,20,24,0xa14ab2ae85a44a5102732a28b0c4d40d0d22b8d12c8ce0b8b302cb104cae9b85334c4e348340503334c322b81334c111440e71688a01c874e609a1c0),
  (12,0,33,0x35334312d34d2c1350e4b90d4c4f3028f134cea238d423cd33b0d1028cf444ce0accd2cccc2d0cb2b4ca330b3028ac34cab3acaa33c941509334c8f2bc532384f34c4e1342f33c2d3bc1334c110b00f4c40c)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w21_2_ok : Pins (sq 21 l21) c21 0x1fffc7fae87eb462200240870000000000000000000000000000000000000000 :=
  certifyPins lat21 w21_2 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w21_3 : List Entry := [
  (12,1,35,0x35334312d34d2c1a91334d0d3b50a440f30a8f22c8f1144f034cea3a8d33b8d23b0d13b4d02c8ce4c4cd2cccc440ca0b8b31b0b104cae0c4ac344730407134c704c0531b85034c4e1303334c324c82c2b81334c111440e),
  (12,2,4,0x130d033050140cc3404c),
  (12,3,33,0x35334312d34d2c1a91334d0d3b50a440f3028f1144f034cea238d423cd33b0d13b4d0028cf150ce4c4cd2cccc440ca330b31ccac33c941509334c8f2b07334c704c06c4c0531b85034c4e3bc1334c112440f),
  (12,4,23,0x4312d2352c1a91334d0d3b50a440f31a8f034cea23cd31ccd13b4d0028cf4c4cd440ca0309334c8f4bc8c344730407134c703bc1334c112440f),
  (12,7,28,0x35334312d34d2c1350e4b90d230f34a8ec34cea238d41c0d31ccd1130d0028cf444ce3bccc3d0ca33c941509334c8f344730407134c704c0531b85034c4e3bc1334c112440f),
  (12,8,13,0x35334312d34d2c2b10e4b90d4b50c4b0d32cccc330b304cae438ac2b81344c0e),
  (12,10,25,0x51ccc331479a8c739e7349d4c035334312d34d2c1a91334d0d3b50a440f31a8f034cea4b0d31ccd13b4d04c4cd440ca344730407134c709c41334c1154e67),
  (12,12,42,0x39e7348d8c035334312d34d2c1a91334d0d3b50a440f31a8f034cea4b0d31ccd13b4d04c4cd628cc440ca344730407134c709c41334c1160e689862869e0888da8531888114881267506079a147506649a1a469d4468a63611a39a1838ce629a2228a26180a219a201),
  (12,13,4,0x6b1244b1a46912c491ac),
  (12,14,4,0x731204b1c07012c481cc),
  (12,15,29,0x780cc331e0830c048e73495ec9b13334d2c6226958d899a1697966860208581e89a58881568586659a1e57a565681c470da468a63611a39a18372662991c284e619a20170600789c0),
  (12,16,34,0x81d2c4b2078cd2748e734860c9b1336226958d899a16989a8851e6861e2869e08599a89a588a2568811488126750a279a147986866a666a0da6506649a1a469d4468a63611a39a1838ce629a22282281a1a619a201),
  (12,17,44,0x888ac2b22274ca22a67348a2c9b13334d2c4b0d32cccc330b36226958d899a169906887966871e4860208509e8589c89a58881568a1d489026751a479a14794e669a246586659a1e57a565681c470da468a63611a39a18379e62895e2991c282281a1a619a20180e60706009a1c0),
  (12,18,36,0x918cc332469c8c609a7349a4c9b13334d2c1a9132cd0a148f30a8f234cea0c4d43a8d33b8d21ccd1130d002cce2d0cb440ca428b334cab3acaa344730407134c704c0531b85034c4e348340503334c322b81334c111440e94e66),
  (12,19,6,0x98d2c4b2639cd2348e734ce6c9b133),
  (12,20,19,0xa04cc332818ccc1322734a28c9b13334d2c4b0d389a888066898628a060898686a0a668ce629a222a1a6180a219a201),
  (13,0,4,0x35334b41304d2d4cc0d),
  (13,2,26,0x1a91334d0d3b50a440f31a8f034cea0c4d43a8d30d0d21ccd13b4d0148cd440ca0b8b304cae344730407134c702b44e4384d348340503334c322b81334c111440e),
  (13,3,12,0x1a91334d0d3b50a440f31a8f034cea3b4d01a8cd440ca3b47334c704406d),
  (13,4,24,0x1a91334d0d3b50a440f31a8f034cea0c4d423cd3050d13b4d0028cf24ccd440ca3349334c8f43c8d340740d07334c701cc34050333bc1334c112440f),
  (13,5,14,0x238d40b4cf150ce2bccd234b30ccad33c941509334c8f2bc532384f34c4e1342f33c2d),
  (13,7,4,0x3b50a434ea3a90d428ed),
  (13,10,46,0x51d2d4b5478cd2748e7341d4d035331a91334d0d3b50a440f31a8f034cea3a8d31ccd13b4d04c4cd440ca344730407134c709c41334c116226958d899a169716887966861e28581e8891c89a588a256850a277a285a02659a1e5681c470da468a63611a39a1838ce629a2227a660715e09a1c0),
  (13,11,13,0x5a4cd3356964cc9322734256d9b51334d0d434d358d8960e689a58864e639a183),
  (13,12,23,0x60d2d4b5839cd2348e7340d8d035331a91334d0d3b50a440f31a8f034cea3a8d31ccd13b4d04c4cd440ca344730407134c709c41334c1164e63),
  (13,14,31,0x700cd335c09b8c010273401cd039131350e34d0d1a8f02c0ea23cd31ccd13b4d012ccf444ce240cb428b334cab3acaa1ac9334c8f2bc8b344730407134c702bc532384f34c4e9c41334c1174e60),
  (13,15,4,0x7b4c6335e6798cd319ed),
  (13,16,44,0x8012d4b60084d2048e734060d035331a91334d0d3b50a440f31a8f034cea3a8d31ccd13b4d04c4cd440ca344730407134c709c41334c116226958d899a1697966860208581e89a58881568586659a1e57a565681c470da468a63611a39a18372662991c284e619a201715e0789c0),
  (13,17,35,0x89ccd33627834c74127340a2d9b51334d0d6226958d899a16989a8851e6861e2869e08599a89a588a25688114888e67506079a147986866a666a0da6506649a1a469d4468a63611a39a1838ce629a22282281a1a619a201),
  (13,18,26,0x9192d4b646a352600a7341a4d1a91334d0d3b50a440f31a8f034cea3a8d31ccd13b4d04c4cd440ca344730407134c709c41334c1189a88a0a28922868ce629a222),
  (13,19,4,0x9b4c433664990cd3126d),
  (14,1,33,0x35334312d34d2c1350e4b90d23cd32b8d1130d00b4cf444ce0accd2cccc240cb144b31b0b14acac34cab1ac9334c8f2bc8b344730407134c704c0531b85034c4e0382f0342e33c2d2b81334c112440f0bc0e),
  (14,3,4,0x1b850138701c04e1406e),
  (14,4,15,0x391324d0e238d40d0d22c8ce0b8b304cae33c940b88f3508e43c3334c322482f2b81344c0e),
  (14,7,32,0x35334312d34d2c1a91334d0d3b50a440f31b8f1144f0128ee34cea238d423cd33b0d13b4d0028cf3ccce4c4cd4d0cc440ca33c941509334c8f344730407134c704c0531b85034c4e3bc1334c112440f),
  (14,9,32,0x1b9334352e4312d34d2c4a90e4b90d3b50a148f30a8f234cea0c4d43a8d33b8d21ccd1130d02c8ce4d0cc440ca0b8b304cae344730407134c704c0531b85034c4e348340503334c322b81334c111440e),
  (14,11,31,0x594ce339659bcc5216731256e238d4250cf33c941509334c8f9b85334c4e8826958a299a16989a8872628a0608589c88156898686a0a6658665726629a222881c282281a1a619a20174e609a1c0),
  (14,12,4,0x638431398360c4e10d8e),
  (14,14,18,0x21673101ce238d4250cf73cce33c941509334c8f9b85334c4e71688a15e87b9c87a285a02659a1e574e609a1c0),
  (14,15,29,0x7a04e139e874c4810273115ee9b8536226958d899a1697966860208589c89a58881568586659a1e57a565681c470da468a63611a39a18372662991c284e619a20180e60706009a1c0),
  (14,16,13,0x804ce33a018ccc1322731060e138d39b85334c4e88a68986288ce629a22280a21),
  (14,18,37,0x9210e43a48829081867311a4e0391334d0d3b50a440f31a8f034cea238d423cd31ccd13b4d0028cf444ce450cd440ca33c941509334c8f344730407134c709b85334c4e3bc1334c112440f90688a060894e669a24682281a1a619a201),
  (14,19,21,0x98cce33a639b0c348e7314e6e9b13334d2c238d423cd312ccf2cccc2d0cb330b34acac34cab33c941509334c8f2bc532384f34c4e),
  (14,20,45,0xa20ae2ba88938a809a731228e035334312d34d2c1a91334d0d3b50a440f30a8f22c8f1144f034cea0c4d43a8d33b8d23b0d13b4d02c8ce0accd2cccc2d0cb440ca144b31b0b14acac34cab344730407134c704c0531b85034c4e348342b43334c324d02d9c41334c11a1a4894e669a246),
  (15,3,24,0x35334312d34d2c1350e4b90d238d41c0d3130d002cce2cccc2d0cb330b34acac34cab33c941d08f13c7334c702406f4c0531b85034c4e2b81344c0e),
  (15,5,4,0x2bc8b23cab2ac8f22caf),
  (15,7,4,0x3bc1303cf33cc0f04cef),
  (15,8,31,0x35334312d34d2c4bd130cd0f1350e4b90d1c8d423cd30d0d2130d012ccf2cccc240cb330b34acac34cab1ac9334c8f2bc8b340740d07334c701b8504404f03c4e43c3334c322482f2b81344c0e)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w21_3_ok : Pins (sq 21 l21) c21 0xd4776a69fb97bff59e000000000000000000000000000000000000000000000000000000000000000 :=
  certifyPins lat21 w21_3 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w21_4 : List Entry := [
  (15,9,31,0xbd332312f34d2c0c4d423cd30d0d22b8d1130d04c8cf02cce2cccc240cb144b31b0b14acac34cab1ac9334c8f2bc8b344730407134c704c0531b85034c4e348340503334c322b81334c111440e),
  (15,11,25,0x5948f23d659cc85216732256f9bc938826958a299a16989a8872628a0608589c88156898686a0a6658665726629a222881c282281a1a619a20174e609a1c0),
  (15,13,42,0x68ccf33da39b0c348e73211af035334312d34d2c1350e4b90d238d423cd302cce2cccc2d0cb330b34acac34cab33c941509334c8f9b85334c4e2b81344c0e51e689862869e0888da88114881267506079a147506649a1a469d4468a638ce629a2228a26180a219a201),
  (15,15,10,0x32273215ef23cd37cccf9bc9334c8f796689bde87ce659a1e5),
  (15,16,33,0x8008f23e009d080102732060f238d4150ce33c949b85334c4e6226958d899a1697966860208581e89a58881568586659a1e57a565681c470da468a63611a39a18372662991c284e619a20180e60715e0789c0),
  (15,19,27,0x984cf33e619c0c11867324e6f035334312d34d2c1350e4b90d238d423cd31ccd1130d0444ce4d0cc33c941509334c8f344730407134c704c0531b85034c4e9c41334c11),
  (15,20,4,0xa3c8823e88a208f2228f),
  (16,0,9,0xc4d4050d134074050701cc34050330c01334c111c410),
  (16,1,10,0x1c8d41c0d30d0d20ccd0340740d07334c703403334c321c830),
  (16,4,4,0x240cb3408b22cd032c90),
  (16,5,31,0x35334312d34d2c1a9131350e4b90d2cd0a440f32ccf0238d423cd31ccd1130d0028cf444ce4d0cc440ca3a8b0340aa33c941509334c8f344730407134c704c0531b85034c4e3bc1334c112440f),
  (16,8,25,0x39133cd103410e1a8f02c0ea23cd31ccd1438d012ccf444ce240cb428b334cab3acaa1ac9334c8f2bc8b344730407134c702384f03c4e2b81334c111440e),
  (16,9,24,0x241331b13034d2c1c8d44b0d30d0d24bcd00b4cf0accd2cccc240cb330b34acac34cab1ac9334c8f2bc8b340740d07334c702b43334c322482f33c2d),
  (16,10,29,0x510701c14454c641867319d509c07371a69989c989a8851e6871e4898628a0608925c8811489026751a479a14792286a0a669a246726629a222881c28a26180a219a20174e609a1c0),
  (16,11,47,0x5a4f03c1698c8e9102731a5701a91334d0d3b50a440f30a8f234cea0c4d43a8d33b8d21ccd13b4d02c8ce450cd440ca0b8b304cae344730407134c709b85334c4e348340503334c322b81334c111440e71a6958a29989c989a88a1a4872628925c892286a0a669a246726629a222881c274e609a1c0),
  (16,12,14,0x624701c189644693227318d90044d31ccd1040719c41334c1160e689a58864e639a183),
  (16,13,4,0x6c0e83c1a86a0f03a1b0),
  (16,14,30,0x72050141c874c4810273181d0035334312d34d2c1350e4b90d23cd3130d012ccf2cccc240cb330b34acac34cab1ac9334c8f2bc8b9c07334c704c0532384f03c4e2b81344c0e74e609a1c0),
  (16,15,13,0x7a0701c1e89c46832273195f0044d31ccd1040719c41334c11796687ce659a1e5),
  (16,16,18,0xa73186101c0d31ccd1844d0344730407134c709c41334c1180668986288c2088ce629a2228a26180a219a201),
  (16,17,11,0x884701c2219cc611867318a309c07388a68986288ce629a2228a261),
  (16,18,4,0x940661c2469187019a50),
  (16,19,31,0x9a4d0342699acc92a6731ce709b13334d2c4c4f3028f134cea0c4d423cd33b0d1028cf2cccc240cb3d0ca330b34acac34cab1ac9334c8f2bc8b340740d07334c701cc34050333bc1334c112440f),
  (17,1,9,0xc4d40c0d11d0d0340740d07334c701cc341c43335031),
  (17,2,4,0x144f03c450140f13c051),
  (17,4,4,0x2440f0448f23c1103c91),
  (17,8,27,0x24513339111350e34d0d1a8f02c0ea0c4d443cd13b4d012ccf450cd240cb428b334cab3acaa1ac9334c8f2bc8b340740d07334c702384f03c4e1cc34050332b81344c0e),
  (17,9,13,0x335310c52d0c4d40d0d22b8d12c8ce0b8b34ccb1344ae348342b43334c324d02d),
  (17,10,31,0x520f13c54854ce839e7301d51035334312d34d2c1350e4b90d4c4f3238d423cd33b0d112ccf444ce2cccc2d0cb330b34acac34cab33c941509334c8f2bc532384f34c4e9c41334c1154e679a147),
  (17,11,14,0x5a4711c569644693227302571044d31ccd19c41334c1158d8960e689a58864e639a183),
  (17,13,4,0x6c404045a469011011b1),
  (17,15,31,0x7a0b12c5e89b0a832273015f19b13334d2c0c4d41c0d32b8d1130d002cce2cccc2d0cb144b34acac34cab340740d07334c704c0531b85034c4e1cc34050332b81334c111440e796687ce659a1e5),
  (17,16,4,0x844e03c600800f138211),
  (17,17,18,0x9a7300a310c4d40d0d28c8d1348340503334c329c41334c1189a88a1a489462892286a0a669a2468ce629a222),
  (17,18,44,0x91cf13c6479cce739e7301a51035334312d34d2c1350e4b90d4c4f3238d423cd33b0d112ccf444ce2cccc2d0cb330b34acac34cab33c941509334c8f2bc532384f34c4e9c41334c1171a69989c989a8871e48a0a28925c89026792286a0a669a246726629a222881c274e609a1c0),
  (17,19,16,0x998711c6669d06609a7304e710c4d41c0d31ccd11d0d0340743447334c701cc34050339c41334c11),
  (17,20,10,0xa20711c6889c4683227302291044d31ccd19c41334c11a4e68),
  (18,0,10,0xc4d40c8d304cd2050d1348340503334c32348130c41234c11),
  (18,2,4,0x148f33c85314cf23cc52),
  (18,3,25,0xc4d41bcd22b8d11d0d012ccf2c8ce240cb0b8b302cb1344ae34cab1ac9334c8f2bc8b34074248733507234c702384f03c4e1cc34050332b81334c111440e),
  (18,4,38,0x35334312d34d2c1a91334d0d3b50a440f31a8f034cea0c4d423cd3230d22b8d13b4d0028cf2c8ce0accd2cccc2d0cb440ca0b8b31b0b1344ae4acac34cab4c8930bc9234c8f344730407134c70348342b43334c324d02d3bc1334c112440f),
  (18,5,6,0x2c4d22b8d12c8ce338b2348b1344ae),
  (18,8,4,0x4482d0c90d434320b512),
  (18,9,30,0x35330b1323492d34d2c23cd32b8d1130d00b4cf02cce4c4cd2cccc240cb144b31b0b14acac34cab1ac9334c8f2bc8b344730407134c704c0531b85034c4e4bc322482f2b81334c111440e),
  (18,10,35,0x520320c94894c2809a7309d529c8335ce699a16989a887966871e4898628a0608509e8589c8815689026751a479a14792286a0a669a246586659a1e57a56579e629a222701e2881c28a26180a219a2017a660715e09a1c0),
  (18,12,12,0x624d23498964cc93227308d920c8d39c83334c3260e689a58864e639a183),
  (18,13,36,0x690d2349a4540c418673091b21c8d41d0d0340740d07334c709c83334c3271a69989c989a8851e6871e4898628a0608925c8811489026751a479a14792286a0a669a24669d44726629a222881c28a26180a219a20174e609a1c0),
  (18,14,20,0x700f23c9c09c8e010273081d20c4d43b8d2050d12c8ce0b8b304cae9b85334c4e348340503334c322b81334c111440e74e60)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w21_4_ok : Pins (sq 21 l21) c21 0x1dcf7f5e2cfff33cd5000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  certifyPins lat21 w21_4 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w21_5 : List Entry := [
  (18,15,42,0x7a0f23c9e8748e810273095f20c4d43b8d2050d12c8ce0b8b304cae9b85334c4e348340503334c322b81334c111440e6226958d899a1697966860208589c89a58881568586659a1e57a565681c470da468a63611a39a18372662991c284e619a20180e60706009a1c0),
  (18,16,41,0x800d234a009b8c010273086120c4d4050d12c8ce0b8b304cae9b85334c4e348340503334c322b81334c111440e6226958d899a1697966860208581e89a58881568586659a1e57a565681c470da468a63611a39a18372662991c284e619a20180e60715e0789c0),
  (18,17,4,0x8c8e93ca298a4f23a632),
  (18,18,18,0x1867309a521c8d4940d21d0d0340740d07334c709c83334c329068884a48a060894e669a24682281a1a619a201),
  (18,19,20,0x99cd234a679a8c739e730ce721a91334d0d3b50a440f31a8f034cea1c8d43b4d0450cd440ca340740d07334c709c83334c32),
  (18,20,4,0xa48e53ca85a14f239692),
  (19,10,31,0x520b32cd485cca82a67399d536226958d899a16989a887966861e28a0608509e89a5888156888e6750a279a14798686a0a66586659a1e57a56564e639a18379e629a222895e282281a1a619a201),
  (19,11,20,0x5a45314d698cc49102739a57371a6958a29989c989a88a1a4872628925c892286a0a669a246726629a222881c274e609a1c0),
  (19,12,22,0x6205314d8874c481027398d93806689862860208891c8681c470da468a63611a39a1838ce629a2228a26180a219a20180e60706009a1c0),
  (19,13,29,0x6a0731cda884c6818673991b371688796689862869e08509e8891c8a1d4881267506079a1477a285a02659a1e570a64681c49a1a479e629a222895e28a26180a219a20174e609a1c0),
  (19,14,33,0x720f33cdc854ce839e73981d36226958d899a169906886926871e4860208599a89a588a2568811489026751a479a1476a6669a246911a6506649a1a469d4464e639a18382281a1a619a20180e60706009a1c0),
  (19,15,29,0x7a01304de88cc0800a73995f3882696062958d899a169796687262860208589c89a58881568586659a1e57a56564e639a183726629a222881c28a26180a219a20180e60706009a1c0),
  (19,16,22,0x8209324e087cc8821673986135ce699a16990688a1a48699e8599a8815686a6669a246915e67a1a6586659a1e57a56582281a1a619a201),
  (19,17,12,0x8a0330ce2894c2809a7398a3389a88a1a4892286a0a669a2468ce629a222),
  (19,18,35,0x9191344e467cd064127399a53882696062958d899a169796687262860208699e8589c888da89a58881568915e6586659a1e57a5656ce649a1a468a63611a39a183726629a222881c28a26180a219a20180e60706009a1c0),
  (19,20,8,0xa211344e886cd08412739a293a11a86ce649a1a4),
  (20,0,6,0x4c740d0731cc34050330cc141d013),
  (20,2,4,0x150932505314c9424c54),
  (20,5,8,0x2b0d42acd32cccc2d0cb32cb4330b3350ac34cab),
  (20,7,33,0x35334312d34d2c1350e4b90d328f42d0f334cea3acd423cd32b8d1130d0028cf444ce2cccc240cb3d0ca144b31b0b14acac34cab1ac9334c8f2bc8b344730407134c704c0531b85034c4e3bc1334c112440f),
  (20,8,6,0x335143511334d0d44cd4434d3450cd),
  (20,9,26,0xb5343d1334312d34d2c1a91334d0d3b50a440f31a8f034cea4a8d44b0d33b4d00accd2cccc2d0cb440ca330b34acac34cab340740d07334c701cc342b4334d02d),
  (20,10,34,0x524741d1497506909a7331d541c8d40d0d29c83334c3251269989c989a8851e6871e4898628a0608925c8811489026751a479a14792286a0a669a246506649a544726629a222881c28a26180a219a20174e609a1c0),
  (20,11,21,0x5a4340d16974c2909a73325740c4d4050d1050339c41334c1158a298a1c989a88a1a4872628925c892286a0a669a2468ce629a222),
  (20,13,24,0x6a0340d1a88d02800a73311b40c4d4050d19c41334c1151e689862869e088114881267506079a147506649a1a469d448ce629a2228a26180a219a201),
  (20,14,19,0x720741d1c89c46832273301d40c4d41c0d31ccd11d0d00d0730407134c701cc34050339c41334c117026874e609a1c0),
  (20,15,32,0x78094251e09d08010273315f4238d4150ce9b85334c4e6226958d899a1697966860208581e89a58881568586659a1e57a565681c470da468a63611a39a18372662991c284e619a20180e6070600789c0),
  (20,16,15,0x804340d201a4c2109a73306140c4d4050d1050339c41334c1190688a1a4894e669a24682281),
  (20,17,18,0x8a4d435229748c909a7330a340d0d29c83334c328a1c989a88a1a4872628925c892286a0a669a2468ce629a222),
  (20,18,11,0x918340d2469cc2609a7331a540c4d4050d1050339c41334c1194e66),
  (20,19,8,0x998d4352669c8c609a7334e740d0d29c83334c32),
  (20,20,10,0x32294412739b51334d0da34d4450cd6d288a11a86ce649a1a4)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w21_5_ok : Pins (sq 21 l21) c21 0x1fefa5bfe007e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  certifyPins lat21 w21_5 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem small21 : GoalAt 21 := by
  have p : Pins (sq 21 l21) c21 0x1fefa5bfe007fdcf7f5e2cfff33cd5d4776a69fb97bff59ffffc7fae87eb46220024087c8e0d72d4eec1f798b6be6ddd4fe7c9ff0b63d2f :=
    (joinPins (joinPins w21_0_ok (joinPins w21_1_ok w21_2_ok)) (joinPins w21_3_ok (joinPins w21_4_ok w21_5_ok)))
  exact finish lat21 unique21 p (by decide +kernel) (by decide +kernel)

/- Order 22. 346 given, 307 protected, 36 splits, 697 forced placements. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def l22 := 0x741aca3e6b9562110d28328a72027262e2da560f718e440549114038516f7564c8b6654a0e010d4131195749b35c5f4810ca08c05409278ae74831ee6caa21a4aa21c080996da4eb28bdd0620075192120ca26ce157c5925ba8308885381265228f8b98b6c2b3928851250638061ac5ed941d3a316040464288ca3a5ec9416ead27169ca6008640a50a93ab19d20d62de9500c70a064114864a8e800ca20ba756c16c7d232005422a4c838c94641eb8b64e9d4a7124c05046442db264693742af508a6410e90807284d74639b57c4e332141200454b22facdb45c9d04a02521c6a0184da45d582d8f94cc5200234092a3c1eb9c9d5a45ac101011992521d4f5d24d9c6ac8386a39125119010464ea3eb09b58b4100312827324b3ab20e93e2ba342919c0229148355cd8b1f284d74
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def c22 := 0x2eef2b6fbbafdaae7df1faade1ed7d3d3b72b8fef379fae7cd7ebfb3ffb6fffefbbff800fff39fffe8fffef8ffffcdfffcbfffd6bffff9bffeec
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def t22 : Unique.Trace :=
 (.split 20614
 (.units 8 0x68a4b4389a00050a81e8313318714834a6
  (.split 21540
 (.units 12 0x18328f1146884408216401220c68c244811e008d024a9123484
  (.dead 133))
 (.units 37 0x394a1a750c228a8122d4826440c3a06a50490822640e1a080903c0820938d514590a30651a338e21c9a0e3c4524718d30c88c234011e409120c9244344220410d400910034892a141521058403424
  (.split 13676
 (.units 8 0x6337317488aea31702ab89163084983a0c
  (.split 15023
 (.units 16 0x1ec99262c5b9635ce20c7137b86bde318f16d78d6b5a36a359229190d8c1ac6ab995
  (.dead 404))
 (.units 7 0xead48566398f18f78b6bc955636af
  (.split 15892
 (.units 2 0x9bea3615
  (.dead 629))
 (.units 30 0x852a3675192a948d47c2a4df516ea926d4ab2a3e531b4810640ac60363228c9139c46c9a318d28d68d6c4932235ee26c7107386b962d8b1ac98f65095283614
  (.split 1168
 (.units 8 0x426a2114c0aaa11520098050c0529c2150
  (.split 15
 (.units 16 0x102887244311a088b0a4a09238315c20ac465a8824c1a2628920a3908449522a8095
  (.dead 84))
 (.units 7 0x543022008f0877872bc2816200f
  (.split 4149
 (.units 29 0x935068a893d441aa18b5144a851d438aa20f41267082b8311c24940a2a084b4111a186d103905248522421130649881443922108c06560822c1056202c
  .solved)
 (.units 15 0x222c41180cac1057262d4292429120c36881c928ea14541028a715520589095
  (.dead 141))))))
 (.units 1 0x8550
  (.split 6325
 (.units 8 0x4c08a61b4395e188e14a709338195820ae
  (.split 4242
 (.units 5 0xf10058522c111a208c
  (.dead 143))
 (.units 15 0x40b04056088b10480023c21de140b100780054292429121039051d442aa9152
  (.dead 140))))
 (.units 1 0x118ae
  (.split 5266
 (.units 8 0x4a2a2502d2860147508a90a44830da2072
  (.split 2187
 (.units 11 0x9250092620ef084780240395e20ac0646082342058202b
  (.dead 244))
 (.units 4 0x48084b4111a208b
  (.dead 304))))
 (.units 1 0x9472
  (.split 143
 (.units 7 0x204c0002a18110877872bc2816200f
  (.split 2187
 (.units 9 0x453102887244311a0c8c1048050c02058202b
  (.dead 147))
 (.units 8 0x2298814439220c8c0816080c02920208b
  (.dead 147))))
 (.units 1 0x800f
  (.split 2189
 (.units 23 0x124c491c28920c4887144211e1caf105603230205820300a480822c281620114c0aa025510560935103a804c030da212d
  (.dead 148))
 (.units 1 0x892d
  (.split 4149
 (.units 19 0x6044391e200b0a458824852242113468a8024042608135444aa454921de082b0a18042301958202c
  (.dead 145))
 (.units 1 0x1102c
  (.split 3244
 (.units 9 0xc9302298844851242051084787244311a208c
  (.dead 275))
 (.units 5 0x8d13065a872bc191820ac
  (.split 7249
 (.units 16 0xc468823c21de20f4527aa135528aa088b0a05880ad106a00900a18084c1026a9c95
  (.dead 145))
 (.units 14 0x49a804940a2a08338491c289210778423c311a209302298724430222051
  (.dead 244))))))))))))))))))))))
 (.units 1 0x456c
  (.split 13745
 (.units 8 0x654a32aac936a49912738955c45b5e51ad
  (.split 21045
 (.units 7 0x137b86cdcc67556eab5654ac603632
  (.dead 52245))
 (.units 11 0xe6308498364d18c68d6488ba42d8b1ae5ab755a464d195
  (.dead 399))))
 (.units 1 0x49b1
  (.split 17045
 (.units 8 0x6159b073984984a9420c80c5c0ac603690
  (.split 15955
 (.units 4 0x1eca0d83073183593
  (.dead 532))
 (.units 12 0x22c7137b86bde318f16d78d6b4a31a398c1aca0f64c649a3653
  (.dead 402))))
 (.units 1 0x14290
  (.split 13901
 (.units 7 0x2c5c163de32551f298c634a35a424c
  (.split 19092
 (.units 11 0x1064c6d56498b16c78e6306b20559127388d5c4aaea3695
  (.dead 691))
 (.units 11 0xe6305b1635902b180d8c9a46abd956555926507c283694
  (.dead 399))))
 (.units 1 0x324d
  (.split 13743
 (.units 9 0x3d9321598daac93162d8f1d578c7bc6b1a51ad
  (.dead 404))
 (.units 1 0x2daf
  (.split 19092
 (.units 11 0x119b86bdc4df527388d5c4aae031751b18158d4a36a3695
  (.dead 629))
 (.units 5 0xcaab254a926507c283694
  (.split 14860
 (.units 11 0x119b86bdc4df527388d5c4aae031751b18158d4a36a3615
  (.dead 629))
 (.units 5 0xbaaf1d0a8e6308498360c
  (.split 15957
 (.units 14 0x8b2435cb16c58d63c6320557018ba948c86c60563528da8dad485663653
  (.dead 466))
 (.units 12 0x22c90d72c5b16358f18c8155c062ea52321b18158d4a36a3655
  (.dead 466))))))))))))))))))))
 (.units 1 0xd0a6
  (.split 14471
 (.units 23 0x14200910644c31a6313218584034242a420d204790a2d451a228f1208084352224940e2906950386820938c19488c23467
  (.dead 130))
 (.units 1 0xb867
  (.split 18560
 (.units 8 0x64913238c92103d0626838b080a0003500
  (.split 21540
 (.units 9 0x340928a4150205a8a34451e24104a071503428
  (.dead 329))
 (.units 16 0x26430d30c89063487204114388688440481e409118468023c081a54150a071483424
  (.dead 198))))
 (.units 1 0xc900
  (.split 15493
 (.units 7 0x2f41978023c4816a28c19480843445
  (.split 19654
 (.units 18 0x681251482a040d3207150446816140d2907108542428000d0805900508224418d18489023486
  (.dead 329))
 (.units 13 0x340928a415020a0003420161415090694838a81a8413320898634c6
  (.dead 329))))
 (.units 1 0xbc45
  (.split 14500
 (.units 29 0x30682804150a06800508016100d090a90844611e008d2048906488228711238c698644c81e43133186a0c3d0820439341c6a4e412224940d108809034a8
  (.dead 232))
 (.units 5 0xb94a1c540e210a84834a4
  (.split 11296
 (.units 21 0x306822308d2048906488228711238c698644c81e43133186a0c3d0820439341c6a4e412224940d10880903428
  (.dead 232))
 (.units 5 0xad4516140b200a0003420
  (.split 13413
 (.units 17 0x350828741332091c4508220438f41869c6488322618d318990c3c811a450c1a0610a4461
  (.dead 328))
 (.units 9 0x4c861a618f204890648e31a750c228690a3065
  (.dead 198)))))))))))))))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem lat22 : IsLatin (sq 22 l22) := by
  apply checkLatin
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem unique22 : Determines (sq 22 l22) (clues 22 c22) :=
  Unique.determines _ _ t22 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w22_0 : List Entry := [
  (0,2,10,0x40928108882004848108121224808222042120804084022100),
  (0,3,9,0x40928481084808221d22188802210041c601a12748067),
  (0,5,4,0x28106400a629900418a0),
  (0,6,33,0x108920409409280190830468490280a408288e8380c8190a821d223988248ce2328802210040cc01a127488872206729c8422024098a418c8101c61220013a48a220ea38083328e3220c34048628106220a6),
  (0,7,4,0x38083200e338c8020ce0),
  (0,9,6,0x4808221d2249c80209204888720127),
  (0,10,4,0x5002808148520200a140),
  (0,12,4,0x601134019364d0044d80),
  (0,13,4,0x68095201b56d480255a0),
  (0,14,4,0x70035081d5754200d5c0),
  (0,17,4,0x88015002358d40005620),
  (0,19,4,0x98115402759d50045660),
  (0,20,4,0xa009420294a508025280),
  (1,1,24,0x108920409190a840928284280190849c680a4084808221d224248022100488871a1272206729c84098a42202409881010212200140486220a628106),
  (1,2,4,0x10485204451148121441),
  (1,5,12,0x190828008404a80188022100404002808122001018a14048628106220a6),
  (1,6,4,0x30468184c8320611a0c1),
  (1,7,31,0x10892040940928004884884821d0839468500280a408104e81a9481212248082220420948022100410204208718107220670a484220243888122001028e151c8a220ea3954a1a88551c6522145),
  (1,8,34,0x5188921549218c80908840ce82a548190a850028385083046809480410202210042087181072206729c84098a42202418c8121901414613a48a220ea220c338083328e328cc640486220a631d061a8852214551c65),
  (1,9,8,0x10892040908528490280a48422024021214a401),
  (1,10,23,0x10892040940928108880144848108500280a408205481212248082220420948022100410200a48422024520812200101541104855084522145),
  (1,11,4,0x58475185755d4611d561),
  (1,12,4,0x60494205946508125181),
  (1,13,4,0x68411005b16c401045a1),
  (1,16,4,0x80495206158548125601),
  (1,18,4,0x904932065394c8124e41),
  (1,19,4,0x98415006759d40105661),
  (1,21,4,0xa840f006afabc0103ea1),
  (2,0,27,0x5188921549218c819c882a548498a811d28014483046850808014822204210402488871a1272206718c8101c6122001220c33248328cc632086220a6104852214550845),
  (2,1,29,0x108920409218c800488288e8190a811d283882848848304680a408398820a0e21102222042488871a1272206729c84098a42202418c8101c6122001220c33248328cc632086220a6),
  (2,3,10,0x11d2819c8848848208681a0822204211c621a1274888722067),
  (2,5,29,0x518892154911d2851488014483046848408218c8190a82a5482908222042118a21a127488872206729c84208a418c8101c612200132483220c33208628cc6220a6104855084522145),
  (2,6,32,0x108920409008c83a88840ce81a9485002821d08304680a40810cc2314420948041020221004208718107220670a4842202418c8101c612200151c8a220ea3954a220c338083328e3104852214550845),
  (2,8,9,0x409281890849c6841c8221d224a102488871a12722067),
  (2,10,35,0x51889215494092809088481083946850028288e8218c8190a83094821d2250c8248ce23a5420948022100410201a127488872206729c8422024098a43a48a220ea38083328e3220c33208628cc6220a61a88551c6522145),
  (2,12,4,0x608531099364c4214d82),
  (2,13,4,0x68851109b16c442145a2),
  (2,14,4,0x7088e209ce73882239c2),
  (2,16,4,0x8085410a148504215202),
  (2,17,4,0x888f538a358d4e23d622),
  (2,18,4,0x9088c20a4c9308223242),
  (2,19,4,0x9885510a759d44215662),
  (2,20,4,0xa089520a95a548225682),
  (2,21,4,0xa889320ab3acc8224ea2),
  (3,0,27,0x518892154911d2851488014483046818c08218c8498a82a54812482220421a127488872206718c8101c612200101c8330403220c33208628cc6220a6104855084522145),
  (3,1,31,0x218c809088190a84092810c284884801908304682800848082121222204201880221004040042087181072206729c84098a42202418c8101c6122001220c3088833102328cc640486220a631d06),
  (3,2,31,0x10892040911d280048838c4830468490280a408288e8218c8190a83988222042128e21a127488872206729c8422024098a418c8101c61220013a48a220ea1288330843220c33208628cc6220a6),
  (3,3,25,0x409280190808c684902828008190a821d22480820188022100404001a127488872206729c8422024098a418c8101c612200119083204634048628106220a6)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w22_0_ok : Pins (sq 22 l22) c22 0x3ff756bb4ff99a76ec :=
  certifyPins lat22 w22_0 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w22_1 : List Entry := [
  (3,5,4,0x28cc630ca6298c3318a3),
  (3,8,29,0x108920409409280048828d0830468490280a408218c8190a821d224808242480221001a127488872206729c8422024098a418c8101c61220014188330103220c33208628cc6220a6),
  (3,9,15,0x518892154950d2830c88218c8498a82a5483212349483220c33208628cc6220a65248522145),
  (3,10,29,0x108920409218c829888190a811d284902801448304680a4081248222042488871a1272206729c84098a42202418c8101c6122001220c3504833154328cc632086220a610d4550845),
  (3,11,4,0x58c9520d755d48325563),
  (3,14,4,0x70c9220dd274883249c3),
  (3,15,4,0x78cce30dee7b8c3339e3),
  (3,19,4,0x98cd530e759d4c335663),
  (4,0,33,0x10892040911d2851488014483046839008288e8218c8498a81a9483988222042128e21a1274888722067028842240418c8101c612200151c8a220ea3954a32483220c33208628cc6220a6104855084522145),
  (4,2,41,0x1089204094092810888310480190839468500280a408288e8218c8498a81a94812122398822204248ce209480221004102042087181072206710c840884422024024812200151c8a220ea3954a38083328e3220c34048631d0628cc6220a61a88551c6522145),
  (4,3,4,0x190a8290681a0a42a064),
  (4,6,23,0x908840ce81a9485002821d083946809480410202210042087181072206708cc4300842202451c8a220ea3954a390c3328e31a8852214551c65),
  (4,7,24,0x4092809088481083946850028210e81a94821d22480820948022100410201a12748887220673a084220240a8e451c8a220ea3954a1a88551c6522145),
  (4,8,4,0x41020091004002408104),
  (4,9,10,0x10892040901128490280a408484840a124220240248122001),
  (4,10,22,0x10892040911148409285002801448481080a4084808212122220420948041020221005088409544220240248122001104852214550845),
  (4,11,4,0x59091211715c48424564),
  (4,12,4,0x61095211956548425584),
  (4,14,4,0x7102b091cb72c240adc4),
  (4,16,4,0x810ac2920c830a42b204),
  (4,17,4,0x89090212308c08424224),
  (4,19,4,0x99035092759d4240d664),
  (4,20,4,0xa103009290a40240c284),
  (4,21,4,0xa90b5292b5ad4a42d6a4),
  (5,0,29,0x5188921549090882a548190a840928500280190849c68214084808221d22094804102022100488871a1272206729c84098a422024024812200140486220a628106020852214550405),
  (5,1,4,0x9480214200808520025),
  (5,5,40,0x108920409409283a888014484810830468500280a408288e8218c8114a81a94821d223988248ce20948022100410201a12748887220670a4842202418c8101c612200151c8a220ea3954a38083328e3220c33208628cc6220a6104852a045518a522145),
  (5,6,32,0x51889215494092801908304685002848408094c8190a82a54821d22480820948022100410201a127488872206729c8422024098a418c8101c612200132483220c34048628106220a63108550cc522145),
  (5,7,4,0x3954a514ea3a945528e5),
  (5,9,8,0x518892154929528498a82a486220a6521254a545),
  (5,12,4,0x6146d1958d634651b585),
  (5,13,4,0x6948f215af6bc8523da5),
  (5,14,4,0x71495215d575485255c5),
  (5,16,4,0x81455116158544515605),
  (5,17,4,0x89552516328c94554a25),
  (5,18,4,0x9147519655954651d645),
  (5,19,4,0x99555516759d54555665),
  (5,20,4,0xa155051690a414554285),
  (6,0,31,0x5188921549090882a548190a840928500280144821d0849c681180848082121222204209480410202210042087181072206729c84098a422024024812200100886220a628406104852214550845),
  (6,1,4,0x98a429824090a629026),
  (6,2,25,0x5188921549409280908821d0849c6850028190a82a548121224984209480221004102042087181072206729c8422024098a41008628846220a65248522145),
  (6,3,32,0x1089500092154940928108880144821d0851868490280a408190a82a54812122480822204201880221004040042087181072206729c8422024098a402481220011948629c66220a6104855084522145),
  (6,7,26,0x51889215494008821d083946850028098e8190a82a54809480221004102042087181072206729c8422024098a43a48a220ea390862a8e6220a61a88551c6522145),
  (6,9,8,0x218c829888498a8319284a0c632086220a62a126),
  (6,10,40,0x10892040940928108880144821d0830468500280a408288e848cc8190a83994812122398822204248ce209480221004102042087181072206729c8422024098a418c8101c61220013a48a220ea38083328e3220c352886220a629546104855084522145),
  (6,12,4,0x61892219926488624986),
  (6,13,4,0x6988d219ad6b486235a6),
  (6,17,4,0x8989521a358d48625626)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w22_1_ok : Pins (sq 22 l22) c22 0x2368f7dcb8fb5fcd233c800000000000000000 :=
  certifyPins lat22 w22_1 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w22_2 : List Entry := [
  (6,18,4,0x9191341a5394d0644e46),
  (6,19,4,0x998b529a759d4a62d666),
  (6,21,4,0xa98af29aafabca62bea6),
  (7,0,4,0x1c6119c010046718407),
  (7,1,22,0x108920409218c829888190a801c28304680a40808487190272206729c84098a42202418c8101c6122001220c33248328cc632086220a6),
  (7,2,33,0x518892154911d2830c8809c4848108394685002840ce8218c8190a82a5480948022100410201a127110874a0472206729c8422024098a43a48a220ea38083328e3220c33208628cc6220a61a88551c6522145),
  (7,5,40,0x1089204094092810888014484810830468500280a408288e8218c839ca81a94812122398822204248ce20948022100410202a88722067198a70a4842202418c8101c612200151c8a220ea3954a38083328e3220c33208628cc6220a6104855084522145),
  (7,6,36,0x10892040940928108880144821d0830468500280a40829cc8190a849548121224808222042094802210041020318871810722067418c729c8422024098a418c8101c612200132483220c33208628cc6220a6104855084522145),
  (7,7,12,0x3946851ce81a94839487220671a8e751c8a220ea3954a1a88551c6522145),
  (7,10,36,0x108920409218c82988841d48190a811d28500280144848108304680a4084808212122220420948041020221004888719547509272206729c84098a42202418c8101c6122001220c33248328cc632086220a6104852214550845),
  (7,12,4,0x61c8f21d8f63c8723d87),
  (7,16,4,0x81c8c21e0c8308723207),
  (7,17,4,0x89c7219e328c8671ca27),
  (7,18,4,0x91c6d19e4d934671b647),
  (7,19,4,0x99c7519e759d4671d667),
  (7,20,4,0xa1d3549e95a55274d687),
  (7,21,4,0xa9c9521eb5ad487256a7),
  (8,11,4,0x5a0d5321755d4c835568),
  (8,12,4,0x620350a195654280d588),
  (8,13,4,0x6a115421b56d508455a8),
  (8,14,4,0x72155521d575548555c8),
  (8,15,4,0x7a095221f57d488255e8),
  (8,16,4,0x82015022158540805608),
  (8,17,4,0x8a0b52a2358d4a82d628),
  (8,18,4,0x920f53a255954e83d648),
  (8,19,4,0x9a1354a2759d5284d668),
  (8,20,4,0xa205512295a544815688),
  (8,21,4,0xaa0751a2b5ad4681d6a8),
  (9,1,6,0xa0892102909088224280a48422024),
  (9,2,10,0x11c892084911d281a44849c681248222042488871a12722067),
  (9,3,10,0x1808921c6919c8821d08424684248022100420871810722067),
  (9,5,10,0x28c89218a929888218c8324a832483220c33208628cc6220a6),
  (9,6,22,0x3148920cc930c8821d083946840ce8524c81a948424802210042087181072206751c8a220ea3954a38083328e3220c31a88551c6522145),
  (9,7,24,0x10893a009228e94008821d0839468500280a408024e81a9480948022100410204208718107220670a4842202451c8a220ea3954a1a88551c6522145),
  (9,8,10,0x40889201094092848848125084808212122220424248022100),
  (9,9,6,0x4a889221294a8e83a5283a48a220ea),
  (9,11,4,0x5a48c2256c5b08923169),
  (9,12,4,0x624932259364c8924d89),
  (9,13,4,0x6a491225b16c489245a9),
  (9,14,4,0x7248b225cb72c8922dc9),
  (9,15,4,0x7a48e225ee7b889239e9),
  (9,16,4,0x82494226148508925209),
  (9,17,4,0x8a492226328c88924a29),
  (9,18,4,0x9248d2264d9348923649),
  (9,19,4,0x9a495226759d48925669),
  (9,20,4,0xa249022690a408924289),
  (9,21,4,0xaa48f226afabc8923ea9),
  (10,0,33,0x51889215490908801908304685002842808218c8190a82a54809480221004102042087181072206729c8422024098a418c8101c61220013840a00cea38083328e3220c34048631d0628cc6220a65248522145)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w22_2_ok : Pins (sq 22 l22) c22 0x1ffefbbff800fc539ec0000000000000000000000000000000000000 :=
  certifyPins lat22 w22_2 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w22_3 : List Entry := [
  (10,1,36,0x10895000921549514880190839468328280a40840ce8218c8190a82a54801880221004040042087181072206729c8422024098a4024812200108c8a3902a220ea38083328e3220c34048631d0628cc6220a61a88551c6522145),
  (10,2,4,0x128e23a842108ea3884a),
  (10,3,33,0x51889215494092809088481083046850028218c8190a82a54821d22480820948022100410201a127488872206729c8422024098a418c81228611848a2146a32483220c33208628cc6220a61a88551c6522145),
  (10,5,28,0x3a88801908304682800840ce8218c8528a81a94801880221004040042087181072206718c8101c612200151c8a220ea398aa2a14a38083328e3220c34048631d0628cc6220a6),
  (10,6,40,0x108920409409283a8880144821d0830468500280a408288e8128c8190a84954812122398822204248ce209480221004102042087181072206729c8422024098a418c8101c61220013088a220ea38cca38083328e3220c32a486220a6104855084522145),
  (10,8,28,0x51889215494a8e82a548190a840928500280a908394684808221d22094804102022100488871a1272206729c84098a4220244108a220ea3810a2a486220a61a8852214551c65),
  (10,9,6,0x3a8884a8e8229284a08a220ea3a12a),
  (10,11,4,0x5a890229705c08a2416a),
  (10,12,4,0x6288d2298d6348a2358a),
  (10,15,4,0x7a88f229ef7bc8a23dea),
  (10,16,4,0x828f43aa14850ea3d20a),
  (10,18,4,0x9289522a559548a2564a),
  (10,19,4,0x9a8f53aa759d4ea3d66a),
  (10,21,4,0xaa8ef3aaafabcea3beaa),
  (11,2,24,0xb48b1542b2444b540952395513cb5041354ac350ac552c4154bc9025550535305548e2c14e254ae4ac8d2552d038912545113c112c48f038af2540f),
  (11,3,10,0x1cc8b2486b1c8952491542c7542c9325513454921cd1225472),
  (11,5,10,0x2c08b238ab2b8952395552cb552c90255505548e2c14e254ae),
  (11,6,6,0x254cb3448b12cd53445512c9125451),
  (11,7,10,0x3b88b250eb3b8d52acf5338b53ac94254f42d4ce3508e254ae),
  (11,8,22,0x43c8b24d0b44c952395513cb554c5502d152c41552c90255505548e2c14e254ae038912545113c111409344453255132c48f038af2540f),
  (11,9,6,0x4d48b2352b4b49522d354ac8d2552d),
  (11,10,10,0x5508b2414b550d5350f53ad553d4d434094254f452c9025550),
  (11,11,28,0x5d18b7316b655cb5ba7582d7573db5ab2159add56d295a4eb5a45946561484294a4d90656906466e9b18e83d8c6556c5d20c6d6719b991655b1ac19363eb36ad8fac5af656af),
  (11,13,33,0xac19363eb35ba75851959b1758b5b5ab215642356d295a4eb56466e9b18e83d8c6556c5d20c6d6719b991655b1a459465614842946c98d62dad6b58b63dab8cd92656328d590a4a30656906ad8fac5af656af),
  (11,15,4,0x7adce72dee7b9cb739eb),
  (11,16,36,0x95193ab25363eb3abd959417573db58ae1584e555c9d5642356d295a4eb59418c6556c5b64c5d5916b171655b1a4594656148429494d8d6564d8498b7520b655cb731928add2656325b5908c570a4a30656906ad8fac5af656af),
  (11,17,40,0x95193636535ba7572d9593df5645758b5b5ab21584e55a39d57ae356d2959beb57d66e7418e655ee9c9ce83d8c6556c5d20c5d5916b171655b1a459465614842946c98d945ad6564d8b98b655cb74a2b731928add265632a4d90656907b58fab9ef656af),
  (11,18,33,0xac19363eb385195941758b5b5ab2155ae55642356d295a4eb583d8c6556c5d20c5d5916b171655b1a459465614842946c98d945ad6564d7364b949cb731928add2656325b5908c570a4a3065690acd8f656af),
  (11,19,6,0x7566b9d58b655cb62e7572d959add5),
  (11,20,28,0x72d95941758b5b5a32555c9d564235aae956aeb59418c6556c5b64c5d5916b171655b16c98d945ad6564dac58b655cb7428ba56ab731928add2656325b5908c570a4a3065690),
  (12,0,23,0xb48b2302b550d53d0950bcf534155041354ac35230153d4d434094254f44bc9025550535304ac8d2552d0548c2542c0bc0c3b08f050ef2540f),
  (12,2,31,0xb48b2302b550d50b095350f52395513cb5041354ac353b0552c4153d4d434094254f44bc9025550535305548e2c14e254ae4ac8d2552d1508c2542c0c44c038912545113c112c48f038af2540f),
  (12,3,12,0xc9551c035530750c89025550530301c08c2542c0c86c530921c15225472),
  (12,6,8,0xb48b2302b4b0d5335354ac8d2552d0d4cc32c2c),
  (12,7,4,0x3b08f230ef3bc8c23cec),
  (12,8,4,0x430b52b115454ac2d50c),
  (12,9,24,0xb48b2302b550d50c955338b51b1354ac352b475238d43409452c90255502d4ce3508e254ae1b88d2552d4c86d4c88c0b52c2542c530921c15225472),
  (12,10,34,0x488b23c0b4b49513155430b50413554c55249152b4751ac154bc9025550535305548e2c14e254ae1b88d2552d4c86d2cc8c2494c53cac12c912545114093444532551353092439521cd12254722c48f038af2540f),
  (12,13,9,0x5ba759b1756466e9b18e6b98c6556c5c5ac6d6719b1b1),
  (12,14,4,0x73192631d27498c649cc),
  (12,15,10,0x5ba757b995631f59b1757d66e9b18e655ee7d58c5b9ec6556c),
  (12,17,33,0x95193636535ba75941758b5b59d21584e55a39d5732356d2956466e7418e9c9ce8ad8c6556c5ca2c6d6719b991655b1a459465614842946c98d945ad6564d74d8b655cb731928add2656325b590a317065690),
  (12,19,6,0x6466e9b18e63a6c9c58c632719b991),
  (12,20,4,0xa31705b290a416c5c28c),
  (12,21,4,0xab253932b3ace4c94eac),
  (13,0,22,0xb48b2302b550d50bcf534155041354ac353b4153d4d434094254f44bc9025550535300508d2552d4bc0d0ac8c2542c3b08f050ef2540f),
  (13,1,33,0xb48b2302b3b8d503c950bcf5430b5134351d05524915348752c41514894254f43c4542d4ce3508e254ae0c48d22c2d2cc8c0b8ac2542c038912545113c1142c9325513454921cd12254723b08f050ef2540f),
  (13,2,24,0x550d54b4953415513cb504135234552c415238d4340944bc9025550535302d4ce3508e254ae1548d2552d4c44d038912545113c112c48f038af2540f)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w22_3_ok : Pins (sq 22 l22) c22 0x1fae7cd7ebfb2d9b6e0000000000000000000000000000000000000000000000000000000 :=
  certifyPins lat22 w22_3 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w22_4 : List Entry := [
  (13,5,4,0x2b4751b4b52d46d1d4ad),
  (13,6,10,0xb48b2302b0b4d5335354ac354d4cd3308d2552d0ac8c2542c),
  (13,7,41,0xb48b2302b550d53d095434f50c95513cb5041354ac351d05524915348752c4153d4d414894254f434c544bc9025550535305548e2c14e254ae3cc8d4d0ed2552d0ac8c2542c038912545113c1114093444532551353092439521cd12254722c48f038af2540f),
  (13,8,23,0x4b4952395513cb50413554c552c4154bc9025550535305548e2c14e254ae4408d2552d4cd0d038912545113c1144453135132c48f038af2540f),
  (13,10,4,0x535304b5505412d4c14d),
  (13,11,34,0x74d8b655cb85195735758b5b5ab2155c9d5642356d295a4eb5a459465614842945b5908c570a4a30656906c98d6416d5bdad83d8c6556c5d20c5d5916b171655b1ac19363eb3731928add2656326ad8fac5af656af),
  (13,14,31,0x95193636535ba75935959b9f56457573db5ab21584e557b5d56aeb57d66e9b18e655ee83d8c6556c5d20c5d5916b171655b184d94656147398d6564d92dcdac58b655cb73eab6ad8fac5af656af),
  (13,15,4,0x7b58f635ef7bd8d63ded),
  (13,16,24,0x5ba75941759c5b5a361584e556d295a459465614842945b590a3170656906466e9b18e8418d9520d6564d5cd8c6556c6d6719b991655b19519363653),
  (13,17,4,0x8b5b56b6358d5ad6d62d),
  (13,19,8,0x836759d21584d94656149566d9ce4d9519363653),
  (13,20,12,0x94175a32555b6959418c6556c5b64ca318d6564d9428d5b590a317065690),
  (13,21,23,0x95193636535ba757b99593df59b175ab21584e55636b57d66e9b18e655ee83d8c6556c5d20c84d9465614ad58d6564d93ead7b58fab9ef656af),
  (14,0,36,0xb48b2302b3b8d51c8950bcf534155430b5041354ac35249152b475538153d4d434094254f44bc902555053530050ce3508e254ae2bc0e1b88d2552d4c86d2cc8c0b8ac2542c42c9325513454921cd12254723b08f050ef2540f),
  (14,1,4,0xb8ac2b82c0b0ae2b02e),
  (14,2,12,0x13cb5038552c41513c8e254ae2c44e038912545113c112c48f038af2540f),
  (14,3,40,0xb48b2302b550d53d0950bcf534155430b5041354ac351d05524915138752c4153d4d414894254f434c544bc9025550535301c48e254ae2c86e4ac8d2552d2cc8c0b8ac2542c038912545113c11140934445325513454921cd12254723b08f050ef2540f),
  (14,7,33,0x488b23c0b3b8d544c954b8f53415513cb50413554c55249152b4751ac154bc9025550535302d4ce3b48e354ee254ae1b88d2552d4c86d12c9125451140934445325513454921cd12254722c48f038af2540f),
  (14,8,36,0xb48b2302b550d53d0950bcf523955430b5041354ac351b9152b47533c153d4d434094254f44bc9025550535304488e2c14e254ae5490e1b88d2552d4c86d2cc8c0b8ac2542c42c9325513454921cd12254723b08f050ef2540f),
  (14,9,22,0xb48b2302b1c895430b50b9354ac35249152b4754b08e254ae2b52e1b88d2552d4c86d2cc8c0b8ac2542c42c9325513454921cd1225472),
  (14,11,9,0x5ba756b9759c5b56466e5c58e9d56e6d6719b991655b1),
  (14,13,10,0x7c6756c5959b9f5639b56d58e655ee7c5ae6d6719b991655b1),
  (14,16,29,0x7c675935959b9f58b5b573a1584e55a39d5642356d295a459465614842948d590a4a30656907418e655ee7d20e855ce6c98d945ad6564d6d6719b991655b195193636538cd9265632),
  (14,17,32,0xac58b655cb73eab72d95645758b5b5ab21584e555c9d593a356aeb584d94656148bdee7ca2e6c98d945ad6564d83d8c6556c5d20c5d5916b171655b19519363653731928add2656327b58fab9ef656af),
  (14,18,27,0x7c6756c59593df58b5b5aba55642359c295a4eb58d590a4a306569093d8e655ee7b64e6c98d945ad6564d6d6719b991655b1ac19363eb38cd92656327b58fab9ef656af),
  (14,20,29,0xac19363eb37c675abd9593df58b5b59b655642356d295a4eb5a518e655ee7c28e6d6719b991655b1a459463a946c98d945ad6564d8cd92656328d590a4a30656907b58fab9ef656af),
  (14,21,35,0xac19363eb35ba75851959b17573db5ab215a39d5642356d2958bab56466eac98e9c9ce74eae83d8c6556c5d20c6d6719b991655b1a4594656148429474d8b655cb731928add2656328d590a4a30656906ad8fac5af656af),
  (15,1,29,0x488b23c0b550d54b4950c955338b50413523c352b4751ac15238d4340944bc9025550535302d4ce3508e254ae1b88d2552d4c86d0ac8c2542c530921c152254720d48f0302f2540f),
  (15,2,4,0x13c1103c511440f0444f),
  (15,3,40,0xb48b2302b550d5144950bcf534155430b5041354ac351d055249153bc752c415238d41489434c544bc9025550535302d4ce3508e254ae4ac8d2552d2cc8c0b8ac2542c038912545113c11140934445325513454921cd12254723b08f1d4ef0486f2540f),
  (15,6,8,0x488b23c0b1bcd5348751ac9225472054cf32c0f),
  (15,8,32,0x488b23c0b550d50c955430b504135330354bd152b4751ac15238d4340944bc9025550535302d4ce3508e254ae1b88d2552d4c86d2cc8c0b8ac2542c42c9325513530921c152254724348f04d0f2540f),
  (15,9,4,0x4bc9023d304c08f2412f),
  (15,10,29,0x488b23c0b550d54b49543d55338b504135249152b4751ac15238d4340944bc9025550535302d4ce3508e254ae1b88d2552d4c86d42c9325513454921cd122547254c8f0414f2540f),
  (15,14,4,0x73db56bdd5755af6d5cf),
  (15,16,4,0x83d8c63e0c8318f6320f),
  (15,17,32,0xac19363eb35ba75941758b5b5ab2159b65583e356d295a4eb56466e9b18e83d8c6556c5d20c6d6719b991655b1a459465614842946c98d945ad6564d8cd92656325b590a3170656908d18faca2f656af),
  (15,18,29,0x5ba7585195941759c5b5ab21563e556d295a4eb5a459465614842945b590a3170656906466e9b18e94d8d6564d83d8c6556c5d20c6d6719b991655b1ac19363eb39558fab64f656af),
  (15,19,8,0xac19363eb3a3e759c295a4d9065690ad66f9ceaf),
  (15,20,40,0x95193636535ba7572d9593df59b1758b5b5ab21584e55a39d5642357be956aeb56466e7418e9c9ce83d8c6556c5d20c6d6719b991655b184d94656146c98d945ad6564dac58b655cb73eab731928add2656328d590a4a30656907b58fa55efac28f656af),
  (16,0,4,0x41354c015055304d410),
  (16,2,4,0x140932405314c9024c50),
  (16,3,4,0x1c152540721c95054870),
  (16,5,9,0x550d534155238d4340942d09025550538b02d4ce340ae),
  (16,6,6,0x238d434094250d033890240ce3508e),
  (16,7,10,0x550d53d095240f5341553d4d434094254f43d490550f025550),
  (16,8,33,0xb48b2302b550d50c955430b5335354ac351d055141152b475238d41489434c54444902555054d102d4ce3508e254ae1b88d2552d4c86d2cc8c0b8ac2542c12c9125451140934445325513530921c15225472),
  (16,13,32,0x95193ab25363eb35ba757b99593df564575ac1b59d21584e556d295a4eb57d66e9b18e655ee9418c6556c5b64c5d5916b171655b1a4594656148429494d8d6564d6bd90a45b0656907b58fab9ef656af)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w22_4_ok : Pins (sq 22 l22) c22 0x21ed7d1d3b72b8fef378000000000000000000000000000000000000000000000000000000000000000000000000 :=
  certifyPins lat22 w22_4 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w22_5 : List Entry := [
  (16,14,26,0xac19363eb35b1956457573db5ab215841d56d295a4eb583d8c6556c5d20c5d5916b171655b1a4594656148429474d8b655cb75190a2dd0656906ad8fac5af656af),
  (16,15,25,0xac19363eb35ba7585195645759c5b5ab2156d295a4eb57d66e9c1ee83d8c6556c5d20c5d5916b171655b1a459465614842947b190a39f065690acd8f656af),
  (16,16,4,0x84294a421485290a5210),
  (16,18,31,0x5ba758519593df5645759c5b5ab2157c2556d295a4eb5a4594656148429493990a3650656907d66e9b18e655ee94d8d6564d83d8c6556c5d20c5d5916b171655b1ac19363eb37b58fab9ef656af),
  (16,19,8,0x8c275a4195642359c295a56708d5909d63065690),
  (16,21,40,0x95193636535ba757b99593df5645758b5b5ab21584e55a39d59ca356d295742b57d66e7418e655ee9c9ce83d8c6556c5d20c5d5916b171655b1a459465614842946c98d945ad6564d74d8b655cb731928add265632aad9065690a3eb07b58fab9ef656af),
  (17,1,33,0x488b23c0b4b4950c955430b50413554435249152b4751ac154bc9025550535305548e2c14e254ae1b88d2552d4c86d2cc8c0b8ac2542c130310cc5114093444532551353092439521cd122547202c8f2540f),
  (17,3,28,0x144950c955430b51c03554c5524915044752c4150c89025550530305548e2c14e254ae2cc8c0b8ac2542c0389125451148711d41114093444532551353092439521cd1225472),
  (17,5,33,0x488b23c0b550d54b49534155430b504135249152b4751ac15238d4340944bc9025550535302d4ce3508e254ae1b88d2552d4c86d2cc8c244ac2b09123cb142c9325513454921cd12254722c48f038af2540f),
  (17,6,6,0x244d51449534455154d13549125451),
  (17,7,4,0x3c454144f43d051150f1),
  (17,8,40,0xb48b2302b550d5144950bcf523955430b5041354ac351d0553c5152b47533c153d4d414894254f434c544bc9025550535305548e2c14e254ae1b88d2552d4c86d2cc8c0b8ac2542c450912545114d111409344453255131ac92254723b08f050ef2540f),
  (17,9,36,0xb48b0402b23c0b03c950c95513cb5445354ac3554c55249152b4751ac150c89025550530305548e2c14e254ae1b88d2552d4c86d0ac8c2542c4cc91135312545114093444532551353092439521cd12254722c48f038af2540f),
  (17,10,28,0x488b23c0b550d54c55513cb504135344552b4751ac15238d4340944bc9025550535302d4ce3508e254ae1b88d2552d4c86d5349114151254511ac92254722c48f038af2540f),
  (17,14,12,0x73db5ac5d56aeb573d91655b16add1ac58b655cb73eab6ad8fac5af656af),
  (17,15,33,0xac19363eb37c6758c995845f59b17573db5ab2155c9d5642356d295a4eb583d8c6556c5d20c6d6717d1919d5f1655b1a4594656148429474d8b655cb731928add2656328d590a4a30656906ad8fac5af656af),
  (17,16,22,0xa41958b5b59461584e55642356d295a459465614842948d590a4a30656906c98d945ad6564d83591655b16d21195193636538cd9265632),
  (17,17,36,0x95193636535ba757b99593df5645758b5b5ab21584e55a46356d2959beb57d66e9b18e655ee83d8c6556c5d20c8c1916b171655b15c231a459465614842946c98d945ad6564d8cd92656328d590a4a30656907b58fab9ef656af),
  (17,18,4,0x945ad6c64d935b16b651),
  (17,20,40,0x95193636535ba757b99593df59b1758b5b5ab21584e55a39d564235746956aeb57d66e7418e655ee9c9ce83d8c6556c5d20ca2d91655b16c29184d94656146c98d945ad6564dac58b655cb73eab731928add2656328d590a4a30656907b58fab9ef656af),
  (17,21,36,0x7c675a419593df59b1758b5b5ab21584e55642356d2955c6b5a459465614842948d590a4a30656907d66e9b18e655ee6c98d945ad6564d83d8c6556c5d20caba719b991655b16beb195193636538cd92656327b58fab9ef656af),
  (18,0,40,0xb48b2302b550d53d0950bcf523955430b5041354ac351d05534d152b475148153d4d414894254f434c544bc9025550535305548e2c14e254ae1b88d2552d4c86d2cc8c0b8ac2542c12c912545114093444532551304492254721bc123b08f050ef2540f),
  (18,1,31,0x488b23c0b550d54b4950bcf523955338b5041353c8352b4751ac153d4d434094254f44bc9025550535305548e2c14e254ae1b88d2552d4c86d0ac8c2542c0d0921b032254723b08f050ef2540f),
  (18,2,26,0x488b23c0b540952395513cb5041354c8552b4751ac154bc9025550535305548e2c14e254ae1b88d2552d4c86d12c9125451134921c452254722c48f038af2540f),
  (18,5,32,0xb48b0402b23c0b550d53d0950bcf523955048b5335354ac352b4751ac153d4d434094254f40c89025550530305548e2c14e254ae1b88d2552d4c86d0ac8c2542c2bc921b8b2254723b08f050ef2540f),
  (18,6,8,0x448d51c89524915348751d4d2454923551225472),
  (18,7,25,0x488b23c0b550d54b49523955338b5041352b4751ac153d4d4348f44bc9025550535305548e2c14e254ae1b88d2552d4c86d3c0921d0f22547202c8f2540f),
  (18,9,4,0x4c86d1c92d4b4721b532),
  (18,11,29,0x95193636535ba7593595a49758b5b59d21584e55642356d2956466e9b18e5cd8c6556c6d6719b991655b1a459465614842946c98d945ad6564d5c1928b172656328d590a4a3065690),
  (18,13,25,0x5ba7594175849b59d215a32556d2956466e9b18e9418c6556c5b64c6d6719b991655b1a459465614842946c98d945ad6564d6d192635b25b590a317065690),
  (18,15,31,0x95193636537c67593595749f58b5b59d21584e55a39d5642356d2957418e655ee7adce6d6719b991655b1a459465614842946c98d945ad6564d74d8b655cb7ad928b9f2656328d590a4a3065690),
  (18,16,31,0x5ba75851959b9f5941758b5b57ca15a3255642356d295a459465614842945b5908c570a4a30656907d66e9b18e655ee6c98d945ad6564d9418c6556c5b64c5d5916b171655b1839928d21265632),
  (18,18,27,0xac19363eb37c675abd9593df58b5b56ca55642359c295a4eb57cd8e655ee6d6719b991655b16c98d945ad6564d945928b652656328d590a4a30656907b58fab9ef656af),
  (18,19,15,0xac19363eb3aca758c995642359c295a4eb58d6729bd92656328d590a4a3065690acd8f656af),
  (18,20,4,0xa4a308ca90a42328c292),
  (18,21,29,0x7c675a419593df58b5b59d21584e55642356d295a459465614842948d590a4a30656907cd8e655ee6c98d945ad6564d6d6719b991655b19519363653ab592656328beb2ab9ef7caaf),
  (19,0,29,0xb48b2302b3b8d51c8950bcf5430b5335354ac35249152b4753ac94254f42d4ce3508e254ae1b88d2552d4c86d2cc8c0b8ac2542c030932551343c13454921cd1225472050ef3cc0f),
  (19,1,27,0x488b23c0b3b8d503c950bcf5430b52cc3524915348751ac153ac94254f42d4ce3508e254ae2cc8c0b8ac2542c0b8934303325513454921cd12254723b08f050ef2540f),
  (19,3,4,0x1cd1244c721c91344873),
  (19,5,25,0x550d50c9554ccb5335351c0352b475238d4340940c89025550530302d4ce3508e254ae1b88d2552d4c86d2cc8c0b8ac2542c2b493230b3530921c15225472),
  (19,6,15,0x488b23c0b04cd544c9524915348751ac15454d333c9325513454921cd122547202c8f2540f),
  (19,7,31,0xb48b2302b3b8d50b09514cf5430b5335354ac351d055249152b47514894254f43c4542d4ce3508e254ae1b88d2552d4c86d2cc8c0b8ac2542c12c91254513c493450f325513454921cd1225472),
  (19,9,31,0x550d54b495350f50c955430b53cd351c035249152b4753d4d434094254f40c89025550530305548e2c14e254ae1b88d2552d4c86d2cc8c0b8ac2542c4d093435332551353092439521cd1225472),
  (19,10,29,0xb48b2302b550d50b0951cd55430b5335354ac35249152b475238d43409452c90255502d4ce3508e254ae1b88d2552d4c86d2cc8c0b8ac2542c548934415325513454921cd1225472),
  (19,11,10,0x5ba759b9f57cd757d66e9b18e655ee5cd8c6556c5b99363173),
  (19,13,10,0x6b193645b36c595645755cdb55cd8c6556c5d5916b171655b1),
  (19,14,24,0x951937565362dd35b1956457573db5ab21584e5594dd56aeb583d8c6556c5d20c5d5916b171655b184d9465614ac58b655cb73eab6ad8fac5af656af),
  (19,15,10,0x7c6756cdf59c5b57cd8e655ee6d6719b991655b17c593639f3)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w22_5_ok : Pins (sq 22 l22) c22 0x3bbafdaae7df1faadc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  certifyPins lat22 w22_5 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private def w22_6 : List Entry := [
  (19,16,6,0x85593652138519564e1584d9465614),
  (19,17,22,0x8bd9364a338c9956457573db55c9d5ace356aeb55cd8c6556c5d5916b171655b1ac58b655cb73eab731928add2656326ad8fac5af656af),
  (19,19,6,0x74d8b655cb74e759add5656739ad93),
  (19,20,10,0xa499364293a4195642358ce958cd92656328d590a4a3065690),
  (20,0,35,0x488b23c0b550d54b4953415513cb5041351d055249152b47545015238d404c9434c5412c144bc9025550535302d4ce3508e254ae1b88d2552d4c86d12c9125451140934445325513454921cd12254722c48f038af2540f),
  (20,1,27,0x488b23c0b3b8d52b8950bcf5430b50503524915348751ac150bc94254f43b0342d4ce3508e254ae2cc8c0b8ac2542c42c9325513454921cd12254723b08f050ef2540f),
  (20,3,29,0x488b23c0b3b8d503c950bcf5430b533035249152b4751ac151b494254f43c8742d4ce3508e254ae1b88d2506d2cc8c0b8ac2542c42c9325513454921cd12254723b08f050ef2540f),
  (20,5,10,0x3b8d52b895350f5250b52d494254f43b8b42d4ce3508e254ae),
  (20,8,32,0xb48b2302b1449523955430b5041354ac3554c550d1152c41543cf43cd144bc9025550535305548e2c14e254ae4ac8d2552d2cc8c0b8ac2542c038912545113c111409344453255133b08f050ef2540f),
  (20,9,29,0xb48b2302b3b8d50b095350f5430b5151354ac351d055249152b47514894254f43b5344d4542d4ce3508e254ae1b88d2552d4c86d2cc8c0b8ac2542c42c9325513454921cd1225472),
  (20,10,9,0x550d52d155338b5238d453894355542d4ce3508e254ae),
  (20,11,4,0x5d20c8516c5b21483174),
  (20,13,4,0x6d295a51b56d694a55b4),
  (20,14,24,0x5ba75851959b17573db5ab215651d56aeb56466e9b18e83d8c6556c5d20c6d6719b991655b1755946561482dd4ac58b655cb73eab6ad8fac5af656af),
  (20,15,41,0x95193636535ba757b9958d1f59417573db5ab21584e55a39d5642359c2956aeb57d66e7418e655ee9c9ce83d8c6556c5d20c5d5916b171655b17c994839f46561494d8d6564dac58b655cb73eab731928add2656325b5908c570a4a30656906ad8fac5af656af),
  (20,17,23,0xac58b655cb73eab851956457573db5ab2155c9d56aeb58b1946561484a3483d8c6556c5d20c5d5916b171655b18add2752326ad8fac5af656af),
  (20,18,33,0x95193636537c675abd9593df58b5b575255a39d5642359c2956aeb57418e655ee7adce6d6719b991655b192d9464e546c98d945ad6564dac58b655cb73eab8cd92656328d590a4a30656907b58fab9ef656af),
  (20,19,10,0x952759d21584e55856749b5946561494d8d6564d9519363653),
  (20,21,22,0x5ba7593df59b175ab21584e557d2b5ab9946561483eb47d66e9b18e655ee94d8d6564d83d8c6556c5d20c95193636537b58fab9ef656af)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem w22_6_ok : Pins (sq 22 l22) c22 0x2eef2b6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  certifyPins lat22 w22_6 (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem small22 : GoalAt 22 := by
  have p : Pins (sq 22 l22) c22 0x2eef2b6fbbafdaae7df1faade1ed7d1d3b72b8fef379fae7cd7ebfb2d9b6fffefbbff800fc539ee368f7dcb8fb5fcd233cbff756bb4ff99a76ec :=
    (joinPins (joinPins w22_0_ok (joinPins w22_1_ok w22_2_ok)) (joinPins (joinPins w22_3_ok w22_4_ok) (joinPins w22_5_ok w22_6_ok)))
  exact finish lat22 unique22 p (by decide +kernel) (by decide +kernel)

end Instances

/-- Both developments use definitionally equal matrix predicates. -/
theorem of_repair {m : ℕ} (h : Repair.Plus m) : GoalAt m := by
  obtain ⟨L,C,crit,size⟩ := h
  exact ⟨L,C,crit,show Repair.f m ≤ C.card by rw [size]; omega⟩

/-- Finite branch of A080572. No dependency on the large-order construction. -/
theorem up_to_29 : ∀ m : ℕ, 1 ≤ m → m ≤ 29 → GoalAt m
  | 0, h, _ => by omega
  | 1, _, _ => power_two 0
  | 2, _, _ => power_two 1
  | 3, _, _ => of_repair (Repair.minus_one 2 (by decide))
  | 4, _, _ => power_two 2
  | 5, _, _ => of_repair (Repair.minus_three 3 (by decide))
  | 6, _, _ => of_repair (Repair.minus_two 3 (by decide))
  | 7, _, _ => of_repair (Repair.minus_one 3 (by decide))
  | 8, _, _ => power_two 3
  | 9, _, _ => small9
  | 10, _, _ => small10
  | 11, _, _ => small11
  | 12, _, _ => small12
  | 13, _, _ => of_repair (Repair.minus_three 4 (by decide))
  | 14, _, _ => of_repair (Repair.minus_two 4 (by decide))
  | 15, _, _ => of_repair (Repair.minus_one 4 (by decide))
  | 16, _, _ => power_two 4
  | 17, _, _ => small17
  | 18, _, _ => small18
  | 19, _, _ => small19
  | 20, _, _ => small20
  | 21, _, _ => small21
  | 22, _, _ => small22
  | 23, _, _ => A080572.Pivot.goal23
  | 24, _, _ => small24
  | 25, _, _ => A080572.Pivot.goal25
  | 26, _, _ => A080572.Pivot.goal26
  | 27, _, _ => A080572.Pivot.goal27
  | 28, _, _ => A080572.Pivot.goal28
  | 29, _, _ => of_repair (Repair.minus_three 5 (by decide))
  | _+30, _, h => by omega

end A080572.Small

theorem OMA.solution : type_of% @OMA.S_oeis_a080572.main := by
  intro n hn
  by_cases h : 30 ≤ n
  · exact A080572.Pivot.goalAt n h
  · exact A080572.Small.up_to_29 n hn (by omega)
