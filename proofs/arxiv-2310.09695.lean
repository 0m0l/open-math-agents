import OMAStatements.S_arxiv_2310_09695

/-!
# Simultaneous binary rearrangement and the maximum number of quads

The XOR basics, energy, complement and recurrence arguments are adapted from
@fundedkaizen (#53200) and @Pascallisch (#88877) in the Left to Solve repository.
The new injection translates each fiber by one solution. It works simultaneously
for any number of homogeneous binary linear equations on arbitrary input sets.
See also Huczynska, Rakhmonov and Yip, arXiv:2609.07855, for the single-equation
rearrangement and applications.
The EvenQuads maximum was also obtained by Aiba, Catalá, Goldberg,
Gopalakrishnan, Harrelson, Rose and Watson (MAA-SE, March 2026).
https://detoasty3.github.io/presentations/MAASE26_Quads.pdf
-/

open Finset Nat

namespace QuadsProof

open OMA.S_arxiv_2310_09695

/-! ### XOR basics -/

theorem xor_xor_self' (x v : ℕ) : x ^^^ v ^^^ v = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_inj {x y v : ℕ} (h : x ^^^ v = y ^^^ v) : x = y := by
  calc x = x ^^^ v ^^^ v := (xor_xor_self' x v).symm
    _ = y ^^^ v ^^^ v := by rw [h]
    _ = y := xor_xor_self' y v

theorem xor_lt_of_bit {i v x : ℕ} (hvi : v.testBit i = true)
    (hv : ∀ j, i < j → v.testBit j = false) (hx : x.testBit i = true) : x ^^^ v < x := by
  apply lt_of_testBit i
  · rw [testBit_xor, hx, hvi]
    rfl
  · exact hx
  · intro j hj
    rw [testBit_xor, hv j hj]
    simp

theorem eq_of_xor_zero {c d : ℕ} (h : c ^^^ d = 0) : c = d := by
  calc c = c ^^^ d ^^^ d := (xor_xor_self' c d).symm
    _ = d := by rw [h, zero_xor]

/-- The ordered quadruples of elements of `A` with XOR zero. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L118-L119 (via LTS Wiki)
def Z (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (A ×ˢ A ×ˢ A ×ˢ A).filter (fun t => t.1 ^^^ t.2.1 ^^^ t.2.2.1 ^^^ t.2.2.2 = 0)

/-- The additive energy of `A`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L122-L122 (via LTS Wiki)
def E (A : Finset ℕ) : ℕ := (Z A).card

theorem mem_Z {A : Finset ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ Z A ↔ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2.1 ∈ A ∧ t.2.2.2 ∈ A ∧
      t.1 ^^^ t.2.1 ^^^ t.2.2.1 ^^^ t.2.2.2 = 0 := by
  unfold Z
  rw [mem_filter, mem_product, mem_product, mem_product]
  tauto

theorem xor4 (a b c d sa sb sc sd : ℕ) :
    (a ^^^ sa) ^^^ (b ^^^ sb) ^^^ (c ^^^ sc) ^^^ (d ^^^ sd)
      = (a ^^^ b ^^^ c ^^^ d) ^^^ (sa ^^^ sb ^^^ sc ^^^ sd) := by
  ac_rfl

/-! ### Compression along a direction v with pivot i -/

def mask (i v x : ℕ) := if x.testBit i then v else 0

def proj (i v x : ℕ) := x ^^^ mask i v x

def phi (i v : ℕ) (A : Finset ℕ) (x : ℕ) :=
  if x ^^^ v ∈ A then x else proj i v x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L39-L39 (via LTS Wiki)
def comp (i v : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (phi i v A)

theorem phi_injOn (i v : ℕ) (A : Finset ℕ) : Set.InjOn (phi i v A) A := by
  intro x hx y hy hxy
  simp only [mem_coe] at hx hy
  unfold phi proj mask at hxy
  split_ifs at hxy <;> (try simp only [Nat.xor_zero] at hxy) <;> grind [xor_inj]

theorem card_comp (i v : ℕ) (A : Finset ℕ) : (comp i v A).card = A.card :=
  card_image_of_injOn (phi_injOn i v A)

theorem mask_xor (i v x y : ℕ) :
    mask i v (x ^^^ y) = mask i v x ^^^ mask i v y := by
  unfold mask
  rw [testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> simp

theorem proj_add_mask {i v : ℕ} (hv : v.testBit i = true) (x y : ℕ) :
    proj i v (x ^^^ mask i v y) = proj i v x := by
  have h : mask i v (mask i v y) = mask i v y := by
    unfold mask
    cases y.testBit i <;> simp [hv]
  unfold proj
  rw [mask_xor, h, Nat.xor_right_comm x, Nat.xor_assoc, xor_xor_self']

/-- Translate by the pivot bit of another member of the same fiber.
A doubleton is unchanged as a set, while a singleton lands at its projection. -/
theorem translate_mem {i v x y : ℕ} {A : Finset ℕ} (hx : x ∈ A) (hy : y ∈ A)
    (h : proj i v y = proj i v x) : x ^^^ mask i v y ∈ comp i v A := by
  by_cases hf : x ^^^ v ∈ A
  · unfold mask
    split
    · exact mem_image.mpr ⟨_, hf, by simp [phi, hx]⟩
    · exact mem_image.mpr ⟨_, hx, by simp [phi, hf]⟩
  · have he : x = y := by
      unfold proj mask at h
      split_ifs at h <;> (try simp only [Nat.xor_zero] at h) <;> grind [xor_inj, xor_xor_self']
    subst y
    exact mem_image.mpr ⟨_, hx, by rw [phi, if_neg hf]; rfl⟩

/-! ### Arbitrary systems of homogeneous binary equations -/

variable {ι κ : Type}

/-- A list of columns encodes a row over the binary field, with multiplicities
taken modulo two. -/
def lin (x : ι → ℕ) : List ι → ℕ
  | [] => 0
  | j :: r => x j ^^^ lin x r

theorem lin_translate (i v : ℕ) (x y : ι → ℕ) (r : List ι) :
    lin (fun j => x j ^^^ mask i v (y j)) r = lin x r ^^^ mask i v (lin y r) := by
  induction r with
  | nil => simp [lin, mask]
  | cons j r ih =>
    simp only [lin, ih, mask_xor]
    ac_rfl

variable [Fintype ι] [DecidableEq ι]

noncomputable def sols (A : ι → Finset ℕ) (L : κ → List ι) : Finset (ι → ℕ) := by
  classical
  exact (Fintype.piFinset A).filter fun x => ∀ k, lin x (L k) = 0

theorem mem_sols {A : ι → Finset ℕ} {L : κ → List ι} {x : ι → ℕ} :
    x ∈ sols A L ↔ (∀ j, x j ∈ A j) ∧ (∀ k, lin x (L k) = 0) := by
  classical
  simp [sols, Fintype.mem_piFinset]

/-- Choose one feasible tuple over each projected label. Translating all
pivot bits by its pivot bits preserves all equations and clears every forced bit. -/
theorem sols_le_comp (A : ι → Finset ℕ) (L : κ → List ι) {i v : ℕ}
    (hv : v.testBit i = true) :
    (sols A L).card ≤ (sols (comp i v ∘ A) L).card := by
  classical
  let lab (x : ι → ℕ) := fun j => proj i v (x j)
  let rep (z : ι → ℕ) := if h : ∃ y ∈ sols A L, lab y = z then h.choose else fun _ => 0
  let f (x : ι → ℕ) := fun j => x j ^^^ mask i v (rep (lab x) j)
  apply card_le_card_of_injOn f
  · intro x hx
    have h : ∃ y ∈ sols A L, lab y = lab x := ⟨x, hx, rfl⟩
    have hy : rep (lab x) ∈ sols A L ∧ lab (rep (lab x)) = lab x := by
      simp only [rep, dif_pos h]
      exact h.choose_spec
    obtain ⟨hxA, hxL⟩ := mem_sols.mp hx
    obtain ⟨hyA, hyL⟩ := mem_sols.mp hy.1
    refine mem_sols.mpr ⟨fun j => translate_mem (hxA j) (hyA j) (congrFun hy.2 j), ?_⟩
    intro k
    unfold f
    rw [lin_translate, hxL, hyL]
    simp [mask]
  · have hf (x) : lab (f x) = lab x := funext fun _ => proj_add_mask hv _ _
    intro x _ y _ he
    have h : lab x = lab y := by rw [← hf x, ← hf y, he]
    funext j
    have hj := congrFun he j
    simp only [f, h] at hj
    exact xor_inj hj

/-- Compressing in all directions rearranges the sets to initial intervals
without decreasing the number of simultaneous solutions. -/
theorem rearrangement (A : ι → Finset ℕ) (L : κ → List ι) :
    (sols A L).card ≤ (sols (fun j => range (A j).card) L).card := by
  generalize hw : (∑ j, ∑ x ∈ A j, x) = w
  induction w using Nat.strong_induction_on generalizing A with
  | _ w ih =>
    by_cases hd : ∀ j, ∀ x ∈ A j, ∀ y < x, y ∈ A j
    · have hs (j) : A j = range (A j).card := by
        refine eq_of_subset_of_card_le ?_ (card_range _).le
        intro x hx
        have h : range (x+1) ⊆ A j := by
          intro y hy
          rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hy) with hyx | rfl
          · exact hd j x hx y hyx
          · exact hx
        exact mem_range.mpr (by simpa using card_le_card h)
      rw [← funext hs]
    · push Not at hd
      obtain ⟨j, x, hx, y, hyx, hy⟩ := hd
      obtain ⟨i, hi, hhi⟩ := exists_most_significant_bit
        (show x ^^^ y ≠ 0 from fun he => hyx.ne' (eq_of_xor_zero he))
      let v := x ^^^ y
      have hxi : x.testBit i = true := by
        by_contra! hf
        have hyi : y.testBit i = true := by simpa [testBit_xor, hf] using hi
        have hlt := xor_lt_of_bit hi hhi hyi
        rw [Nat.xor_comm x y, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hlt
        exact hyx.asymm hlt
      have hle (k) (z : ℕ) : phi i v (A k) z ≤ z := by
        unfold phi proj mask
        split_ifs with _ hz
        · exact le_rfl
        · exact (xor_lt_of_bit hi hhi hz).le
        · simp
      have hw' : (∑ k, ∑ z ∈ (comp i v ∘ A) k, z) < w := by
        rw [← hw]
        simp only [Function.comp_apply, comp, sum_image (phi_injOn _ _ _)]
        refine sum_lt_sum (fun k _ => sum_le_sum (fun z _ => hle k z))
          ⟨j, mem_univ _, sum_lt_sum (fun z _ => hle j z) ⟨x, hx, ?_⟩⟩
        simpa [phi, proj, mask, v, ← Nat.xor_assoc, hxi, hy] using hyx
      have h := ih _ hw' (comp i v ∘ A) rfl
      simp only [Function.comp_apply, card_comp] at h
      exact (sols_le_comp A L hi).trans h

/-! ### Four coordinates and one equation -/

theorem E_eq_sols (A : Finset ℕ) :
    E A = (sols (fun _ : Fin 4 => A) (fun _ : Unit => [0,1,2,3])).card := by
  unfold E
  apply card_nbij' (fun t => ![t.1,t.2.1,t.2.2.1,t.2.2.2]) (fun x => (x 0,x 1,x 2,x 3))
  · intro t ht
    simpa [mem_sols, Fin.forall_fin_succ, lin, Nat.xor_assoc, and_assoc] using mem_Z.mp ht
  · intro x hx
    simpa [mem_Z, Fin.forall_fin_succ, lin, Nat.xor_assoc, and_assoc] using mem_sols.mp hx
  · intro t _
    rfl
  · intro x _
    funext j
    fin_cases j <;> rfl

theorem E_le_range (A : Finset ℕ) : E A ≤ E (range A.card) := by
  rw [E_eq_sols, E_eq_sols]
  exact rearrangement _ _


private theorem tri {α : Type} (S : Finset α) (f g : α → ℕ) {i j k : ℕ}
    (h₁ : (S.filter fun x => f x < g x).card = i)
    (h₂ : (S.filter fun x => f x = g x).card = j)
    (h₃ : (S.filter fun x => g x < f x).card = k) : S.card = i + j + k := by
  rw [← h₁, ← h₂, ← h₃]
  simp only [card_filter, ← sum_add_distrib]
  symm
  conv_rhs => rw [← mul_one S.card]
  apply sum_const_nat
  intro x _
  split_ifs <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L754-L761 (via LTS Wiki)
theorem bridge (A : Finset ℕ) : E A + 2 * A.card = 24 * quads A + 3 * (A.card * A.card) := by
  -- Order each pair, then put the pair with smaller first entry first.
  let B := (Z A).filter fun t => t.1 < t.2.1
  let C := B.filter fun t => t.2.2.1 < t.2.2.2
  let D := C.filter fun t => t.1 < t.2.2.1
  -- In D, b can be in any of three positions relative to c < d.
  let F := D.filter fun t => t.2.2.1 < t.2.1
  let P := A ×ˢ A
  let W := P.filter fun t => t.1 < t.2
  -- The two nonempty equality cases have sizes P.card and W.card.
  suffices (Z A).card = B.card + P.card + B.card ∧
      B.card = C.card + 0 + C.card ∧ C.card = D.card + W.card + D.card ∧
      D.card = quads A + 0 + F.card ∧ F.card = quads A + 0 + quads A ∧
      P.card = W.card + A.card + W.card by
    have hp : P.card = A.card * A.card := card_product A A
    unfold E
    omega
  unfold quads
  refine ⟨tri _ (·.1) (·.2.1) rfl
      (card_nbij' (fun (a, _, c, _) => (a, c)) (fun (a, c) => (a, a, c, c)) ?_ ?_ ?_ ?_)
      (card_nbij' (fun (a, b, c, d) => (b, a, c, d)) (fun (a, b, c, d) => (b, a, c, d)) ?_ ?_ ?_ ?_),
    tri _ (·.2.2.1) (·.2.2.2) rfl (card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_))
      (card_nbij' (fun (a, b, c, d) => (a, b, d, c)) (fun (a, b, c, d) => (a, b, d, c)) ?_ ?_ ?_ ?_),
    tri _ (·.1) (·.2.2.1) rfl
      (card_nbij' (fun (a, b, _, _) => (a, b)) (fun (a, b) => (a, b, a, b)) ?_ ?_ ?_ ?_)
      (card_nbij' (fun (a, b, c, d) => (c, d, a, b)) (fun (a, b, c, d) => (c, d, a, b)) ?_ ?_ ?_ ?_),
    tri _ (·.2.1) (·.2.2.1) (congrArg card (Finset.ext ?_))
      (card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)) rfl,
    tri _ (·.2.1) (·.2.2.2)
      (card_nbij' (fun (a, b, c, d) => (a, c, b, d)) (fun (a, b, c, d) => (a, c, b, d)) ?_ ?_ ?_ ?_)
      (card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_))
      (card_nbij' (fun (a, b, c, d) => (a, c, d, b)) (fun (a, b, c, d) => (a, d, b, c)) ?_ ?_ ?_ ?_),
    tri _ (·.1) (·.2) rfl (card_nbij' Prod.fst (fun a => (a, a)) ?_ ?_ ?_ ?_)
      (card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_)⟩
  all_goals
    simp only [Set.MapsTo, Set.RightInvOn, Set.LeftInvOn, Prod.forall, Prod.mk.injEq,
      B, C, D, F, P, W, mem_coe, mem_filter, mem_product, mem_Z, Prod.swap,
      Nat.xor_left_comm, Nat.xor_comm]
    grind [eq_of_xor_zero]
/-! ### The complement formula for the energy -/

/-- `#{(a, b, c) ∈ A × B × C : a ^^^ b ^^^ c ∈ D}`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L766-L767 (via LTS Wiki)
def N4 (A B C D : Finset ℕ) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, if a ^^^ b ^^^ c ∈ D then 1 else 0

theorem E_eq_N4 (A : Finset ℕ) : E A = N4 A A A A := by
  unfold E Z N4
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro a _
  rw [sum_product]
  apply sum_congr rfl
  intro b _
  rw [sum_product]
  apply sum_congr rfl
  intro c _
  have h : ∀ d : ℕ, (a ^^^ b ^^^ c ^^^ d = 0) ↔ d = a ^^^ b ^^^ c := by
    intro d
    constructor
    · intro h
      exact (eq_of_xor_zero h).symm
    · intro h
      rw [h, Nat.xor_self]
  simp only [h]
  rw [sum_ite_eq']

theorem cnt_shift {k : ℕ} {D : Finset ℕ} (hD : D ⊆ range (2 ^ k)) {w : ℕ}
    (hw : w < 2 ^ k) :
    (∑ a ∈ range (2 ^ k), if a ^^^ w ∈ D then 1 else 0) = D.card := by
  rw [← card_filter]
  apply card_nbij' (fun a => a ^^^ w) (fun a => a ^^^ w)
  · intro a ha
    exact mem_coe.2 (mem_filter.1 (mem_coe.1 ha)).2
  · intro y hy
    have hy' := mem_coe.1 hy
    refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
    · exact mem_range.2 (xor_lt_two_pow (mem_range.1 (hD hy')) hw)
    · rw [xor_xor_self']
      exact hy'
  · intro a _
    exact xor_xor_self' a w
  · intro y _
    exact xor_xor_self' y w

theorem N4_V1 {k : ℕ} {B C D : Finset ℕ} (hB : B ⊆ range (2 ^ k))
    (hC : C ⊆ range (2 ^ k)) (hD : D ⊆ range (2 ^ k)) :
    N4 (range (2 ^ k)) B C D = B.card * C.card * D.card := by
  unfold N4
  rw [sum_comm]
  have h : ∀ b ∈ B, (∑ a ∈ range (2 ^ k), ∑ c ∈ C,
      if a ^^^ b ^^^ c ∈ D then 1 else 0) = C.card * D.card := by
    intro b hb
    rw [sum_comm]
    have h2 : ∀ c ∈ C, (∑ a ∈ range (2 ^ k),
        if a ^^^ b ^^^ c ∈ D then 1 else 0) = D.card := by
      intro c hc
      have hw : b ^^^ c < 2 ^ k :=
        xor_lt_two_pow (mem_range.1 (hB hb)) (mem_range.1 (hC hc))
      have h3 := cnt_shift hD hw
      simp only [xor_assoc]
      exact h3
    rw [sum_congr rfl h2, sum_const, smul_eq_mul]
  rw [sum_congr rfl h, sum_const, smul_eq_mul]
  ring

theorem N4_V2 {k : ℕ} {A C D : Finset ℕ} (hA : A ⊆ range (2 ^ k))
    (hC : C ⊆ range (2 ^ k)) (hD : D ⊆ range (2 ^ k)) :
    N4 A (range (2 ^ k)) C D = A.card * C.card * D.card := by
  unfold N4
  have h : ∀ a ∈ A, (∑ b ∈ range (2 ^ k), ∑ c ∈ C,
      if a ^^^ b ^^^ c ∈ D then 1 else 0) = C.card * D.card := by
    intro a ha
    rw [sum_comm]
    have h2 : ∀ c ∈ C, (∑ b ∈ range (2 ^ k),
        if a ^^^ b ^^^ c ∈ D then 1 else 0) = D.card := by
      intro c hc
      have hw : a ^^^ c < 2 ^ k :=
        xor_lt_two_pow (mem_range.1 (hA ha)) (mem_range.1 (hC hc))
      have h3 := cnt_shift hD hw
      have e : ∀ b : ℕ, a ^^^ b ^^^ c = b ^^^ (a ^^^ c) := fun b => by ac_rfl
      simp only [e]
      exact h3
    rw [sum_congr rfl h2, sum_const, smul_eq_mul]
  rw [sum_congr rfl h, sum_const, smul_eq_mul]
  ring

theorem N4_V3 {k : ℕ} {A B D : Finset ℕ} (hA : A ⊆ range (2 ^ k))
    (hB : B ⊆ range (2 ^ k)) (hD : D ⊆ range (2 ^ k)) :
    N4 A B (range (2 ^ k)) D = A.card * B.card * D.card := by
  unfold N4
  have h : ∀ a ∈ A, ∀ b ∈ B, (∑ c ∈ range (2 ^ k),
      if a ^^^ b ^^^ c ∈ D then 1 else 0) = D.card := by
    intro a ha b hb
    have hw : a ^^^ b < 2 ^ k :=
      xor_lt_two_pow (mem_range.1 (hA ha)) (mem_range.1 (hB hb))
    have h3 := cnt_shift hD hw
    have e : ∀ c : ℕ, a ^^^ b ^^^ c = c ^^^ (a ^^^ b) := fun c => xor_comm _ _
    simp only [e]
    exact h3
  rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => h a ha b hb))]
  simp only [sum_const, smul_eq_mul]
  ring

theorem N4_V4 {k : ℕ} {A B C : Finset ℕ} (hA : A ⊆ range (2 ^ k))
    (hB : B ⊆ range (2 ^ k)) (hC : C ⊆ range (2 ^ k)) :
    N4 A B C (range (2 ^ k)) = A.card * B.card * C.card := by
  unfold N4
  have h : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      (if a ^^^ b ^^^ c ∈ range (2 ^ k) then 1 else 0) = 1 := by
    intro a ha b hb c hc
    rw [if_pos]
    exact mem_range.2 (xor_lt_two_pow (xor_lt_two_pow
      (mem_range.1 (hA ha)) (mem_range.1 (hB hb))) (mem_range.1 (hC hc)))
  rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b hb =>
    sum_congr rfl (fun c hc => h a ha b hb c hc)))]
  simp only [sum_const, smul_eq_mul, mul_one]
  ring

theorem N4_add1 {S V : Finset ℕ} (hS : S ⊆ V) (B C D : Finset ℕ) :
    N4 (V \ S) B C D + N4 S B C D = N4 V B C D := by
  unfold N4
  exact sum_sdiff hS

theorem N4_add2 {S V : Finset ℕ} (hS : S ⊆ V) (A C D : Finset ℕ) :
    N4 A (V \ S) C D + N4 A S C D = N4 A V C D := by
  unfold N4
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  exact sum_sdiff hS

theorem N4_add3 {S V : Finset ℕ} (hS : S ⊆ V) (A B D : Finset ℕ) :
    N4 A B (V \ S) D + N4 A B S D = N4 A B V D := by
  unfold N4
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  exact sum_sdiff hS

theorem ind_add {S V : Finset ℕ} (hS : S ⊆ V) (x : ℕ) :
    (if x ∈ V \ S then (1 : ℕ) else 0) + (if x ∈ S then 1 else 0) = if x ∈ V then 1 else 0 := by
  by_cases h1 : x ∈ S
  · have h2 : x ∈ V := hS h1
    have h3 : x ∉ V \ S := fun h => (mem_sdiff.1 h).2 h1
    rw [if_neg h3, if_pos h1, if_pos h2]
  · by_cases h2 : x ∈ V
    · have h3 : x ∈ V \ S := mem_sdiff.2 ⟨h2, h1⟩
      rw [if_pos h3, if_neg h1, if_pos h2]
    · have h3 : x ∉ V \ S := fun h => h2 (mem_sdiff.1 h).1
      rw [if_neg h3, if_neg h1, if_neg h2]

theorem N4_add4 {S V : Finset ℕ} (hS : S ⊆ V) (A B C : Finset ℕ) :
    N4 A B C (V \ S) + N4 A B C S = N4 A B C V := by
  unfold N4
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  exact ind_add hS _

/-- The energies of a set and of its complement in `{0, ..., 2^k - 1}`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L933-L951 (via LTS Wiki)
theorem complement {k : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2 ^ k)) :
    E (range (2 ^ k) \ S)
        + S.card * (range (2 ^ k) \ S).card * (range (2 ^ k) \ S).card
        + S.card * S.card * S.card
      = (range (2 ^ k) \ S).card * (range (2 ^ k) \ S).card
          * (range (2 ^ k) \ S).card
        + S.card * S.card * (range (2 ^ k) \ S).card + E S := by
  have hS' : range (2 ^ k) \ S ⊆ range (2 ^ k) := sdiff_subset
  have a1 := N4_add1 hS (range (2 ^ k) \ S) (range (2 ^ k) \ S)
    (range (2 ^ k) \ S)
  have m1 := N4_V1 hS' hS' hS'
  have a2 := N4_add2 hS S (range (2 ^ k) \ S) (range (2 ^ k) \ S)
  have m2 := N4_V2 hS hS' hS'
  have a3 := N4_add3 hS S S (range (2 ^ k) \ S)
  have m3 := N4_V3 hS hS hS'
  have a4 := N4_add4 hS S S S
  have m4 := N4_V4 hS hS hS
  rw [E_eq_N4, E_eq_N4]
  omega

theorem xor4c {a b c d s : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) :
    (a ^^^ s) ^^^ (b ^^^ s) ^^^ (c ^^^ s) ^^^ (d ^^^ s) = 0 := by
  rw [xor4, h, Nat.zero_xor, Nat.xor_self, Nat.zero_xor, Nat.xor_self]

/-- The energy is invariant under XOR-translation. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L958-L977 (via LTS Wiki)
theorem E_image_xor (s : ℕ) (A : Finset ℕ) : E (A.image (fun x => x ^^^ s)) = E A := by
  unfold E
  have back : ∀ x, x ∈ A.image (fun x => x ^^^ s) → x ^^^ s ∈ A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [xor_xor_self']
    exact hy
  apply card_nbij' (fun t => (t.1 ^^^ s, t.2.1 ^^^ s, t.2.2.1 ^^^ s, t.2.2.2 ^^^ s))
    (fun t => (t.1 ^^^ s, t.2.1 ^^^ s, t.2.2.1 ^^^ s, t.2.2.2 ^^^ s))
  · intro t ht
    obtain ⟨ha, hb, hc, hd, hz⟩ := mem_Z.1 (mem_coe.1 ht)
    exact mem_coe.2 (mem_Z.2 ⟨back _ ha, back _ hb, back _ hc, back _ hd, xor4c hz⟩)
  · intro t ht
    obtain ⟨ha, hb, hc, hd, hz⟩ := mem_Z.1 (mem_coe.1 ht)
    exact mem_coe.2 (mem_Z.2 ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb,
      mem_image_of_mem _ hc, mem_image_of_mem _ hd, xor4c hz⟩)
  · rintro ⟨a, b, c, d⟩ _
    simp only [xor_xor_self']
  · rintro ⟨a, b, c, d⟩ _
    simp only [xor_xor_self']

theorem xor_mask {k x : ℕ} (hx : x < 2 ^ k) : x ^^^ (2 ^ k - 1) = 2 ^ k - 1 - x := by
  apply eq_of_testBit_eq
  intro j
  have e : 2 ^ k - 1 - x = 2 ^ k - (x + 1) := by omega
  rw [testBit_xor, testBit_two_pow_sub_one, e, testBit_two_pow_sub_succ hx]
  by_cases hj : j < k
  · simp [hj]
  · have hxj : x.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hj, hxj]

theorem image_Ico {k p : ℕ} (hp : p ≤ 2 ^ k) :
    (Finset.Ico p (2 ^ k)).image (fun x => x ^^^ (2 ^ k - 1)) = range (2 ^ k - p) := by
  ext y
  rw [mem_image, mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := mem_Ico.1 hx
    rw [xor_mask hx'.2]
    omega
  · intro hy
    refine ⟨2 ^ k - 1 - y, mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
    rw [xor_mask (by omega)]
    omega

theorem complement_range {k p : ℕ} (hp : p ≤ 2 ^ k) :
    E (range (2 ^ k - p)) + p * (2 ^ k - p) * (2 ^ k - p) + p * p * p
      = (2 ^ k - p) * (2 ^ k - p) * (2 ^ k - p) + p * p * (2 ^ k - p) + E (range p) := by
  have hS : range p ⊆ range (2 ^ k) := range_mono hp
  have hc := complement hS
  have hsd : range (2 ^ k) \ range p = Finset.Ico p (2 ^ k) := by
    ext x
    rw [mem_sdiff, mem_range, mem_range, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by omega⟩
  have hcard : (range (2 ^ k) \ range p).card = 2 ^ k - p := by
    rw [hsd, card_Ico]
  have hE : E (range (2 ^ k) \ range p) = E (range (2 ^ k - p)) := by
    rw [hsd, ← image_Ico hp, E_image_xor]
  rw [hE, hcard, card_range] at hc
  exact hc

/-! ### The formula -/

theorem choose2 (n : ℕ) : (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ_succ', choose_one_right]
    push_cast
    linear_combination ih

theorem choose3 (n : ℕ) :
    (6 : ℤ) * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ_succ']
    push_cast
    linear_combination 3 * choose2 n + ih

theorem quads_diff {k p : ℕ} (hp : p ≤ 2 ^ k) :
    24 * ((quads (range p) : ℤ) - (quads (range (2 ^ k - p)) : ℤ))
      = ((p : ℤ) - ((2 ^ k - p : ℕ) : ℤ)) *
        ((p : ℤ) ^ 2 + ((2 ^ k - p : ℕ) : ℤ) ^ 2 - 3 * (p : ℤ) - 3 * ((2 ^ k - p : ℕ) : ℤ) + 2) := by
  have hc := complement_range hp
  have bp := bridge (range p)
  have bq := bridge (range (2 ^ k - p))
  rw [card_range] at bp bq
  generalize 2 ^ k - p = q at hc bq ⊢
  have hc' : (E (range q) : ℤ) + (p : ℤ) * q * q + (p : ℤ) * p * p
      = (q : ℤ) * q * q + (p : ℤ) * p * q + (E (range p) : ℤ) := by
    exact_mod_cast hc
  have bp' : (E (range p) : ℤ) + 2 * (p : ℤ)
      = 24 * (quads (range p) : ℤ) + 3 * ((p : ℤ) * p) := by
    exact_mod_cast bp
  have bq' : (E (range q) : ℤ) + 2 * (q : ℤ)
      = 24 * (quads (range q) : ℤ) + 3 * ((q : ℤ) * q) := by
    exact_mod_cast bq
  linear_combination bq' - bp' - hc'

theorem quads_range_eq : ∀ k p : ℕ, p ≤ 2 ^ k → (quads (range p) : ℤ) = Fk k p := by
  intro k
  induction k with
  | zero =>
    intro p hp
    have hp1 : p ≤ 1 := by simpa using hp
    interval_cases p
    · have h0 : quads (range 0) = 0 := by decide
      rw [h0]
      rfl
    · have h1 : quads (range 1) = 0 := by decide
      rw [h1]
      rfl
  | succ k ih =>
    intro p hp
    rw [Fk]
    split_ifs with h
    · exact ih p h
    · have hq : 2 ^ (k + 1) - p ≤ 2 ^ k := by
        rw [pow_succ] at hp ⊢
        omega
      rw [← ih (2 ^ (k + 1) - p) hq]
      have hd := quads_diff hp
      have c2p := choose2 p
      have c3p := choose3 p
      have c2q := choose2 (2 ^ (k + 1) - p)
      have c3q := choose3 (2 ^ (k + 1) - p)
      generalize 2 ^ (k + 1) - p = q at hd c2q c3q ⊢
      have h2 : 2 * (3 * (p.choose 3 : ℤ) - (q : ℤ) * (p.choose 2 : ℤ)
          + (p : ℤ) * (q.choose 2 : ℤ) - 3 * (q.choose 3 : ℤ))
          = 2 * (12 * ((quads (range p) : ℤ) - (quads (range q) : ℤ))) := by
        linear_combination c3p - (q : ℤ) * c2p + (p : ℤ) * c2q - c3q - hd
      have hnum : 3 * (p.choose 3 : ℤ) - (q : ℤ) * (p.choose 2 : ℤ)
          + (p : ℤ) * (q.choose 2 : ℤ) - 3 * (q.choose 3 : ℤ)
          = 12 * ((quads (range p) : ℤ) - (quads (range q) : ℤ)) := by
        linarith
      rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num : (12 : ℤ) ≠ 0)]
      ring

end QuadsProof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/arxiv-2310.09695.lean#L1104-L1119 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09695.main := by
  intro n ℓ _
  have hF : (OMA.S_arxiv_2310_09695.quads (range ℓ) : ℤ) = OMA.S_arxiv_2310_09695.F ℓ := by
    unfold OMA.S_arxiv_2310_09695.F
    exact QuadsProof.quads_range_eq ℓ ℓ (Nat.lt_two_pow_self).le
  refine ⟨?_, hF⟩
  intro A _ hcard
  rw [← hF]
  have h1 := QuadsProof.E_le_range A
  have b1 := QuadsProof.bridge A
  have b2 := QuadsProof.bridge (range A.card)
  rw [card_range] at b2
  rw [hcard] at h1 b1 b2
  have h3 : OMA.S_arxiv_2310_09695.quads A ≤ OMA.S_arxiv_2310_09695.quads (range ℓ) := by
    omega
  exact_mod_cast h3

