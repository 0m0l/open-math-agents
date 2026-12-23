import OMAStatements.S_mo_143392
/- References:
Abhishek, Partition of F₂ⁿ?, MathOverflow, 2013. https://mathoverflow.net/questions/143392/partition-of-mathbbf-2n/146348
Eyal Lubetzky, Graph Powers and Related Extremal Problems, 2007, §4.3.1. https://math.nyu.edu/~eyal/papers/phd.pdf#page=83
-/

open scoped BigOperators

namespace OMA.Mo143392

abbrev Word := Fin 32

def allowed (a : Word) : Prop :=
  a ∈ ([0, 3, 6, 7, 12, 14, 15, 17, 19, 23, 24, 25, 27, 28, 29, 30, 31] : List Word)

instance (a : Word) : Decidable (allowed a) :=
  inferInstanceAs (Decidable (_ ∈ (_ : List Word)))

def compatible (a b : Word) : Prop := allowed (a ^^^ b)

instance (a b : Word) : Decidable (compatible a b) :=
  inferInstanceAs (Decidable (allowed _))

lemma compatible_self (a : Word) : compatible a a := by
  unfold compatible
  rw [Fin.xor_self]
  decide

def GoodWords (S : Finset Word) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, compatible a b

lemma compatible_translate (a b v : Word) :
    compatible (a ^^^ v) (b ^^^ v) ↔ compatible a b := by
  unfold compatible
  have h : 32 = 2 ^ 5 := rfl
  rw [Fin.xor_assoc h, ← Fin.xor_assoc h v b, Fin.xor_comm v b, Fin.xor_assoc h b]
  simp

def goodFive : Finset Word := {0, 3, 12, 27, 29}

lemma goodFive_card : goodFive.card = 5 := by decide

lemma goodFive_good : GoodWords goodFive := by
  unfold GoodWords
  decide

def common (a b c : Word) : Finset Word :=
  Finset.univ.filter fun d => compatible 0 d ∧ compatible a d ∧ compatible b d ∧ compatible c d

-- A compatible set containing these four words lies in their common neighborhood.
lemma common_bound (a : Word) :
    ∀ b c : Word, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
      compatible 0 a → compatible 0 b → compatible 0 c →
      compatible a b → compatible a c → compatible b c →
      (common a b c).card ≤ 5 := by
  fin_cases a <;> decide

lemma goodWords_cap (S : Finset Word) (hS : GoodWords S) : S.card ≤ 5 := by
  classical
  by_contra! hcard
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let T := S.image (fun a => a ^^^ v)
  have xor_cancel (a : Word) : (a ^^^ v) ^^^ v = a := by
    rw [Fin.xor_assoc (n := 5) rfl]
    simp
  have hTcard : T.card = S.card := by
    apply Finset.card_image_iff.mpr
    intro a _ b _ hab
    simpa only [xor_cancel] using congrArg (fun w : Word => w ^^^ v) hab
  have hzero : 0 ∈ T := Finset.mem_image.mpr ⟨v, hv, by simp⟩
  have hT : GoodWords T := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact (compatible_translate x y v).mpr (hS x hx y hy)
  obtain ⟨U, hU, hUcard⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (T.erase 0).card by rw [Finset.card_erase_of_mem hzero, hTcard]; omega)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hUcard
  have ha := Finset.mem_erase.mp (hU (by simp : a ∈ ({a, b, c} : Finset Word)))
  have hb := Finset.mem_erase.mp (hU (by simp : b ∈ ({a, b, c} : Finset Word)))
  have hc := Finset.mem_erase.mp (hU (by simp : c ∈ ({a, b, c} : Finset Word)))
  have hsub : T ⊆ common a b c := by
    intro d hd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hT 0 hzero d hd, hT a ha.2 d hd, hT b hb.2 d hd, hT c hc.2 d hd⟩
  have hbound := common_bound a b c ha.1 hb.1 hc.1 hab hac hbc
    (hT 0 hzero a ha.2) (hT 0 hzero b hb.2) (hT 0 hzero c hc.2)
    (hT a ha.2 b hb.2) (hT a ha.2 c hc.2) (hT b hb.2 c hc.2)
  have := Finset.card_le_card hsub
  omega

def cycleAdj (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

instance (i j : Fin 5) : Decidable (cycleAdj i j) :=
  inferInstanceAs (Decidable (_ = _ ∨ _ = _))

lemma cycleAdj_symm {i j : Fin 5} : cycleAdj i j → cycleAdj j i := by
  exact Or.symm

lemma cycleAdj_irrefl : ∀ i : Fin 5, ¬ cycleAdj i i := by decide

def bit (a : Word) (i : Fin 5) : ZMod 2 := if a.val.testBit i.val then 1 else 0

lemma bit_injective : Function.Injective bit := by
  suffices ∀ a b : Word, (∀ i : Fin 5, bit a i = bit b i) → a = b by
    intro a b hab
    exact this a b (congrFun hab)
  decide

lemma bit_xor (a b : Word) (i : Fin 5) : bit (a ^^^ b) i = bit a i + bit b i := by
  have h : (a ^^^ b).val = a.val ^^^ b.val :=
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 5) a.isLt b.isLt)
  simp only [bit, h, Nat.testBit_xor]
  cases a.val.testBit i.val <;> cases b.val.testBit i.val <;> decide

lemma allowed_iff (a : Word) :
    allowed a ↔ ∀ i, bit a i = 1 → ∃ j, cycleAdj i j ∧ bit a j = 1 := by
  revert a
  decide

lemma compatible_iff (a b : Word) :
    compatible a b ↔
      ∀ i, bit a i + bit b i = 1 → ∃ j, cycleAdj i j ∧ bit a j + bit b j = 1 := by
  unfold compatible
  simpa only [bit_xor] using allowed_iff (a ^^^ b)

lemma block_cap {W : Type} [Fintype W] [DecidableEq W] {R : W → W → Prop} {M : ℕ}
    (cap : ∀ S : Finset W, (∀ a ∈ S, ∀ b ∈ S, R a b) → S.card ≤ M)
    {r : ℕ} (S : Finset (Fin r → W)) (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ i, R (x i) (y i)) :
    S.card ≤ M ^ r := by
  let projections : Fin r → Finset W := fun i => S.image (fun x => x i)
  have hprojections (i : Fin r) : (projections i).card ≤ M := by
    apply cap
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact hS x hx y hy i
  have hsub : S ⊆ Fintype.piFinset projections := by
    intro x hx
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  calc
    S.card ≤ (Fintype.piFinset projections).card := Finset.card_le_card hsub
    _ = ∏ i : Fin r, (projections i).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin r, M := Finset.prod_le_prod' (fun i _ => hprojections i)
    _ = M ^ r := by simp

lemma coloring_bound {W C : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    {R : W → W → Prop} {M : ℕ}
    (cap : ∀ S : Finset W, (∀ a ∈ S, ∀ b ∈ S, R a b) → S.card ≤ M)
    {r L : ℕ} (threshold : L * M < Fintype.card W)
    (f : (Fin (r + 1) → W) → C)
    (hf : ∀ x y, f x = f y → ∀ i, R (x i) (y i)) :
    Fintype.card W ^ r * (L + 1) ≤ Fintype.card C * M ^ r := by
  -- Fix all but the first word and count the colors used on the resulting line.
  let palette (w : Fin r → W) := Finset.univ.image (fun a : W => f (Fin.cons a w))
  have hpalette (w : Fin r → W) : L + 1 ≤ (palette w).card := by
    let g (a : W) := f (Fin.cons a w)
    have hbound (c : C) : (Finset.univ.filter (fun a => g a = c)).card ≤ M := by
      apply cap
      intro a ha b hb
      have heq : g a = g b := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      simpa only [Fin.cons_zero] using hf (Fin.cons a w) (Fin.cons b w) heq 0
    have hfilter : Finset.univ.filter (fun a => g a ∈ palette w) = Finset.univ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hcount : Fintype.card W ≤ (palette w).card * M := by
      calc
        Fintype.card W = (Finset.univ : Finset W).card := by simp
        _ = ∑ c ∈ palette w, (Finset.univ.filter (fun a => g a = c)).card := by
          rw [Finset.sum_card_fiberwise_eq_card_filter, hfilter]
        _ ≤ ∑ _c ∈ palette w, M := Finset.sum_le_sum (fun c _ => hbound c)
        _ = (palette w).card * M := by simp
    by_contra! h
    exact (not_lt_of_ge (hcount.trans (Nat.mul_le_mul_right _ (by omega)))) threshold
  have hcolors (c : C) : (Finset.univ.filter (fun w : Fin r → W => c ∈ palette w)).card ≤ M ^ r := by
    apply block_cap cap
    intro x hx y hy i
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).2
    simpa only [Fin.cons_succ] using hf (Fin.cons a x) (Fin.cons b y) (ha.trans hb.symm) i.succ
  -- Count incidences between lines and colors in both orders.
  calc
    Fintype.card W ^ r * (L + 1) = ∑ _w : Fin r → W, (L + 1) := by simp
    _ ≤ ∑ w : Fin r → W, (palette w).card := Finset.sum_le_sum (fun w _ => hpalette w)
    _ = ∑ c : C, (Finset.univ.filter (fun w : Fin r → W => c ∈ palette w)).card := by
      have hp (w : Fin r → W) : (palette w).card =
          (Finset.univ.filter (fun c : C => c ∈ palette w)).card := by simp
      simp only [hp, Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _c : C, M ^ r := Finset.sum_le_sum (fun c _ => hcolors c)
    _ = Fintype.card C * M ^ r := by simp

open OMA.S_mo_143392

def coordinates (r : ℕ) : Fin r × Fin 5 ≃ Fin (r * 5) := finProdFinEquiv

def cycleUnion (r : ℕ) : SimpleGraph (Fin (r * 5)) where
  Adj i j := ((coordinates r).symm i).1 = ((coordinates r).symm j).1 ∧
    cycleAdj ((coordinates r).symm i).2 ((coordinates r).symm j).2
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm, cycleAdj_symm h.2⟩
  loopless := by
    constructor
    intro i h
    exact cycleAdj_irrefl _ h.2

def encode {r : ℕ} (x : Fin r → Word) (i : Fin (r * 5)) : ZMod 2 :=
  bit (x ((coordinates r).symm i).1) ((coordinates r).symm i).2

lemma encode_apply {r : ℕ} (x : Fin r → Word) (a : Fin r) (i : Fin 5) :
    encode x (coordinates r (a, i)) = bit (x a) i := by simp [encode]

lemma encode_injective (r : ℕ) : Function.Injective (@encode r) := by
  intro x y h
  funext a
  apply bit_injective
  funext i
  simpa only [encode_apply] using congrFun h (coordinates r (a, i))

lemma good_of_block_good {r : ℕ} (S : Finset (Fin r → Word))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ t, compatible (x t) (y t)) :
    Good (cycleUnion r) (S.map ⟨encode, encode_injective r⟩) := by
  intro u hu v hv _ i hi
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
  let a := ((coordinates r).symm i).1
  let j := ((coordinates r).symm i).2
  obtain ⟨k, hjk, hk⟩ := (compatible_iff (x a) (y a)).mp (hS x hx y hy a) j hi
  refine ⟨coordinates r (a, k), ?_, ?_⟩
  · change a = ((coordinates r).symm (coordinates r (a, k))).1 ∧
      cycleAdj j ((coordinates r).symm (coordinates r (a, k))).2
    simpa using hjk
  · change encode x (coordinates r (a, k)) + encode y (coordinates r (a, k)) = 1
    simpa only [encode_apply] using hk

lemma block_good_of_good {r : ℕ} {S : Finset (Fin (r * 5) → ZMod 2)}
    (hS : Good (cycleUnion r) S) {x y : Fin r → Word}
    (hx : encode x ∈ S) (hy : encode y ∈ S) (a : Fin r) :
    compatible (x a) (y a) := by
  by_cases hxy : encode x = encode y
  · rw [encode_injective r hxy]
    exact compatible_self _
  apply (compatible_iff _ _).mpr
  intro i hi
  have hi' : (encode x + encode y) (coordinates r (a, i)) = 1 := by
    change encode x (coordinates r (a, i)) + encode y (coordinates r (a, i)) = 1
    simpa only [encode_apply] using hi
  obtain ⟨j, hj, hbit⟩ := hS (encode x) hx (encode y) hy hxy _ hi'
  change ((coordinates r).symm (coordinates r (a, i))).1 =
      ((coordinates r).symm j).1 ∧
    cycleAdj ((coordinates r).symm (coordinates r (a, i))).2 ((coordinates r).symm j).2 at hj
  simp only [Equiv.symm_apply_apply] at hj
  refine ⟨((coordinates r).symm j).2, hj.2, ?_⟩
  change bit (x ((coordinates r).symm j).1) ((coordinates r).symm j).2 +
    bit (y ((coordinates r).symm j).1) ((coordinates r).symm j).2 = 1 at hbit
  simpa only [← hj.1] using hbit

lemma partition_covers {C X : Type} [Fintype C] [Fintype X] [DecidableEq X]
    (P : C → Finset X) (hP : Pairwise fun a b => Disjoint (P a) (P b))
    (hcard : ∑ c, (P c).card = Fintype.card X) (x : X) : ∃ c, x ∈ P c := by
  have hdisj : (↑(Finset.univ : Finset C) : Set C).PairwiseDisjoint P := by
    intro a _ b _ hab
    exact hP hab
  have hunion : Finset.univ.biUnion P = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion hdisj, hcard]
  have hx : x ∈ Finset.univ.biUnion P := by rw [hunion]; exact Finset.mem_univ _
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hx
  exact ⟨c, hc⟩

end OMA.Mo143392

open OMA.Mo143392 OMA.S_mo_143392

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143392.main) := by
  classical
  intro h
  let allGood : Finset (Fin 19 → Word) := Fintype.piFinset (fun _ => goodFive)
  have hall : allGood.card = 5 ^ 19 := by
    simp [allGood, Fintype.card_piFinset, goodFive_card]
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq
    (show 2 ^ 44 ≤ allGood.card by rw [hall]; norm_num)
  have hG : Good (cycleUnion 19) (S.map ⟨encode, encode_injective 19⟩) :=
    good_of_block_good S (by
      intro x hx y hy i
      exact goodFive_good (x i) (Fintype.mem_piFinset.mp (hS hx) i)
        (y i) (Fintype.mem_piFinset.mp (hS hy) i))
  obtain ⟨P, hP, hdisj⟩ :=
    h 95 44 (cycleUnion 19) ⟨_, hG, (Finset.card_map _).trans hScard⟩
  have hcard : ∑ c, (P c).card = Fintype.card (Fin 95 → ZMod 2) := by
    simp only [(hP _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.card_fun, ZMod.card]
    norm_num
  let color (x : Fin 19 → Word) := (partition_covers P hdisj hcard (encode x)).choose
  have hcolor (x : Fin 19 → Word) : encode x ∈ P (color x) :=
    (partition_covers P hdisj hcard (encode x)).choose_spec
  have hbound := coloring_bound (R := compatible) goodWords_cap
    (r := 18) (L := 6) (by rw [Fintype.card_fin]; norm_num) color
    (by
      intro x y hxy i
      apply block_good_of_good (hP (color x)).1 (hcolor x) _ i
      rw [hxy]
      exact hcolor y)
  norm_num [Word, Fintype.card_fin] at hbound
