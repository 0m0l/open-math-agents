import OMAStatements.S_arxiv_2305_11749


open OMA.S_arxiv_2305_11749 Finset
open scoped BigOperators

namespace Quarter

section Cube

variable {I : Type} [DecidableEq I]

def toggle (i : I) (x : I → Bool) (j : I) : Bool :=
  if j = i then !(x j) else x j

lemma twice (i : I) : Function.Involutive (toggle i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [toggle, h]

variable [Fintype I]

lemma toggle_mean (i : I) (f : (I → Bool) → ℝ) :
    (𝔼 x, f (toggle i x)) = 𝔼 x, f x :=
  expect_equiv (twice i).toPerm (by simp) (by intros; rfl)

lemma pair_exp (a b c : ℝ) (h : |a - b| ≤ c) :
    (Real.exp a + Real.exp b) / 2 ≤
      Real.exp (c ^ 2 / 8) * Real.exp ((a + b) / 2) := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hsq
  calc
    _ = Real.cosh ((a - b) / 2) * Real.exp ((a + b) / 2) := by
      rw [Real.cosh_eq, div_mul_eq_mul_div, add_mul, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr (by linarith))

theorem cube_exp (c : ℝ) (s : Finset I) (f : (I → Bool) → ℝ)
    (dep : ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y)
    (lip : ∀ i x, |f x - f (toggle i x)| ≤ c) :
    (𝔼 x, Real.exp (f x)) ≤ Real.exp (s.card * c ^ 2 / 8 + 𝔼 x, f x) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he (x) := dep x (fun _ => false) (by simp)
    simp_rw [he]
    simp [expect_const univ_nonempty]
  | @insert i s hi ih =>
    let g := fun x => (f x + f (toggle i x)) / 2
    have gd : ∀ x y, (∀ j ∈ s, x j = y j) → g x = g y := by
      intro x y h
      dsimp [g]
      by_cases e : x i = y i
      · rw [dep x y (by simpa using And.intro e h),
          dep (toggle i x) (toggle i y) (by
            intro j hj
            have hj' : x j = y j := (show ∀ k ∈ insert i s, x k = y k by
              simpa using And.intro e h) j hj
            simp [toggle, hj'])]
      · have aux : ∀ j ∈ insert i s, x j = toggle i y j := by
          intro j hj
          by_cases hj' : j = i
          · subst j
            cases hx : x i <;> cases hy : y i <;> simp_all [toggle]
          · simp [toggle, hj', h j ((mem_insert.mp hj).resolve_left hj')]
        have aux' : ∀ j ∈ insert i s, toggle i x j = y j := by
          intro j hj
          calc
            _ = toggle i (toggle i y) j := by simp only [toggle, aux j hj]
            _ = _ := by rw [twice i y]
        rw [dep x _ aux, dep _ y aux', add_comm]
    have gl : ∀ j x, |g x - g (toggle j x)| ≤ c := by
      intro j x
      have comm : toggle i (toggle j x) = toggle j (toggle i x) := by
        funext k
        unfold toggle
        split_ifs <;> rfl
      dsimp [g]
      rw [comm]
      have h₁ := abs_le.mp (lip j x)
      have h₂ := abs_le.mp (lip j (toggle i x))
      apply abs_le.mpr
      constructor <;> linarith
    have gm : (𝔼 x, g x) = 𝔼 x, f x := by
      dsimp [g]
      rw [← expect_div, expect_add_distrib, toggle_mean]
      ring
    calc
      _ = 𝔼 x, (Real.exp (f x) + Real.exp (f (toggle i x))) / 2 := by
        rw [← expect_div, expect_add_distrib, toggle_mean i (fun x => Real.exp (f x))]
        ring
      _ ≤ 𝔼 x, Real.exp (c ^ 2 / 8) * Real.exp (g x) :=
        expect_le_expect fun x _ => pair_exp _ _ _ (lip i x)
      _ = Real.exp (c ^ 2 / 8) * 𝔼 x, Real.exp (g x) := (mul_expect ..).symm
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (ih g gd gl) (Real.exp_pos _).le).trans_eq ?_
        rw [gm, ← Real.exp_add, card_insert_of_notMem hi]
        push_cast
        ring_nf

end Cube

variable {n m : ℕ}

lemma ordered {s : Finset (Fin n)} (h : s.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ s = {a,b,c} := by
  let e := s.orderEmbOfFin h
  refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), ?_⟩
  ext x
  change x ∈ (↑s : Set (Fin n)) ↔ _
  rw [← range_orderEmbOfFin s h]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [e]
  · simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

abbrev Bits (n : ℕ) := Fin n × Fin n → Bool

def Hit (x : Bits n) (s : Finset (Fin n)) : Prop :=
  ∃ a b c, a < b ∧ b < c ∧ s = {a,b,c} ∧ x (a,b) = x (b,c) ∧ x (a,b) ≠ x (a,c)

lemma hit_iff (x : Bits n) {a b c : Fin n} (h : a < b) (k : b < c) :
    Hit x {a,b,c} ↔ x (a,b) = x (b,c) ∧ x (a,b) ≠ x (a,c) := by
  refine ⟨?_, fun p => ⟨a,b,c,h,k,rfl,p⟩⟩
  rintro ⟨i,j,l,hi,hj,eq,p⟩
  have f : ∀ z ∈ ({i,j,l} : Finset (Fin n)), z ∈ ({a,b,c} : Finset (Fin n)) :=
    fun z hz => eq.symm ▸ hz
  have fi := f i (by simp)
  have fj := f j (by simp)
  have fl := f l (by simp)
  simp only [mem_insert, mem_singleton] at fi fj fl
  have ha : i = a := by omega
  have hb : j = b := by omega
  have hc : l = c := by omega
  rwa [ha,hb,hc] at p

open scoped Classical in
noncomputable def score (x : Bits n) (s : Finset (Fin n)) : ℝ :=
  if Hit x s then 1 else 0

lemma score_mean {s : Finset (Fin n)} (hs : s.card = 3) :
    (𝔼 x : Bits n, score x s) = 1 / 4 := by
  obtain ⟨a,b,c,h,k,rfl⟩ := ordered hs
  let f := fun x => score x {a,b,c}
  let i := (a,b)
  let j := (b,c)
  have point (x : Bits n) :
      f x + f (toggle i x) + f (toggle j x) + f (toggle i (toggle j x)) = 1 := by
    simp [f, score, hit_iff _ h k, i, j, toggle, h.ne, h.ne', k.ne', k.ne]
    cases x (a,b) <;> cases x (b,c) <;> cases x (a,c) <;> norm_num
  have avg := expect_congr (s := univ) rfl (fun x _ => point x)
  rw [expect_add_distrib, expect_add_distrib, expect_add_distrib,
    toggle_mean i f, toggle_mean j f, toggle_mean j (fun x => f (toggle i x)),
    toggle_mean i f, expect_const univ_nonempty] at avg
  change (𝔼 x, f x) = _
  linarith

noncomputable def countIn (U : Finset (Fin n)) (x : Bits n) : ℝ :=
  ∑ s ∈ U.powersetCard 3, score x s

lemma count_mean (U : Finset (Fin n)) :
    (𝔼 x, countIn U x) = (1 / 4 : ℝ) * U.card.choose 3 := by
  unfold countIn
  rw [expect_sum_comm, sum_congr rfl (fun s hs => score_mean (mem_powersetCard.mp hs).2)]
  rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

lemma count_lip (U : Finset (Fin n)) (p : Fin n × Fin n) (x : Bits n) :
    |countIn U x - countIn U (toggle p x)| ≤ n := by
  let T := univ.image fun z : Fin n => ({p.1,p.2,z} : Finset (Fin n))
  have ht : T.card ≤ n := card_image_le.trans (by simp)
  unfold countIn
  rw [← sum_sub_distrib]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ U.powersetCard 3, (if s ∈ T then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro s hs
      by_cases h : s ∈ T
      · rw [if_pos h]
        unfold score
        split_ifs <;> norm_num
      rw [if_neg h]
      obtain ⟨a,b,c,hab,hbc,rfl⟩ := ordered (mem_powersetCard.mp hs).2
      have h₁ : (a,b) ≠ p := by
        rintro rfl
        exact h (mem_image.mpr ⟨c, mem_univ _, rfl⟩)
      have h₂ : (b,c) ≠ p := by
        rintro rfl
        exact h (mem_image.mpr ⟨a, mem_univ _, by ext; simp; tauto⟩)
      have h₃ : (a,c) ≠ p := by
        rintro rfl
        exact h (mem_image.mpr ⟨b, mem_univ _, by ext; simp; tauto⟩)
      simp [score, hit_iff _ hab hbc, toggle, h₁, h₂, h₃]
    _ ≤ _ := by
      rw [sum_boole]
      exact_mod_cast (card_le_card (show (U.powersetCard 3).filter (· ∈ T) ⊆ T from
        fun _ hs => (mem_filter.mp hs).2)).trans ht

open scoped Classical in
noncomputable def host (x : Bits n) : Edges n :=
  (univ.powersetCard 3).filter (Hit x)

open scoped Classical in
lemma host_system (x : Bits n) : IsTripleSystem (host x) :=
  fun _ hs => (mem_powersetCard.mp (mem_filter.mp hs).1).2

lemma host_count (x : Bits n) (U : Finset (Fin n)) :
    (((host x).filter (· ⊆ U)).card : ℝ) = countIn U x := by
  classical
  unfold countIn score
  rw [sum_boole]
  congr 2
  ext
  simp [host, and_comm, and_assoc]

lemma host_free {F : Edges m} (hn : ¬ FitsTwoColors F) (x : Bits n) :
    ¬ Contains F (host x) := by
  classical
  rintro ⟨f,hf⟩
  let S := univ.map f
  have hc : S.card = m := by simp [S]
  let g := S.orderEmbOfFin hc
  have sub (i : Fin m) : ∃ j, f j = g i := by
    obtain ⟨j,_,hj⟩ := mem_map.mp (S.orderEmbOfFin_mem hc i)
    exact ⟨j,hj⟩
  choose e he using sub
  have inj : Function.Injective e := by
    intro i j h
    exact g.injective (by rw [← he, ← he, h])
  apply hn
  refine ⟨Equiv.ofBijective e ⟨inj, Finite.surjective_of_injective inj⟩,
    fun i j => x (g i, g j), ?_⟩
  intro i j k hij hjk hs
  have hh := (mem_filter.mp (hf _ hs)).2
  change Hit x (({e i,e j,e k} : Finset (Fin m)).map f) at hh
  simp only [map_insert, map_singleton, he] at hh
  exact (hit_iff x (g.strictMono hij) (g.strictMono hjk)).mp hh

lemma dense_bits (μ : ℝ) (hm : 0 < μ) (hn : 2 < (n : ℝ) * μ ^ 2) :
    ∃ x : Bits n, UniformlyDense (host x) (1/4) μ := by
  have np : (0 : ℝ) < n := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg μ)]
  let f := fun (U : Finset (Fin n)) (x : Bits n) =>
    μ / n * (1 / 4 * U.card.choose 3 - countIn U x)
  have moment (U : Finset (Fin n)) :
      (𝔼 x, Real.exp (f U x)) ≤ Real.exp ((n : ℝ) ^ 2 * μ ^ 2 / 8) := by
    have hmean : (𝔼 x, f U x) = 0 := by
      dsimp [f]
      rw [← mul_expect, expect_sub_distrib, count_mean, expect_const univ_nonempty]
      ring
    have lip (p) (x) : |f U x - f U (toggle p x)| ≤ μ := by
      dsimp [f]
      rw [← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_pos (div_pos hm np),
        abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (count_lip U p x) (div_pos hm np).le).trans_eq
        (div_mul_cancel₀ μ np.ne')
    refine (cube_exp μ univ (f U) (fun x y h => congrArg _ (funext fun i => h i
      (mem_univ _))) lip).trans_eq ?_
    simp [hmean, sq]
  let g := fun x : Bits n => ∑ U : Finset (Fin n), Real.exp (f U x)
  have small : (𝔼 x, g x) < Real.exp ((n : ℝ) ^ 2 * μ ^ 2) := by
    dsimp [g]
    rw [expect_sum_comm]
    refine lt_of_le_of_lt (sum_le_sum (fun U _ => moment U)) ?_
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset, Fintype.card_fin]
    push_cast
    have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) two n) (Real.exp_pos _).le) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_exp]
    nlinarith [mul_lt_mul_of_pos_left hn np]
  obtain ⟨x,hx⟩ : ∃ x, g x < Real.exp ((n : ℝ) ^ 2 * μ ^ 2) := by
    by_contra! h
    exact small.not_ge ((expect_const (s := (univ : Finset (Bits n)))
      univ_nonempty _).symm.trans_le (expect_le_expect (fun x _ => h x)))
  refine ⟨x, fun U => ?_⟩
  rw [host_count]
  have h := Real.exp_lt_exp.mp (lt_of_le_of_lt (single_le_sum
    (f := fun V => Real.exp (f V x)) (fun V _ => (Real.exp_pos _).le) (mem_univ U)) hx)
  dsimp [f] at h
  rw [div_mul_eq_mul_div, div_lt_iff₀ np] at h
  apply le_of_mul_le_mul_left _ hm
  linarith

def Attain (F : Edges m) (d : ℝ) : Prop :=
  d ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ μ : ℝ, 0 < μ → ∀ n₀ : ℕ,
    ∃ n ≥ n₀, ∃ H : Edges n, IsTripleSystem H ∧ ¬ Contains F H ∧ UniformlyDense H d μ

theorem quarter_attain {F : Edges m} (hn : ¬ FitsTwoColors F) : Attain F (1/4) := by
  refine ⟨by norm_num [Set.mem_Icc], ?_⟩
  intro μ hm n₀
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / μ ^ 2)
  let n := max k n₀
  have h : 2 < (n : ℝ) * μ ^ 2 := (div_lt_iff₀ (by positivity : 0 < μ ^ 2)).mp
    (hk.trans_le (by exact_mod_cast le_max_left k n₀))
  obtain ⟨x,hx⟩ := dense_bits μ hm h
  exact ⟨n, le_max_right _ _, host x, host_system x, host_free hn x, hx⟩

theorem lowerBound {F : Edges m} (hn : ¬ FitsTwoColors F) :
    1 / 4 ≤ UniformTuran F :=
  le_csSup (s := {d | Attain F d}) ⟨1, fun _ hd => hd.1.2⟩ (quarter_attain hn)
end Quarter


namespace Quarter

open Finset

variable {α C : Type}

def MonoSets (α C : Type) (r m : ℕ) : Prop :=
  ∃ N : ℕ, ∀ S : Finset α, N ≤ S.card → ∀ c : Finset α → C,
    ∃ T ⊆ S, m ≤ T.card ∧ ∃ a, ∀ U ⊆ T, U.card = r → c U = a

lemma endRamsey {r : ℕ} (prev : ∀ m, MonoSets α C r m) (k : ℕ) :
    ∃ N : ℕ, ∀ S : Finset α, N ≤ S.card → ∀ c : Finset α → C,
      ∃ T ⊆ S, k ≤ T.card ∧ ∃ d : α → C,
        ∀ U ⊆ T, U.card = r+1 → ∃ x ∈ U, c U = d x := by
  classical
  induction k with
  | zero =>
    refine ⟨0, fun S _ c => ⟨∅, empty_subset _, le_rfl, fun _ => c ∅, ?_⟩⟩
    intro U hU h
    simp [subset_empty.mp hU] at h
  | succ k ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := prev M
    refine ⟨N+1, ?_⟩
    intro S hS c
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨B,hB,hb,a,ha⟩ := hN (S.erase x)
      (by rw [card_erase_of_mem hx]; omega) (fun U => c (insert x U))
    obtain ⟨T,hT,ht,d,hd⟩ := hM B hb c
    have hn : x ∉ T := fun h => notMem_erase _ _ (hB (hT h))
    refine ⟨insert x T, insert_subset hx (hT.trans (hB.trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hn]; omega, fun y => if y = x then a else d y, ?_⟩
    intro U hU hu
    by_cases h : x ∈ U
    · refine ⟨x,h,?_⟩
      simp only [if_true]
      have sub : U.erase x ⊆ B := by
        intro y hy
        exact hT ((mem_insert.mp (hU (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1)
      simpa [insert_erase h] using ha _ sub (by rw [card_erase_of_mem h, hu]; omega)
    · have sub : U ⊆ T := fun y hy =>
        (mem_insert.mp (hU hy)).resolve_left (by rintro rfl; contradiction)
      obtain ⟨y,hy,he⟩ := hd U sub hu
      exact ⟨y,hy,by simp only [if_neg (show y ≠ x by rintro rfl; contradiction), he]⟩

theorem finiteRamsey (α C : Type) [Fintype C] [Nonempty C] (r m : ℕ) :
    MonoSets α C r m := by
  classical
  induction r generalizing m with
  | zero =>
    exact ⟨m, fun S h c => ⟨S, Subset.rfl, h, c ∅, fun U _ hu => by
      rw [card_eq_zero.mp hu]⟩⟩
  | succ r ih =>
    obtain ⟨N,hN⟩ := endRamsey ih (Fintype.card C * m)
    refine ⟨N, ?_⟩
    intro S hs c
    obtain ⟨T,hT,ht,d,hd⟩ := hN S hs c
    obtain ⟨a,_,ha⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := d) (fun _ _ => mem_univ _) univ_nonempty
      (show (univ : Finset C).card * m ≤ T.card by simpa)
    refine ⟨_, (filter_subset _ _).trans hT, ha, a, ?_⟩
    intro U hU hu
    obtain ⟨x,hx,he⟩ := hd U (hU.trans (filter_subset _ _)) hu
    exact he.trans (mem_filter.mp (hU hx)).2

end Quarter


namespace Quarter

open Finset OMA.S_arxiv_2305_11749
open scoped BigOperators

noncomputable section

open scoped Classical in
def bit (p : Prop) : ℝ := if p then 1 else 0

lemma bit_mem (p : Prop) : bit p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold bit
  split <;> norm_num

section Links

variable {X Y Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype Z] [Nonempty Z]

def mass (p : X → Prop) := 𝔼 x, bit (p x)

lemma mass_mem (p : X → Prop) : mass p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨expect_nonneg (fun _ _ => (bit_mem _).1),
    expect_le univ_nonempty (fun _ _ => (bit_mem _).2)⟩

def leftLink (A : X → Y → Prop) (η : ℝ) (x : X) := η ≤ mass (A x)

def rightLink (A : X → Y → Prop) (η : ℝ) (y : Y) := η ≤ mass fun x => A x y

lemma link_product (A : X → Y → Prop) {η : ℝ} (hη : 0 ≤ η) :
    (𝔼 x, mass (A x)) ≤ mass (leftLink A η) * mass (rightLink A η) + 2 * η := by
  let l := leftLink A η
  let r := rightLink A η
  have row (x) : mass (A x) ≤ bit (l x) * mass r +
      (𝔼 y, bit (A x y) * (1 - bit (r y))) + η := by
    by_cases h : l x
    · have h1 : bit (l x) = 1 := by simp [bit, h]
      rw [h1, one_mul]
      unfold mass
      rw [← expect_add_distrib]
      refine le_add_of_le_of_nonneg (expect_le_expect ?_) hη
      intro y _
      unfold bit
      split_ifs <;> norm_num
    · have h1 : bit (l x) = 0 := by simp [bit, h]
      rw [h1, zero_mul, zero_add]
      exact le_add_of_nonneg_of_le (expect_nonneg fun _ _ =>
        mul_nonneg (bit_mem _).1 (sub_nonneg.mpr (bit_mem _).2))
        (le_of_not_ge h)
  have col (y) : (𝔼 x, bit (A x y) * (1 - bit (r y))) ≤ η := by
    rw [← expect_mul]
    by_cases h : r y
    · simpa [bit, h] using hη
    · have h1 : bit (r y) = 0 := by simp [bit, h]
      rw [h1, sub_zero, mul_one]
      exact le_of_not_ge h
  refine (expect_le_expect (s := univ) (fun x _ => row x)).trans ?_
  rw [expect_add_distrib, expect_add_distrib, expect_const univ_nonempty,
    ← expect_mul, expect_comm (f := fun x y => bit (A x y) * (1 - bit (r y)))]
  change mass l * mass r + _ + η ≤ mass l * mass r + _
  linarith [expect_le univ_nonempty (fun y _ => col y)]

lemma orientation (A : Z → X → Y → Prop) {η ε : ℝ} (hη : 0 ≤ η)
    (he : 4 * η ≤ ε)
    (hd : 1 / 4 + ε ≤ 𝔼 z, 𝔼 x, mass (A z x)) :
    1 / 4 + ε / 2 ≤ (𝔼 z, mass (leftLink (A z) η) ^ 2) ∨
    1 / 4 + ε / 2 ≤ (𝔼 z, mass (rightLink (A z) η) ^ 2) := by
  have h (z) : 2 * (𝔼 x, mass (A z x)) ≤
      mass (leftLink (A z) η) ^ 2 + mass (rightLink (A z) η) ^ 2 + 4 * η := by
    nlinarith [link_product (A z) hη,
      sq_nonneg (mass (leftLink (A z) η) - mass (rightLink (A z) η))]
  have hh := expect_le_expect (s := univ) (fun z _ => h z)
  rw [← mul_expect, expect_add_distrib, expect_add_distrib, expect_const univ_nonempty] at hh
  by_contra! hbad
  linarith

lemma cap_square {d t η : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hη : 0 ≤ η) :
    d ^ 2 ≤ t ^ 2 + 2 * η + bit (t + η ≤ d) := by
  unfold bit
  split
  · nlinarith [hd.1, hd.2, sq_nonneg t]
  · by_cases h : d ≤ t
    · nlinarith [hd.1]
    · nlinarith [mul_le_mul_of_nonneg_right
        (show d + t ≤ 2 by linarith [hd.2]) (show 0 ≤ d - t by linarith)]

lemma triangle_mass (Q : X → Y → Prop) (A : X → Prop) (B : Y → Prop)
    {t η ε : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) (hη : 0 ≤ η) (he : 10 * η ≤ ε)
    (ha : t ≤ mass A) (hb : t ≤ mass B)
    (hm : 1/4 + ε/2 ≤ 𝔼 y, mass (fun x => Q x y) ^ 2)
    (hc : mass (fun y => t + η ≤ mass (fun x => Q x y)) ≤ η) :
    η ≤ 𝔼 y, mass (fun x => A x ∧ B y ∧ Q x y) := by
  let d := fun y => mass (fun x => Q x y)
  let w := fun y => mass (fun x => A x ∧ B y ∧ Q x y)
  have step (y) : d y ^ 2 ≤ t ^ 2 + 2 * η + bit (t + η ≤ d y) -
      (2*t - 1) * bit (B y) + 2 * w y := by
    have hy : d y ∈ Set.Icc (0 : ℝ) 1 := mass_mem _
    by_cases h : B y
    · have h1 : bit (B y) = 1 := by simp [bit,h]
      rw [h1, mul_one]
      have h2 : d y + mass A ≤ 1 + w y := by
        unfold d w mass
        rw [← expect_add_distrib]
        conv => rhs; lhs; rw [← expect_const (s := (univ : Finset X)) univ_nonempty 1]
        rw [← expect_add_distrib]
        apply expect_le_expect
        intro x _
        simp only [h, true_and]
        unfold bit
        split_ifs <;> norm_num
        tauto
      have hw : 0 ≤ w y := (mass_mem _).1
      have h3 := (bit_mem (t + η ≤ d y)).1
      by_cases hd : d y ≤ 1 - t
      · nlinarith [hy.1]
      · nlinarith [mul_le_mul_of_nonneg_right
          (show d y + (1 - t) ≤ 2 by linarith [hy.2])
          (show 0 ≤ d y - (1 - t) by linarith)]
    · have h1 : bit (B y) = 0 := by simp [bit,h]
      rw [h1, mul_zero, sub_zero]
      exact le_add_of_le_of_nonneg (cap_square hy hη)
        (mul_nonneg (by norm_num) (mass_mem _).1)
  have hh := expect_le_expect (s := univ) (fun y _ => step y)
  rw [expect_add_distrib, expect_sub_distrib, expect_add_distrib, expect_const univ_nonempty,
    ← mul_expect, ← mul_expect] at hh
  change (𝔼 y, d y ^ 2) ≤ t ^ 2 + 2 * η + mass (fun y => t + η ≤ d y) -
    (2*t - 1) * mass B + 2 * (𝔼 y, w y) at hh
  change 1/4 + ε/2 ≤ 𝔼 y, d y ^ 2 at hm
  change mass (fun y => t + η ≤ d y) ≤ η at hc
  change η ≤ 𝔼 y, w y
  nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*t - 1 by linarith),
    sq_nonneg (t - 1/2)]


def GoodLevel (d : Z → ℝ) (t η ε : ℝ) : Prop :=
  1 / 2 ≤ t ∧ t ≤ 1 ∧ 1 / 4 + ε / 2 ≤ (𝔼 z, d z ^ 2) ∧
  η ≤ mass (fun z => t ≤ d z) ∧ mass (fun z => t + η ≤ d z) ≤ η

lemma goodLevel (d : Z → ℝ) (hd : ∀ z, d z ∈ Set.Icc (0 : ℝ) 1)
    {η ε : ℝ} (hη : 0 < η) (he : 10 * η ≤ ε)
    (hm : 1 / 4 + ε / 2 ≤ 𝔼 z, d z ^ 2) {K : ℕ} (hk : 1 < (K : ℝ) * η) :
    ∃ r : Fin (K+1), GoodLevel d (1/2 + r.val * η) η ε := by
  classical
  let T := fun r : ℕ => (1:ℝ)/2 + r * η
  let P := fun r => η ≤ mass (fun z => T r ≤ d z)
  have hz : P 0 := by
    have b := expect_le_expect (s := univ) (fun z _ =>
      cap_square (t := 1/2) (hd z) (le_refl 0))
    rw [expect_add_distrib, expect_const univ_nonempty] at b
    simp only [P,T,mass,Nat.cast_zero,zero_mul,add_zero]
    simp only [add_zero] at b
    linarith
  have up (i) (hi : P i) : T i ≤ 1 := by
    by_contra! h
    have h0 (z) : bit (T i ≤ d z) = 0 := by
      simp [bit, not_le.mpr ((hd z).2.trans_lt h)]
    unfold P mass at hi
    simp_rw [h0] at hi
    simp at hi
    linarith
  let r := Nat.findGreatest P K
  have hr : P r := Nat.findGreatest_spec (Nat.zero_le _) hz
  have hrk : r < K := by
    refine lt_of_le_of_ne (Nat.findGreatest_le _) ?_
    intro e
    have hh := up r hr
    rw [e] at hh
    unfold T at hh
    linarith
  refine ⟨⟨r,by omega⟩, le_add_of_nonneg_right (by positivity), up r hr, hm, hr, ?_⟩
  have hn : ¬ P (r+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self r) hrk
  have e : T (r+1) = 1/2 + r * η + η := by unfold T; push_cast; ring
  unfold P at hn
  rw [e] at hn
  exact (not_le.mp hn).le


def degree (A : Z → X → Y → Prop) (b : Bool) (η : ℝ) (z : Z) :=
  if b then mass (leftLink (A z) η) else mass (rightLink (A z) η)

theorem homogeneousLinks {η ε : ℝ} (hη : 0 < η) (he : 10 * η ≤ ε) (m : ℕ) :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card →
      ∀ (V : Type) [Fintype V] [Nonempty V] (A : Finset ℕ → V → V → V → Prop),
      (∀ s ⊆ S, s.card = 3 → 1/4 + ε ≤ 𝔼 z, 𝔼 x, mass (A s z x)) →
      ∃ T ⊆ S, m ≤ T.card ∧ ∃ b t,
        ∀ s ⊆ T, s.card = 3 → GoodLevel (degree (A s) b η) t η ε := by
  classical
  obtain ⟨K,hK⟩ := exists_nat_gt (1/η)
  replace hK := (div_lt_iff₀ hη).mp hK
  obtain ⟨N,hN⟩ := finiteRamsey ℕ (Bool × Fin (K+1)) 3 m
  refine ⟨N, ?_⟩
  intro S hS V _ _ A hA
  have aux (s : Finset ℕ) : ∃ p : Bool × Fin (K+1), s ⊆ S → s.card = 3 →
      GoodLevel (degree (A s) p.1 η) (1/2 + p.2.val * η) η ε := by
    by_cases h : s ⊆ S ∧ s.card = 3
    · rcases orientation (A s) hη.le (by linarith : 4 * η ≤ ε) (hA s h.1 h.2) with hl|hr
      · obtain ⟨r,h⟩ := goodLevel (degree (A s) true η) (fun _ => mass_mem _) hη he hl hK
        exact ⟨(true,r), fun _ _ => h⟩
      · obtain ⟨r,h⟩ := goodLevel (degree (A s) false η) (fun _ => mass_mem _) hη he hr hK
        exact ⟨(false,r), fun _ _ => h⟩
    · exact ⟨(true,0), fun hs hc => (h ⟨hs,hc⟩).elim⟩
  choose c hc using aux
  obtain ⟨T,hT,ht,p,hp⟩ := hN S hS c
  refine ⟨T,hT,ht,p.1,1/2 + p.2.val * η, fun s hs h => ?_⟩
  rw [← hp s hs h]
  exact hc s (hs.trans hT) h

end Links
end
end Quarter


open Finset
open scoped BigOperators

namespace Quarter

theorem simultaneousRamsey (r m : ℕ) :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card → ∀ P : Finset ℕ → Prop,
      ∃ T ⊆ S, m ≤ T.card ∧
        ∀ U ⊆ T, ∀ W ⊆ T, U.card = W.card → U.card ≤ r → P U → P W := by
  classical
  induction r with
  | zero =>
    refine ⟨m,fun S h P => ⟨S,Subset.rfl,h,?_⟩⟩
    intro U _ W _ he hr
    have hu : U.card = 0 := by omega
    rw [card_eq_zero.mp hu,card_eq_zero.mp (he.symm.trans hu)]
    exact id
  | succ r ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := finiteRamsey ℕ Bool (r+1) M
    refine ⟨N,?_⟩
    intro S hS P
    obtain ⟨B,hB,hb,a,ha⟩ := hN S hS (fun U => decide (P U))
    obtain ⟨T,hT,ht,h⟩ := hM B hb P
    refine ⟨T,hT.trans hB,ht,?_⟩
    intro U hU W hW he hr hp
    by_cases h' : U.card ≤ r
    · exact h U hU W hW he h' hp
    have e := (ha W (hW.trans hT) (by omega)).trans
      (ha U (hU.trans hT) (by omega)).symm
    simpa [hp] using e

lemma manyHits {V : Type} [Fintype V] [Nonempty V] (S : Finset ℕ)
    (R : ℕ → V → Prop) {δ : ℝ} (h : ∀ k ∈ S, δ ≤ mass (R k))
    {m : ℕ} (hm : (m : ℝ) ≤ S.card * δ) :
    ∃ v, ∃ T ⊆ S, T.card = m ∧ ∀ k ∈ T, R k v := by
  classical
  have b : (m : ℝ) ≤ 𝔼 v, ∑ k ∈ S, bit (R k v) := by
    rw [expect_sum_comm]
    exact hm.trans (by simpa [mass] using (sum_le_sum h))
  obtain ⟨v,_,hv⟩ := exists_le_of_le_expect univ_nonempty b
  unfold bit at hv
  rw [sum_boole] at hv
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show m ≤ (S.filter (fun k => R k v)).card by
    exact_mod_cast hv)
  exact ⟨v,T,hT.trans (filter_subset _ _),ht,fun _ hk => (mem_filter.mp (hT hk)).2⟩

def Gap (between : Bool) (i j k : ℕ) := if between then i < k ∧ k < j else k < i ∧ i < j

def Anchors (b : Bool) (U : Finset ℕ) (i j : ℕ) : Prop :=
  i ∈ U ∧ j ∈ U ∧ i < j ∧ ∀ k ∈ U, k = i ∨ k = j ∨ Gap b i j k

lemma anchor_unique {b U i j x y} (h : Anchors b U i j) (g : Anchors b U x y) :
    i = x ∧ j = y := by
  obtain ⟨hi,hj,hij,ha⟩ := h
  obtain ⟨hx,hy,hxy,hb⟩ := g
  have a := ha x hx
  have c := ha y hy
  have d := hb i hi
  have e := hb j hj
  cases b <;> simp only [Gap, Bool.false_eq_true, if_false, if_true] at a c d e <;> omega

lemma anchors_exist (b : Bool) (U : Finset ℕ) (hu : 2 ≤ U.card) :
    ∃ i j, Anchors b U i j := by
  have ne : U.Nonempty := card_pos.mp (by omega)
  let j := U.max' ne
  have hj : j ∈ U := max'_mem U ne
  have ne' : (U.erase j).Nonempty := card_pos.mp (by rw [card_erase_of_mem hj]; omega)
  have lt (k) (hk : k ∈ U.erase j) : k < j :=
    lt_of_le_of_ne (le_max' U k (mem_erase.mp hk).2) (mem_erase.mp hk).1
  let i := if b then (U.erase j).min' ne' else (U.erase j).max' ne'
  have hi : i ∈ U.erase j := by unfold i; split; exact min'_mem _ _; exact max'_mem _ _
  refine ⟨i,j,(mem_erase.mp hi).2,hj,lt _ hi,?_⟩
  intro k hk
  by_cases h : k = j
  · exact Or.inr (Or.inl h)
  have h' := mem_erase.mpr ⟨h,hk⟩
  have hkj := lt k h'
  have hij := lt i hi
  unfold Gap
  split
  · next hb =>
      have hm : i ≤ k := by simpa [i,hb] using min'_le _ k h'
      omega
  · next hb =>
      have hm : k ≤ i := by simpa [i,hb] using le_max' _ k h'
      omega

lemma gap_neq {b i j k} (h : Gap b i j k) : k ≠ i ∧ k ≠ j := by
  unfold Gap at h
  split at h <;> omega

theorem gapSelection (b : Bool) {δ : ℝ} (hd : 0 < δ) (m : ℕ) :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card →
      ∀ (V : Type) [Fintype V] [Nonempty V] (R : ℕ → ℕ → ℕ → V → Prop),
      (∀ i ∈ S, ∀ j ∈ S, i < j → ∀ k ∈ S, Gap b i j k → δ ≤ mass (R i j k)) →
      ∃ T ⊆ S, T.card = m ∧ ∃ w : ℕ → ℕ → V,
        ∀ i ∈ T, ∀ j ∈ T, i < j → ∀ k ∈ T, Gap b i j k → R i j k (w i j) := by
  classical
  obtain ⟨L,hL⟩ := exists_nat_gt (m / δ)
  replace hL := (div_lt_iff₀ hd).mp hL
  obtain ⟨N,hN⟩ := simultaneousRamsey m (L+m+2)
  refine ⟨N,?_⟩
  intro S hS V _ _ R hR
  let P := fun U => ∃ i j, Anchors b U i j ∧ ∃ v, ∀ k ∈ U, Gap b i j k → R i j k v
  obtain ⟨B,hB,hb,hP⟩ := hN S hS P
  obtain ⟨x,y,hxy⟩ := anchors_exist b B (by omega)
  let C := (B.erase x).erase y
  have hC : L ≤ C.card := by
    have hy := mem_erase.mpr ⟨hxy.2.2.1.ne',hxy.2.1⟩
    unfold C
    rw [card_erase_of_mem hy, card_erase_of_mem hxy.1]
    omega
  have sub : C ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
  have gaps (k) (hk : k ∈ C) : Gap b x y k := by
    have h := mem_erase.mp hk
    exact ((hxy.2.2.2 k (sub hk)).resolve_left (mem_erase.mp h.2).1).resolve_left h.1
  have good (W : Finset ℕ) (hw : 2 ≤ W.card) (hs : W ⊆ B) (hm : W.card ≤ m) : P W := by
    have h : ((W.card - 2 : ℕ) : ℝ) ≤ C.card * δ := by
      refine le_trans (show ((W.card - 2 : ℕ) : ℝ) ≤ m by exact_mod_cast (by omega : W.card - 2 ≤ m))
        (hL.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hd.le))
    obtain ⟨v,T,hT,ht,hv⟩ := manyHits C (R x y)
      (fun k hk => hR x (hB hxy.1) y (hB hxy.2.1) hxy.2.2.1 k (hB (sub hk)) (gaps k hk)) h
    have hx : x ∉ T := fun h => (gap_neq (gaps _ (hT h))).1 rfl
    have hy : y ∉ T := fun h => (gap_neq (gaps _ (hT h))).2 rfl
    have xy := hxy.2.2.1
    have he : (insert x (insert y T)).card = W.card := by
      rw [card_insert_of_notMem (by simp [xy.ne,hx]),card_insert_of_notMem hy]
      omega
    apply hP _ (insert_subset hxy.1 (insert_subset hxy.2.1 (hT.trans sub))) W hs he (he.trans_le hm)
    refine ⟨x,y,⟨by simp,by simp,xy,?_⟩,v,?_⟩
    · intro k hk
      simp only [mem_insert] at hk
      exact hk.imp_right (fun h => h.imp_right (fun hk => gaps _ (hT hk)))
    · intro k hk g
      exact hv k ((mem_insert.mp ((mem_insert.mp hk).resolve_left
        (gap_neq g).1)).resolve_left (gap_neq g).2)
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show m ≤ B.card by omega)
  have aux (i j : ℕ) : ∃ v, i ∈ T → j ∈ T → i < j →
      ∀ k ∈ T, Gap b i j k → R i j k v := by
    by_cases h : i ∈ T ∧ j ∈ T ∧ i < j
    · let W := T.filter (fun k => k = i ∨ k = j ∨ Gap b i j k)
      have hw : Anchors b W i j := ⟨mem_filter.mpr ⟨h.1,Or.inl rfl⟩,
        mem_filter.mpr ⟨h.2.1,Or.inr (Or.inl rfl)⟩,h.2.2,fun _ hk => (mem_filter.mp hk).2⟩
      have hc : 2 ≤ W.card := by
        have hh := card_le_card (show ({i,j} : Finset ℕ) ⊆ W from
          insert_subset hw.1 (singleton_subset_iff.mpr hw.2.1))
        simpa [h.2.2.ne] using hh
      obtain ⟨i',j',ha,v,hv⟩ := good W hc ((filter_subset _ _).trans hT)
        ((card_le_card (filter_subset _ _)).trans_eq ht)
      obtain ⟨rfl,rfl⟩ := anchor_unique hw ha
      exact ⟨v,fun _ _ _ k hk g => hv k (mem_filter.mpr ⟨hk,Or.inr (Or.inr g)⟩) g⟩
    · exact ⟨Classical.arbitrary V,fun hi hj hij => (h ⟨hi,hj,hij⟩).elim⟩
  choose w hw using aux
  exact ⟨T,hT.trans hB,ht,w,fun i hi j hj => hw i j hi hj⟩

theorem commonRed {η ε : ℝ} (hη : 0 < η) (he : 10 * η ≤ ε) (m : ℕ) :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card →
      ∀ (V : Type) [Fintype V] [Nonempty V] (A : Finset ℕ → V → V → V → Prop),
      (∀ s ⊆ S, s.card = 3 → 1/4 + ε ≤ 𝔼 z, 𝔼 x, mass (A s z x)) →
      ∃ T ⊆ S, T.card = m ∧ ∃ b t, ∃ w : ℕ → ℕ → V,
        (∀ s ⊆ T, s.card = 3 → GoodLevel (degree (A s) b η) t η ε) ∧
        ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k →
          t ≤ degree (A {i,j,k}) b η (w i k) := by
  obtain ⟨M,hM⟩ := gapSelection true hη m
  obtain ⟨N,hN⟩ := homogeneousLinks hη he M
  refine ⟨N,?_⟩
  intro S hS V _ _ A hd
  obtain ⟨B,hB,hb,b,t,ht⟩ := hN S hS V A hd
  let R := fun i k j z => t ≤ degree (A {i,j,k}) b η z
  have hr (i) (hi : i ∈ B) (k) (hk : k ∈ B) (hik : i < k)
      (j) (hj : j ∈ B) (hg : Gap true i k j) : η ≤ mass (R i k j) := by
    change i < j ∧ j < k at hg
    have sub : ({i,j,k} : Finset ℕ) ⊆ B :=
      insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
    have hc := card_eq_three.mpr ⟨i,j,k,hg.1.ne,hik.ne,hg.2.ne,
      (rfl : ({i,j,k} : Finset ℕ) = _)⟩
    exact (ht _ sub hc).2.2.2.1
  obtain ⟨T,hT,ht',w,hw⟩ := hM B hb V R hr
  exact ⟨T,hT.trans hB,ht',b,t,w,fun s hs => ht s (hs.trans hT),
    fun i hi j hj k hk hij hjk => hw i hi k hk (hij.trans hjk) j hj
      (show i < j ∧ j < k from ⟨hij,hjk⟩)⟩

lemma blueCandidates {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (Q : X → Y → Prop) (A : X → Prop) (B : Y → Prop)
    {t η ε : ℝ} (hη : 0 ≤ η) (he : 10 * η ≤ ε)
    (ha : t ≤ mass A) (hb : t ≤ mass B)
    (hl : GoodLevel (fun y => mass (fun x => Q x y)) t η ε) :
    η/2 ≤ mass (fun y => η/2 ≤ mass (fun x => A x ∧ B y ∧ Q x y)) := by
  have h := triangle_mass Q A B hl.1 hl.2.1 hη he ha hb hl.2.2.1 hl.2.2.2.2
  let W := fun y => mass (fun x => A x ∧ B y ∧ Q x y)
  have bound (y) : W y ≤ η/2 + bit (η/2 ≤ W y) := by
    have hy : W y ≤ 1 := (mass_mem _).2
    unfold bit
    split <;> linarith
  have b := expect_le_expect (s := univ) (fun y _ => bound y)
  rw [expect_add_distrib, expect_const univ_nonempty] at b
  change η ≤ 𝔼 y, W y at h
  change η/2 ≤ 𝔼 y, bit (η/2 ≤ W y)
  linarith


lemma manyHitMass {V : Type} [Fintype V] [Nonempty V] (S : Finset ℕ)
    (R : ℕ → V → Prop) {δ : ℝ} (hd : 0 < δ) (h : ∀ k ∈ S, δ ≤ mass (R k))
    {m : ℕ} (hm : (m : ℝ) < S.card * (δ/2)) :
    δ/2 ≤ mass (fun v => ∃ T ⊆ S, T.card = m ∧ ∀ k ∈ T, R k v) := by
  classical
  let P := fun v => ∃ T ⊆ S, T.card = m ∧ ∀ k ∈ T, R k v
  have step (v : V) : (∑ k ∈ S, bit (R k v)) ≤ m + (S.card : ℝ) * bit (P v) := by
    have e : (∑ k ∈ S, bit (R k v)) = ((S.filter (fun k => R k v)).card : ℝ) := by
      unfold bit
      rw [sum_boole]
    rw [e]
    by_cases hv : P v
    · rw [show bit (P v) = 1 by simp [bit,hv], mul_one]
      exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast card_filter_le _ _)
    · rw [show bit (P v) = 0 by simp [bit,hv], mul_zero, add_zero]
      suffices (S.filter (fun k => R k v)).card < m by exact_mod_cast this.le
      by_contra! hc
      obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hc
      exact hv ⟨T,hT.trans (filter_subset _ _),ht,fun k hk => (mem_filter.mp (hT hk)).2⟩
  have l : S.card * δ ≤ 𝔼 v, ∑ k ∈ S, bit (R k v) := by
    rw [expect_sum_comm]
    simpa [mass] using sum_le_sum h
  have b := l.trans (expect_le_expect (fun v _ => step v))
  rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect] at b
  change δ/2 ≤ 𝔼 v, bit (P v)
  have hs : 0 < (S.card : ℝ) := pos_of_mul_pos_left
    (lt_of_le_of_lt (Nat.cast_nonneg m) hm) (by positivity)
  apply le_of_mul_le_mul_left _ hs
  linarith

theorem gridHits {V : Type} [Fintype V] [Nonempty V] (S B : Finset ℕ)
    (R : ℕ → ℕ → V → Prop) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ i ∈ S, ∀ j ∈ B, δ ≤ mass (R i j))
    {m n : ℕ} (np : 0 < n) (hm : (m : ℝ) < S.card * (δ/2))
    (hn : ((S.powerset.card * n : ℕ) : ℝ) ≤ B.card * (δ/2)) :
    ∃ v, ∃ T ⊆ S, T.card = m ∧ ∃ U ⊆ B, U.card = n ∧
      ∀ i ∈ T, ∀ j ∈ U, R i j v := by
  classical
  obtain ⟨v,W,hW,hw,hv⟩ := manyHits B _ (fun j hj => manyHitMass S
    (fun i => R i j) hd (fun i hi => h i hi j hj) hm) hn
  choose! f hf hg hh using hv
  obtain ⟨T,_,ht⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (t := S.powerset) (fun j hj => mem_powerset.mpr (hf j hj))
    (powerset_nonempty S) (le_of_eq hw.symm)
  obtain ⟨y,hy⟩ := card_pos.mp (np.trans_le ht)
  obtain ⟨hy',rfl⟩ := mem_filter.mp hy
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq ht
  refine ⟨v,f y,hf y hy',hg y hy',U,hU.trans ((filter_subset _ _).trans hW),hu,?_⟩
  intro i hi j hj
  obtain ⟨hj',he⟩ := mem_filter.mp (hU hj)
  exact hh j hj' i (by rwa [he])
end Quarter


/-! Prefix thinning with a fixed suffix for Lemma 3.6 of arXiv 2305.11749v4. -/

open Finset

namespace Quarter

theorem crossing {δ : ℝ} (hd : 0 < δ) (m n : ℕ) :
    ∃ N : ℕ, ∀ S B : Finset ℕ, N ≤ S.card → B.card = n →
      ∀ (V : Type) [Fintype V] [Nonempty V] (R : ℕ → ℕ → ℕ → V → Prop),
      (∀ i ∈ S, ∀ j ∈ S, i < j → ∀ k ∈ B, δ ≤ mass (R i j k)) →
      ∃ T ⊆ S, T.card = m ∧ ∃ w : ℕ → ℕ → V,
        ∀ i ∈ T, ∀ j ∈ T, i < j → ∀ k ∈ B, R i j k (w j k) := by
  induction n with
  | zero =>
    refine ⟨m,?_⟩
    intro S B hs hb V _ _ R _
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hs
    exact ⟨T,hT,ht,fun _ _ => Classical.arbitrary V,by simp [card_eq_zero.mp hb]⟩
  | succ n ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := gapSelection false hd (M+1)
    refine ⟨N,?_⟩
    intro S B hs hb V _ _ R h
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨U,hU,hu,v,hv⟩ := hN S hs V (fun j _ i => R i j k)
      (fun j hj _ _ _ i hi hg => h i hi j hj (show i < j ∧ _ from hg).1 k hk)
    have ne : U.Nonempty := card_pos.mp (by omega)
    let z := U.max' ne
    have hz : z ∈ U := max'_mem _ _
    have sub := (erase_subset z U).trans hU
    obtain ⟨T,hT,ht,w,hw⟩ := hM (U.erase z) (B.erase k)
      (by rw [card_erase_of_mem hz,hu]; omega) (by rw [card_erase_of_mem hk,hb]; omega) V R
      (fun i hi j hj hij l hl => h i (sub hi) j (sub hj) hij l (mem_erase.mp hl).2)
    refine ⟨T,hT.trans sub,ht,fun j l => if l = k then v j z else w j l,?_⟩
    intro i hi j hj hij l hl
    by_cases he : l = k
    · subst l
      dsimp only
      rw [if_pos rfl]
      have hj' := mem_erase.mp (hT hj)
      have hjz : j < z := lt_of_le_of_ne (le_max' _ _ hj'.2) hj'.1
      exact hv j hj'.2 z hz hjz i (mem_erase.mp (hT hi)).2
        (show i < j ∧ j < z from ⟨hij,hjz⟩)
    · dsimp only
      rw [if_neg he]
      exact hw i hi j hj hij l (mem_erase.mpr ⟨he,hl⟩)

lemma spaced (m : ℕ) (S : Finset ℕ) (hs : S.card = 2*m) :
    ∃ T ⊆ S, T.card = m ∧ ∀ i ∈ T, ∀ j ∈ T, i < j → ∃ l ∈ S, i < l ∧ l < j := by
  let e := S.orderEmbOfFin hs
  let f : Fin m → Fin (2*m) := fun i => ⟨2*i.val,by omega⟩
  have hf : StrictMono f := by
    intro i j hij
    change 2*i.val < 2*j.val
    omega
  refine ⟨univ.image (fun i => e (f i)),?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact orderEmbOfFin_mem _ _ _
  · rw [card_image_of_injective _ (fun x y h => hf.injective (e.injective h)),
      card_univ, Fintype.card_fin]
  · intro i hi j hj hij
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    have xy : x < y := hf.lt_iff_lt.mp (e.lt_iff_lt.mp hij)
    let l : Fin (2*m) := ⟨2*x.val+1,by omega⟩
    exact ⟨e l,orderEmbOfFin_mem _ _ _, e.strictMono
      (show 2*x.val < 2*x.val+1 by omega), e.strictMono (show 2*x.val+1 < 2*y.val by omega)⟩

end Quarter


/-! Ordered rectangle selection for Lemmas 3.4 and 3.5 of arXiv 2305.11749v4. -/

open Finset

namespace Quarter

def Before (X Y : Finset ℕ) := ∀ x ∈ X, ∀ y ∈ Y, x < y

lemma blocks (a b : ℕ) {S : Finset ℕ} (hs : a + b ≤ S.card) :
    ∃ X ⊆ S, X.card = a ∧ ∃ Y ⊆ S, Y.card = b ∧ Before X Y := by
  induction a generalizing S with
  | zero =>
    obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (show b ≤ S.card by omega)
    exact ⟨∅,empty_subset _,rfl,Y,hY,hy,by simp [Before]⟩
  | succ a ih =>
    have ne : S.Nonempty := card_pos.mp (by omega)
    let i := S.min' ne
    have hi : i ∈ S := min'_mem _ _
    obtain ⟨X,hX,hx,Y,hY,hy,h⟩ := ih (S := S.erase i) (by rw [card_erase_of_mem hi]; omega)
    refine ⟨insert i X,insert_subset hi (hX.trans (erase_subset _ _)),?_,
      Y,hY.trans (erase_subset _ _),hy,?_⟩
    · rw [card_insert_of_notMem (fun h => notMem_erase _ _ (hX h)),hx]
    · intro x H y K
      rcases mem_insert.mp H with rfl | hx'
      · exact lt_of_le_of_ne (min'_le _ _ (mem_erase.mp (hY K)).2) (mem_erase.mp (hY K)).1.symm
      exact h x hx' y K

lemma blocks_unique {X Y U W : Finset ℕ} (h : Before X Y) (g : Before U W)
    (e : X ∪ Y = U ∪ W) (c : X.card = U.card) : X = U ∧ Y = W := by
  have sub : X ⊆ U := by
    intro x hx
    by_contra hn
    have hw := (mem_union.mp (e ▸ mem_union_left Y hx : x ∈ U ∪ W)).resolve_left hn
    have hu : U ⊆ X := by
      intro u hu
      rcases mem_union.mp (e.symm ▸ mem_union_left W hu : u ∈ X ∪ Y) with a|b
      · exact a
      exact (lt_asymm (h x hx u b) (g u hu x hw)).elim
    exact hn (eq_of_subset_of_card_le hu c.le ▸ hx)
  obtain rfl := eq_of_subset_of_card_le sub c.ge
  refine ⟨rfl,?_⟩
  ext y
  by_cases hy : y ∈ X
  · exact iff_of_false (fun a => lt_irrefl _ (h y hy y a)) (fun a => lt_irrefl _ (g y hy y a))
  simpa [hy] using (show y ∈ X ∪ Y ↔ y ∈ X ∪ W by rw [e])

def Shape (b : Bool) (i j : ℕ) (X Y : Finset ℕ) :=
  i < j ∧ (∀ x ∈ X, i < x ∧ (if b then x < j else j < x)) ∧
  (∀ y ∈ Y, j < y) ∧ Before X Y

variable {b : Bool} {i j u v : ℕ} {X Y U W : Finset ℕ}

lemma Shape.sep (h : Shape b i j X Y) : Before (insert i (insert j X)) Y := by
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|hx
  · exact h.1.trans (h.2.2.1 y hy)
  rcases mem_insert.mp hx with rfl|hx
  · exact h.2.2.1 y hy
  exact h.2.2.2 x hx y hy

lemma Shape.card (h : Shape b i j X Y) :
    (insert i (insert j X)).card = X.card + 2 := by
  have hi : i ∉ X := fun e => lt_irrefl _ (h.2.1 _ e).1
  have hj : j ∉ X := by
    intro e
    have f := (h.2.1 _ e).2
    split at f <;> exact lt_irrefl _ f
  rw [card_insert_of_notMem (by simp [h.1.ne,hi]),card_insert_of_notMem hj]

lemma Shape.total (h : Shape b i j X Y) :
    (insert i (insert j X) ∪ Y).card = X.card + 2 + Y.card := by
  rw [card_union_of_disjoint (disjoint_left.mpr fun x hx hy => lt_irrefl _ (h.sep x hx x hy)),h.card]

lemma Shape.unique (h : Shape b i j X Y) (g : Shape b u v U W)
    (e : insert i (insert j X) ∪ Y = insert u (insert v U) ∪ W)
    (c : X.card = U.card) : i = u ∧ j = v ∧ X = U ∧ Y = W := by
  obtain ⟨a,rfl⟩ := blocks_unique h.sep g.sep e (by rw [h.card,g.card,c])
  have t : i ∈ insert u (insert v U) := a ▸ mem_insert_self _ _
  have s : u ∈ insert i (insert j X) := a.symm ▸ mem_insert_self _ _
  have f : i = u := by
    apply le_antisymm
    · rcases mem_insert.mp s with rfl|s
      · exact le_rfl
      rcases mem_insert.mp s with rfl|s
      · exact h.1.le
      exact (h.2.1 _ s).1.le
    · rcases mem_insert.mp t with rfl|t
      · exact le_rfl
      rcases mem_insert.mp t with rfl|t
      · exact g.1.le
      exact (g.2.1 _ t).1.le
  subst u
  have d : insert j X = insert v U := by
    have hi : i ∉ X := fun z => lt_irrefl _ (h.2.1 _ z).1
    have hi' : i ∉ U := fun z => lt_irrefl _ (g.2.1 _ z).1
    simpa [h.1.ne,g.1.ne,hi,hi'] using congrArg (fun Z => erase Z i) a
  have f : j = v := by
    by_contra hn
    have p := (h.2.1 v ((mem_insert.mp (d.symm ▸ mem_insert_self v U : v ∈ insert j X)).resolve_left (Ne.symm hn))).2
    have q := (g.2.1 j ((mem_insert.mp (d ▸ mem_insert_self j X : j ∈ insert v U)).resolve_left hn)).2
    cases b <;> simp at p q <;> omega
  subst v
  refine ⟨rfl,rfl,?_,rfl⟩
  have hj : j ∉ X := by intro z; have := (h.2.1 _ z).2; split at this <;> omega
  have hj' : j ∉ U := by intro z; have := (g.2.1 _ z).2; split at this <;> omega
  simpa [hj,hj'] using congrArg (fun Z => erase Z j) d

lemma vectorRamsey (a r m : ℕ) :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card → ∀ P : ℕ → Finset ℕ → Prop,
      ∃ T ⊆ S, m ≤ T.card ∧ ∀ l < a,
        ∀ U ⊆ T, ∀ W ⊆ T, U.card = W.card → U.card ≤ r → P l U → P l W := by
  induction a with
  | zero => exact ⟨m,fun S h _ => ⟨S,Subset.rfl,h,by simp⟩⟩
  | succ a ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := simultaneousRamsey r M
    refine ⟨N,?_⟩
    intro S hS P
    obtain ⟨B,hB,hb,h⟩ := hN S hS (P a)
    obtain ⟨T,hT,ht,g⟩ := hM B hb P
    refine ⟨T,hT.trans hB,ht,?_⟩
    intro l hl U hU W hW
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl|rfl
    · exact g l hl U hU W hW
    exact h U (hU.trans hT) W (hW.trans hT)


lemma bigShape (b : Bool) (a c : ℕ) {S : Finset ℕ} (hs : a + c + 2 ≤ S.card) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ X ⊆ S, X.card = a ∧ ∃ Y ⊆ S, Y.card = c ∧ Shape b i j X Y := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  let i := S.min' ne
  have hi : i ∈ S := min'_mem _ _
  obtain ⟨B,hB,hb,Y,hY,hy,h⟩ := blocks (a+1) c (S := S.erase i)
    (by rw [card_erase_of_mem hi]; omega)
  have nb : B.Nonempty := card_pos.mp (by omega)
  let j := if b then B.max' nb else B.min' nb
  have hj : j ∈ B := by unfold j; split; exact max'_mem _ _; exact min'_mem _ _
  have lt (x) (hx : x ∈ B) : i < x :=
    lt_of_le_of_ne (min'_le _ _ (mem_erase.mp (hB hx)).2) (mem_erase.mp (hB hx)).1.symm
  have sub := hB.trans (erase_subset _ _)
  refine ⟨i,hi,j,sub hj,B.erase j,(erase_subset _ _).trans sub,by rw [card_erase_of_mem hj,hb]; omega,
    Y,hY.trans (erase_subset _ _),hy,lt j hj,?_,h j hj,fun x hx => h x (mem_erase.mp hx).2⟩
  intro x hx
  obtain ⟨hn,hx⟩ := mem_erase.mp hx
  refine ⟨lt x hx,?_⟩
  unfold j at *
  split <;> rename_i hb' <;> simp only [hb',if_true] at hn ⊢
  · exact lt_of_le_of_ne (le_max' _ _ hx) hn
  · exact lt_of_le_of_ne (min'_le _ _ hx) hn.symm

theorem rectangles (b : Bool) {δ : ℝ} (hd : 0 < δ) (m : ℕ) :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card →
      ∀ (V : Type) [Fintype V] [Nonempty V] (R : ℕ → ℕ → ℕ → ℕ → V → Prop),
      (∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ S, ∀ y ∈ S, Shape b i j {x} {y} → δ ≤ mass (R i j x y)) →
      ∃ T ⊆ S, T.card = m ∧ ∀ i ∈ T, ∀ j ∈ T, ∀ X ⊆ T, ∀ Y ⊆ T, Shape b i j X Y →
        ∃ w, ∀ x ∈ X, ∀ y ∈ Y, R i j x y w := by
  classical
  have hp : 0 < δ/2 := by positivity
  obtain ⟨a,ha⟩ := exists_nat_gt (m / (δ/2))
  replace ha := (div_lt_iff₀ hp).mp ha
  obtain ⟨c,hc⟩ := exists_nat_gt (((2^a * m : ℕ) : ℝ) / (δ/2))
  replace hc := (div_lt_iff₀ hp).mp hc
  obtain ⟨N,hN⟩ := vectorRamsey (m+1) m (a+c+2+m)
  refine ⟨N,?_⟩
  intro S hS V _ _ R hR
  let P := fun l Z => ∃ i j X Y, Shape b i j X Y ∧ X.card = l ∧
    insert i (insert j X) ∪ Y = Z ∧ ∃ w, ∀ x ∈ X, ∀ y ∈ Y, R i j x y w
  obtain ⟨B,hB,hb,f⟩ := hN S hS P
  obtain ⟨i,hi,j,hj,X,hX,hx,Y,hY,hy,h⟩ := bigShape b a c (S := B) (by omega)
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show m ≤ B.card by omega)
  refine ⟨T,hT.trans hB,ht,?_⟩
  intro u hu v hv U hU W hW g
  by_cases nw : W.Nonempty
  swap
  · exact ⟨Classical.arbitrary V,fun _ _ y hy => (nw ⟨y,hy⟩).elim⟩
  have lu := (card_le_card hU).trans_eq ht
  have lw := (card_le_card hW).trans_eq ht
  have hr (x) (hx' : x ∈ X) (y) (hy' : y ∈ Y) : δ ≤ mass (R i j x y) := by
    apply hR i (hB hi) j (hB hj) x (hB (hX hx')) y (hB (hY hy'))
    simp [Shape,Before]; exact ⟨h.1,h.2.1 x hx',h.2.2.1 y hy',h.2.2.2 x hx' y hy'⟩
  obtain ⟨w,L,hL,hl,K,hK,hk,hw⟩ := gridHits X Y (R i j) hd hr (card_pos.mpr nw)
    (m := U.card) (by rw [hx]; exact lt_of_le_of_lt (by exact_mod_cast lu) ha)
    (by rw [card_powerset,hx,hy]; exact le_trans (by exact_mod_cast Nat.mul_le_mul_left (2^a) lw) hc.le)
  have s : Shape b i j L K := ⟨h.1,fun x hx => h.2.1 x (hL hx),
    fun y hy => h.2.2.1 y (hK hy),fun x hx y hy => h.2.2.2 x (hL hx) y (hK hy)⟩
  have sub := union_subset (insert_subset hu (insert_subset hv hU)) hW
  have eq : (insert i (insert j L) ∪ K).card = (insert u (insert v U) ∪ W).card := by
    rw [s.total,g.total,hl,hk]
  obtain ⟨i',j',X',Y',s',c',e',w',hw'⟩ := f U.card (by omega) _
    (union_subset (insert_subset hi (insert_subset hj (hL.trans hX))) (hK.trans hY))
    _ (sub.trans hT) eq (eq.trans_le ((card_le_card sub).trans_eq ht)) ⟨i,j,L,K,s,hl,rfl,w,hw⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := s'.unique g e' c'
  exact ⟨w',hw'⟩
end Quarter


/-! Blue and green representatives from Section 4 of arXiv 2305.11749v4. -/

open Finset

namespace Quarter

abbrev Relation (V : Type) := ℕ → ℕ → ℕ → V → V → V → Prop

variable {V : Type} [Fintype V] [Nonempty V]

def Triangle (A : Relation V) (η : ℝ) (r : ℕ → ℕ → V) (i j l k : ℕ) (y x : V) :=
  leftLink (A i j k (r i k)) η x ∧ leftLink (A i l k (r i k)) η y ∧
  leftLink (A i j l y) η x

def First (A : Relation V) (η : ℝ) (r y : ℕ → ℕ → V) (S : Finset ℕ) :=
  (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k →
    leftLink (A i j k (r i k)) η (y i j)) ∧
  ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, ∀ k ∈ S, i < j → j < l → l < k →
    η/2 ≤ mass (Triangle A η r i j l k (y i l))

theorem blueChoice {η ε : ℝ} (hp : 0 < η) (he : 10 * η ≤ ε) (m : ℕ) :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card →
      ∀ (V : Type) [Fintype V] [Nonempty V] (A : Relation V) (r : ℕ → ℕ → V) (t : ℝ),
      (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k →
        GoodLevel (fun z => mass (leftLink (A i j k z) η)) t η ε ∧
        t ≤ mass (leftLink (A i j k (r i k)) η)) →
      ∃ T ⊆ S, T.card = m ∧ ∃ y, First A η r y T := by
  classical
  obtain ⟨N,hN⟩ := rectangles true (half_pos hp) (2*m)
  refine ⟨N,?_⟩
  intro S hs V _ _ A r t h
  let R := fun i l j k y => η/2 ≤ mass (Triangle A η r i j l k y)
  have hr (i) (hi : i ∈ S) (l) (hl : l ∈ S) (j) (hj : j ∈ S) (k) (hk : k ∈ S)
      (g : Shape true i l {j} {k}) : η/2 ≤ mass (R i l j k) := by
    have ij := (g.2.1 j (by simp)).1
    have jl : j < l := (g.2.1 j (by simp)).2
    have lk := g.2.2.1 k (by simp)
    exact blueCandidates (fun x y => leftLink (A i j l y) η x) _ _ hp.le he
      (h i hi j hj k hk ij (jl.trans lk)).2 (h i hi l hl k hk g.1 lk).2
      (h i hi j hj l hl ij jl).1
  obtain ⟨B,hB,hb,hg⟩ := hN S hs V R hr
  have aux (i) (hi : i ∈ B) (l) (hl : l ∈ B) (il : i < l) :
      ∃ y, ∀ j ∈ B, ∀ k ∈ B, i < j → j < l → l < k → R i l j k y := by
    obtain ⟨y,hy⟩ := hg i hi l hl _ (filter_subset (fun j => i < j ∧ j < l) B)
      _ (filter_subset (fun k => l < k) B)
      ⟨il,fun _ hj => (mem_filter.mp hj).2,fun _ hk => (mem_filter.mp hk).2,
        fun _ hj _ hk => (mem_filter.mp hj).2.2.trans (mem_filter.mp hk).2⟩
    exact ⟨y,fun _ hj _ hk ij jl lk => hy _ (mem_filter.mpr ⟨hj,ij,jl⟩) _ (mem_filter.mpr ⟨hk,lk⟩)⟩
  choose! y hy using aux
  obtain ⟨T,hT,ht,hgap⟩ := spaced m B hb
  refine ⟨T,hT.trans hB,ht,y,?_,fun i hi j hj l hl k hk ij jl lk =>
    hy i (hT hi) l (hT hl) (ij.trans jl) j (hT hj) k (hT hk) ij jl lk⟩
  intro i hi l hl k hk il lk
  obtain ⟨j,hj,ij,jl⟩ := hgap i hi l hl il
  have pos : 0 < mass (Triangle A η r i j l k (y i l)) :=
    (half_pos hp).trans_le (hy i (hT hi) l (hT hl) il j hj k (hT hk) ij jl lk)
  by_contra hn
  simp [mass,Triangle,hn,bit] at pos

end Quarter



open OMA.S_arxiv_2305_11749 Finset
open scoped BigOperators

namespace Quarter

variable {m n : ℕ} {X V : Type}

def Ignores (i : Fin m) (P : (Fin m → X) → Prop) : Prop :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → (P x ↔ P y)

inductive Test (s : Finset (Fin m)) : ((Fin m → X) → Prop) → Prop
  | top : Test s (fun _ => True)
  | atom {P} (i : Fin m) (hi : i ∈ s) (h : Ignores i P) : Test s P
  | inter {P Q} (hp : Test s P) (hq : Test s Q) : Test s (fun x => P x ∧ Q x)

def AllOn (T : Edges m) (A : Finset (Fin m) → (Fin m → X) → Prop) (x : Fin m → X) :=
  ∀ t ∈ T, A t x

lemma otherTest {s : Finset (Fin m)} {T : Edges m} (hs : s.card = 3) (hn : s ∉ T)
    (ht : IsTripleSystem T) (A : Finset (Fin m) → (Fin m → X) → Prop)
    (loc : ∀ t i, i ∉ t → Ignores i (A t)) :
    Test s (AllOn T A) := by
  induction T using Finset.induction_on with
  | empty =>
    have eq : AllOn ∅ A = fun _ => True := by ext; simp [AllOn]
    rw [eq]
    exact Test.top
  | @insert t T _ ih =>
    have heq : AllOn (insert t T) A = fun x => A t x ∧ AllOn T A x := by
      ext
      simp [AllOn]
    rw [heq]
    have hsub : ¬ s ⊆ t := by
      intro h
      apply hn
      rw [eq_of_subset_of_card_le h (by rw [ht t (by simp), hs])]
      exact mem_insert_self _ _
    obtain ⟨i,hi,hit⟩ := not_subset.mp hsub
    exact Test.inter (Test.atom i hi (loc t i hit))
      (ih (fun h => hn (mem_insert_of_mem h)) (fun u hu => ht u (mem_insert_of_mem hu)))

section Count
variable [Fintype X] [Nonempty X]

def RegularOn (B A : (Fin m → X) → Prop) (s : Finset (Fin m)) (δ ρ : ℝ) : Prop :=
  ∀ P, Test s P → δ * mass (fun x => B x ∧ P x) - ρ ≤
    mass (fun x => B x ∧ A x ∧ P x)

omit [Nonempty X] in
theorem count_lower (T : Edges m) (ht : IsTripleSystem T)
    (A : Finset (Fin m) → (Fin m → X) → Prop) (B : (Fin m → X) → Prop)
    (loc : ∀ t i, i ∉ t → Ignores i (A t)) {δ ρ : ℝ}
    (hd : δ ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ ρ)
    (reg : ∀ s ∈ T, RegularOn B (A s) s δ ρ) :
    δ ^ T.card * mass B - T.card * ρ ≤ mass (fun x => B x ∧ AllOn T A x) := by
  induction T using Finset.induction_on with
  | empty => simp [AllOn]
  | @insert t T hn ih =>
    have hT : IsTripleSystem T := fun s hs => ht s (mem_insert_of_mem hs)
    have h := ih hT (fun s hs => reg s (mem_insert_of_mem hs))
    have hstep := reg t (mem_insert_self _ _) (AllOn T A)
      (otherTest (ht t (by simp)) hn hT A loc)
    have aux : (fun x => B x ∧ AllOn (insert t T) A x) =
        (fun x => B x ∧ A t x ∧ AllOn T A x) := by ext; simp [AllOn]
    rw [aux, card_insert_of_notMem hn, pow_succ]
    push_cast
    refine le_trans ?_ hstep
    have he := mul_le_mul_of_nonneg_right hd.2
      (show 0 ≤ (T.card : ℝ) * ρ by positivity)
    linarith [mul_le_mul_of_nonneg_left h hd.1]

def actual (H : Edges n) (v : Fin m → X → Fin n) (s : Finset (Fin m)) (x : Fin m → X) :=
  s.image (fun i => v i (x i)) ∈ H

theorem lift_count (H : Edges n) (T : Edges m) (ht : IsTripleSystem T)
    (v : Fin m → X → Fin n) (hv : ∀ x : Fin m → X, Function.Injective (fun i => v i (x i)))
    (B : (Fin m → X) → Prop) {δ ρ : ℝ}
    (hd : δ ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ ρ)
    (reg : ∀ s ∈ T, RegularOn B (actual H v s) s δ ρ)
    (err : T.card * ρ < δ ^ T.card * mass B) : Contains T H := by
  have loc (t : Finset (Fin m)) (i) (hi : i ∉ t) : Ignores i (actual H v t) := by
    intro x y h
    unfold actual
    rw [image_congr (show ∀ j ∈ t, v j (x j) = v j (y j) from fun j hj =>
      congrArg (v j) (h j (by rintro rfl; contradiction)))]
  have h := (sub_pos.mpr err).trans_le (count_lower T ht _ B loc hd hr reg)
  obtain ⟨x,_,hx⟩ := exists_lt_of_lt_expect univ_nonempty h
  have ha : B x ∧ AllOn T (actual H v) x := by
    by_contra hn
    simp [bit,hn] at hx
  refine ⟨⟨_,hv x⟩, fun s hs => ?_⟩
  rw [map_eq_image]
  exact ha.2 s hs

end Count

abbrev Reduced (V : Type) := Finset ℕ → V → V → V → Prop

def Admits (A : Reduced V) (p : Fin m → ℕ) (i j k : Fin m) (a b c : V) : Prop :=
  if p i < p k then A {p i,p j,p k} c a b else A {p i,p j,p k} c b a

def Config (A : Reduced V) (S : Finset ℕ) (cut : Fin m) : Prop :=
  ∃ (p : Fin m ↪ ℕ) (w : Color → Fin m → Fin m → V), (∀ i, p i ∈ S) ∧ (StrictMono p ∨ StrictAnti p) ∧
    ∀ i j k, i < j → j < k →
      Admits A p i j k (w .blue i j) (w .violet j k) (w .red i k) ∧
      (k ≤ cut → Admits A p i j k (w .green i j) (w .cyan j k) (w .blue i k)) ∧
      (j < cut → cut < k → Admits A p i j k (w .green i j) (w .black j k) (w .red i k))

def Models (A : Reduced V) (S : Finset ℕ) (T : Edges m) : Prop :=
  ∃ (p : Fin m ↪ ℕ) (u : Fin m → Fin m → V), (∀ i, p i ∈ S) ∧ (StrictMono p ∨ StrictAnti p) ∧
    ∀ i j k, i < j → j < k → ({i,j,k} : Finset (Fin m)) ∈ T →
      Admits A p i j k (u i j) (u j k) (u i k)

theorem model_of_config {A : Reduced V} {S : Finset ℕ} {F : Edges m}
    (hs : FitsSixColors F) (hc : ∀ cut : Fin m, Config A S cut) :
    ∃ e : Fin m ≃ Fin m, Models A S (F.map e.finsetCongr.symm.toEmbedding) := by
  obtain ⟨e,cut,χ,hχ⟩ := hs
  obtain ⟨p,w,hp,ho,hw⟩ := hc cut
  refine ⟨e,p,fun i j => w (χ i j) i j,hp,ho,?_⟩
  intro i j k hij hjk h
  obtain ⟨s,hs,he⟩ := mem_map.mp h
  have himage := e.finsetCongr.symm_apply_eq.mp he
  change s = Finset.map e.toEmbedding {i,j,k} at himage
  simp only [map_insert, map_singleton, Equiv.coe_toEmbedding] at himage
  have hf : ({e i,e j,e k} : Finset (Fin m)) ∈ F := by rwa [← himage]
  obtain ⟨ha,hb,hc'⟩ := hw i j k hij hjk
  have ht := hχ i j k hij hjk hf
  simp only [Prod.mk.injEq] at ht
  dsimp only
  rcases ht with ⟨h₁,h₂,h₃⟩ | ⟨hk,h₁,h₂,h₃⟩ | ⟨hj,hk,h₁,h₂,h₃⟩
  · rw [h₁,h₂,h₃]
    exact ha
  · rw [h₁,h₂,h₃]
    exact hb hk
  · rw [h₁,h₂,h₃]
    exact hc' hj hk

def Certificate (T : Edges m) (H : Edges n) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (v : Fin m → X → Fin n)
    (B : (Fin m → X) → Prop) (δ ρ : ℝ),
    (∀ x : Fin m → X, Function.Injective (fun i => v i (x i))) ∧
    δ ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ ρ ∧
    (∀ s ∈ T, RegularOn B (actual H v s) s δ ρ) ∧ T.card * ρ < δ ^ T.card * mass B

theorem embedSix {A : Reduced V} {S : Finset ℕ} {F : Edges m} {H : Edges n}
    (ht : IsTripleSystem F) (hs : FitsSixColors F) (hc : ∀ cut : Fin m, Config A S cut)
    (lift : ∀ T : Edges m, IsTripleSystem T → Models A S T → Certificate T H) :
    Contains F H := by
  obtain ⟨e,hmodel⟩ := model_of_config hs hc
  let T := F.map e.finsetCongr.symm.toEmbedding
  have hT : IsTripleSystem T := by
    intro t h
    obtain ⟨s,hs,rfl⟩ := mem_map.mp h
    change (s.map e.symm.toEmbedding).card = 3
    rw [card_map, ht s hs]
  obtain ⟨X,fx,nx,v,B,δ,ρ,hv,hd,hr,reg,err⟩ := lift T hT hmodel
  obtain ⟨g,hg⟩ := lift_count H T hT v hv B hd hr reg err
  refine ⟨e.symm.toEmbedding.trans g, fun s h => ?_⟩
  rw [← map_map]
  exact hg _ (mem_map.mpr ⟨s,h,rfl⟩)

end Quarter


open OMA.S_arxiv_2305_11749 Finset
open scoped BigOperators

namespace Quarter

noncomputable section

variable {X : Type}

def Piece (D : (X → Prop) → Prop) (k : ℕ) (g : X → ℝ) : Prop :=
  ∃ C : Finset (X → Prop), C.card ≤ k ∧ (∀ P ∈ C, D P) ∧
    ∀ x y, (∀ P ∈ C, P x ↔ P y) → g x = g y

variable [Fintype X] [Nonempty X]

def loss (f g : X → ℝ) := 𝔼 x, (f x - g x) ^ 2

def CutClose (D : (X → Prop) → Prop) (f g : X → ℝ) (τ : ℝ) : Prop :=
  ∀ P, D P → |𝔼 x, (f x - g x) * bit (P x)| ≤ τ

lemma cut_step {D : (X → Prop) → Prop} {k : ℕ} (f g : X → ℝ) (hg : Piece D k g)
    {τ : ℝ} (ht : 0 ≤ τ) (bad : ¬ CutClose D f g τ) :
    ∃ h, Piece D (k+1) h ∧ loss f h ≤ loss f g - τ ^ 2 := by
  classical
  unfold CutClose at bad
  push Not at bad
  obtain ⟨P,hp,hb⟩ := bad
  let a := 𝔼 x, (f x - g x) * bit (P x)
  refine ⟨fun x => g x + a * bit (P x), ?_, ?_⟩
  · obtain ⟨C,hc,hs,he⟩ := hg
    refine ⟨insert P C, (card_insert_le _ _).trans (by omega),
      by rw [forall_mem_insert]; exact ⟨hp,hs⟩, ?_⟩
    intro x y h
    simp only [forall_mem_insert] at h
    dsimp only
    rw [he x y h.2, propext h.1]
  · have bound (x) : (f x - (g x + a * bit (P x))) ^ 2 ≤
        (f x - g x) ^ 2 - 2 * a * ((f x - g x) * bit (P x)) + a ^ 2 := by
      unfold bit
      split <;> nlinarith [sq_nonneg a]
    have e := expect_le_expect (s := univ) (fun x _ => bound x)
    rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_const univ_nonempty] at e
    have ha := pow_le_pow_left₀ ht (show τ ≤ |a| from hb.le) 2
    rw [sq_abs] at ha
    unfold loss
    unfold a at *
    linarith

omit [Nonempty X] in
lemma loss_nonneg (f g : X → ℝ) : 0 ≤ loss f g :=
  expect_nonneg fun _ _ => sq_nonneg _

lemma weak_reg {D : (X → Prop) → Prop} (f : X → ℝ) {τ : ℝ} (ht : 0 < τ)
    (i k : ℕ) (g : X → ℝ) (hg : Piece D k g) (hi : loss f g < i * τ ^ 2) :
    ∃ h, Piece D (k+i) h ∧ loss f h ≤ loss f g ∧ CutClose D f h τ := by
  induction i generalizing k g with
  | zero =>
    simp at hi
    exact (hi.not_ge (loss_nonneg f g)).elim
  | succ i ih =>
    by_cases good : CutClose D f g τ
    · obtain ⟨C,hc,h⟩ := hg
      exact ⟨g,⟨C,by omega,h⟩,le_rfl,good⟩
    obtain ⟨g',hg',he⟩ := cut_step f g hg ht.le good
    push_cast at hi
    obtain ⟨h,hp,hle,hc⟩ := ih (k+1) g' hg' (by linarith)
    rw [show k + (i+1) = k+1+i by omega]
    exact ⟨h,hp,hle.trans (he.trans (sub_le_self _ (sq_nonneg _))),hc⟩

omit [Nonempty X] in
lemma loss_mid (f g h : X → ℝ) :
    loss f (fun x => (g x + h x)/2) = (loss f g + loss f h)/2 - loss g h / 4 := by
  unfold loss
  rw [← expect_add_distrib, expect_div, expect_div, ← expect_sub_distrib]
  apply expect_congr rfl
  intros
  ring


def Decomp (D : (X → Prop) → Prop) (f : X → ℝ) (ε : ℝ) (τ : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ k ≤ N, ∃ g h, Piece D k g ∧ Piece D N h ∧ loss g h ≤ ε ∧ CutClose D f h (τ k)

lemma iterate_reg {ε : ℝ} (τ : ℕ → ℝ) (ht : ∀ k, 0 < τ k) (i k : ℕ) :
    ∃ N ≥ k, ∀ (Y : Type) [Fintype Y] [Nonempty Y] (D : (Y → Prop) → Prop)
      (f g : Y → ℝ), Piece D k g → loss f g ≤ 1 → loss f g < i * ε / 4 →
      Decomp D f ε τ N := by
  classical
  induction i generalizing k with
  | zero =>
    refine ⟨k,le_rfl,?_⟩
    intro Y _ _ D f g _ _ h
    simp at h
    exact (h.not_ge (loss_nonneg f g)).elim
  | succ i ih =>
    obtain ⟨j,hj⟩ := exists_nat_gt (1 / τ k ^ 2)
    have hu := (div_lt_iff₀ (by have := ht k; positivity : 0 < τ k ^ 2)).mp hj
    obtain ⟨N,hN,h⟩ := ih (k+(k+j))
    refine ⟨N,by omega,?_⟩
    intro Y _ _ D f g hg h1 he
    obtain ⟨b,hb,hl,hc⟩ := weak_reg f (ht k) j k g hg (h1.trans_lt hu)
    by_cases good : loss g b ≤ ε
    · obtain ⟨C,hC,hc'⟩ := hb
      exact ⟨k,by omega,g,b,hg,⟨C,by omega,hc'⟩,good,hc⟩
    apply h Y D f (fun x => (g x + b x) / 2)
    · obtain ⟨C,hC,hs,ht'⟩ := hg
      obtain ⟨E,hE,hu',hv⟩ := hb
      refine ⟨C ∪ E, (card_union_le _ _).trans (Nat.add_le_add hC hE), ?_, ?_⟩
      · intro P hP
        exact (mem_union.mp hP).elim (hs P) (hu' P)
      · intro x y hxy
        dsimp only
        rw [ht' x y (fun P hP => hxy P (mem_union_left _ hP)),
            hv x y (fun P hP => hxy P (mem_union_right _ hP))]
    · rw [loss_mid]
      linarith [loss_nonneg g b]
    · rw [loss_mid]
      push_cast at he
      linarith

theorem strong_reg {ε : ℝ} (he : 0 < ε) (τ : ℕ → ℝ) (ht : ∀ k, 0 < τ k) :
    ∃ N, ∀ (Y : Type) [Fintype Y] [Nonempty Y] (D : (Y → Prop) → Prop)
      (f : Y → ℝ), (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) → Decomp D f ε τ N := by
  obtain ⟨i,hi⟩ := exists_nat_gt (4/ε)
  have hi' := (div_lt_iff₀ he).mp hi
  obtain ⟨N,_,h⟩ := iterate_reg (ε := ε) τ ht i 0
  refine ⟨N,?_⟩
  intro Y _ _ D f hf
  have h1 : loss f (fun _ => 0) ≤ 1 := by
    apply expect_le univ_nonempty
    intro y _
    nlinarith [(hf y).1, (hf y).2]
  exact h Y D f (fun _ => 0) ⟨∅,by simp,by simp,by simp⟩ h1 (by linarith)

end

def DenseReduced {X : Type} [Fintype X] (A : Reduced X) (S : Finset ℕ) (d : ℝ) : Prop :=
  ∀ s ⊆ S, s.card = 3 → d ≤ 𝔼 z, 𝔼 x, mass (A s z x)

def Selection (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card →
    ∀ (V : Type) [Fintype V] [Nonempty V] (A : Reduced V),
      DenseReduced A S (1/4 + ε) → ∀ cut : Fin m, Config A S cut

def Extraction (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ μ : ℝ, 0 < μ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ H : Edges n, IsTripleSystem H → UniformlyDense H (1/4 + 2 * ε) μ →
    ∃ (S : Finset ℕ) (_ : N ≤ S.card) (V : Type) (_ : Fintype V) (_ : Nonempty V)
      (A : Reduced V), DenseReduced A S (1/4 + ε) ∧
        ∀ T : Edges m, IsTripleSystem T → Models A S T → Certificate T H

theorem criterion {m : ℕ} {F : Edges m} (ht : IsTripleSystem F)
    (hn : ¬ FitsTwoColors F) (hs : FitsSixColors F)
    (sel : Selection m) (ext : Extraction m) : UniformTuran F = 1/4 := by
  refine le_antisymm (csSup_le (s := {d | Attain F d})
    ⟨1/4,quarter_attain hn⟩ ?_) (lowerBound hn)
  intro d hd
  by_contra! h
  let ε := (d - 1/4)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨N,hN⟩ := sel ε he
  obtain ⟨μ,hμ,n₀,h₀⟩ := ext ε he N
  obtain ⟨n,hn',H,hh,hf,hu⟩ := hd.2 μ hμ n₀
  rw [show d = 1/4 + 2 * ε by unfold ε; ring] at hu
  obtain ⟨S,hS,V,fv,nv,A,ha,hl⟩ := h₀ n hn' H hh hu
  exact hf (embedSix ht hs (hN S hS V A ha) hl)

theorem regular_of_cut {m : ℕ} {V : Type} [Fintype V]
    {s : Finset (Fin m)} {A B : (Fin m → V) → Prop}
    {δ τ κ : ℝ} {g h : (Fin m → V) → ℝ}
    (hb : Test s B) (hg : ∀ x, B x → δ ≤ g x)
    (he : (𝔼 x, |g x - h x| * bit (B x)) ≤ κ)
    (hc : CutClose (Test s) (fun x => bit (A x)) h τ) :
    RegularOn B A s δ (κ + τ) := by
  intro P hp
  have hcut := (abs_le.mp (hc _ (Test.inter hb hp))).1
  have bound (x) :
      δ * bit (B x ∧ P x) + (bit (A x) - h x) * bit (B x ∧ P x) ≤
      bit (B x ∧ A x ∧ P x) + |g x - h x| * bit (B x) := by
    by_cases hx : B x
    · by_cases hy : P x
      · simp only [hx,hy,true_and,and_true]
        rw [show bit True = 1 by simp [bit]]
        linarith [hg x hx, le_abs_self (g x - h x)]
      · simp [bit,hx,hy]
    · simp [bit,hx]
  have h1 := expect_le_expect (s := univ) (fun x _ => bound x)
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect] at h1
  unfold mass
  dsimp only at hcut
  linarith
end Quarter


/-! Simultaneous six-color representative selection completing Section 4 of arXiv 2305.11749v4. -/

open OMA.S_arxiv_2305_11749 Finset
open scoped BigOperators

namespace Quarter

lemma forwardConfig {η ε : ℝ} (hp : 0 < η) (he : 10 * η ≤ ε) {m : ℕ} (cut : Fin m) :
    ∃ N : ℕ, ∀ S : Finset ℕ, N ≤ S.card →
      ∀ (V : Type) [Fintype V] [Nonempty V] (A : Relation V) (r : ℕ → ℕ → V) (t : ℝ),
      (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k →
        GoodLevel (fun z => mass (leftLink (A i j k z) η)) t η ε ∧
        t ≤ mass (leftLink (A i j k (r i k)) η)) →
      ∃ (q : Fin m ↪ ℕ) (w : Color → Fin m → Fin m → V),
        (∀ i, q i ∈ S) ∧ StrictMono q ∧
        ∀ i j k, i < j → j < k →
          A (q i) (q j) (q k) (w .red i k) (w .blue i j) (w .violet j k) ∧
          (k ≤ cut → A (q i) (q j) (q k) (w .blue i k) (w .green i j) (w .cyan j k)) ∧
          (j < cut → cut < k → A (q i) (q j) (q k) (w .red i k) (w .green i j) (w .black j k)) := by
  classical
  let a := cut.val + 1
  let b := m - a
  have hab : a + b = m := by dsimp [a, b]; omega
  obtain ⟨M₆, hM₆⟩ := crossing hp a b
  obtain ⟨M₅, hM₅⟩ := gapSelection false hp M₆
  obtain ⟨M₄, hM₄⟩ := rectangles false (half_pos hp) (M₅ + 1 + (b + 1))
  obtain ⟨M₃, hM₃⟩ := gapSelection false hp M₄
  obtain ⟨N, hN⟩ := blueChoice hp he M₃
  refine ⟨N, ?_⟩
  intro S hS V _ _ A r t hA
  obtain ⟨T₁, hT₁, ht₁, y, hFirst⟩ := hN S hS V A r t hA
  obtain ⟨T₃, hT₃, ht₃, vio, hvio⟩ := hM₃ T₁ (by omega) V
    (fun j k i v => A i j k (r i k) (y i j) v)
    (fun j hj k hk _ i hi hg => hFirst.1 i hi j hj k hk hg.1 hg.2)
  obtain ⟨T₄, hT₄, ht₄, hrect⟩ := hM₄ T₃ (by omega) V
    (fun i j l k z => Triangle A η r i j l k (y i l) z)
    (fun i hi j hj l hl k hk gs => by
      have ij : i < j := gs.1
      have jl : j < l := (gs.2.1 l (by simp)).2
      have lk : l < k := gs.2.2.2 l (by simp) k (by simp)
      exact hFirst.2 i (hT₃ hi) j (hT₃ hj) l (hT₃ hl) k (hT₃ hk) ij jl lk)
  obtain ⟨P, hP, hPc, Q, hQ, hQc, hPQ⟩ := blocks (M₅ + 1) (b + 1) (S := T₄) (by omega)
  have hQne : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨q₀, hq₀⟩ := hQne
  have hPne : P.Nonempty := card_pos.mp (by omega)
  let l₀ := P.max' hPne
  have hl₀ : l₀ ∈ P := max'_mem P hPne
  have hgreen (i j : ℕ) : ∃ z : V, i ∈ P → j ∈ P → i < j →
      ∀ l ∈ P, j < l → ∀ k ∈ Q, Triangle A η r i j l k (y i l) z := by
    by_cases hij : i ∈ P ∧ j ∈ P ∧ i < j
    · let X := P.filter (fun l => j < l)
      have hsh : Shape false i j X Q := by
        refine ⟨hij.2.2, ?_, ?_, ?_⟩
        · intro l hl
          have hjl : j < l := (mem_filter.mp hl).2
          exact ⟨hij.2.2.trans hjl, hjl⟩
        · intro k hk
          exact hPQ j hij.2.1 k hk
        · intro l hl k hk
          exact hPQ l (mem_filter.mp hl).1 k hk
      obtain ⟨z, hz⟩ := hrect i (hP hij.1) j (hP hij.2.1) X
        ((filter_subset _ _).trans hP) Q hQ hsh
      exact ⟨z, fun _ _ _ l hl hjl k hk => hz l (mem_filter.mpr ⟨hl, hjl⟩) k hk⟩
    · exact ⟨Classical.arbitrary V, fun hi hj hlt => (hij ⟨hi, hj, hlt⟩).elim⟩
  choose z hz using hgreen
  let P₅ := P.erase l₀
  have hP₅c : M₅ ≤ P₅.card := by
    dsimp [P₅]
    rw [card_erase_of_mem hl₀, hPc]
    omega
  have hP₅P : P₅ ⊆ P := erase_subset l₀ P
  obtain ⟨P₆, hP₆, hP₆c, cya, hcya⟩ := hM₅ P₅ hP₅c V
    (fun j k i v => A i j k (y i k) (z i j) v)
    (fun j hj k hk _ i hi hg =>
      (hz i j (hP₅P hi) (hP₅P hj) hg.1 k (hP₅P hk) hg.2 q₀ hq₀).2.2)
  obtain ⟨Qf, hQf, hQfc⟩ := exists_subset_card_eq (show b ≤ Q.card by omega)
  obtain ⟨Pf, hPf, hPfc, blk, hblk⟩ := hM₆ P₆ Qf (by omega) hQfc V
    (fun i j k v => A i j k (r i k) (z i j) v)
    (fun i hi j hj hij k hk => by
      have hj' := mem_erase.mp (hP₆ hj)
      have hjl₀ : j < l₀ := lt_of_le_of_ne (le_max' P j hj'.2) hj'.1
      exact (hz i j (hP₅P (hP₆ hi)) (hP₅P (hP₆ hj)) hij l₀ hl₀ hjl₀ k (hQf hk)).1)
  have hPfP : Pf ⊆ P := hPf.trans (hP₆.trans hP₅P)
  have hdisj : Disjoint Pf Qf := disjoint_left.mpr fun x hxP hxQ =>
    lt_irrefl x (hPQ x (hPfP hxP) x (hQf hxQ))
  let U := Pf ∪ Qf
  have hUc : U.card = m := by
    dsimp [U]
    rw [card_union_of_disjoint hdisj, hPfc, hQfc, hab]
  let e := U.orderEmbOfFin hUc
  have hU_sub : U ⊆ S := by
    intro x hx
    rcases mem_union.mp hx with hxP | hxQ
    · exact hT₁ (hT₃ (hT₄ (hP (hPfP hxP))))
    · exact hT₁ (hT₃ (hT₄ (hQ (hQf hxQ))))
  have hU_T₃ : U ⊆ T₃ := by
    intro x hx
    rcases mem_union.mp hx with hxP | hxQ
    · exact hT₄ (hP (hPfP hxP))
    · exact hT₄ (hQ (hQf hxQ))
  have hmemP : ∀ i : Fin m, i ≤ cut → e i ∈ Pf := by
    intro i hi
    have hmem : e i ∈ U := orderEmbOfFin_mem U hUc i
    rcases mem_union.mp hmem with hP' | hQ'
    · exact hP'
    · exfalso
      have hsub : Pf ⊆ (univ.filter (fun j : Fin m => j < i)).image e := by
        intro x hx
        have hxU : x ∈ U := mem_union_left Qf hx
        obtain ⟨j, hj⟩ := Set.mem_range.mp
          (show x ∈ Set.range e by rw [range_orderEmbOfFin]; exact hxU)
        refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, ?_⟩, hj⟩
        have hlt : e j < e i := by rw [hj]; exact hPQ x (hPfP hx) (e i) (hQf hQ')
        exact e.lt_iff_lt.mp hlt
      have hcard := (card_le_card hsub).trans card_image_le
      have hfilt : (univ.filter (fun j : Fin m => j < i)).card = i.val := by
        have : univ.filter (fun j : Fin m => j < i) =
            (Finset.range i.val).attach.image (fun k => ⟨k.1, lt_trans (mem_range.mp k.2) i.2⟩) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
            mem_range]
          constructor
          · intro hji
            exact ⟨j.val, hji, Fin.ext rfl⟩
          · rintro ⟨k, hk, hkj⟩
            have : j.val = k := congrArg Fin.val hkj.symm
            exact Fin.lt_def.mpr (by omega)
        rw [this, card_image_of_injective, card_attach, card_range]
        intro x y hxy
        exact Subtype.ext (congrArg Fin.val hxy)
      have : a ≤ i.val := by rw [← hPfc]; exact hcard.trans_eq hfilt
      have : i.val ≤ cut.val := hi
      dsimp [a] at *
      omega
  have hmemQ : ∀ i : Fin m, cut < i → e i ∈ Qf := by
    intro i hi
    have hmem : e i ∈ U := orderEmbOfFin_mem U hUc i
    rcases mem_union.mp hmem with hP' | hQ'
    · exfalso
      have hsub : (univ.filter (fun j : Fin m => j ≤ i)).image e ⊆ Pf := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        have hji : j ≤ i := (mem_filter.mp hj).2
        rcases mem_union.mp (orderEmbOfFin_mem U hUc j) with hjP | hjQ
        · exact hjP
        · exfalso
          have h1 : e j ≤ e i := e.monotone hji
          have h2 : e i < e j := hPQ (e i) (hPfP hP') (e j) (hQf hjQ)
          omega
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ e.injective, hPfc] at hcard
      have hfilt : (univ.filter (fun j : Fin m => j ≤ i)).card = i.val + 1 := by
        have : univ.filter (fun j : Fin m => j ≤ i) =
            (Finset.range (i.val + 1)).attach.image
              (fun k => ⟨k.1, by have := mem_range.mp k.2; omega⟩) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
            mem_range]
          constructor
          · intro hji
            exact ⟨j.val, by exact Nat.lt_succ_of_le hji, Fin.ext rfl⟩
          · rintro ⟨k, hk, hkj⟩
            have : j.val = k := congrArg Fin.val hkj.symm
            exact Fin.le_def.mpr (by omega)
        rw [this, card_image_of_injective, card_attach, card_range]
        intro x y hxy
        exact Subtype.ext (congrArg Fin.val hxy)
      rw [hfilt] at hcard
      have : cut.val < i.val := hi
      dsimp [a] at *
      omega
    · exact hQ'
  let w : Color → Fin m → Fin m → V := fun c i j =>
    match c with
    | .red => r (e i) (e j)
    | .blue => y (e i) (e j)
    | .green => z (e i) (e j)
    | .violet => vio (e i) (e j)
    | .cyan => cya (e i) (e j)
    | .black => blk (e i) (e j)
  refine ⟨e.toEmbedding, w, fun i => hU_sub (orderEmbOfFin_mem U hUc i), e.strictMono, ?_⟩
  intro i j k hij hjk
  have eij : e i < e j := e.strictMono hij
  have ejk : e j < e k := e.strictMono hjk
  refine ⟨?_, ?_, ?_⟩
  · exact hvio (e j) (hU_T₃ (orderEmbOfFin_mem U hUc j))
      (e k) (hU_T₃ (orderEmbOfFin_mem U hUc k)) ejk
      (e i) (hU_T₃ (orderEmbOfFin_mem U hUc i)) ⟨eij, ejk⟩
  · intro hk
    exact hcya (e j) (hPf (hmemP j (hjk.le.trans hk)))
      (e k) (hPf (hmemP k hk)) ejk
      (e i) (hPf (hmemP i ((hij.trans hjk).le.trans hk))) ⟨eij, ejk⟩
  · intro hj hk
    exact hblk (e i) (hmemP i (hij.le.trans hj.le))
      (e j) (hmemP j hj.le) eij (e k) (hmemQ k hk)

lemma selectionAt {m : ℕ} (cut : Fin m) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card →
      ∀ (V : Type) [Fintype V] [Nonempty V] (A : Reduced V),
        DenseReduced A S (1/4 + ε) → Config A S cut := by
  classical
  let η := ε / 10
  have hη : 0 < η := by positivity
  have h10 : 10 * η ≤ ε := by dsimp [η]; linarith
  obtain ⟨M, hM⟩ := forwardConfig hη h10 cut
  obtain ⟨N, hN⟩ := commonRed hη h10 (max M 1)
  refine ⟨N, ?_⟩
  intro S hS V _ _ A hA
  obtain ⟨T, hT, hTc, b, t, r, hgood, hred⟩ := hN S hS V A hA
  cases b with
  | true =>
    let A' : Relation V := fun i j k z x y => A {i, j, k} z x y
    have hA' : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k →
        GoodLevel (fun z => mass (leftLink (A' i j k z) η)) t η ε ∧
        t ≤ mass (leftLink (A' i j k (r i k)) η) := by
      intro i hi j hj k hk hij hjk
      have hsub : ({i, j, k} : Finset ℕ) ⊆ T :=
        insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
      have hcard : ({i, j, k} : Finset ℕ).card = 3 :=
        card_eq_three.mpr ⟨i, j, k, hij.ne, (hij.trans hjk).ne, hjk.ne, rfl⟩
      exact ⟨hgood {i, j, k} hsub hcard, hred i hi j hj k hk hij hjk⟩
    obtain ⟨q, w, hqT, hqMono, hq⟩ := hM T (by omega) V A' r t hA'
    refine ⟨q, w, fun i => hT (hqT i), Or.inl hqMono, ?_⟩
    intro i j k hij hjk
    have hlt : q i < q k := hqMono (hij.trans hjk)
    obtain ⟨h1, h2, h3⟩ := hq i j k hij hjk
    exact ⟨by simp [Admits, hlt, A', h1], fun hk => by simp [Admits, hlt, A', h2 hk],
      fun hj hk => by simp [Admits, hlt, A', h3 hj hk]⟩
  | false =>
    have hTne : T.Nonempty := card_pos.mp (by omega)
    let M₀ := T.max' hTne
    let T' := T.image (fun x => M₀ - x)
    have hT'c : T'.card = T.card := by
      apply card_image_of_injOn
      intro x hx y hy hxy
      have hxm : x ≤ M₀ := le_max' T x hx
      have hym : y ≤ M₀ := le_max' T y hy
      dsimp only at hxy
      omega
    have hrev_mem : ∀ x ∈ T', M₀ - x ∈ T ∧ x ≤ M₀ := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have hym : y ≤ M₀ := le_max' T y hy
      exact ⟨by rwa [Nat.sub_sub_self hym], Nat.sub_le M₀ y⟩
    let A' : Relation V := fun i j k z x y => A {M₀ - i, M₀ - j, M₀ - k} z y x
    let r' : ℕ → ℕ → V := fun i k => r (M₀ - k) (M₀ - i)
    have hA' : ∀ i ∈ T', ∀ j ∈ T', ∀ k ∈ T', i < j → j < k →
        GoodLevel (fun z => mass (leftLink (A' i j k z) η)) t η ε ∧
        t ≤ mass (leftLink (A' i j k (r' i k)) η) := by
      intro i hi j hj k hk hij hjk
      obtain ⟨hi', hil⟩ := hrev_mem i hi
      obtain ⟨hj', hjl⟩ := hrev_mem j hj
      obtain ⟨hk', hkl⟩ := hrev_mem k hk
      have hkj' : M₀ - k < M₀ - j := by omega
      have hji' : M₀ - j < M₀ - i := by omega
      have hset : ({M₀ - i, M₀ - j, M₀ - k} : Finset ℕ) = {M₀ - k, M₀ - j, M₀ - i} := by
        ext x; simp only [mem_insert, mem_singleton]; tauto
      have hsub : ({M₀ - k, M₀ - j, M₀ - i} : Finset ℕ) ⊆ T :=
        insert_subset hk' (insert_subset hj' (singleton_subset_iff.mpr hi'))
      have hcard : ({M₀ - k, M₀ - j, M₀ - i} : Finset ℕ).card = 3 :=
        card_eq_three.mpr ⟨M₀ - k, M₀ - j, M₀ - i, hkj'.ne, (hkj'.trans hji').ne, hji'.ne, rfl⟩
      have hdeg : ∀ z, mass (leftLink (A' i j k z) η) =
          degree (A {M₀ - k, M₀ - j, M₀ - i}) false η z := by
        intro z
        simp only [A', hset, degree, Bool.false_eq_true, if_false]
        rfl
      have h1 := hgood {M₀ - k, M₀ - j, M₀ - i} hsub hcard
      have h2 := hred (M₀ - k) hk' (M₀ - j) hj' (M₀ - i) hi' hkj' hji'
      simp_rw [hdeg]
      exact ⟨h1, h2⟩
    obtain ⟨q, w, hqT', hqMono, hq⟩ := hM T' (by omega) V A' r' t hA'
    have hpAnti : StrictAnti (fun i : Fin m => M₀ - q i) := by
      intro i j hij
      have h1 : q i < q j := hqMono hij
      have h2 : q j ≤ M₀ := (hrev_mem (q j) (hqT' j)).2
      dsimp only
      omega
    let p : Fin m ↪ ℕ := ⟨fun i => M₀ - q i, hpAnti.injective⟩
    refine ⟨p, w, fun i => hT (hrev_mem (q i) (hqT' i)).1, Or.inr hpAnti, ?_⟩
    intro i j k hij hjk
    have hgt : p k < p i := hpAnti (hij.trans hjk)
    have hnlt : ¬ p i < p k := not_lt.mpr hgt.le
    obtain ⟨h1, h2, h3⟩ := hq i j k hij hjk
    exact ⟨by unfold Admits; rw [if_neg hnlt]; exact h1,
      fun hk => by unfold Admits; rw [if_neg hnlt]; exact h2 hk,
      fun hj hk => by unfold Admits; rw [if_neg hnlt]; exact h3 hj hk⟩

theorem selection (m : ℕ) : Selection m := by
  intro ε he
  choose N hN using fun cut : Fin m => selectionAt cut he
  refine ⟨univ.sup N, ?_⟩
  intro S hS V _ _ A hA cut
  exact hN cut S ((le_sup (mem_univ cut)).trans hS) V A hA

end Quarter


/-! Finite energy increment and strong partition for 3-graphs and pair colorings. -/

namespace Quarter
namespace Reg

open Finset
open scoped BigOperators

noncomputable section

variable {X Y : Type} [Fintype X]

def cell (p : X → Y) (y : Y) :=
  open scoped Classical in univ.filter fun x => p x = y

def mean (f : X → ℝ) (p : X → Y) (y : Y) := 𝔼 x ∈ cell p y, f x

lemma meanUnit {f : X → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (p : X → Y) (y : Y) : mean f p y ∈ Set.Icc (0 : ℝ) 1 := by
  rcases (cell p y).eq_empty_or_nonempty with h | h
  · simp [mean, h]
  exact ⟨expect_nonneg fun x _ => (hf x).1, expect_le h fun x _ => (hf x).2⟩

lemma center (f : X → ℝ) (p : X → Y) (y : Y) :
    ∑ x ∈ cell p y, (f x - mean f p y) = 0 := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mean, expect_eq_sum_div_card]
  rcases (cell p y).eq_empty_or_nonempty with h | h
  · simp [h]
  have hc : ((cell p y).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  rw [mul_div_cancel₀ _ hc, sub_self]

def fit (f : X → ℝ) (p : X → Y) (x : X) := mean f p (p x)

lemma orthogonal [Fintype Y] (f : X → ℝ) (p : X → Y) (g : Y → ℝ) :
    (𝔼 x, (f x - fit f p x) * g (p x)) = 0 := by
  classical
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_fiberwise univ p]
  suffices H : ∀ y, ∑ x ∈ cell p y, (f x - fit f p x) * g (p x) = 0 by
    simp only [cell] at H
    rw [sum_eq_zero (fun y _ => H y), zero_div]
  intro y
  calc
    _ = ∑ x ∈ cell p y, (f x - mean f p y) * g y := by
      apply sum_congr rfl
      intro x hx
      simp only [fit, (mem_filter.mp hx).2]
    _ = 0 := by rw [← sum_mul, center, zero_mul]

lemma best [Fintype Y] (f : X → ℝ) (p : X → Y) (g : Y → ℝ) :
    loss f (fit f p) ≤ loss f (fun x => g (p x)) := by
  classical
  have orth : (𝔼 x, (f x - fit f p x) * (fit f p x - g (p x))) = 0 :=
    orthogonal f p (fun y => mean f p y - g y)
  unfold loss
  rw [← add_zero (𝔼 x, (f x - fit f p x) ^ 2), ← mul_zero (2 : ℝ), ← orth, mul_expect,
    ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  nlinarith [sq_nonneg (fit f p x - g (p x))]

lemma descend [Nonempty X] (f g w : X → ℝ) {δ : ℝ} (hd : 0 < δ)
    (hw : ∀ x, |w x| ≤ 1) (h : δ < 𝔼 x, (f x - g x) * w x) :
    loss f (fun x => g x + δ * w x) < loss f g - δ ^ 2 := by
  have H : loss f (fun x => g x + δ * w x) ≤
      loss f g - 2 * δ * (𝔼 x, (f x - g x) * w x) + δ ^ 2 := by
    unfold loss
    rw [mul_expect, ← expect_sub_distrib]
    conv_rhs => rhs; rw [← Fintype.expect_const (ι := X) (δ ^ 2)]
    rw [← expect_add_distrib]
    apply expect_le_expect
    intro x _
    have he := abs_le.mp (hw x)
    have hsq : (w x) ^ 2 ≤ 1 := by nlinarith [he.1, he.2]
    linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg δ)]
  linarith [mul_lt_mul_of_pos_left h hd]

variable {Z I D E : Type} {k j : ℕ}

def observe (tag : X → D) (face : X → I → Z) (p : Z → Fin k) (x : X) :=
  (tag x, fun i => p (face x i))

def regular (f : X → ℝ) (tag : X → D) (face : X → I → Z)
    (B : ℕ → ℕ) (δ : ℝ) (p : Z → Fin k) :=
  ∀ (q : Z → Fin (B k)) (w : D → (I → Fin k) → (I → Fin (B k)) → ℝ),
    (∀ a b c, |w a b c| ≤ 1) →
    (𝔼 x, (f x - fit f (observe tag face p) x) *
      w (tag x) (fun i => p (face x i)) (fun i => q (face x i))) ≤ δ

def refines (p : Z → Fin k) (q : Z → Fin j) := ∃ r : Fin j → Fin k, ∀ x, r (q x) = p x

def cap (B : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n + 1 => max k (cap B (k * B k) n)

lemma iteration [Fintype I] [Fintype D] [Nonempty X]
    (f : X → ℝ) (tag : X → D) (face : X → I → Z)
    (B : ℕ → ℕ) {δ : ℝ} (hd : 0 < δ) (fuel : ℕ) (p : Z → Fin k)
    (hp : loss f (fit f (observe tag face p)) < fuel * δ ^ 2) :
    ∃ j ≤ cap B k fuel, ∃ q : Z → Fin j, refines p q ∧ regular f tag face B δ q := by
  classical
  induction fuel generalizing k with
  | zero =>
    have hn : 0 ≤ loss f (fit f (observe tag face p)) := expect_nonneg fun _ _ => sq_nonneg _
    simp only [Nat.cast_zero, zero_mul] at hp
    exact (hp.not_ge hn).elim
  | succ n ih =>
    rw [cap]
    by_cases H : regular f tag face B δ p
    · exact ⟨k, le_max_left _ _, p, ⟨id, fun _ => rfl⟩, H⟩
    unfold regular at H
    push Not at H
    obtain ⟨q, w, hw, h⟩ := H
    let e := finProdFinEquiv (m := k) (n := B k)
    let u (z) := e (p z, q z)
    let old := mean f (observe tag face p)
    let upd (a : D × (I → Fin (k * B k))) :=
      let b := fun i => (e.symm (a.2 i)).1
      let c := fun i => (e.symm (a.2 i)).2
      old (a.1, b) + δ * w a.1 b c
    have hu : loss f (fit f (observe tag face u)) < n * δ ^ 2 := by
      refine (best f (observe tag face u) upd).trans_lt ?_
      have he := descend f (fit f (observe tag face p))
        (fun x => w (tag x) (fun i => p (face x i)) (fun i => q (face x i)))
        hd (fun x => hw _ _ _) h
      have he' : loss f (fit f (observe tag face p)) - δ ^ 2 ≤ n * δ ^ 2 := by
        rw [Nat.cast_succ] at hp
        linarith
      simpa only [upd, old, fit, observe, u, Equiv.symm_apply_apply] using he.trans_le he'
    obtain ⟨j, hj, v, ⟨r, hr⟩, hv⟩ := ih u hu
    refine ⟨j, le_max_of_le_right hj, v, ⟨fun a => (e.symm (r a)).1, fun x => ?_⟩, hv⟩
    simp [hr, u]

theorem energy (B : ℕ → ℕ) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, ∀ (X Z I D : Type) [Fintype X] [Nonempty X] [Fintype I] [Fintype D]
      (f : X → ℝ) (tag : X → D) (face : X → I → Z) (p : Z → Fin k),
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      ∃ j ≤ K, ∃ q : Z → Fin j, refines p q ∧ regular f tag face B δ q := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ ^ 2)
  refine ⟨cap B k m, ?_⟩
  intro X Z I D _ _ _ _ f tag face p hf
  apply iteration f tag face B hd m p
  refine lt_of_le_of_lt (b := (1 : ℝ)) ?_ ((div_lt_iff₀ (sq_pos_of_pos hd)).mp hm)
  apply expect_le univ_nonempty
  intro x _
  have h := meanUnit hf (observe tag face p) (observe tag face p x)
  unfold fit
  nlinarith [h.1, h.2, (hf x).1, (hf x).2]

abbrev Box (I D E : Type) (k : ℕ) := D × (I → Fin k) × (I → E)
abbrev Code (I D E : Type) (k : ℕ) := E × (Box I D E k → I → Bool)

def size (I D E : Type) [Fintype I] [Fintype D] [Fintype E] (k : ℕ) :=
  open scoped Classical in Fintype.card (Code I D E k)

def boxOf (tag : X → D) (face : X → I → Z) (p : Z → Fin k) (v : Z → E)
    (x : X) : Box I D E k :=
  (tag x, fun i => p (face x i), fun i => v (face x i))

def cuts [Fintype I] (f : X → ℝ) (tag : X → D) (face : X → I → Z) (p : Z → Fin k)
    (v : Z → E) (δ : ℝ) :=
  ∀ (test : Box I D E k → I → Z → Bool) (w : Box I D E k → ℝ),
    (∀ b, |w b| ≤ 1) →
    (𝔼 x, (f x - fit f (observe tag face p) x) *
      (let b := boxOf tag face p v x
       if ∀ i, test b i (face x i) then w b else 0)) ≤ δ

lemma adaptive [Fintype I] [Fintype D] [Fintype E]
    {f : X → ℝ} {tag : X → D} {face : X → I → Z} {p : Z → Fin k}
    {B : ℕ → ℕ} {δ : ℝ} (h : regular f tag face B δ p) (v : Z → E)
    (hb : B k = size I D E k) :
    cuts f tag face p v δ := by
  classical
  intro test w hw
  let e : Code I D E k ≃ Fin (B k) :=
    (Fintype.equivFin _).trans (finCongr hb.symm)
  let q (z : Z) := e (v z, fun b i => test b i z)
  let g (a : D) (b : I → Fin k) (c : I → Fin (B k)) :=
    let u : Box I D E k := (a, b, fun i => (e.symm (c i)).1)
    if ∀ i, (e.symm (c i)).2 u i then w u else 0
  have hg (a b c) : |g a b c| ≤ 1 := by
    unfold g
    dsimp only
    split
    · exact hw _
    · norm_num
  simpa only [g, q, boxOf, Equiv.symm_apply_apply] using! h q g hg

def rectangle (x : X × X × Fin k) : Fin 2 → X := ![x.1, x.2.1]
def triad (x : X × X × X) : Fin 3 → X × X :=
  ![(x.1, x.2.1), (x.2.1, x.2.2), (x.1, x.2.2)]

def paint (p : X × X → Fin k) (x : X × X × Fin k) : ℝ :=
  if p (x.1, x.2.1) = x.2.2 then 1 else 0

def pairCuts (p : X × X → Fin k) (v : X → Fin j) (η : ℝ) :=
  cuts (paint p) (fun x => x.2.2) rectangle v (fun _ => ()) η

theorem vertexLevel (b : ℕ) (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) :
    ∃ J : ℕ → ℕ, ∀ (X : Type) [Fintype X] [Nonempty X]
      (k : ℕ) (p : X × X → Fin k) (v₀ : X → Fin b),
      ∃ v : X → Fin (J k), refines v₀ v ∧ pairCuts p v (η k) := by
  classical
  choose J hJ using fun k => energy (size (Fin 2) (Fin k) Unit) b (hη k)
  refine ⟨J, ?_⟩
  intro X _ _ k p v₀
  let x := Classical.arbitrary X
  let _ : Nonempty (Fin k) := ⟨p (x, x)⟩
  have hu (a) : paint p a ∈ Set.Icc (0 : ℝ) 1 := by
    unfold paint
    split <;> norm_num
  obtain ⟨j, hj, u, ⟨r, hr⟩, hu'⟩ := hJ k _ _ _ _ (paint p) (fun x => x.2.2) rectangle v₀ hu
  let e := Fin.castLEEmb hj
  let v := fun a => e (u a)
  let _ : Nonempty (Fin j) := ⟨u x⟩
  let d := Function.invFun e
  have he (a) : d (e a) = a := Function.leftInverse_invFun e.injective a
  refine ⟨v, ⟨fun a => r (d a), fun a => by simp [v, he, hr]⟩, ?_⟩
  have eq : fit (paint p) (observe (fun x => x.2.2) rectangle v) =
      fit (paint p) (observe (fun x => x.2.2) rectangle u) := by
    funext a
    unfold fit mean cell
    simp only [observe, v, Prod.mk.injEq, funext_iff, e.injective.eq_iff]
  intro test w hw
  let m (a : Box (Fin 2) (Fin k) Unit j) : Box (Fin 2) (Fin k) Unit (J k) :=
    (a.1, fun i => e (a.2.1 i), a.2.2)
  rw [eq]
  exact adaptive hu' (fun _ => ()) rfl (fun a => test (m a)) (fun a => w (m a))
    (fun _ => hw _)

def discrepancy (f : X → ℝ) (tag : X → D) (face : X → I → Z)
    (p : Z → Fin k) (v : Z → E) (b : Box I D E k) (t : I → Z → Bool) :=
  open scoped Classical in
  𝔼 x, if boxOf tag face p v x = b ∧ ∀ i, t i (face x i) then
    f x - fit f (observe tag face p) x else 0

lemma budget [Fintype Z] [Fintype I] [Fintype D] [Fintype E]
    {f : X → ℝ} {tag : X → D} {face : X → I → Z} {p : Z → Fin k} {v : Z → E} {δ : ℝ}
    (h : cuts f tag face p v δ) :
    open scoped Classical in
    ∃ err : Box I D E k → ℝ, (∑ b, err b) ≤ δ ∧
      ∀ b, 0 ≤ err b ∧ ∀ t, |discrepancy f tag face p v b t| ≤ err b := by
  classical
  let Δ := discrepancy f tag face p v
  have pick (b) := exists_max_image univ (fun t => |Δ b t|) univ_nonempty
  choose t _ ht using pick
  refine ⟨fun b => |Δ b (t b)|, ?_, fun b => ⟨abs_nonneg _, fun u => ht b u (mem_univ _)⟩⟩
  let w (b) : ℝ := if 0 ≤ Δ b (t b) then 1 else -1
  have hw (b) : |w b| ≤ 1 := by unfold w; split <;> norm_num
  have eq (b) : |Δ b (t b)| = Δ b (t b) * w b := by
    unfold w
    split_ifs with e
    · rw [abs_of_nonneg e, mul_one]
    · rw [abs_of_neg (lt_of_not_ge e), mul_neg_one]
  rw [sum_congr rfl (fun b _ => eq b)]
  unfold Δ discrepancy
  simp_rw [expect_mul]
  rw [← expect_sum_comm]
  refine le_trans ?_ (h t w hw)
  apply expect_le_expect
  intro x _
  rw [sum_eq_single (boxOf tag face p v x)]
  · simp only [true_and]
    split <;> simp_all only [mul_zero, zero_mul, le_refl]
  · intro b _ he
    simp [Ne.symm he]
  · simp

def polarity (u : ℝ) : ℝ := if 0 ≤ u then 1 else -1

lemma pol (u : ℝ) : |polarity u| ≤ 1 := by unfold polarity; split <;> norm_num

lemma polMul (u : ℝ) : |u| = u * polarity u := by
  unfold polarity
  split
  · rename_i h
    rw [abs_of_nonneg h, mul_one]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h), mul_neg_one]

lemma closeFit [Fintype I] [Fintype D] [Nonempty Z]
    {f : X → ℝ} {tag : X → D} {face : X → I → Z}
    {p : Z → Fin k} {B : ℕ → ℕ} {δ : ℝ} (h : regular f tag face B δ p)
    {q : Z → Fin j} (hj : j ≤ B k) (hq : refines p q) :
    (𝔼 x, |fit f (observe tag face q) x - fit f (observe tag face p) x|) ≤ δ := by
  classical
  obtain ⟨r, hr⟩ := hq
  let _ : Nonempty (Fin j) := ⟨q (Classical.arbitrary Z)⟩
  let e := Fin.castLEEmb hj
  let d := Function.invFun e
  have he (a) : d (e a) = a := Function.leftInverse_invFun e.injective a
  let g (a : D × (I → Fin j)) := polarity (mean f (observe tag face q) a -
    mean f (observe tag face p) (a.1, fun i => r (a.2 i)))
  let w (a : D) (_ : I → Fin k) (c : I → Fin (B k)) := g (a, fun i => d (c i))
  have H := h (fun z => e (q z)) w (fun _ _ _ => pol _)
  have H' : (𝔼 x, (f x - fit f (observe tag face p) x) * g (observe tag face q x)) ≤ δ := by
    simpa only [w, he, observe] using H
  have hh := sub_le_sub H' (orthogonal f (observe tag face q) g).ge
  rw [sub_zero, ← expect_sub_distrib] at hh
  refine le_trans ?_ hh
  apply expect_le_expect
  intro x _
  rw [polMul, ← sub_mul, sub_sub_sub_cancel_left]
  simp only [g, fit, observe, hr, le_refl]

def model (f : X × X × X → ℝ) (p : X × X → Fin k) :=
  fit f (observe (fun _ => ()) triad p)

def tiny (f g : X × X × X → ℝ) (ξ : ℝ) :=
  ∀ t : Fin 3 → X × X → Bool,
    |𝔼 x, if ∀ i, t i (triad x i) then f x - g x else 0| ≤ ξ

lemma fineTests {f : X × X × X → ℝ} {q : X × X → Fin j} {ξ : ℝ}
    (h : regular f (fun _ => ()) triad
      (fun _ => Fintype.card (Fin 3 → Bool)) ξ q) :
    tiny f (model f q) ξ := by
  intro t
  let e := Fintype.equivFin (Fin 3 → Bool)
  let a := 𝔼 x, if ∀ i, t i (triad x i) then f x - model f q x else 0
  let w (_ : Unit) (_ : Fin 3 → Fin j) (c : Fin 3 → Fin (Fintype.card (Fin 3 → Bool))) :=
    if ∀ i, e.symm (c i) i then polarity a else 0
  have hw (u v c) : |w u v c| ≤ 1 := by
    unfold w
    split
    · exact pol _
    · norm_num
  change |a| ≤ ξ
  rw [polMul]
  refine le_trans ?_ (h (fun z => e (fun i => t i z)) w hw)
  change (𝔼 x, if ∀ i, t i (triad x i) then f x - model f q x else 0) * polarity a ≤ _
  rw [expect_mul]
  apply expect_le_expect
  intro x _
  simp only [w, Equiv.symm_apply_apply, model, ite_mul, mul_ite, zero_mul, mul_zero, le_refl]

theorem strongPartition (b : ℕ) {δ : ℝ} (hd : 0 < δ)
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (ξ : ℕ → ℕ → ℝ) (hξ : ∀ k j, 0 < ξ k j) :
    ∃ K : ℕ, ∃ J : ℕ → ℕ, ∀ (X : Type) [Fintype X] [Nonempty X]
      (f : X × X × X → ℝ) (v₀ : X → Fin b),
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      ∃ k ≤ K, ∃ (p : X × X → Fin k) (v : X → Fin (J k)) (g : X × X × X → ℝ),
        refines v₀ v ∧ pairCuts p v (η k) ∧ (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
        (𝔼 x, |g x - model f p x|) ≤ δ ∧ tiny f g (ξ k (J k)) := by
  classical
  obtain ⟨J, hJ⟩ := vertexLevel b η hη
  choose B hB using fun k => energy (fun _ => Fintype.card (Fin 3 → Bool)) k (hξ k (J k))
  obtain ⟨K, hK⟩ := energy B 1 hd
  refine ⟨K, J, ?_⟩
  intro X _ _ f v₀ hf
  obtain ⟨k, hk, p, _, hp⟩ := hK _ _ _ _ f (fun _ => ()) triad (fun _ => 0) hf
  obtain ⟨v, hv, hv'⟩ := hJ X k p v₀
  obtain ⟨j, hj, q, hq, hq'⟩ := hB k _ _ _ _ f (fun _ => ()) triad p hf
  exact ⟨k, hk, p, v, model f q, hv, hv', fun _ => meanUnit hf _ _,
    closeFit hp hj hq, fineTests hq'⟩

end
end Reg
end Quarter


/-! Bipartite graph counting, pair regularity across vertex blocks, and triple averages. -/

namespace Quarter
namespace Reg

open Finset Function OMA.S_arxiv_2305_11749
open scoped BigOperators

noncomputable section

abbrev unitVal (x : ℝ) := x ∈ Set.Icc (0 : ℝ) 1

lemma unitBit (P : Prop) : unitVal (bit P) := bit_mem P

lemma unitMul {x y : ℝ} (h : unitVal x) (g : unitVal y) : unitVal (x * y) :=
  ⟨mul_nonneg h.1 g.1, mul_le_one₀ h.2 g.1 g.2⟩

lemma bit_on {P : Prop} (h : P) : bit P = 1 := by simp [bit, h]

lemma bit_off {P : Prop} (h : ¬ P) : bit P = 0 := by simp [bit, h]

lemma bitAnd (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> by_cases h' : Q <;> simp [bit, h, h']

variable {X Y A B C : Type} [Fintype X] [Fintype Y]

lemma avgUnit [Nonempty X] (f : X → ℝ) (h : ∀ a, unitVal (f a)) : unitVal (𝔼 a, f a) :=
  ⟨expect_nonneg fun a _ => (h a).1, expect_le univ_nonempty fun a _ => (h a).2⟩

lemma absAvg [Nonempty X] {f : X → ℝ} {d : ℝ} (h : ∀ x, |f x| ≤ d) :
    |𝔼 x, f x| ≤ d :=
  abs_le.mpr ⟨le_expect univ_nonempty fun x _ => (abs_le.mp (h x)).1,
    expect_le univ_nonempty fun x _ => (abs_le.mp (h x)).2⟩

lemma avgProd (f : X × Y → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 y, f (x, y) := by
  rw [← univ_product_univ, expect_product]

lemma resample {I : Type} [DecidableEq I] [Fintype I] {W : I → Type}
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] (i : I) (F : (∀ j, W j) → ℝ) :
    (𝔼 q, F q) = 𝔼 q, 𝔼 x : W i, F (update q i x) := by
  let sw : ((∀ j, W j) × W i) → ((∀ j, W j) × W i) := fun p => (update p.1 i p.2, p.1 i)
  have hinv : Function.Involutive sw := by
    rintro ⟨q, x⟩
    refine Prod.ext ?_ (update_self i x q)
    funext j
    by_cases hj : j = i
    · subst j; simp [sw]
    · simp [sw, hj]
  have h1 : (𝔼 p : (∀ j, W j) × W i, F p.1) = 𝔼 p : (∀ j, W j) × W i, F (sw p).1 :=
    Fintype.expect_equiv hinv.toPerm (fun p => F p.1) (fun p => F (sw p).1)
      (fun p => by simp [hinv p])
  rw [avgProd, avgProd] at h1
  simpa [sw, Fintype.expect_const] using h1

lemma expect_diag {m : ℕ} {W : Fin m → Type} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (F : (∀ i, W i) → ℝ) :
    (𝔼 x : Fin m → (∀ i, W i), F (fun i => x i i)) = 𝔼 y : (∀ i, W i), F y := by
  classical
  let Off := ∀ p : {p : Fin m × Fin m // p.1 ≠ p.2}, W p.1.2
  let e : (Fin m → (∀ i, W i)) ≃ (∀ i, W i) × Off :=
    { toFun := fun x => (fun i => x i i, fun p => x p.1.1 p.1.2)
      invFun := fun z i j => if h : i = j then h ▸ z.1 i else z.2 ⟨(i, j), h⟩
      left_inv := fun x => by
        funext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      right_inv := fun z => by
        refine Prod.ext ?_ ?_
        · funext i; simp
        · funext ⟨⟨i, j⟩, h⟩; simp [h] }
  have hne : Nonempty Off := ⟨fun p => Classical.arbitrary (W p.1.2)⟩
  have h1 := Fintype.expect_equiv e (fun x => F (fun i => x i i)) (fun z => F z.1)
    (fun _ => rfl)
  rw [h1, avgProd]
  simp

lemma linearTest (f w : X → ℝ) (hw : ∀ x, unitVal (w x)) {d : ℝ}
    (h : ∀ u : X → Prop, |𝔼 x, f x * bit (u x)| ≤ d) :
    |𝔼 x, f x * w x| ≤ d := by
  apply abs_le.mpr
  constructor
  · refine le_trans (abs_le.mp (h fun x => f x < 0)).1 (expect_le_expect ?_)
    intro x _
    by_cases e : f x < 0
    · rw [bit_on e, mul_one]
      nlinarith [(hw x).2]
    rw [bit_off e, mul_zero]
    exact mul_nonneg (not_lt.mp e) (hw x).1
  · refine le_trans (expect_le_expect ?_) (abs_le.mp (h fun x => 0 < f x)).2
    intro x _
    by_cases e : 0 < f x
    · rw [bit_on e, mul_one]
      nlinarith [(hw x).2]
    rw [bit_off e, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp e) (hw x).1

def rect (f : X → Y → ℝ) (d : ℝ) :=
  ∀ (u : X → Prop) (v : Y → Prop), |𝔼 x, 𝔼 y, f x y * bit (u x) * bit (v y)| ≤ d

lemma rectWeights {f : X → Y → ℝ} {d : ℝ} (h : rect f d)
    (u : X → ℝ) (v : Y → ℝ) (hu : ∀ x, unitVal (u x)) (hv : ∀ y, unitVal (v y)) :
    |𝔼 x, 𝔼 y, f x y * (u x * v y)| ≤ d := by
  simp_rw [← mul_assoc]
  rw [expect_comm]
  simp_rw [← expect_mul]
  apply linearTest _ _ hv
  intro b
  simp_rw [expect_mul, mul_right_comm (f _ _) (u _)]
  rw [expect_comm]
  simp_rw [← expect_mul]
  apply linearTest _ _ hu
  intro a
  simp_rw [expect_mul, mul_right_comm (f _ _) (bit (b _))]
  exact h a b

abbrev Pair (l : ℕ) := Fin l × Fin l

section GraphCount
variable {l : ℕ} {V : Fin l → Type} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

abbrev Draw {l : ℕ} (V : Fin l → Type) := ∀ i, V i

def separate (i j : Fin l) (F : Draw V → ℝ) :=
  ∀ q : Draw V, ∃ (u : V i → ℝ) (v : V j → ℝ),
    (∀ x, unitVal (u x)) ∧ (∀ y, unitVal (v y)) ∧
    ∀ x y, F (update (update q i x) j y) = u x * v y

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
lemma sepMul {i j : Fin l} {F G : Draw V → ℝ} (hf : separate i j F)
    (hg : separate i j G) : separate i j (fun q => F q * G q) := by
  intro q
  obtain ⟨u, v, hu, hv, h⟩ := hf q
  obtain ⟨s, t, hs, ht, g⟩ := hg q
  exact ⟨fun x => u x * s x, fun y => v y * t y, fun x => unitMul (hu x) (hs x),
    fun y => unitMul (hv y) (ht y), fun x y => by dsimp only; rw [h, g]; ring⟩

def ignores (i : Fin l) (F : Draw V → ℝ) := ∀ q x, F (update q i x) = F q

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
lemma sepOf {i j : Fin l} {F : Draw V → ℝ} (hne : i ≠ j)
    (hf : ∀ q, unitVal (F q)) (h : ignores i F ∨ ignores j F) : separate i j F := by
  intro q
  rcases h with h | h
  · refine ⟨fun _ => 1, fun y => F (update q j y), fun _ => by simp [unitVal],
      fun _ => hf _, fun x y => ?_⟩
    rw [update_comm hne, h, one_mul]
  · exact ⟨fun x => F (update q i x), fun _ => 1, fun _ => hf _,
      fun _ => by simp [unitVal], fun x y => by rw [h, mul_one]⟩

lemma sepBound {i j : Fin l} (hne : i ≠ j) {F : Draw V → ℝ} (hF : separate i j F)
    {f : V i → V j → ℝ} {d : ℝ} (h : rect f d) :
    |𝔼 q : Draw V, f (q i) (q j) * F q| ≤ d := by
  rw [resample j, expect_comm]
  have h1 : (𝔼 y : V j, 𝔼 q : Draw V, f (update q j y i) (update q j y j) * F (update q j y)) =
      𝔼 q : Draw V, 𝔼 x : V i, 𝔼 y : V j, f x y * F (update (update q i x) j y) := by
    calc
      _ = 𝔼 y : V j, 𝔼 q : Draw V, f (q i) y * F (update q j y) := by
        simp only [update_self, update_of_ne hne]
      _ = 𝔼 y : V j, 𝔼 q : Draw V, 𝔼 x : V i, f x y * F (update (update q i x) j y) := by
        apply expect_congr rfl; intro y _
        rw [resample i]
        apply expect_congr rfl; intro q _
        apply expect_congr rfl; intro x _
        rw [update_self, update_comm hne]
      _ = 𝔼 q : Draw V, 𝔼 y : V j, 𝔼 x : V i, f x y * F (update (update q i x) j y) :=
        expect_comm _ _ _
      _ = 𝔼 q : Draw V, 𝔼 x : V i, 𝔼 y : V j, f x y * F (update (update q i x) j y) :=
        expect_congr rfl fun _ _ => expect_comm _ _ _
  rw [h1]
  apply absAvg
  intro q
  obtain ⟨u, v, hu, hv, H⟩ := hF q
  simp_rw [H]
  exact rectWeights h u v hu hv

abbrev Kern {l : ℕ} (V : Fin l → Type) := ∀ e : Pair l, V e.1 → V e.2 → ℝ

def mask (f : Kern V) (s : Finset (Pair l)) (q : Draw V) :=
  ∏ e ∈ s, f e (q e.1) (q e.2)

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
lemma maskSep {f : Kern V} {s : Finset (Pair l)} {i j : Fin l} (hij : i ≠ j)
    (h : ∀ e ∈ s, e ≠ (i, j) ∧ e ≠ (j, i) ∧ ∀ x y, unitVal (f e x y)) :
    separate i j (mask f s) := by
  induction s using Finset.induction_on with
  | empty =>
    exact sepOf hij (by simp [mask, unitVal]) (Or.inl (by simp [ignores, mask]))
  | @insert e s he ih =>
    obtain ⟨ha, hb, hf⟩ := h e (mem_insert_self _ _)
    have eq : mask f (insert e s) =
        fun q => f e (q e.1) (q e.2) * mask f s q := by
      funext q
      exact prod_insert he
    rw [eq]
    apply sepMul _ (ih fun a hx => h a (mem_insert_of_mem hx))
    apply sepOf hij (fun _ => hf _ _)
    have H : (e.1 ≠ i ∧ e.2 ≠ i) ∨ (e.1 ≠ j ∧ e.2 ≠ j) := by
      obtain ⟨a, b⟩ := e
      simp only [ne_eq, Prod.mk.injEq] at ha hb
      grind
    rcases H with ⟨u, v⟩ | ⟨u, v⟩
    · left; intro q x; simp only [update_of_ne u, update_of_ne v]
    · right; intro q x; simp only [update_of_ne u, update_of_ne v]

set_option maxHeartbeats 800000 in
theorem graphCount (f : Kern V) (m : Pair l → ℝ) (F : Draw V → ℝ)
    (s : Finset (Pair l)) {d : ℝ}
    (h : ∀ e ∈ s, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ s ∧ (∀ x y, unitVal (f e x y)) ∧
      unitVal (m e) ∧ rect (fun x y => f e x y - m e) d ∧ separate e.1 e.2 F) :
    |(𝔼 q, mask f s q * F q) - (∏ e ∈ s, m e) * (𝔼 q, F q)| ≤ s.card * d := by
  induction s using Finset.induction_on with
  | empty => simp [mask]
  | @insert e s he ih =>
    obtain ⟨hne, hrev, _, hm, hr, hs⟩ := h e (mem_insert_self _ _)
    have H := ih (fun a ha => by
      obtain ⟨t, u, w⟩ := h a (mem_insert_of_mem ha)
      exact ⟨t, fun g => u (mem_insert_of_mem g), w⟩)
    have sep : separate e.1 e.2 (mask f s) := by
      refine maskSep hne fun a ha => ⟨?_, ?_, (h a (mem_insert_of_mem ha)).2.2.1⟩
      · exact fun g => he ((show a = e from g) ▸ ha)
      · exact fun g => hrev (mem_insert_of_mem (g ▸ ha))
    have A := sepBound hne (sepMul sep hs) hr
    simp only [sub_mul, expect_sub_distrib, ← mul_expect] at A
    have B := mul_le_mul_of_nonneg_left H hm.1
    rw [← abs_of_nonneg hm.1, ← abs_mul] at B
    have C := B.trans (mul_le_of_le_one_left ((abs_nonneg _).trans H)
      (by rw [abs_of_nonneg hm.1]; exact hm.2))
    rw [prod_insert he, card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm (_ * d) d]
    refine le_trans ?_ (add_le_add A C)
    refine le_trans ?_ (abs_add_le _ _)
    apply le_of_eq
    congr 1
    simp only [mask, prod_insert he, mul_assoc, mul_sub, sub_add_sub_cancel]

end GraphCount

section Blocks
variable {j k : ℕ}

abbrev Block (v : X → Fin j) (a : Fin j) := ↥(univ.filter fun x => v x = a)

lemma label {v : X → Fin j} {a} (x : Block v a) : v x = a := (mem_filter.mp x.property).2

def prob (v : X → Fin j) (a : Fin j) := (Fintype.card (Block v a) : ℝ) / Fintype.card X

lemma probNN (v : X → Fin j) (a) : 0 ≤ prob v a := by unfold prob; positivity

lemma probPos {v : X → Fin j} {a} (h : 0 < prob v a) : Nonempty (Block v a) := by
  unfold prob at h
  have hc : 0 < Fintype.card (Block v a) := by
    by_contra hc'
    push Not at hc'
    have hz : Fintype.card (Block v a) = 0 := by omega
    simp [hz] at h
  exact Fintype.card_pos_iff.mp hc

lemma restrictAvg (v : X → Fin j) (a : Fin j) (f : X → ℝ) :
    (𝔼 x, if v x = a then f x else 0) = prob v a * 𝔼 x : Block v a, f x := by
  classical
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, Fintype.expect_eq_sum_div_card]
  unfold prob Block
  rw [sum_coe_sort, Fintype.card_coe]
  rcases (univ.filter fun x => v x = a).eq_empty_or_nonempty with h | h
  · simp [h]
  have : (0 : ℝ) < (univ.filter fun x => v x = a).card := by exact_mod_cast card_pos.mpr h
  rw [div_mul_div_comm, mul_comm (Fintype.card X : ℝ), mul_div_mul_left _ _ this.ne']

lemma byBlocks (v : X → Fin j) (f : X → ℝ) :
    (𝔼 x, f x) = ∑ a, prob v a * 𝔼 x : Block v a, f x := by
  simp_rw [← restrictAvg]
  rw [← expect_sum_comm]
  simp

lemma labelsAvg (v : X → Fin j) (f : Fin j → ℝ) :
    (𝔼 x, f (v x)) = ∑ a, prob v a * f a := by
  rw [byBlocks v]
  apply sum_congr rfl
  intro a _
  simp only [label]
  cases isEmpty_or_nonempty (Block v a) with
  | inl h => simp [prob]
  | inr h => rw [Fintype.expect_const]

def matchColor (p : X × X → Fin k) (v : X → Fin j) (a b : Fin j) (c : Fin k)
    (x : Block v a) (y : Block v b) := bit (p (x, y) = c)

def freq (p : X × X → Fin k) (v : X → Fin j) (a b : Fin j) (c : Fin k) :=
  𝔼 x, 𝔼 y, matchColor p v a b c x y

lemma freqUnit (p : X × X → Fin k) (v : X → Fin j) (a b : Fin j)
    [Nonempty (Block v a)] [Nonempty (Block v b)] (c : Fin k) :
    unitVal (freq p v a b c) := avgUnit _ fun _ => avgUnit _ fun _ => unitBit _

lemma freqSum (p : X × X → Fin k) (v : X → Fin j) (a b : Fin j)
    [Nonempty (Block v a)] [Nonempty (Block v b)] :
    (∑ c : Fin k, freq p v a b c) = 1 := by
  unfold freq matchColor
  simp only [← expect_sum_comm]
  have h1 (x : Block v a) (y : Block v b) : (∑ c : Fin k, bit (p (x, y) = c)) = 1 := by
    rw [sum_eq_single (p (x, y))]
    · exact bit_on rfl
    · intro c _ hc; exact bit_off hc.symm
    · simp
  simp_rw [h1, Fintype.expect_const]

def clean (p : X × X → Fin k) (v : X → Fin j) (r : ℝ) (a b : Fin j) :=
  ∀ c, rect (fun x y => matchColor p v a b c x y - freq p v a b c) r

lemma recenter [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A → B → ℝ) (m r : ℝ) (h : rect (fun x y => f x y - m) r) :
    rect (fun x y => f x y - (𝔼 a, 𝔼 b, f a b)) (2 * r) := by
  have hm := h (fun _ => True) (fun _ => True)
  simp only [bit_on trivial, mul_one, expect_sub_distrib, Fintype.expect_const] at hm
  intro u w
  have hh := absAvg (X := A) (f := fun x => 𝔼 y : B,
    ((𝔼 a, 𝔼 b, f a b) - m) * bit (u x) * bit (w y)) (d := r) fun x =>
      absAvg fun y => by
        rw [mul_assoc, abs_mul]
        have H := unitMul (unitBit (u x)) (unitBit (w y))
        rw [abs_of_nonneg H.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) H.2).trans hm
  refine le_trans ?_ ((abs_sub _ _).trans ((add_le_add (h u w) hh).trans (by linarith)))
  rw [← expect_sub_distrib]
  apply le_of_eq
  congr 1
  apply expect_congr rfl
  intro x _
  rw [← expect_sub_distrib]
  exact expect_congr rfl fun y _ => by ring

def pairBox (a b : Fin j) (c : Fin k) : Box (Fin 2) (Fin k) Unit j :=
  (c, ![a, b], fun _ => ())

def estimate (p : X × X → Fin k) (v : X → Fin j) (a b : Fin j) (c : Fin k) :=
  mean (paint p) (observe (fun x => x.2.2) rectangle v) (c, ![a, b])

set_option maxHeartbeats 800000 in
lemma boxRect (p : X × X → Fin k) (v : X → Fin j) (a b : Fin j) (c : Fin k)
    (u : Block v a → Prop) (w : Block v b → Prop) :
    ∃ t, discrepancy (paint p) (fun x => x.2.2) rectangle v (fun _ => ()) (pairBox a b c) t =
      prob v a * (prob v b * ((𝔼 x, 𝔼 y, (matchColor p v a b c x y - estimate p v a b c) *
        bit (u x) * bit (w y)) / k)) := by
  classical
  let U (x : X) := ∃ z : Block v a, z.val = x ∧ u z
  let W (y : X) := ∃ z : Block v b, z.val = y ∧ w z
  let t : Fin 2 → X → Bool := ![fun x => decide (U x), fun y => decide (W y)]
  refine ⟨t, ?_⟩
  let g (x y : X) := (bit (p (x, y) = c) - estimate p v a b c) * bit (U x) * bit (W y)
  have eq (x y : X) (z : Fin k) :
      (if boxOf (fun x => x.2.2) rectangle v (fun _ => ()) (x, y, z) = pairBox a b c ∧
        ∀ i, t i (rectangle (x, y, z) i) then
        paint p (x, y, z) - fit (paint p) (observe (fun x => x.2.2) rectangle v) (x, y, z)
        else 0) = if v x = a then if v y = b then if z = c then g x y else 0 else 0 else 0 := by
    have hb : boxOf (fun x => x.2.2) rectangle v (fun _ => ()) (x, y, z) = pairBox a b c ↔
        z = c ∧ v x = a ∧ v y = b := by
      simp [boxOf, pairBox, funext_iff, Fin.forall_fin_two, rectangle]
    have ht : (∀ i, t i (rectangle (x, y, z) i)) ↔ U x ∧ W y := by
      simp only [Fin.forall_fin_two]
      change (decide (U x) = true ∧ decide (W y) = true) ↔ _
      simp only [decide_eq_true_eq]
    simp only [hb, ht]
    by_cases hx : v x = a
    case neg => simp [hx]
    subst a
    by_cases hy : v y = b
    case neg => simp [hy]
    subst b
    by_cases hz : z = c
    case neg => simp [hz]
    subst c
    have e : observe (fun x => x.2.2) rectangle v (x, y, z) = (z, ![v x, v y]) := by
      simp [observe, funext_iff, Fin.forall_fin_two, rectangle]
    by_cases hu : U x <;> by_cases hw : W y <;> simp [g, fit, e, estimate, paint, bit, hu, hw]
  unfold discrepancy
  rw [avgProd]
  simp only [avgProd]
  rw [show (𝔼 x : X, 𝔼 y : X, 𝔼 z : Fin k, _) =
      𝔼 x : X, 𝔼 y : X, 𝔼 z : Fin k,
        if v x = a then if v y = b then if z = c then g x y else 0 else 0 else 0 from
    expect_congr rfl fun x _ => expect_congr rfl fun y _ => expect_congr rfl fun z _ => by
      convert eq x y z]
  have A' (x y : X) : (𝔼 z : Fin k, if v x = a then if v y = b then
      if z = c then g x y else 0 else 0 else 0) =
      if v x = a then if v y = b then g x y / k else 0 else 0 := by
    split_ifs
    · rw [Fintype.expect_eq_sum_div_card]; simp
    · simp
    · simp
  have B' (x : X) : (𝔼 y, if v x = a then if v y = b then g x y / k else 0 else 0) =
      if v x = a then prob v b * 𝔼 y : Block v b, g x y / k else 0 := by
    by_cases h : v x = a
    · simp only [if_pos h]; exact restrictAvg v b (fun y => g x y / k)
    simp [h]
  simp_rw [A', B']
  rw [restrictAvg, ← mul_expect]
  have hu (x : Block v a) : U x ↔ u x := ⟨fun ⟨z, hz, h⟩ => Subtype.ext hz ▸ h, fun h => ⟨x, rfl, h⟩⟩
  have hw (y : Block v b) : W y ↔ w y := ⟨fun ⟨z, hz, h⟩ => Subtype.ext hz ▸ h, fun h => ⟨y, rfl, h⟩⟩
  simp only [g, hu, hw, matchColor, div_eq_mul_inv, ← expect_mul]

lemma reindexBound [Fintype A] [Fintype B] (u : A → B)
    (hi : Function.Injective u) (f : B → ℝ) (h : ∀ b, 0 ≤ f b) :
    (∑ a, f (u a)) ≤ ∑ b, f b := by
  classical
  rw [← sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h i

set_option maxHeartbeats 800000 in
lemma badPairs [NeZero k] {p : X × X → Fin k} {v : X → Fin j} {η r : ℝ}
    (h : pairCuts p v η) (hr : 0 < r) :
    (𝔼 x, 𝔼 y, bit (¬ clean p v (2 * r) (v x) (v y))) ≤ η * k / r := by
  classical
  obtain ⟨err, he, H⟩ := budget h
  let f (a b : Fin j) := bit (¬ clean p v (2 * r) a b)
  have eq : (𝔼 x, 𝔼 y, f (v x) (v y)) =
      ∑ a, ∑ b, prob v a * (prob v b * f a b) := by
    rw [labelsAvg v (fun a => 𝔼 y, f a (v y))]
    simp_rw [labelsAvg v (f _), mul_sum]
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  change (𝔼 x, 𝔼 y, f (v x) (v y)) ≤ _
  rw [eq, le_div_iff₀ hr, ← div_le_iff₀ hk, Finset.sum_mul, Finset.sum_div]
  let B' (z : Fin j × Fin j × Fin k) := pairBox z.1 z.2.1 z.2.2
  have inj : Function.Injective B' := by
    rintro ⟨a, b, c⟩ ⟨x, y, z⟩ h'
    simp [B', pairBox, funext_iff, Fin.forall_fin_two] at h'
    grind
  have L : (∑ a, ∑ b, ∑ c, err (pairBox a b c)) ≤ η := by
    have he' : (∑ b, err b) ≤ η := by convert he
    have G := (reindexBound B' inj err (fun i => (H i).1)).trans he'
    simpa only [Fintype.sum_prod_type, B'] using G
  refine le_trans ?_ L
  apply sum_le_sum
  intro a _
  rw [Finset.sum_mul, Finset.sum_div]
  apply sum_le_sum
  intro b _
  have hn := sum_nonneg (s := univ) fun c _ => (H (pairBox a b c)).1
  cases isEmpty_or_nonempty (Block v a) with
  | inl ha => simpa [prob, ha] using hn
  | inr ha =>
    cases isEmpty_or_nonempty (Block v b) with
    | inl hb => simpa [prob, hb] using hn
    | inr hb =>
      by_cases h' : clean p v (2 * r) a b
      · simpa [f, bit, h'] using hn
      rw [show f a b = 1 from bit_on h', mul_one]
      have bad : ¬ ∀ c, rect (fun x y => matchColor p v a b c x y - estimate p v a b c) r :=
        fun h'' => h' (fun c => recenter _ _ _ (h'' c))
      unfold rect at bad
      push Not at bad
      obtain ⟨c, u, w, hc⟩ := bad
      obtain ⟨t, ht⟩ := boxRect p v a b c u w
      have hh := (H (pairBox a b c)).2 t
      rw [ht, abs_mul, abs_mul, abs_div, abs_of_nonneg (probNN v a),
        abs_of_nonneg (probNN v b), abs_of_pos hk] at hh
      refine le_trans ?_ (hh.trans (single_le_sum (fun z _ => (H (pairBox a b z)).1)
        (mem_univ c)))
      rw [mul_assoc, mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hc.le hk.le) (probNN _ _)) (probNN _ _)

end Blocks

section GoodCells

lemma triangle [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    (f : A → B → ℝ) (g : B → C → ℝ) (h : A → C → ℝ)
    (hf : ∀ x y, unitVal (f x y)) (hg : ∀ y z, unitVal (g y z))
    (hh : ∀ x z, unitVal (h x z)) {r : ℝ} (hr : 0 ≤ r)
    (rf : rect (fun x y => f x y - (𝔼 a, 𝔼 b, f a b)) r)
    (rg : rect (fun y z => g y z - (𝔼 b, 𝔼 c, g b c)) r) :
    (𝔼 x, 𝔼 y, 𝔼 z, f x y * (g y z * h x z)) ≤
      (𝔼 x, 𝔼 y, f x y) * (𝔼 y, 𝔼 z, g y z) * (𝔼 x, 𝔼 z, h x z) + 2 * r := by
  let m := 𝔼 x, 𝔼 y, f x y
  let n := 𝔼 y, 𝔼 z, g y z
  have hm : unitVal m := avgUnit _ fun x => avgUnit _ (hf x)
  have H : (𝔼 x, 𝔼 y, 𝔼 z, (f x y - m) * (g y z * h x z)) ≤ r := by
    simp_rw [expect_comm (univ : Finset B) (univ : Finset C)]
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro z _
    simp_rw [mul_comm (g _ z)]
    exact (le_abs_self _).trans (rectWeights rf (fun x => h x z) (fun y => g y z)
      (fun x => hh x z) (fun y => hg y z))
  have G : (𝔼 x, 𝔼 y, 𝔼 z, (g y z - n) * h x z) ≤ r := by
    apply expect_le univ_nonempty
    intro x _
    simpa only [one_mul] using (le_abs_self _).trans
      (rectWeights rg (fun _ => 1) (h x) (fun _ => by simp [unitVal]) (hh x))
  simp only [sub_mul, expect_sub_distrib] at H G
  simp_rw [← mul_expect] at G
  have hH : (𝔼 x, 𝔼 y, 𝔼 z, f x y * (g y z * h x z)) -
      m * (𝔼 x, 𝔼 y, 𝔼 z, g y z * h x z) ≤ r := by
    simpa only [← mul_expect] using H
  simp only [Fintype.expect_const] at G
  change _ ≤ m * n * _ + _
  linarith only [hH, G, mul_le_mul_of_nonneg_left G hm.1, mul_le_of_le_one_left hr hm.2]

abbrev Triple (X : Type) := X × X × X
abbrev Col (k : ℕ) := Triple (Fin k)

def host {n : ℕ} (E : Edges n) (x : Triple (Fin n)) : ℝ :=
  if {x.1, x.2.1, x.2.2} ∈ E then 1 else 0

lemma hostUnit {n : ℕ} (E : Edges n) (x : Triple (Fin n)) : unitVal (host E x) := by
  unfold host; split <;> simp [unitVal]

def colors {n k : ℕ} (p : Pair n → Fin k) (x : Triple (Fin n)) : Col k :=
  (p (x.1, x.2.1), p (x.2.1, x.2.2), p (x.1, x.2.2))

def density {n k : ℕ} (E : Edges n) (p : Pair n → Fin k) (z : Col k) :=
  mean (host E) (observe (fun _ => ()) triad p) ((), ![z.1, z.2.1, z.2.2])

lemma densityUnit {n k : ℕ} (E : Edges n) (p : Pair n → Fin k) (z : Col k) :
    unitVal (density E p z) :=
  meanUnit (hostUnit E) _ _

lemma modelEq {n k : ℕ} (E : Edges n) (p : Pair n → Fin k) (x : Triple (Fin n)) :
    model (host E) p x = density E p (colors p x) := by
  unfold model fit density
  congr 1
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> rfl

def tripleAvg {j : ℕ} (v : X → Fin j) (a b c : Fin j) (F : Triple X → ℝ) :=
  𝔼 x : Block v a, 𝔼 y : Block v b, 𝔼 z : Block v c, F (x, y, z)

def mass3 {n j k : ℕ} (p : Pair n → Fin k) (v : Fin n → Fin j) (a b c : Fin j) (z : Col k) :=
  freq p v a b z.1 * freq p v b c z.2.1 * freq p v a c z.2.2

def portion {n j k : ℕ} (p : Pair n → Fin k) (v : Fin n → Fin j) (a b c : Fin j)
    (F : Triple (Fin n) → ℝ) (z : Col k) :=
  tripleAvg v a b c fun x => bit (colors p x = z) * F x

def errFn {n k : ℕ} (E : Edges n) (p : Pair n → Fin k) (G : Triple (Fin n) → ℝ) :=
  fun x => |G x - model (host E) p x|

lemma errFnUnit {n k : ℕ} (E : Edges n) (p : Pair n → Fin k) {G : Triple (Fin n) → ℝ}
    (hG : ∀ x, unitVal (G x)) (x : Triple (Fin n)) : unitVal (errFn E p G x) := by
  have hm : unitVal (model (host E) p x) := meanUnit (hostUnit E) _ _
  refine ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hG x).1, hm.2], by linarith [(hG x).2, hm.1]⟩⟩

def keep {n j k : ℕ} (E : Edges n) (p : Pair n → Fin k) (v : Fin n → Fin j)
    (G : Triple (Fin n) → ℝ) (δ τ θ : ℝ) (a b c : Fin j) (z : Col k) :=
  δ ≤ density E p z ∧ τ ≤ freq p v a b z.1 ∧ τ ≤ freq p v b c z.2.1 ∧
    τ ≤ freq p v a c z.2.2 ∧ portion p v a b c (errFn E p G) z ≤ θ * mass3 p v a b c z

lemma portionSum {n j k : ℕ} (p : Pair n → Fin k) (v : Fin n → Fin j) (a b c : Fin j) (F) :
    ∑ z, portion p v a b c F z = tripleAvg v a b c F := by
  unfold portion tripleAvg
  simp only [← expect_sum_comm, bit, ite_mul, zero_mul]
  simp

lemma tinyOnBlock {j : ℕ} {F G : Triple X → ℝ} {ξ : ℝ} (h : tiny F G ξ)
    (v : X → Fin j) (a b c : Fin j)
    (ha : 0 < prob v a) (hb : 0 < prob v b) (hc : 0 < prob v c)
    (Qab : Block v a → Block v b → Prop) (Qbc : Block v b → Block v c → Prop)
    (Qac : Block v a → Block v c → Prop) :
    |𝔼 x : Block v a, 𝔼 y : Block v b, 𝔼 z : Block v c,
      (F (x, y, z) - G (x, y, z)) * bit (Qab x y ∧ Qbc y z ∧ Qac x z)| ≤
      ξ / (prob v a * prob v b * prob v c) := by
  classical
  let P0 (u : X × X) := ∃ (x : Block v a) (y : Block v b), x.val = u.1 ∧ y.val = u.2 ∧ Qab x y
  let P1 (u : X × X) := ∃ (y : Block v b) (z : Block v c), y.val = u.1 ∧ z.val = u.2 ∧ Qbc y z
  let P2 (u : X × X) := ∃ (x : Block v a) (z : Block v c), x.val = u.1 ∧ z.val = u.2 ∧ Qac x z
  let t : Fin 3 → X × X → Bool := ![fun u => decide (P0 u), fun u => decide (P1 u), fun u => decide (P2 u)]
  have ht := h t
  rw [avgProd] at ht
  simp only [avgProd] at ht
  have heq (x y z : X) :
      (if ∀ i, t i (triad (x, y, z) i) then F (x, y, z) - G (x, y, z) else 0) =
      if v x = a then if v y = b then if v z = c then
        (F (x, y, z) - G (x, y, z)) * bit (P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z))
      else 0 else 0 else 0 := by
    have htri : (∀ i, t i (triad (x, y, z) i) = true) ↔ P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z) := by
      constructor
      · intro h'; exact ⟨of_decide_eq_true (h' 0), of_decide_eq_true (h' 1), of_decide_eq_true (h' 2)⟩
      · rintro ⟨h0, h1, h2⟩ i
        fin_cases i
        · exact decide_eq_true h0
        · exact decide_eq_true h1
        · exact decide_eq_true h2
    simp only [htri]
    by_cases hx : v x = a
    · by_cases hy : v y = b
      · by_cases hz : v z = c
        · simp only [hx, hy, hz, if_true]
          by_cases hP : P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z) <;> simp [bit, hP]
        · simp only [hx, hy, hz, if_true, if_false]
          have hnp : ¬ (P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z)) := by
            rintro ⟨_, ⟨_, z', _, rfl, _⟩, _⟩
            exact hz (label z')
          simp [hnp]
      · simp only [hx, hy, if_true, if_false]
        have hnp : ¬ (P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z)) := by
          rintro ⟨⟨_, y', _, rfl, _⟩, _⟩
          exact hy (label y')
        simp [hnp]
    · simp only [hx, if_false]
      have hnp : ¬ (P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z)) := by
        rintro ⟨⟨x', _, rfl, _⟩, _⟩
        exact hx (label x')
      simp [hnp]
  have hrhs : (𝔼 x : X, 𝔼 y : X, 𝔼 z : X,
      if ∀ i, t i (triad (x, y, z) i) then F (x, y, z) - G (x, y, z) else 0) =
      prob v a * prob v b * prob v c *
      𝔼 x : Block v a, 𝔼 y : Block v b, 𝔼 z : Block v c,
        (F (x, y, z) - G (x, y, z)) * bit (Qab x y ∧ Qbc y z ∧ Qac x z) := by
    have hstep1 : ∀ x y : X, (𝔼 z : X, if v x = a then if v y = b then if v z = c then
        (F (x, y, z) - G (x, y, z)) * bit (P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z))
        else 0 else 0 else 0) =
        if v x = a then if v y = b then prob v c * 𝔼 z : Block v c,
          (F (x, y, z) - G (x, y, z)) * bit (P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z))
        else 0 else 0 := by
      intro x y
      by_cases hx : v x = a
      · by_cases hy : v y = b
        · simp only [hx, hy, if_true]
          exact restrictAvg v c _
        · simp [hx, hy]
      · simp [hx]
    have hstep2 : ∀ x : X, (𝔼 y : X, if v x = a then if v y = b then prob v c * 𝔼 z : Block v c,
        (F (x, y, z) - G (x, y, z)) * bit (P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z))
        else 0 else 0) =
        if v x = a then prob v b * (prob v c * 𝔼 y : Block v b, 𝔼 z : Block v c,
          (F (x, y, z) - G (x, y, z)) * bit (P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z))) else 0 := by
      intro x
      by_cases hx : v x = a
      · simp only [hx, if_true]
        rw [restrictAvg v b, ← mul_expect]
      · simp [hx]
    calc
      _ = 𝔼 x : X, 𝔼 y : X, 𝔼 z : X, if v x = a then if v y = b then if v z = c then
            (F (x, y, z) - G (x, y, z)) * bit (P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z))
            else 0 else 0 else 0 :=
          expect_congr rfl fun x _ => expect_congr rfl fun y _ => expect_congr rfl fun z _ => heq x y z
      _ = 𝔼 x : X, if v x = a then prob v b * (prob v c * 𝔼 y : Block v b, 𝔼 z : Block v c,
            (F (x, y, z) - G (x, y, z)) * bit (P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z))) else 0 := by
          simp_rw [hstep1, hstep2]
      _ = prob v a * (prob v b * (prob v c * 𝔼 x : Block v a, 𝔼 y : Block v b, 𝔼 z : Block v c,
            (F (x, y, z) - G (x, y, z)) * bit (P0 (x, y) ∧ P1 (y, z) ∧ P2 (x, z)))) := by
          rw [restrictAvg v a, ← mul_expect, ← mul_expect]
      _ = prob v a * prob v b * prob v c *
            𝔼 x : Block v a, 𝔼 y : Block v b, 𝔼 z : Block v c,
              (F (x, y, z) - G (x, y, z)) * bit (Qab x y ∧ Qbc y z ∧ Qac x z) := by
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          apply expect_congr rfl; intro x _
          apply expect_congr rfl; intro y _
          apply expect_congr rfl; intro z _
          have h0 : P0 (x.val, y.val) ↔ Qab x y :=
            ⟨fun ⟨x', y', hx', hy', hq⟩ => (Subtype.ext hx') ▸ (Subtype.ext hy') ▸ hq,
              fun hq => ⟨x, y, rfl, rfl, hq⟩⟩
          have h1 : P1 (y.val, z.val) ↔ Qbc y z :=
            ⟨fun ⟨y', z', hy', hz', hq⟩ => (Subtype.ext hy') ▸ (Subtype.ext hz') ▸ hq,
              fun hq => ⟨y, z, rfl, rfl, hq⟩⟩
          have h2 : P2 (x.val, z.val) ↔ Qac x z :=
            ⟨fun ⟨x', z', hx', hz', hq⟩ => (Subtype.ext hx') ▸ (Subtype.ext hz') ▸ hq,
              fun hq => ⟨x, z, rfl, rfl, hq⟩⟩
          simp only [h0, h1, h2]
  rw [hrhs, abs_mul] at ht
  have hpos : 0 < prob v a * prob v b * prob v c := by positivity
  rw [abs_of_pos hpos] at ht
  exact (le_div_iff₀' hpos).mpr ht

end GoodCells

end
end Reg
end Quarter


/-! Uniform density cross-block lower bound and random selection of clean regular blocks. -/

namespace Quarter
namespace Reg

open Finset Function OMA.S_arxiv_2305_11749
open scoped BigOperators

noncomputable section

variable {n b t : ℕ}

lemma groupRows {A B : Type} [Fintype A] [Fintype B]
    (f : (A × B) → (A × B) → (A × B) → ℝ) :
    (𝔼 i : A, 𝔼 j : A, 𝔼 k : A, 𝔼 x : B, 𝔼 y : B, 𝔼 z : B, f (i, x) (j, y) (k, z)) =
      𝔼 u : A × B, 𝔼 v : A × B, 𝔼 w : A × B, f u v w := by
  simp_rw [avgProd]
  calc
    _ = 𝔼 i : A, 𝔼 j : A, 𝔼 x : B, 𝔼 k : A, 𝔼 y : B, 𝔼 z : B, f (i, x) (j, y) (k, z) :=
      expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => expect_comm _ _ _
    _ = 𝔼 i : A, 𝔼 x : B, 𝔼 j : A, 𝔼 k : A, 𝔼 y : B, 𝔼 z : B, f (i, x) (j, y) (k, z) :=
      expect_congr rfl fun _ _ => expect_comm _ _ _
    _ = 𝔼 i : A, 𝔼 x : B, 𝔼 j : A, 𝔼 y : B, 𝔼 k : A, 𝔼 z : B, f (i, x) (j, y) (k, z) :=
      expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
        expect_comm _ _ _

lemma sampleOne {I : Type} [DecidableEq I] [Fintype I] {W : I → Type}
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] (i : I) (f : W i → ℝ) :
    (𝔼 q : ∀ r, W r, f (q i)) = 𝔼 a : W i, f a := by
  rw [resample i]
  simp

lemma sampleTwo {I : Type} [DecidableEq I] [Fintype I] {W : I → Type}
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {i j : I} (hij : i ≠ j)
    (f : W i → W j → ℝ) :
    (𝔼 q : ∀ r, W r, f (q i) (q j)) = 𝔼 a : W i, 𝔼 b : W j, f a b := by
  rw [resample j, expect_comm]
  calc
    _ = 𝔼 b : W j, 𝔼 q : ∀ r, W r, f (q i) b := by
      apply expect_congr rfl; intro b _
      simp only [update_self, update_of_ne hij]
    _ = 𝔼 b : W j, 𝔼 a : W i, f a b :=
      expect_congr rfl fun b _ => sampleOne i (fun a => f a b)
    _ = 𝔼 a : W i, 𝔼 b : W j, f a b := expect_comm _ _ _

lemma sampleThree {I : Type} [DecidableEq I] [Fintype I] {W : I → Type}
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {i j k : I}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : W i → W j → W k → ℝ) :
    (𝔼 q : ∀ r, W r, f (q i) (q j) (q k)) = 𝔼 a : W i, 𝔼 b : W j, 𝔼 c : W k, f a b c := by
  rw [resample k, expect_comm]
  calc
    _ = 𝔼 c : W k, 𝔼 q : ∀ r, W r, f (q i) (q j) c := by
      apply expect_congr rfl; intro c _
      simp only [update_self, update_of_ne hik, update_of_ne hjk]
    _ = 𝔼 c : W k, 𝔼 a : W i, 𝔼 b : W j, f a b c :=
      expect_congr rfl fun c _ => sampleTwo hij (fun a b => f a b c)
    _ = 𝔼 a : W i, 𝔼 c : W k, 𝔼 b : W j, f a b c := expect_comm _ _ _
    _ = 𝔼 a : W i, 𝔼 b : W j, 𝔼 c : W k, f a b c :=
      expect_congr rfl fun _ _ => expect_comm _ _ _

lemma distinctMean [NeZero b] (F : Fin b → Fin b → Fin b → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hdist : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → M ≤ F i j k)
    (hnn : ∀ i j k, 0 ≤ F i j k) :
    M * (1 - 3 / (b : ℝ)) ≤ 𝔼 i : Fin b, 𝔼 j : Fin b, 𝔼 k : Fin b, F i j k := by
  have hpt (i j k : Fin b) :
      M * (1 - bit (i = j) - bit (i = k) - bit (j = k)) ≤ F i j k := by
    by_cases h1 : i = j
    · have hb : 1 - bit (i = j) - bit (i = k) - bit (j = k) ≤ 0 := by
        rw [bit_on h1]; linarith [(unitBit (i = k)).1, (unitBit (j = k)).1]
      exact (mul_nonpos_of_nonneg_of_nonpos hM hb).trans (hnn i j k)
    by_cases h2 : i = k
    · have hb : 1 - bit (i = j) - bit (i = k) - bit (j = k) ≤ 0 := by
        rw [bit_on h2]; linarith [(unitBit (i = j)).1, (unitBit (j = k)).1]
      exact (mul_nonpos_of_nonneg_of_nonpos hM hb).trans (hnn i j k)
    by_cases h3 : j = k
    · have hb : 1 - bit (i = j) - bit (i = k) - bit (j = k) ≤ 0 := by
        rw [bit_on h3]; linarith [(unitBit (i = j)).1, (unitBit (i = k)).1]
      exact (mul_nonpos_of_nonneg_of_nonpos hM hb).trans (hnn i j k)
    rw [bit_off h1, bit_off h2, bit_off h3]
    simpa using hdist i j k h1 h2 h3
  have heq_diag (x : Fin b) : (𝔼 y : Fin b, bit (x = y)) = 1 / (b : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card, sum_eq_single x]
    · simp [bit]
    · intro y _ hy; exact bit_off hy.symm
    · simp
  have hsum := expect_le_expect (s := (univ : Finset (Fin b))) fun i _ =>
    expect_le_expect (s := (univ : Finset (Fin b))) fun j _ =>
      expect_le_expect (s := (univ : Finset (Fin b))) fun k _ => hpt i j k
  simp only [← mul_expect, expect_sub_distrib, Fintype.expect_const, heq_diag] at hsum
  simp only [div_eq_mul_inv] at hsum ⊢
  linarith

set_option maxHeartbeats 600000 in
lemma orderedEdges {A : Type} [Fintype A] (f : A ↪ Fin n) (E : Edges n)
    (hu : IsTripleSystem E) :
    6 * ((E.filter (· ⊆ univ.image f)).card : ℝ) ≤
      ∑ x, ∑ y, ∑ z, host E (f x, f y, f z) := by
  classical
  let T := E.filter fun e => e ⊆ univ.image f
  let S := (univ : Finset (A × A × A)).filter fun z => {f z.1, f z.2.1, f z.2.2} ∈ E
  let F (z : A × A × A) := ({f z.1, f z.2.1, f z.2.2} : Finset _)
  have H (e) (he : e ∈ T) : 6 ≤ (S.filter fun z => F z = e).card := by
    obtain ⟨hE, hf⟩ := mem_filter.mp he
    let g := (Fintype.equivFinOfCardEq (show Fintype.card ↥e = 3 by
      rw [Fintype.card_coe, hu e hE])).symm
    have ex (i : Fin 3) := mem_image.mp (hf (g i).property)
    choose a _ ha using ex
    have hi : Injective a := fun i j h => g.injective (Subtype.ext
      ((ha i).symm.trans ((congrArg f h).trans (ha j))))
    let r (p : Equiv.Perm (Fin 3)) := (a (p 0), a (p 1), a (p 2))
    have hr (p) : F (r p) = e := by
      ext x
      simp only [F, r, ha, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl) <;> exact Subtype.property _
      · intro hx
        obtain ⟨i, hi'⟩ := (p.trans g).surjective ⟨x, hx⟩
        have eq : (g (p i)).val = x := congrArg Subtype.val hi'
        fin_cases i <;>
          first | exact Or.inl eq.symm | exact Or.inr (Or.inl eq.symm) | exact Or.inr (Or.inr eq.symm)
    have inj : Injective r := by
      intro p q eq
      simp only [r, Prod.mk.injEq, hi.eq_iff] at eq
      apply Equiv.ext; intro i
      fin_cases i <;> first | exact eq.1 | exact eq.2.1 | exact eq.2.2
    have sub : univ.image r ⊆ S.filter fun z => F z = e := by
      intro z hz
      obtain ⟨p, _, rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, show F (r p) ∈ E by rw [hr]; exact hE⟩,
        hr p⟩
    have hh := card_le_card sub
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_perm, Fintype.card_fin] at hh
    exact hh
  have hh := sum_le_sum H
  rw [sum_const, smul_eq_mul] at hh
  have hcard : T.card * 6 ≤ S.card := by
    refine hh.trans ?_
    have he : (∑ e, (S.filter fun z => F z = e).card) = S.card :=
      (card_eq_sum_card_fiberwise (f := F) (s := S) (t := univ) (fun _ _ => mem_univ _)).symm
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => Nat.zero_le _)).trans he.le
  have eq : (S.card : ℝ) = ∑ x, ∑ y, ∑ z, host E (f x, f y, f z) := by
    unfold S
    rw [← sum_boole, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, host]
  rw [← eq, mul_comm]
  exact_mod_cast hcard

lemma uniformDraw [NeZero b] [NeZero t] {E : Edges n} (hu : IsTripleSystem E)
    {p μ γ : ℝ} (hp : unitVal (p - γ)) (hd : UniformlyDense E p μ)
    (hb : 3 ≤ (b : ℝ)) (hμ : μ * (n : ℝ) ^ 3 ≤ γ * ((b * t).choose 3 : ℝ))
    (f : Fin b × Fin t ↪ Fin n) :
    p - γ - 6 / (b : ℝ) ≤
      𝔼 i, 𝔼 j, 𝔼 k, 𝔼 x, 𝔼 y, 𝔼 z, host E (f (i, x), f (j, y), f (k, z)) := by
  let U := univ.image f
  have hc : U.card = b * t := by simp [U, card_image_of_injective _ f.injective]
  have h2 : (b : ℝ) ≤ U.card := by
    rw [hc]; exact_mod_cast Nat.le_mul_of_pos_right b (NeZero.pos t)
  have hn : (3 : ℝ) ≤ U.card := hb.trans h2
  have hn' : 3 ≤ U.card := by exact_mod_cast hn
  have H0 : p * (U.card.choose 3 : ℝ) - μ * (n : ℝ) ^ 3 ≤ ((E.filter (· ⊆ U)).card : ℝ) := hd U
  have H : (p - γ) * (U.card.choose 3 : ℝ) ≤ ((E.filter (· ⊆ U)).card : ℝ) := by
    rw [hc] at *
    linarith
  have L := Nat.pow_le_choose (α := ℝ) 3 U.card
  rw [Nat.cast_sub (by omega : 3 ≤ U.card + 1)] at L
  norm_num [Nat.factorial] at L
  have A := orderedEdges f E hu
  rw [groupRows (fun x y z => host E (f x, f y, f z))]
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, Fintype.card_prod,
    Fintype.card_fin, ← hc]
  have h0 : 0 < (U.card : ℝ) := by linarith
  have hb' : 0 < (b : ℝ) := by linarith
  rw [le_div_iff₀ h0, le_div_iff₀ h0, le_div_iff₀ h0]
  have hh : 6 * (U.card : ℝ) ^ 2 ≤ 6 / (b : ℝ) * (U.card : ℝ) ^ 3 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb']
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (U.card : ℝ))]
  linarith only [A, H, hh, mul_le_mul_of_nonneg_left L hp.1,
    mul_le_mul_of_nonneg_right hp.2 (sq_nonneg (U.card : ℝ)),
    mul_nonneg hp.1 (show 0 ≤ 12 * (U.card : ℝ) - 8 by linarith)]

lemma equalSamples {A : Type} [Fintype A] [Nonempty A] (h : t ≤ Fintype.card A) :
    ∃ g : A → Fin t ↪ A, ∀ i (f : A → ℝ), (𝔼 x, f (g x i)) = 𝔼 x, f x := by
  let _ : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  let e := Fintype.equivFin A
  refine ⟨fun x => (Fin.castLEEmb h).trans ((Equiv.addLeft (e x)).trans e.symm).toEmbedding,
    fun i f => ?_⟩
  exact Fintype.expect_equiv ((e.trans (Equiv.addRight (Fin.castLE h i))).trans e.symm)
    _ _ (fun _ => rfl)

set_option maxHeartbeats 1000000 in
theorem uniformCut [NeZero b] [NeZero t] {V : Fin b → Type}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    {E : Edges n} (hu : IsTripleSystem E)
    {p μ γ d : ℝ} (hp : unitVal (p - γ)) (hd : UniformlyDense E p μ)
    (hb : 3 ≤ (b : ℝ)) (hμ : μ * (n : ℝ) ^ 3 ≤ γ * ((b * t).choose 3 : ℝ))
    (hgap : d + 9 / (b : ℝ) < p - γ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (f : ∀ i, V i → Fin n) (hf : ∀ i, Injective (f i))
    (hs : ∀ i j x y, f i x = f j y → i = j)
    (hc : ∀ i, t ≤ Fintype.card (V i))
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (𝔼 x, 𝔼 y, 𝔼 z, host E (f i x, f j y, f k z)) ≤ d) : False := by
  choose g hg using fun i => equalSamples (hc i)
  let r (q : Draw V) (x : Fin b × Fin t) := f x.1 (g x.1 (q x.1) x.2)
  have hi (q) : Injective (r q) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    have e : i = j := hs _ _ _ _ he
    subst j
    exact Prod.ext rfl ((g i (q i)).injective (hf i he))
  let H (i j k : Fin b) := 𝔼 q, 𝔼 x, 𝔼 y, 𝔼 z,
    host E (r q (i, x), r q (j, y), r q (k, z))
  have lower : p - γ - 6 / (b : ℝ) ≤ 𝔼 i, 𝔼 j, 𝔼 k, H i j k := by
    have L := le_expect (univ_nonempty (α := Draw V)) fun q _ =>
      uniformDraw hu hp hd hb hμ ⟨r q, hi q⟩
    rw [expect_comm] at L
    refine L.trans (le_of_eq ?_)
    apply expect_congr rfl
    intro i _
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  have D (i j k : Fin b) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : H i j k ≤ d := by
    unfold H
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro x _
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro y _
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro z _
    rw [sampleThree hij hik hjk (fun a b' c =>
      host E (f i (g i a x), f j (g j b' y), f k (g k c z)))]
    refine le_trans (le_of_eq ?_) (h _ _ _ hij hik hjk)
    rw [← hg i x (fun a => 𝔼 b', 𝔼 c, host E (f i a, f j b', f k c))]
    apply expect_congr rfl
    intro a _
    rw [← hg j y (fun b' => 𝔼 c, host E (f i (g i a x), f j b', f k c))]
    exact expect_congr rfl fun b' _ => hg k z (fun c =>
      host E (f i (g i a x), f j (g j b' y), f k c))
  have L := distinctMean (fun i j k => 1 - H i j k) (1 - d) (by linarith)
    (fun i j k a b' c => sub_le_sub_left (D i j k a b' c) 1)
    (fun i j k => sub_nonneg.mpr (by
      unfold H
      iterate 4
        apply expect_le univ_nonempty
        intro _ _
      exact (hostUnit E _).2))
  simp only [expect_sub_distrib, Fintype.expect_const] at L
  have hb0 : 0 < (b : ℝ) := by linarith
  have h1 : (1 - d) * (1 - 3 / (b : ℝ)) ≥ 1 - d - 3 / (b : ℝ) := by
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 3 by norm_num) hb0.le]
  simp only [div_eq_mul_inv] at L lower hgap h1
  linarith

def equipartition (b₀ n : ℕ) [NeZero b₀] : Fin n → Fin b₀ :=
  fun x => ⟨x.val % b₀, Nat.mod_lt x.val (NeZero.pos b₀)⟩

lemma equipartition_prob {b₀ n j : ℕ} [NeZero b₀] (hn : b₀ ≤ n)
    {v : Fin n → Fin j} (href : refines (equipartition b₀ n) v) (a : Fin j) :
    prob v a ≤ 2 / (b₀ : ℝ) := by
  classical
  obtain ⟨r, hr⟩ := href
  have hsub : (univ.filter fun x : Fin n => v x = a) ⊆
      univ.filter fun x : Fin n => equipartition b₀ n x = r a := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, by rw [← hr x, (mem_filter.mp hx).2]⟩
  have hcard : (univ.filter fun x : Fin n => equipartition b₀ n x = r a).card ≤ n / b₀ + 1 := by
    have hinj : Set.InjOn (fun x : Fin n => x.val / b₀)
        ↑(univ.filter fun x : Fin n => equipartition b₀ n x = r a) := by
      intro x hx y hy hxy
      have hx' : x.val % b₀ = (r a).val := congrArg Fin.val (mem_filter.mp hx).2
      have hy' : y.val % b₀ = (r a).val := congrArg Fin.val (mem_filter.mp hy).2
      apply Fin.ext
      dsimp only at hxy
      rw [← Nat.div_add_mod x.val b₀, ← Nat.div_add_mod y.val b₀, hxy, hx', hy']
    have himg : (univ.filter fun x : Fin n => equipartition b₀ n x = r a).image
        (fun x : Fin n => x.val / b₀) ⊆ Finset.range (n / b₀ + 1) := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le))
    calc
      _ = ((univ.filter fun x : Fin n => equipartition b₀ n x = r a).image
            (fun x : Fin n => x.val / b₀)).card := (card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (n / b₀ + 1)).card := card_le_card himg
      _ = n / b₀ + 1 := card_range _
  have hle : Fintype.card (Block v a) ≤ n / b₀ + 1 := by
    rw [Fintype.card_coe]
    exact (card_le_card hsub).trans hcard
  have hdiv : 1 ≤ n / b₀ := (Nat.le_div_iff_mul_le (NeZero.pos b₀)).mpr (by omega)
  have hmul : (n / b₀ + 1) * b₀ ≤ 2 * n := by
    have h1 : (n / b₀) * b₀ ≤ n := Nat.div_mul_le_self n b₀
    nlinarith
  have hb0 : 0 < (b₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos b₀)
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (NeZero.pos b₀) hn)
  unfold prob
  rw [Fintype.card_fin, div_le_div_iff₀ hn0 hb0]
  have hle' : (Fintype.card (Block v a) : ℝ) ≤ (n / b₀ + 1 : ℕ) := by exact_mod_cast hle
  have hmul' : ((n / b₀ + 1 : ℕ) : ℝ) * (b₀ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hmul
  nlinarith

lemma tripleAvg_expect {X : Type} [Fintype X] {j : ℕ} [Nonempty X] (v : X → Fin j) (F : Triple X → ℝ) :
    (𝔼 x : X, 𝔼 y : X, 𝔼 z : X, tripleAvg v (v x) (v y) (v z) F) =
      𝔼 x : X, 𝔼 y : X, 𝔼 z : X, F (x, y, z) := by
  rw [labelsAvg v (fun a => 𝔼 y : X, 𝔼 z : X, tripleAvg v a (v y) (v z) F)]
  have h1 : ∀ a : Fin j, (𝔼 y : X, 𝔼 z : X, tripleAvg v a (v y) (v z) F) =
      ∑ b : Fin j, prob v b * ∑ c : Fin j, prob v c * tripleAvg v a b c F := by
    intro a
    rw [labelsAvg v (fun b => 𝔼 z : X, tripleAvg v a b (v z) F)]
    exact sum_congr rfl fun b _ => by rw [labelsAvg v (fun c => tripleAvg v a b c F)]
  simp_rw [h1]
  rw [byBlocks v (fun x => 𝔼 y : X, 𝔼 z : X, F (x, y, z))]
  apply sum_congr rfl; intro a _
  congr 1
  simp_rw [byBlocks v (fun y => 𝔼 z : X, F (_, y, z))]
  rw [expect_sum_comm]
  apply sum_congr rfl; intro b _
  rw [← mul_expect]
  congr 1
  simp_rw [byBlocks v (fun z => F (_, _, z))]
  simp_rw [expect_sum_comm]
  apply sum_congr rfl; intro c _
  simp_rw [← mul_expect]
  rfl

set_option maxHeartbeats 800000 in
theorem selectGoodBlocks {R k j : ℕ} [NeZero k] (hR : 1 ≤ R)
    {b₀ : ℕ} [NeZero b₀] (hn : b₀ ≤ n) (hb₀ : 16 * R ^ 2 ≤ b₀)
    {H : Edges n} {p : Pair n → Fin k} {v : Fin n → Fin j} {G : Triple (Fin n) → ℝ}
    (href : refines (equipartition b₀ n) v)
    {η r δ_L1 δ_tri α : ℝ}
    (hα : α = 1 / (8 * (R : ℝ)))
    (hr : 0 < r) (hη : 8 * (R : ℝ) ^ 2 * η * k ≤ r)
    (hδt : 0 < δ_tri) (hδL : 8 * (R : ℝ) ^ 3 * δ_L1 ≤ δ_tri)
    (hpc : pairCuts p v η)
    (herr : (𝔼 x, errFn H p G x) ≤ δ_L1) :
    ∃ a : Fin R ↪ Fin j,
      (∀ i, α / (j : ℝ) ≤ prob v (a i)) ∧
      (∀ i i', i ≠ i' → clean p v (2 * r) (a i) (a i')) ∧
      (∀ i i' i'', i ≠ i' → i ≠ i'' → i' ≠ i'' →
        tripleAvg v (a i) (a i') (a i'') (errFn H p G) ≤ δ_tri) := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le (NeZero.pos b₀) hn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hj_pos : 0 < j := lt_of_le_of_lt (Nat.zero_le _) (v ⟨0, hn_pos⟩).isLt
  have hj_r : 0 < (j : ℝ) := Nat.cast_pos.mpr hj_pos
  have hR_r : 0 < (R : ℝ) := by exact_mod_cast hR
  have hb₀_r : 0 < (b₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos b₀)
  let bad1 (x : Fin R → Fin n) : ℝ :=
    ∑ i : Fin R, ∑ i' : Fin R, if i ≠ i' then bit (v (x i) = v (x i')) else 0
  let bad2 (x : Fin R → Fin n) : ℝ :=
    ∑ i : Fin R, bit (prob v (v (x i)) < α / (j : ℝ))
  let bad3 (x : Fin R → Fin n) : ℝ :=
    ∑ i : Fin R, ∑ i' : Fin R, if i ≠ i' then bit (¬ clean p v (2 * r) (v (x i)) (v (x i'))) else 0
  let bad4 (x : Fin R → Fin n) : ℝ :=
    ∑ i : Fin R, ∑ i' : Fin R, ∑ i'' : Fin R,
      if i ≠ i' ∧ i ≠ i'' ∧ i' ≠ i'' then
        bit (δ_tri < tripleAvg v (v (x i)) (v (x i')) (v (x i'')) (errFn H p G))
      else 0
  have hb1 : (𝔼 x, bad1 x) ≤ 1 / 8 := by
    unfold bad1
    simp_rw [expect_sum_comm]
    have hpair (i i' : Fin R) :
        (𝔼 x : Fin R → Fin n, if i ≠ i' then bit (v (x i) = v (x i')) else 0) ≤ 2 / (b₀ : ℝ) := by
      by_cases hne : i ≠ i'
      · simp only [if_pos hne]
        rw [sampleTwo (W := fun _ => Fin n) hne (fun u w => bit (v u = v w))]
        rw [labelsAvg v (fun a => 𝔼 w, bit (a = v w))]
        have hstep (a : Fin j) : prob v a * (𝔼 w : Fin n, bit (a = v w)) ≤
            prob v a * (2 / (b₀ : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (probNN v a)
          rw [labelsAvg v (fun b => bit (a = b))]
          calc
            _ = prob v a := by
              rw [sum_eq_single a]
              · simp [bit]
              · intro b _ hb; simp [bit, hb.symm]
              · simp
            _ ≤ 2 / (b₀ : ℝ) := equipartition_prob hn href a
        calc
          _ ≤ ∑ a : Fin j, prob v a * (2 / (b₀ : ℝ)) := sum_le_sum fun a _ => hstep a
          _ = (∑ a : Fin j, prob v a) * (2 / (b₀ : ℝ)) := (sum_mul ..).symm
          _ = 1 * (2 / (b₀ : ℝ)) := by
            congr 1
            have := labelsAvg v (fun _ : Fin j => (1 : ℝ))
            simpa [Fintype.expect_const] using this.symm
          _ = 2 / (b₀ : ℝ) := one_mul _
      · simp only [if_neg hne, Fintype.expect_const]; positivity
    calc
      _ ≤ ∑ _i : Fin R, ∑ _i' : Fin R, (2 / (b₀ : ℝ)) :=
        sum_le_sum fun i _ => sum_le_sum fun i' _ => hpair i i'
      _ = (R : ℝ) ^ 2 * (2 / (b₀ : ℝ)) := by simp [sq, mul_assoc]
      _ ≤ 1 / 8 := by
        rw [mul_div_assoc', div_le_div_iff₀ hb₀_r (by norm_num : (0 : ℝ) < 8)]
        have hb₀' : 16 * (R : ℝ) ^ 2 ≤ (b₀ : ℝ) := by exact_mod_cast hb₀
        linarith
  have hb2 : (𝔼 x, bad2 x) ≤ 1 / 8 := by
    unfold bad2
    rw [expect_sum_comm]
    have hone (i : Fin R) : (𝔼 x : Fin R → Fin n, bit (prob v (v (x i)) < α / (j : ℝ))) ≤ α := by
      rw [sampleOne (W := fun _ => Fin n) i (fun u => bit (prob v (v u) < α / (j : ℝ)))]
      rw [labelsAvg v (fun a => bit (prob v a < α / (j : ℝ)))]
      calc
        _ ≤ ∑ _a : Fin j, (α / (j : ℝ)) := by
          apply sum_le_sum; intro a _
          by_cases hlt : prob v a < α / (j : ℝ)
          · rw [bit_on hlt, mul_one]; exact hlt.le
          · rw [bit_off hlt, mul_zero]; rw [hα]; positivity
        _ = α := by simp [mul_div_cancel₀ _ hj_r.ne']
    calc
      _ ≤ ∑ _i : Fin R, α := sum_le_sum fun i _ => hone i
      _ = (R : ℝ) * α := by simp
      _ = 1 / 8 := by rw [hα]; field_simp
  have hb3 : (𝔼 x, bad3 x) ≤ 1 / 8 := by
    unfold bad3
    simp_rw [expect_sum_comm]
    have hpair (i i' : Fin R) :
        (𝔼 x : Fin R → Fin n, if i ≠ i' then bit (¬ clean p v (2 * r) (v (x i)) (v (x i'))) else 0) ≤
          η * k / r := by
      by_cases hne : i ≠ i'
      · simp only [if_pos hne]
        rw [sampleTwo (W := fun _ => Fin n) hne (fun u w => bit (¬ clean p v (2 * r) (v u) (v w)))]
        exact badPairs hpc hr
      · simp only [if_neg hne, Fintype.expect_const]
        have hnn : 0 ≤ η * k / r := by
          have := badPairs hpc hr
          exact (expect_nonneg fun _ _ => expect_nonneg fun _ _ => (unitBit _).1).trans this
        exact hnn
    calc
      _ ≤ ∑ _i : Fin R, ∑ _i' : Fin R, (η * k / r) :=
        sum_le_sum fun i _ => sum_le_sum fun i' _ => hpair i i'
      _ = (R : ℝ) ^ 2 * (η * k / r) := by simp [sq, mul_assoc]
      _ ≤ 1 / 8 := by
        rw [mul_div_assoc', div_le_div_iff₀ hr (by norm_num : (0 : ℝ) < 8)]
        linarith
  have hb4 : (𝔼 x, bad4 x) ≤ 1 / 8 := by
    unfold bad4
    simp_rw [expect_sum_comm]
    have htri (i i' i'' : Fin R) :
        (𝔼 x : Fin R → Fin n, if i ≠ i' ∧ i ≠ i'' ∧ i' ≠ i'' then
          bit (δ_tri < tripleAvg v (v (x i)) (v (x i')) (v (x i'')) (errFn H p G)) else 0) ≤
          δ_L1 / δ_tri := by
      by_cases hne : i ≠ i' ∧ i ≠ i'' ∧ i' ≠ i''
      · simp only [if_pos hne]
        rw [sampleThree (W := fun _ => Fin n) hne.1 hne.2.1 hne.2.2
          (fun u w z => bit (δ_tri < tripleAvg v (v u) (v w) (v z) (errFn H p G)))]
        have hmarkov (u w z : Fin n) :
            bit (δ_tri < tripleAvg v (v u) (v w) (v z) (errFn H p G)) ≤
              tripleAvg v (v u) (v w) (v z) (errFn H p G) / δ_tri := by
          by_cases hlt : δ_tri < tripleAvg v (v u) (v w) (v z) (errFn H p G)
          · rw [bit_on hlt]; exact (one_le_div hδt).mpr hlt.le
          · rw [bit_off hlt]
            apply div_nonneg _ hδt.le
            unfold tripleAvg errFn
            exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _
        calc
          _ ≤ 𝔼 u, 𝔼 w, 𝔼 z, (tripleAvg v (v u) (v w) (v z) (errFn H p G) / δ_tri) :=
            expect_le_expect fun u _ => expect_le_expect fun w _ => expect_le_expect fun z _ => hmarkov u w z
          _ = (𝔼 u, 𝔼 w, 𝔼 z, tripleAvg v (v u) (v w) (v z) (errFn H p G)) / δ_tri := by
            simp_rw [expect_div]
          _ = (𝔼 u, 𝔼 w, 𝔼 z, errFn H p G (u, w, z)) / δ_tri := by rw [tripleAvg_expect]
          _ = (𝔼 u : Triple (Fin n), errFn H p G u) / δ_tri := by simp_rw [avgProd]
          _ ≤ δ_L1 / δ_tri := div_le_div_of_nonneg_right herr hδt.le
      · simp only [if_neg hne, Fintype.expect_const]
        have hnn : 0 ≤ δ_L1 :=
          (expect_nonneg fun _ _ => abs_nonneg _).trans herr
        exact div_nonneg hnn hδt.le
    calc
      _ ≤ ∑ _i : Fin R, ∑ _i' : Fin R, ∑ _i'' : Fin R, (δ_L1 / δ_tri) :=
        sum_le_sum fun i _ => sum_le_sum fun i' _ => sum_le_sum fun i'' _ => htri i i' i''
      _ = (R : ℝ) ^ 3 * (δ_L1 / δ_tri) := by simp [pow_succ, mul_assoc]
      _ ≤ 1 / 8 := by
        rw [mul_div_assoc', div_le_div_iff₀ hδt (by norm_num : (0 : ℝ) < 8)]
        linarith
  have htot : (𝔼 x, (bad1 x + bad2 x + bad3 x + bad4 x)) < 1 := by
    rw [expect_add_distrib, expect_add_distrib, expect_add_distrib]
    linarith
  obtain ⟨x, _, hx⟩ := exists_lt_of_expect_lt univ_nonempty htot
  have hnn1 : 0 ≤ bad1 x := sum_nonneg fun i _ => sum_nonneg fun i' _ => by
    split_ifs <;> [exact (unitBit _).1; exact le_rfl]
  have hnn2 : 0 ≤ bad2 x := sum_nonneg fun i _ => (unitBit _).1
  have hnn3 : 0 ≤ bad3 x := sum_nonneg fun i _ => sum_nonneg fun i' _ => by
    split_ifs <;> [exact (unitBit _).1; exact le_rfl]
  have hnn4 : 0 ≤ bad4 x := sum_nonneg fun i _ => sum_nonneg fun i' _ => sum_nonneg fun i'' _ => by
    split_ifs <;> [exact (unitBit _).1; exact le_rfl]
  have hinj : Injective (fun i : Fin R => v (x i)) := by
    intro i i' heq
    by_contra hne
    have h1 : (1 : ℝ) ≤ bad1 x := by
      have hterm := single_le_sum (f := fun j => if i ≠ j then bit (v (x i) = v (x j)) else 0)
        (fun j _ => by split_ifs <;> [exact (unitBit _).1; exact le_rfl]) (mem_univ i')
      have houter := single_le_sum (f := fun r => ∑ j, if r ≠ j then bit (v (x r) = v (x j)) else 0)
        (fun r _ => sum_nonneg fun j _ => by split_ifs <;> [exact (unitBit _).1; exact le_rfl]) (mem_univ i)
      simp only [if_pos hne, bit_on heq] at hterm
      exact hterm.trans houter
    linarith
  refine ⟨⟨fun i => v (x i), hinj⟩, ?_, ?_, ?_⟩
  · intro i
    by_contra hlt
    push Not at hlt
    simp only [Function.Embedding.coeFn_mk] at hlt
    have h2 : (1 : ℝ) ≤ bad2 x := by
      have hterm := single_le_sum (f := fun s : Fin R => bit (prob v (v (x s)) < α / (j : ℝ)))
        (fun s _ => (unitBit _).1) (mem_univ i)
      rw [bit_on hlt] at hterm
      exact hterm
    linarith
  · intro i i' hne
    by_contra hbad
    simp only [Function.Embedding.coeFn_mk] at hbad
    have h3 : (1 : ℝ) ≤ bad3 x := by
      have hterm := single_le_sum
        (f := fun q : Fin R => if i ≠ q then bit (¬ clean p v (2 * r) (v (x i)) (v (x q))) else 0)
        (fun q _ => by split_ifs <;> [exact (unitBit _).1; exact le_rfl]) (mem_univ i')
      have houter := single_le_sum
        (f := fun s : Fin R => ∑ q : Fin R, if s ≠ q then bit (¬ clean p v (2 * r) (v (x s)) (v (x q))) else 0)
        (fun s _ => sum_nonneg fun q _ => by split_ifs <;> [exact (unitBit _).1; exact le_rfl]) (mem_univ i)
      rw [if_pos hne, bit_on hbad] at hterm
      exact hterm.trans houter
    linarith
  · intro i i' i'' h1 h2 h3
    by_contra hbad
    push Not at hbad
    simp only [Function.Embedding.coeFn_mk] at hbad
    have h4 : (1 : ℝ) ≤ bad4 x := by
      have hne : i ≠ i' ∧ i ≠ i'' ∧ i' ≠ i'' := ⟨h1, h2, h3⟩
      have ht1 := single_le_sum
        (f := fun s : Fin R => if i ≠ i' ∧ i ≠ s ∧ i' ≠ s then
          bit (δ_tri < tripleAvg v (v (x i)) (v (x i')) (v (x s)) (errFn H p G)) else 0)
        (fun s _ => by split_ifs <;> [exact (unitBit _).1; exact le_rfl]) (mem_univ i'')
      have ht2 := single_le_sum
        (f := fun q : Fin R => ∑ s : Fin R, if i ≠ q ∧ i ≠ s ∧ q ≠ s then
          bit (δ_tri < tripleAvg v (v (x i)) (v (x q)) (v (x s)) (errFn H p G)) else 0)
        (fun q _ => sum_nonneg fun s _ => by split_ifs <;> [exact (unitBit _).1; exact le_rfl]) (mem_univ i')
      have ht3 := single_le_sum
        (f := fun u : Fin R => ∑ q : Fin R, ∑ s : Fin R, if u ≠ q ∧ u ≠ s ∧ q ≠ s then
          bit (δ_tri < tripleAvg v (v (x u)) (v (x q)) (v (x s)) (errFn H p G)) else 0)
        (fun u _ => sum_nonneg fun q _ => sum_nonneg fun s _ => by
          split_ifs <;> [exact (unitBit _).1; exact le_rfl]) (mem_univ i)
      rw [if_pos hne, bit_on hbad] at ht1
      exact ht1.trans (ht2.trans ht3)
    linarith

end
end Reg
end Quarter


/-! Cumulative rounding, kept-triad mass lower bound, and certificate lifting. -/

namespace Quarter
namespace Reg

open Finset Function OMA.S_arxiv_2305_11749
open scoped BigOperators

noncomputable section

section Rounding

def cdf {k : ℕ} (f : Fin k → ℝ) (c : Fin k) : ℝ :=
  ∑ c' ∈ univ.filter (· ≤ c), f c'

def cdfPrev {k : ℕ} (f : Fin k → ℝ) (c : Fin k) : ℝ :=
  ∑ c' ∈ univ.filter (· < c), f c'

lemma cdf_eq_prev_add {k : ℕ} (f : Fin k → ℝ) (c : Fin k) :
    cdf f c = cdfPrev f c + f c := by
  unfold cdf cdfPrev
  have h1 : univ.filter (· ≤ c) = insert c (univ.filter (· < c)) := by
    ext x; simp [le_iff_lt_or_eq, or_comm]
  rw [h1, sum_insert (by simp), add_comm]

lemma cdf_le_prev {k : ℕ} {f : Fin k → ℝ} (hf : ∀ c, 0 ≤ f c) {a b : Fin k} (hab : a < b) :
    cdf f a ≤ cdfPrev f b := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans_lt hab⟩
  · intro x _ _; exact hf x

lemma cdf_last {k : ℕ} [NeZero k] {f : Fin k → ℝ} (hs : ∑ c, f c = 1) :
    cdf f ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ = 1 := by
  unfold cdf
  have h : univ.filter (fun c' : Fin k => c' ≤ ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) = univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact Fin.le_def.mpr (Nat.le_sub_one_of_lt x.isLt)
  rw [h, hs]

lemma cdfPrev_nonneg {k : ℕ} {f : Fin k → ℝ} (hf : ∀ c, 0 ≤ f c) (c : Fin k) :
    0 ≤ cdfPrev f c :=
  sum_nonneg fun x _ => hf x

lemma cdf_le_one {k : ℕ} {f : Fin k → ℝ} (hf : ∀ c, 0 ≤ f c) (hs : ∑ c, f c = 1) (c : Fin k) :
    cdf f c ≤ 1 := by
  rw [← hs]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hf x

lemma slot_exists {k M : ℕ} [NeZero k] [NeZero M] {f : Fin k → ℝ} (hs : ∑ c, f c = 1) (u : Fin M) :
    ∃ c : ℕ, ∃ hc : c < k, (u.val : ℝ) / (M : ℝ) < cdf f ⟨c, hc⟩ := by
  refine ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos, ?_⟩
  rw [cdf_last hs]
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [div_lt_one hM]
  exact_mod_cast u.isLt

def slot {k M : ℕ} [NeZero k] [NeZero M] (f : Fin k → ℝ) (hs : ∑ c, f c = 1) (u : Fin M) : Fin k :=
  open scoped Classical in
  ⟨Nat.find (slot_exists hs u), (Nat.find_spec (slot_exists hs u)).1⟩

lemma slot_eq_iff {k M : ℕ} [NeZero k] [NeZero M] {f : Fin k → ℝ} (hf : ∀ c, 0 ≤ f c)
    (hs : ∑ c, f c = 1) (u : Fin M) (c : Fin k) :
    slot f hs u = c ↔ cdfPrev f c ≤ (u.val : ℝ) / (M : ℝ) ∧ (u.val : ℝ) / (M : ℝ) < cdf f c := by
  classical
  let h := slot_exists hs u
  have hspec := Nat.find_spec h
  constructor
  · intro heq
    have hval : Nat.find h = c.val := congrArg Fin.val heq
    refine ⟨?_, ?_⟩
    · by_cases hc0 : c.val = 0
      · have : cdfPrev f c = 0 := by
          unfold cdfPrev
          apply sum_eq_zero
          intro x hx
          have : x.val < c.val := (mem_filter.mp hx).2
          omega
        rw [this]
        positivity
      · have hlt : c.val - 1 < Nat.find h := by omega
        have hmin := Nat.find_min h hlt
        push Not at hmin
        have hprev : cdf f ⟨c.val - 1, by omega⟩ = cdfPrev f c := by
          unfold cdf cdfPrev
          congr 1
          ext x
          simp only [mem_filter, mem_univ, true_and, Fin.le_def, Fin.lt_def]
          omega
        rw [← hprev]
        exact hmin (by omega)
    · convert hspec.2 using 2
      exact Fin.ext hval.symm
  · rintro ⟨hlo, hhi⟩
    apply Fin.ext
    change Nat.find h = c.val
    apply le_antisymm
    · exact Nat.find_min' h ⟨c.isLt, hhi⟩
    · by_contra hlt
      push Not at hlt
      have hspec' := hspec.2
      have hcmp : cdf f ⟨Nat.find h, hspec.1⟩ ≤ cdfPrev f c :=
        cdf_le_prev hf (Fin.lt_def.mpr hlt)
      linarith

lemma slot_approx {k M : ℕ} [NeZero k] [NeZero M] {f : Fin k → ℝ} (hf : ∀ c, 0 ≤ f c)
    (hs : ∑ c, f c = 1) (c : Fin k) :
    |mass (fun u : Fin M => slot f hs u = c) - f c| ≤ 1 / (M : ℝ) := by
  classical
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  let A := (M : ℝ) * cdfPrev f c
  let B := (M : ℝ) * cdf f c
  have hA0 : 0 ≤ A := mul_nonneg hM.le (cdfPrev_nonneg hf c)
  have hAB : A ≤ B := by
    dsimp [A, B]
    rw [cdf_eq_prev_add]
    nlinarith [hf c]
  have hBM : B ≤ (M : ℝ) := by
    dsimp [B]
    nlinarith [cdf_le_one hf hs c]
  let lo := Nat.ceil A
  let hi := Nat.ceil B
  have hlo_hi : lo ≤ hi := Nat.ceil_mono hAB
  have hhi_M : hi ≤ M := Nat.ceil_le.mpr hBM
  have hcard : (univ.filter fun u : Fin M => slot f hs u = c).card = hi - lo := by
    have himg : (univ.filter fun u : Fin M => slot f hs u = c).image Fin.val = Finset.Ico lo hi := by
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨h1, h2⟩ := (slot_eq_iff hf hs u c).mp hu
        have h1' : A ≤ (u.val : ℝ) := by
          dsimp [A]; exact (le_div_iff₀' hM).mp h1
        have h2' : (u.val : ℝ) < B := by
          dsimp [B]; exact (div_lt_iff₀' hM).mp h2
        exact ⟨Nat.ceil_le.mpr h1', Nat.lt_ceil.mpr h2'⟩
      · rintro ⟨h1, h2⟩
        have hxM : x < M := lt_of_lt_of_le h2 hhi_M
        refine ⟨⟨x, hxM⟩, (slot_eq_iff hf hs ⟨x, hxM⟩ c).mpr ⟨?_, ?_⟩, rfl⟩
        · exact (le_div_iff₀' hM).mpr (Nat.ceil_le.mp h1)
        · exact (div_lt_iff₀' hM).mpr (Nat.lt_ceil.mp h2)
    rw [← card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
  have hmass : mass (fun u : Fin M => slot f hs u = c) = ((hi - lo : ℕ) : ℝ) / (M : ℝ) := by
    unfold mass
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← hcard]
    congr 1
    rw [← sum_boole]
    apply sum_congr rfl; intro u _
    by_cases hu : slot f hs u = c <;> simp [bit, hu]
  have hA1 : A ≤ (lo : ℝ) := Nat.le_ceil A
  have hA2 : (lo : ℝ) < A + 1 := Nat.ceil_lt_add_one hA0
  have hB1 : B ≤ (hi : ℝ) := Nat.le_ceil B
  have hB2 : (hi : ℝ) < B + 1 := Nat.ceil_lt_add_one (hA0.trans hAB)
  have hBA : B - A = (M : ℝ) * f c := by
    dsimp [A, B]; rw [cdf_eq_prev_add]; ring
  have hsub : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := Nat.cast_sub hlo_hi
  rw [hmass, hsub]
  have hdiff : ((hi : ℝ) - (lo : ℝ)) / (M : ℝ) - f c = (((hi : ℝ) - (lo : ℝ)) - (B - A)) / (M : ℝ) := by
    rw [hBA]; field_simp
  rw [hdiff, abs_div, abs_of_pos hM]
  apply div_le_div_of_nonneg_right _ hM.le
  rw [abs_le]
  constructor <;> linarith

lemma prod3_diff {a₁ a₂ a₃ b₁ b₂ b₃ d : ℝ}
    (ha₂ : unitVal a₂) (ha₃ : unitVal a₃)
    (hb₁ : unitVal b₁) (hb₂ : unitVal b₂)
    (h1 : |a₁ - b₁| ≤ d) (h2 : |a₂ - b₂| ≤ d) (h3 : |a₃ - b₃| ≤ d) :
    |a₁ * a₂ * a₃ - b₁ * b₂ * b₃| ≤ 3 * d := by
  have heq : a₁ * a₂ * a₃ - b₁ * b₂ * b₃ =
      (a₁ - b₁) * (a₂ * a₃) + (a₂ - b₂) * (b₁ * a₃) + (a₃ - b₃) * (b₁ * b₂) := by ring
  rw [heq]
  have t1 : |(a₁ - b₁) * (a₂ * a₃)| ≤ d := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg ha₂.1 ha₃.1)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (unitMul ha₂ ha₃).2).trans h1
  have t2 : |(a₂ - b₂) * (b₁ * a₃)| ≤ d := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hb₁.1 ha₃.1)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (unitMul hb₁ ha₃).2).trans h2
  have t3 : |(a₃ - b₃) * (b₁ * b₂)| ≤ d := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hb₁.1 hb₂.1)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (unitMul hb₁ hb₂).2).trans h3
  have htri1 := abs_add_le ((a₁ - b₁) * (a₂ * a₃) + (a₂ - b₂) * (b₁ * a₃)) ((a₃ - b₃) * (b₁ * b₂))
  have htri2 := abs_add_le ((a₁ - b₁) * (a₂ * a₃)) ((a₂ - b₂) * (b₁ * a₃))
  linarith

end Rounding

section KeptMass

set_option maxHeartbeats 800000 in
lemma keptMassLower {n j k : ℕ} {H : Edges n} {p : Pair n → Fin k} {v : Fin n → Fin j}
    {G : Triple (Fin n) → ℝ} (a b c : Fin j)
    [Nonempty (Block v a)] [Nonempty (Block v b)] [Nonempty (Block v c)]
    {d₀ err_tiny δ_tri δ_edge τ θ r : ℝ}
    (hr : 0 ≤ r) (hθ : 0 < θ) (hδe : 0 ≤ δ_edge) (hτ : 0 ≤ τ)
    (hc1 : clean p v (2 * r) a b) (hc2 : clean p v (2 * r) b c)
    (herr : tripleAvg v a b c (errFn H p G) ≤ δ_tri)
    (htiny : |tripleAvg v a b c (host H) - tripleAvg v a b c G| ≤ err_tiny)
    (hd₀ : d₀ ≤ tripleAvg v a b c (host H)) :
    d₀ - err_tiny - δ_tri - δ_edge - 3 * (k : ℝ) * τ - δ_tri / θ - 4 * (k : ℝ) ^ 3 * r ≤
      open scoped Classical in
      ∑ z : Col k, if keep H p v G δ_edge τ θ a b c z then mass3 p v a b c z else 0 := by
  classical
  have hmodel_low : d₀ - err_tiny - δ_tri ≤ tripleAvg v a b c (model (host H) p) := by
    have hdiff : tripleAvg v a b c G - tripleAvg v a b c (model (host H) p) ≤ δ_tri := by
      calc
        _ = tripleAvg v a b c (fun x => G x - model (host H) p x) := by
          unfold tripleAvg
          simp only [expect_sub_distrib]
        _ ≤ tripleAvg v a b c (errFn H p G) := by
          unfold tripleAvg errFn
          exact expect_le_expect fun _ _ => expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
            le_abs_self _
        _ ≤ δ_tri := herr
    have h1 := (abs_le.mp htiny).2
    linarith
  let act (z : Col k) := portion p v a b c (fun _ => (1 : ℝ)) z
  have hact_nn (z : Col k) : 0 ≤ act z := by
    unfold act portion tripleAvg
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => by
      dsimp only; rw [mul_one]; exact (unitBit _).1
  have hact_sum : ∑ z : Col k, act z = 1 := by
    unfold act
    rw [portionSum]
    unfold tripleAvg
    simp_rw [Fintype.expect_const]
  have hact_le (z : Col k) : act z ≤ mass3 p v a b c z + 4 * r := by
    have htr := triangle (matchColor p v a b z.1) (matchColor p v b c z.2.1)
      (matchColor p v a c z.2.2)
      (fun _ _ => unitBit _) (fun _ _ => unitBit _) (fun _ _ => unitBit _)
      (by linarith : 0 ≤ 2 * r) (hc1 z.1) (hc2 z.2.1)
    have heq : act z = 𝔼 x : Block v a, 𝔼 y : Block v b, 𝔼 w : Block v c,
        matchColor p v a b z.1 x y * (matchColor p v b c z.2.1 y w * matchColor p v a c z.2.2 x w) := by
      unfold act portion tripleAvg matchColor colors
      apply expect_congr rfl; intro x _
      apply expect_congr rfl; intro y _
      apply expect_congr rfl; intro w _
      dsimp only
      rw [mul_one, ← bitAnd, ← bitAnd]
      have : ((p (x, y), p (y, w), p (x, w)) = z) ↔
          (p (x, y) = z.1 ∧ p (y, w) = z.2.1 ∧ p (x, w) = z.2.2) := by
        rcases z with ⟨c1, c2, c3⟩
        simp
      rw [this]
    rw [heq]
    unfold mass3 freq at *
    linarith
  have hmodel_eq : tripleAvg v a b c (model (host H) p) = ∑ z : Col k, density H p z * act z := by
    rw [← portionSum p v a b c (model (host H) p)]
    apply sum_congr rfl; intro z _
    unfold act portion tripleAvg
    rw [mul_expect]
    apply expect_congr rfl; intro x _
    rw [mul_expect]
    apply expect_congr rfl; intro y _
    rw [mul_expect]
    apply expect_congr rfl; intro w _
    dsimp only
    rw [mul_one, modelEq]
    by_cases h : colors p (x, y, w) = z
    · rw [h, bit_on rfl]; ring
    · rw [bit_off h]; ring
  have hpt (z : Col k) :
      density H p z * act z ≤
        (if keep H p v G δ_edge τ θ a b c z then mass3 p v a b c z else 0) +
        4 * r + δ_edge * act z +
        bit (freq p v a b z.1 < τ) * act z +
        bit (freq p v b c z.2.1 < τ) * act z +
        bit (freq p v a c z.2.2 < τ) * act z +
        portion p v a b c (errFn H p G) z / θ := by
    have hd := densityUnit H p z
    have ha := hact_nn z
    have hda : density H p z * act z ≤ act z := mul_le_of_le_one_left ha hd.2
    have hpor_nn : 0 ≤ portion p v a b c (errFn H p G) z := by
      unfold portion tripleAvg errFn
      exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        mul_nonneg (unitBit _).1 (abs_nonneg _)
    have hm3_nn : 0 ≤ mass3 p v a b c z := by
      unfold mass3
      exact mul_nonneg (mul_nonneg (freqUnit p v a b z.1).1 (freqUnit p v b c z.2.1).1)
        (freqUnit p v a c z.2.2).1
    have h1 : 0 ≤ δ_edge * act z := mul_nonneg hδe ha
    have h2 : 0 ≤ bit (freq p v a b z.1 < τ) * act z := mul_nonneg (unitBit _).1 ha
    have h3 : 0 ≤ bit (freq p v b c z.2.1 < τ) * act z := mul_nonneg (unitBit _).1 ha
    have h4 : 0 ≤ bit (freq p v a c z.2.2 < τ) * act z := mul_nonneg (unitBit _).1 ha
    have h5 : 0 ≤ portion p v a b c (errFn H p G) z / θ := div_nonneg hpor_nn hθ.le
    by_cases hk : keep H p v G δ_edge τ θ a b c z
    · rw [if_pos hk]
      linarith [hact_le z]
    · rw [if_neg hk]
      unfold keep at hk
      by_cases h_d : density H p z < δ_edge
      · have : density H p z * act z ≤ δ_edge * act z := mul_le_mul_of_nonneg_right h_d.le ha
        linarith
      by_cases h_f1 : freq p v a b z.1 < τ
      · rw [bit_on h_f1, one_mul]
        linarith
      by_cases h_f2 : freq p v b c z.2.1 < τ
      · rw [bit_on h_f2, one_mul]
        linarith
      by_cases h_f3 : freq p v a c z.2.2 < τ
      · rw [bit_on h_f3, one_mul]
        linarith
      have h_por : θ * mass3 p v a b c z < portion p v a b c (errFn H p G) z := by
        by_contra hle
        exact hk ⟨not_lt.mp h_d, not_lt.mp h_f1, not_lt.mp h_f2, not_lt.mp h_f3, not_lt.mp hle⟩
      have hm_le : mass3 p v a b c z ≤ portion p v a b c (errFn H p G) z / θ :=
        (le_div_iff₀' hθ).mpr h_por.le
      linarith [hact_le z]
  have hsum := sum_le_sum fun z (_ : z ∈ univ) => hpt z
  simp only [sum_add_distrib, ← mul_sum, ← sum_div] at hsum
  have hcard3 : 4 * (∑ _z : Col k, r) = 4 * (k : ℝ) ^ 3 * r := by
    simp [Col, Triple, Fintype.card_prod, pow_succ]
    ring
  have hmarg1 : (∑ z : Col k, bit (freq p v a b z.1 < τ) * act z) ≤ (k : ℝ) * τ := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← mul_sum]
    have hinner (c1 : Fin k) : (∑ c2 : Fin k, ∑ c3 : Fin k, act (c1, c2, c3)) = freq p v a b c1 := by
      unfold act portion tripleAvg freq matchColor colors
      simp only [← expect_sum_comm, mul_one]
      apply expect_congr rfl; intro x _
      apply expect_congr rfl; intro y _
      have heq (w : Block v c) :
          (∑ c2 : Fin k, ∑ c3 : Fin k, bit ((p (x, y), p (y, w), p (x, w)) = (c1, c2, c3))) =
            bit (p (x, y) = c1) := by
        rw [sum_eq_single (p (y, w))]
        · rw [sum_eq_single (p (x, w))]
          · simp
          · intro c3 _ hc3; exact bit_off (by intro h; exact hc3 (congrArg (fun u => u.2.2) h.symm))
          · simp
        · intro c2 _ hc2
          apply sum_eq_zero; intro c3 _
          exact bit_off (by intro h; exact hc2 (congrArg (fun u => u.2.1) h.symm))
        · simp
      simp_rw [heq, Fintype.expect_const]
    simp_rw [hinner]
    calc
      _ ≤ ∑ _c1 : Fin k, τ := by
        apply sum_le_sum; intro c1 _
        by_cases hlt : freq p v a b c1 < τ
        · rw [bit_on hlt, one_mul]; exact hlt.le
        · rw [bit_off hlt, zero_mul]; exact hτ
      _ = (k : ℝ) * τ := by simp
  have hmarg2 : (∑ z : Col k, bit (freq p v b c z.2.1 < τ) * act z) ≤ (k : ℝ) * τ := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [sum_comm]
    simp_rw [← mul_sum]
    have hinner (c2 : Fin k) : (∑ c1 : Fin k, ∑ c3 : Fin k, act (c1, c2, c3)) = freq p v b c c2 := by
      unfold act portion tripleAvg freq matchColor colors
      simp only [← expect_sum_comm, mul_one]
      have heq (x : Block v a) (y : Block v b) (w : Block v c) :
          (∑ c1 : Fin k, ∑ c3 : Fin k, bit ((p (x, y), p (y, w), p (x, w)) = (c1, c2, c3))) =
            bit (p (y, w) = c2) := by
        rw [sum_eq_single (p (x, y))]
        · rw [sum_eq_single (p (x, w))]
          · simp
          · intro c3 _ hc3; exact bit_off (by intro h; exact hc3 (congrArg (fun u => u.2.2) h.symm))
          · simp
        · intro c1 _ hc1
          apply sum_eq_zero; intro c3 _
          exact bit_off (by intro h; exact hc1 (congrArg Prod.fst h.symm))
        · simp
      simp_rw [heq, Fintype.expect_const]
    simp_rw [hinner]
    calc
      _ ≤ ∑ _c2 : Fin k, τ := by
        apply sum_le_sum; intro c2 _
        by_cases hlt : freq p v b c c2 < τ
        · rw [bit_on hlt, one_mul]; exact hlt.le
        · rw [bit_off hlt, zero_mul]; exact hτ
      _ = (k : ℝ) * τ := by simp
  have hmarg3 : (∑ z : Col k, bit (freq p v a c z.2.2 < τ) * act z) ≤ (k : ℝ) * τ := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    conv_lhs => arg 2; ext c1; rw [sum_comm]
    rw [sum_comm]
    simp_rw [← mul_sum]
    have hinner (c3 : Fin k) : (∑ c1 : Fin k, ∑ c2 : Fin k, act (c1, c2, c3)) = freq p v a c c3 := by
      unfold act portion tripleAvg freq matchColor colors
      simp only [← expect_sum_comm, mul_one]
      have heq (x : Block v a) (y : Block v b) (w : Block v c) :
          (∑ c1 : Fin k, ∑ c2 : Fin k, bit ((p (x, y), p (y, w), p (x, w)) = (c1, c2, c3))) =
            bit (p (x, w) = c3) := by
        rw [sum_eq_single (p (x, y))]
        · rw [sum_eq_single (p (y, w))]
          · simp
          · intro c2 _ hc2; exact bit_off (by intro h; exact hc2 (congrArg (fun u => u.2.1) h.symm))
          · simp
        · intro c1 _ hc1
          apply sum_eq_zero; intro c2 _
          exact bit_off (by intro h; exact hc1 (congrArg Prod.fst h.symm))
        · simp
      simp_rw [heq, Fintype.expect_const]
    simp_rw [hinner]
    calc
      _ ≤ ∑ _c3 : Fin k, τ := by
        apply sum_le_sum; intro c3 _
        by_cases hlt : freq p v a c c3 < τ
        · rw [bit_on hlt, one_mul]; exact hlt.le
        · rw [bit_off hlt, zero_mul]; exact hτ
      _ = (k : ℝ) * τ := by simp
  have herr_div : (∑ z : Col k, portion p v a b c (errFn H p G) z) / θ ≤ δ_tri / θ := by
    rw [portionSum]
    exact div_le_div_of_nonneg_right herr hθ.le
  rw [← hmodel_eq, hcard3, hact_sum, mul_one] at hsum
  linarith

end KeptMass

section CutAndLift

lemma test_decomp {m : ℕ} {X : Type} {s : Finset (Fin m)} {a b c : Fin m}
    (hs : s = {a, b, c}) {P : (Fin m → X) → Prop} (hP : Test s P) :
    ∃ Qa Qb Qc : (Fin m → X) → Prop,
      Ignores a Qa ∧ Ignores b Qb ∧ Ignores c Qc ∧ ∀ x, P x ↔ Qa x ∧ Qb x ∧ Qc x := by
  induction hP with
  | top =>
    refine ⟨fun _ => True, fun _ => True, fun _ => True,
      fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, by simp⟩
  | atom i hi hign =>
    rw [hs] at hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨_, fun _ => True, fun _ => True, hign, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, by simp⟩
    · exact ⟨fun _ => True, _, fun _ => True, fun _ _ _ => Iff.rfl, hign, fun _ _ _ => Iff.rfl, by simp⟩
    · exact ⟨fun _ => True, fun _ => True, _, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, hign, by simp⟩
  | inter _ _ ihp ihq =>
    obtain ⟨Qa1, Qb1, Qc1, ha1, hb1, hc1, h1⟩ := ihp
    obtain ⟨Qa2, Qb2, Qc2, ha2, hb2, hc2, h2⟩ := ihq
    refine ⟨fun x => Qa1 x ∧ Qa2 x, fun x => Qb1 x ∧ Qb2 x, fun x => Qc1 x ∧ Qc2 x,
      fun x y h => and_congr (ha1 x y h) (ha2 x y h),
      fun x y h => and_congr (hb1 x y h) (hb2 x y h),
      fun x y h => and_congr (hc1 x y h) (hc2 x y h),
      fun x => by dsimp only; rw [h1, h2]; tauto⟩

lemma test_finset_forall {m : ℕ} {X : Type} {s : Finset (Fin m)} (hs : s.card = 3)
    (E : Finset (Fin m × Fin m)) (P : Fin m × Fin m → (Fin m → X) → Prop)
    (hP : ∀ e ∈ E, ∀ i, i ≠ e.1 → i ≠ e.2 → Ignores i (P e)) :
    Test s (fun x => ∀ e ∈ E, P e x) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    have heq : (fun x : Fin m → X => ∀ e ∈ (∅ : Finset (Fin m × Fin m)), P e x) = fun _ => True := by
      ext; simp
    rw [heq]
    exact Test.top
  | @insert e E _ ih =>
    have heq : (fun x : Fin m → X => ∀ u ∈ insert e E, P u x) =
        fun x => P e x ∧ ∀ u ∈ E, P u x := by
      ext; simp
    rw [heq]
    have hnot : ¬ s ⊆ ({e.1, e.2} : Finset (Fin m)) := by
      intro hsub
      have h1 := card_le_card hsub
      have h2 : ({e.1, e.2} : Finset (Fin m)).card ≤ 2 :=
        (card_insert_le _ _).trans (by simp)
      omega
    obtain ⟨i, his, hi_not⟩ := not_subset.mp hnot
    simp only [mem_insert, mem_singleton, not_or] at hi_not
    exact Test.inter (Test.atom i his (hP e (mem_insert_self _ _) i hi_not.1 hi_not.2))
      (ih fun u hu => hP u (mem_insert_of_mem hu))

lemma resample3 {I : Type} [DecidableEq I] [Fintype I] {W : I → Type}
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] (a b c : I) (Φ : (∀ i, W i) → ℝ) :
    (𝔼 x, Φ x) = 𝔼 xc : W c, 𝔼 xb : W b, 𝔼 xa : W a, 𝔼 x,
      Φ (update (update (update x a xa) b xb) c xc) := by
  calc
    _ = 𝔼 xc : W c, 𝔼 x, Φ (update x c xc) := by rw [resample c, expect_comm]
    _ = 𝔼 xc : W c, 𝔼 xb : W b, 𝔼 x, Φ (update (update x b xb) c xc) := by
      apply expect_congr rfl; intro xc _
      rw [resample b, expect_comm]
    _ = 𝔼 xc : W c, 𝔼 xb : W b, 𝔼 xa : W a, 𝔼 x,
          Φ (update (update (update x a xa) b xb) c xc) := by
      apply expect_congr rfl; intro xc _
      apply expect_congr rfl; intro xb _
      rw [resample a, expect_comm]

set_option maxHeartbeats 800000 in
lemma cutCloseOfTiny {m n j : ℕ} {H : Edges n} {v : Fin n → Fin j}
    {G : Triple (Fin n) → ℝ} {ξ : ℝ} (htiny : tiny (host H) G ξ)
    (blk : Fin m ↪ Fin j) [∀ i, Nonempty (Block v (blk i))]
    (hprob : ∀ i, 0 < prob v (blk i))
    (s : Finset (Fin m)) {a b c : Fin m} (hs : s = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    CutClose (Test s)
      (fun x : Fin m → (∀ i, Block v (blk i)) => bit (actual H (fun i xi => (xi i).val) s x))
      (fun x : Fin m → (∀ i, Block v (blk i)) => G ((x a a).val, (x b b).val, (x c c).val))
      (ξ / (prob v (blk a) * prob v (blk b) * prob v (blk c))) := by
  classical
  let X := ∀ i : Fin m, Block v (blk i)
  let vmap : Fin m → X → Fin n := fun i xi => (xi i).val
  intro P hP
  obtain ⟨Qa, Qb, Qc, hQa, hQb, hQc, hPeq⟩ := test_decomp hs hP
  let Φ (x : Fin m → X) : ℝ :=
    (bit (actual H vmap s x) - G (vmap a (x a), vmap b (x b), vmap c (x c))) * bit (P x)
  change |𝔼 x : Fin m → X, Φ x| ≤ _
  let upd (x : Fin m → X) (xa xb xc : X) (ya : Block v (blk a)) (yb : Block v (blk b))
      (yc : Block v (blk c)) : Fin m → X :=
    update (update (update x a (update xa a ya)) b (update xb b yb)) c (update xc c yc)
  have h1 : (𝔼 x : Fin m → X, Φ x) =
      𝔼 xc : X, 𝔼 xb : X, 𝔼 xa : X, 𝔼 x : Fin m → X,
        𝔼 ya : Block v (blk a), 𝔼 yb : Block v (blk b), 𝔼 yc : Block v (blk c),
          Φ (upd x xa xb xc ya yb yc) := by
    rw [resample3 (W := fun _ => X) a b c Φ]
    calc
      _ = 𝔼 xc : X, 𝔼 yc : Block v (blk c), 𝔼 xb : X, 𝔼 xa : X, 𝔼 x : Fin m → X,
            Φ (update (update (update x a xa) b xb) c (update xc c yc)) := by
          rw [resample c]
      _ = 𝔼 xc : X, 𝔼 xb : X, 𝔼 xa : X, 𝔼 x : Fin m → X, 𝔼 yc : Block v (blk c),
            Φ (update (update (update x a xa) b xb) c (update xc c yc)) := by
          apply expect_congr rfl; intro xc _
          rw [expect_comm]
          apply expect_congr rfl; intro xb _
          rw [expect_comm]
          apply expect_congr rfl; intro xa _
          exact expect_comm _ _ _
      _ = 𝔼 xc : X, 𝔼 xb : X, 𝔼 yb : Block v (blk b), 𝔼 xa : X, 𝔼 x : Fin m → X,
            𝔼 yc : Block v (blk c),
              Φ (update (update (update x a xa) b (update xb b yb)) c (update xc c yc)) := by
          apply expect_congr rfl; intro xc _
          rw [resample b]
      _ = 𝔼 xc : X, 𝔼 xb : X, 𝔼 xa : X, 𝔼 x : Fin m → X,
            𝔼 yb : Block v (blk b), 𝔼 yc : Block v (blk c),
              Φ (update (update (update x a xa) b (update xb b yb)) c (update xc c yc)) := by
          apply expect_congr rfl; intro xc _
          apply expect_congr rfl; intro xb _
          rw [expect_comm]
          apply expect_congr rfl; intro xa _
          exact expect_comm _ _ _
      _ = 𝔼 xc : X, 𝔼 xb : X, 𝔼 xa : X, 𝔼 ya : Block v (blk a), 𝔼 x : Fin m → X,
            𝔼 yb : Block v (blk b), 𝔼 yc : Block v (blk c),
              Φ (upd x xa xb xc ya yb yc) := by
          apply expect_congr rfl; intro xc _
          apply expect_congr rfl; intro xb _
          rw [resample a]
      _ = _ := by
          apply expect_congr rfl; intro xc _
          apply expect_congr rfl; intro xb _
          apply expect_congr rfl; intro xa _
          exact expect_comm _ _ _
  rw [h1]
  apply absAvg; intro xc
  apply absAvg; intro xb
  apply absAvg; intro xa
  apply absAvg; intro x
  let ya₀ : Block v (blk a) := Classical.arbitrary _
  let yb₀ : Block v (blk b) := Classical.arbitrary _
  let yc₀ : Block v (blk c) := Classical.arbitrary _
  have hinner : (𝔼 ya : Block v (blk a), 𝔼 yb : Block v (blk b), 𝔼 yc : Block v (blk c),
      Φ (upd x xa xb xc ya yb yc)) =
      𝔼 ya : Block v (blk a), 𝔼 yb : Block v (blk b), 𝔼 yc : Block v (blk c),
        (host H (ya.val, yb.val, yc.val) - G (ya.val, yb.val, yc.val)) *
          bit (Qc (upd x xa xb xc ya yb yc₀) ∧ Qa (upd x xa xb xc ya₀ yb yc) ∧
            Qb (upd x xa xb xc ya yb₀ yc)) := by
    apply expect_congr rfl; intro ya _
    apply expect_congr rfl; intro yb _
    apply expect_congr rfl; intro yc _
    have hva : vmap a (upd x xa xb xc ya yb yc a) = ya.val := by
      simp [vmap, upd, update_of_ne hac, update_of_ne hab, update_self]
    have hvb : vmap b (upd x xa xb xc ya yb yc b) = yb.val := by
      simp [vmap, upd, update_of_ne hbc, update_self]
    have hvc : vmap c (upd x xa xb xc ya yb yc c) = yc.val := by
      simp [vmap, upd, update_self]
    have hact : bit (actual H vmap s (upd x xa xb xc ya yb yc)) = host H (ya.val, yb.val, yc.val) := by
      unfold actual host bit
      rw [hs]
      simp [hva, hvb, hvc]
    have hqa : Qa (upd x xa xb xc ya yb yc) ↔ Qa (upd x xa xb xc ya₀ yb yc) := by
      apply hQa
      intro j hj
      by_cases hjc : j = c
      · subst j; simp [upd]
      by_cases hjb : j = b
      · subst j; simp [upd, hjc]
      simp [upd, hjc, hjb, hj]
    have hqb : Qb (upd x xa xb xc ya yb yc) ↔ Qb (upd x xa xb xc ya yb₀ yc) := by
      apply hQb
      intro j hj
      by_cases hjc : j = c
      · subst j; simp [upd]
      simp [upd, hjc, hj]
    have hqc : Qc (upd x xa xb xc ya yb yc) ↔ Qc (upd x xa xb xc ya yb yc₀) := by
      apply hQc
      intro j hj
      simp [upd, hj]
    have hp : P (upd x xa xb xc ya yb yc) ↔
        Qc (upd x xa xb xc ya yb yc₀) ∧ Qa (upd x xa xb xc ya₀ yb yc) ∧
          Qb (upd x xa xb xc ya yb₀ yc) := by
      rw [hPeq, hqa, hqb, hqc]
      tauto
    unfold Φ
    rw [hact, hva, hvb, hvc, propext hp]
  rw [hinner]
  exact tinyOnBlock htiny v (blk a) (blk b) (blk c) (hprob a) (hprob b) (hprob c)
    (fun ya yb => Qc (upd x xa xb xc ya yb yc₀))
    (fun yb yc => Qa (upd x xa xb xc ya₀ yb yc))
    (fun ya yc => Qb (upd x xa xb xc ya yb₀ yc))

lemma triple_order {m : ℕ} {s : Finset (Fin m)} (hs : s.card = 3)
    {q : Fin m ↪ ℕ} (hord : StrictMono q ∨ StrictAnti q) :
    ∃ a b c : Fin m, q a < q b ∧ q b < q c ∧ s = {a, b, c} ∧
      ((a < b ∧ b < c) ∨ (c < b ∧ b < a)) := by
  let e := s.orderEmbOfFin hs
  let i0 := e ⟨0, by omega⟩
  let i1 := e ⟨1, by omega⟩
  let i2 := e ⟨2, by omega⟩
  have h01 : i0 < i1 := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : i1 < i2 := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hseq : s = {i0, i1, i2} := by
    have hsub : ({i0, i1, i2} : Finset (Fin m)) ⊆ s :=
      insert_subset (orderEmbOfFin_mem s hs _)
        (insert_subset (orderEmbOfFin_mem s hs _) (singleton_subset_iff.mpr (orderEmbOfFin_mem s hs _)))
    have hc : ({i0, i1, i2} : Finset (Fin m)).card = 3 :=
      card_eq_three.mpr ⟨i0, i1, i2, h01.ne, (h01.trans h12).ne, h12.ne, rfl⟩
    exact (eq_of_subset_of_card_le hsub (by rw [hs, hc])).symm
  rcases hord with hm | ha
  · exact ⟨i0, i1, i2, hm h01, hm h12, hseq, Or.inl ⟨h01, h12⟩⟩
  · refine ⟨i2, i1, i0, ha h12, ha h01, ?_, Or.inr ⟨h01, h12⟩⟩
    rw [hseq]; ext x; simp only [mem_insert, mem_singleton]; tauto

lemma choose_three_le_cube (m : ℕ) : m.choose 3 ≤ m ^ 3 := by
  have h1 : Nat.factorial 3 * m.choose 3 = m.descFactorial 3 :=
    (Nat.descFactorial_eq_factorial_mul_choose m 3).symm
  have h2 : m.descFactorial 3 ≤ m ^ 3 := Nat.descFactorial_le_pow m 3
  have h3 : 1 ≤ Nat.factorial 3 := by decide
  nlinarith

set_option maxHeartbeats 1200000 in
theorem liftCertificate {m n j k M : ℕ} [NeZero k] [NeZero M] (hj : 0 < j)
    {H : Edges n} {p_pair : Pair n → Fin k} {v : Fin n → Fin j}
    {G : Triple (Fin n) → ℝ} (hG : ∀ x, unitVal (G x))
    {δ_edge τ θ r ξ α : ℝ}
    (hδe : δ_edge ∈ Set.Icc (0 : ℝ) 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hθ : 0 < θ) (hr : 0 < r) (hξ : 0 ≤ ξ) (hα : 0 < α)
    {S : Finset ℕ} (hS : ∀ x ∈ S, x < j)
    (hprob : ∀ x (hx : x ∈ S), α / (j : ℝ) ≤ prob v ⟨x, hS x hx⟩)
    (hclean : ∀ x (hx : x ∈ S), ∀ y (hy : y ∈ S), x ≠ y →
      clean p_pair v (2 * r) ⟨x, hS x hx⟩ ⟨y, hS y hy⟩)
    (htiny : tiny (host H) G ξ)
    (slotMap : ℕ → ℕ → Fin M → Fin k)
    (A : Reduced (Fin M))
    (hA : ∀ x (hx : x ∈ S), ∀ y (hy : y ∈ S), ∀ z (hz : z ∈ S), x < y → y < z →
      ∀ u3 u1 u2, A {x, y, z} u3 u1 u2 →
        keep H p_pair v G δ_edge τ θ ⟨x, hS x hx⟩ ⟨y, hS y hy⟩ ⟨z, hS z hz⟩
          (slotMap x y u1, slotMap y z u2, slotMap x z u3))
    (h_theta : ((m ^ 3 + 1 : ℕ) : ℝ) * θ ≤ δ_edge ^ (m ^ 3 + 1) / 4)
    (h_r1 : 2 * ((m ^ 2 + 1 : ℕ) : ℝ) * r ≤ τ ^ (m ^ 2 + 1) / 2)
    (h_r2 : ((m ^ 3 + 1 : ℕ) : ℝ) * (2 * ((m ^ 2 + 1 : ℕ) : ℝ) * r) ≤
      (δ_edge ^ (m ^ 3 + 1) / 16) * τ ^ (m ^ 2 + 1))
    (h_xi : ((m ^ 3 + 1 : ℕ) : ℝ) * (ξ / (α / (j : ℝ)) ^ 3) <
      (δ_edge ^ (m ^ 3 + 1) / 16) * τ ^ (m ^ 2 + 1))
    {T : Edges m} (hT : IsTripleSystem T) (hM : Models A S T) :
    Certificate T H := by
  classical
  obtain ⟨q, u, hqS, hqOrd, hAdmits⟩ := hM
  let blk : Fin m ↪ Fin j :=
    ⟨fun i => ⟨q i, hS (q i) (hqS i)⟩, fun i₁ i₂ h => q.injective (congrArg Fin.val h)⟩
  have hprob_blk : ∀ i : Fin m, α / (j : ℝ) ≤ prob v (blk i) := fun i => hprob (q i) (hqS i)
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hprob_pos : ∀ i : Fin m, 0 < prob v (blk i) := fun i =>
    lt_of_lt_of_le (div_pos hα hj_pos) (hprob_blk i)
  let _ : ∀ i : Fin m, Nonempty (Block v (blk i)) := fun i => probPos (hprob_pos i)
  let W : Fin m → Type := fun i => Block v (blk i)
  let X := ∀ i : Fin m, W i
  let vmap : Fin m → X → Fin n := fun i xi => (xi i).val
  have hv_inj : ∀ x : Fin m → X, Injective (fun i => vmap i (x i)) := by
    intro x i₁ i₂ heq
    apply blk.injective
    rw [← label (x i₁ i₁), ← label (x i₂ i₂)]
    exact congrArg v heq
  let col : Fin m → Fin m → Fin k := fun i₁ i₂ =>
    if i₁ < i₂ then slotMap (q i₁) (q i₂) (u i₁ i₂) else slotMap (q i₁) (q i₂) (u i₂ i₁)
  have hkeep_s : ∀ s ∈ T, ∀ a b c : Fin m, q a < q b → q b < q c → s = {a, b, c} →
      keep H p_pair v G δ_edge τ θ (blk a) (blk b) (blk c) (col a b, col b c, col a c) := by
    intro s hs a b c hab hbc hseq
    rcases hqOrd with hm | ha
    · have h1 : a < b := hm.lt_iff_lt.mp hab
      have h2 : b < c := hm.lt_iff_lt.mp hbc
      have hadm := hAdmits a b c h1 h2 (hseq ▸ hs)
      unfold Admits at hadm
      rw [if_pos (hab.trans hbc)] at hadm
      have hk' := hA (q a) (hqS a) (q b) (hqS b) (q c) (hqS c) hab hbc _ _ _ hadm
      change keep H p_pair v G δ_edge τ θ (blk a) (blk b) (blk c) _ at hk'
      simpa only [col, if_pos h1, if_pos h2, if_pos (h1.trans h2)] using hk'
    · have h1 : c < b := ha.lt_iff_gt.mp hbc
      have h2 : b < a := ha.lt_iff_gt.mp hab
      have hset : ({c, b, a} : Finset (Fin m)) = s := by
        rw [hseq]; ext x; simp only [mem_insert, mem_singleton]; tauto
      have hadm := hAdmits c b a h1 h2 (hset.symm ▸ hs)
      unfold Admits at hadm
      rw [if_neg (not_lt.mpr (hab.trans hbc).le)] at hadm
      have hqset : ({q c, q b, q a} : Finset ℕ) = {q a, q b, q c} := by
        ext x; simp only [mem_insert, mem_singleton]; tauto
      rw [hqset] at hadm
      have hk' := hA (q a) (hqS a) (q b) (hqS b) (q c) (hqS c) hab hbc _ _ _ hadm
      change keep H p_pair v G δ_edge τ θ (blk a) (blk b) (blk c) _ at hk'
      have hn1 : ¬ a < b := not_lt.mpr h2.le
      have hn2 : ¬ b < c := not_lt.mpr h1.le
      have hn3 : ¬ a < c := not_lt.mpr (h1.trans h2).le
      simpa only [col, if_neg hn1, if_neg hn2, if_neg hn3] using hk'
  let Ep : Finset (Pair m) := univ.filter fun e => q e.1 < q e.2 ∧ ∃ s ∈ T, e.1 ∈ s ∧ e.2 ∈ s
  let B : (Fin m → X) → Prop := fun x =>
    ∀ e ∈ Ep, p_pair (vmap e.1 (x e.1), vmap e.2 (x e.2)) = col e.1 e.2
  let fK : Kern W := fun e x y => matchColor p_pair v (blk e.1) (blk e.2) (col e.1 e.2) x y
  let mK : Pair m → ℝ := fun e => freq p_pair v (blk e.1) (blk e.2) (col e.1 e.2)
  let P_prod : ℝ := ∏ e ∈ Ep, mK e
  have hEp_freq : ∀ e ∈ Ep, τ ≤ mK e := by
    intro e he
    obtain ⟨hqlt, s, hsT, he1, he2⟩ := (mem_filter.mp he).2
    obtain ⟨a, b, c, hab, hbc, hseq, _⟩ := triple_order (hT s hsT) hqOrd
    have hk := hkeep_s s hsT a b c hab hbc hseq
    rw [hseq] at he1 he2
    simp only [mem_insert, mem_singleton] at he1 he2
    dsimp only [mK]
    rcases he1 with h1 | h1 | h1 <;> rcases he2 with h2 | h2 | h2 <;>
      rw [h1, h2] at hqlt ⊢
    · exact (lt_irrefl _ hqlt).elim
    · exact hk.2.1
    · exact hk.2.2.2.1
    · exact (lt_asymm hab hqlt).elim
    · exact (lt_irrefl _ hqlt).elim
    · exact hk.2.2.1
    · exact (lt_asymm (hab.trans hbc) hqlt).elim
    · exact (lt_asymm hbc hqlt).elim
    · exact (lt_irrefl _ hqlt).elim
  have hEp_card : Ep.card ≤ m ^ 2 + 1 := by
    have h1 : Ep.card ≤ (univ : Finset (Pair m)).card := card_le_card (subset_univ _)
    simp only [Pair, card_univ, Fintype.card_prod, Fintype.card_fin] at h1
    nlinarith
  have hP_low : τ ^ (m ^ 2 + 1) ≤ P_prod := by
    have h1 : τ ^ Ep.card ≤ P_prod := by
      calc
        _ = ∏ _e ∈ Ep, τ := by simp
        _ ≤ ∏ e ∈ Ep, mK e := prod_le_prod (fun _ _ => hτ0.le) hEp_freq
    exact (pow_le_pow_of_le_one hτ0.le hτ1 hEp_card).trans h1
  have hP_pos : 0 < P_prod := (pow_pos hτ0 _).trans_le hP_low
  have hB_diag : mass B = 𝔼 y : Draw W, mask fK Ep y := by
    have hpt (x : Fin m → X) : bit (B x) = mask fK Ep (fun i => x i i) := by
      unfold mask fK matchColor
      by_cases hB : B x
      · rw [bit_on hB]
        symm
        apply prod_eq_one
        intro e he
        exact bit_on (hB e he)
      · rw [bit_off hB]
        unfold B at hB
        push Not at hB
        obtain ⟨e, he, hne⟩ := hB
        symm
        exact prod_eq_zero he (bit_off hne)
    unfold mass
    simp_rw [hpt]
    exact expect_diag (W := W) (mask fK Ep)
  have hB_count : |mass B - P_prod| ≤ (Ep.card : ℝ) * (2 * r) := by
    have hgc := graphCount fK mK (fun _ => (1 : ℝ)) Ep (d := 2 * r) (by
      intro e he
      have hqlt : q e.1 < q e.2 := (mem_filter.mp he).2.1
      have hne : e.1 ≠ e.2 := fun h => lt_irrefl _ (h ▸ hqlt)
      refine ⟨hne, ?_, fun _ _ => unitBit _, freqUnit _ _ _ _ _, ?_,
        sepOf hne (fun _ => by simp [unitVal]) (Or.inl fun _ _ => rfl)⟩
      · intro hrev
        exact lt_asymm hqlt (mem_filter.mp hrev).2.1
      · exact hclean (q e.1) (hqS e.1) (q e.2) (hqS e.2) hqlt.ne (col e.1 e.2))
    simpa [hB_diag, P_prod, Fintype.expect_const] using hgc
  have hB_low : P_prod / 2 ≤ mass B := by
    have h1 := (abs_le.mp hB_count).1
    have h2 : (Ep.card : ℝ) * (2 * r) ≤ 2 * ((m ^ 2 + 1 : ℕ) : ℝ) * r := by
      have : (Ep.card : ℝ) ≤ ((m ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hEp_card
      nlinarith
    linarith
  let κ : ℝ := θ * P_prod + 2 * ((m ^ 2 + 1 : ℕ) : ℝ) * r
  let τ_cut : ℝ := ξ / (α / (j : ℝ)) ^ 3
  let ρ : ℝ := κ + τ_cut
  have hρ_nn : 0 ≤ ρ := by
    have h1 : 0 ≤ τ_cut := div_nonneg hξ (pow_nonneg (div_nonneg hα.le hj_pos.le) 3)
    have h2 : 0 ≤ 2 * ((m ^ 2 + 1 : ℕ) : ℝ) * r := by positivity
    have h3 : 0 ≤ θ * P_prod := mul_nonneg hθ.le hP_pos.le
    dsimp [ρ, κ]
    linarith
  have hreg : ∀ s ∈ T, RegularOn B (actual H vmap s) s δ_edge ρ := by
    intro s hsT
    obtain ⟨a, b, c, hab, hbc, hseq, _⟩ := triple_order (hT s hsT) hqOrd
    have hab_ne : a ≠ b := fun h => lt_irrefl _ (h ▸ hab)
    have hac_ne : a ≠ c := fun h => lt_irrefl _ (h ▸ (hab.trans hbc))
    have hbc_ne : b ≠ c := fun h => lt_irrefl _ (h ▸ hbc)
    have hkeep := hkeep_s s hsT a b c hab hbc hseq
    have hTestB : Test s B := by
      apply test_finset_forall (hT s hsT) Ep
      intro e _ i hi1 hi2 x y hxy
      have h1 : x e.1 = y e.1 := hxy e.1 hi1.symm
      have h2 : x e.2 = y e.2 := hxy e.2 hi2.symm
      dsimp only
      rw [h1, h2]
    have hab_in : (a, b) ∈ Ep := mem_filter.mpr ⟨mem_univ _, hab, s, hsT, by simp [hseq]⟩
    have hbc_in : (b, c) ∈ Ep := mem_filter.mpr ⟨mem_univ _, hbc, s, hsT, by simp [hseq]⟩
    have hac_in : (a, c) ∈ Ep := mem_filter.mpr ⟨mem_univ _, hab.trans hbc, s, hsT, by simp [hseq]⟩
    have hg_low : ∀ x, B x → δ_edge ≤ model (host H) p_pair (vmap a (x a), vmap b (x b), vmap c (x c)) := by
      intro x hBx
      rw [modelEq]
      have h1 := hBx (a, b) hab_in
      have h2 := hBx (b, c) hbc_in
      have h3 := hBx (a, c) hac_in
      have hc_eq : colors p_pair (vmap a (x a), vmap b (x b), vmap c (x c)) = (col a b, col b c, col a c) := by
        simp [colors, h1, h2, h3]
      rw [hc_eq]
      exact hkeep.1
    have hL1 : (𝔼 x : Fin m → X,
        |model (host H) p_pair (vmap a (x a), vmap b (x b), vmap c (x c)) -
          G (vmap a (x a), vmap b (x b), vmap c (x c))| * bit (B x)) ≤ κ := by
      let tri : Finset (Pair m) := {(a, b), (b, c), (a, c)}
      let sout : Finset (Pair m) := Ep \ tri
      have htri_sub : tri ⊆ Ep := by
        intro e he
        simp only [tri, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      have hdisj : Disjoint sout tri := sdiff_disjoint
      have hunion : sout ∪ tri = Ep := sdiff_union_of_subset htri_sub
      have htri_card : tri.card = 3 := by
        refine card_eq_three.mpr ⟨(a, b), (b, c), (a, c), ?_, ?_, ?_, rfl⟩
        · simp [hab_ne]
        · simp [hbc_ne]
        · simp [hab_ne.symm]
      let F (y : Draw W) : ℝ :=
        bit (colors p_pair ((y a).val, (y b).val, (y c).val) = (col a b, col b c, col a c)) *
          errFn H p_pair G ((y a).val, (y b).val, (y c).val)
      have hF_unit (y : Draw W) : unitVal (F y) :=
        unitMul (unitBit _) (errFnUnit H p_pair hG _)
      have hdiag : (𝔼 x : Fin m → X,
          |model (host H) p_pair (vmap a (x a), vmap b (x b), vmap c (x c)) -
            G (vmap a (x a), vmap b (x b), vmap c (x c))| * bit (B x)) =
          𝔼 y : Draw W, mask fK sout y * F y := by
        have hpt (x : Fin m → X) :
            |model (host H) p_pair (vmap a (x a), vmap b (x b), vmap c (x c)) -
              G (vmap a (x a), vmap b (x b), vmap c (x c))| * bit (B x) =
              mask fK sout (fun i => x i i) * F (fun i => x i i) := by
          have hB_split : bit (B x) = mask fK sout (fun i => x i i) *
              bit (colors p_pair (vmap a (x a), vmap b (x b), vmap c (x c)) = (col a b, col b c, col a c)) := by
            have hfull : bit (B x) = mask fK Ep (fun i => x i i) := by
              unfold mask fK matchColor
              by_cases hB : B x
              · rw [bit_on hB]; symm; exact prod_eq_one fun e he => bit_on (hB e he)
              · rw [bit_off hB]; unfold B at hB; push Not at hB; obtain ⟨e, he, hne⟩ := hB
                symm; exact prod_eq_zero he (bit_off hne)
            rw [hfull, ← hunion]
            unfold mask
            rw [prod_union hdisj]
            congr 1
            have h1 : (a, b) ∉ ({(b, c), (a, c)} : Finset (Pair m)) := by simp [hab_ne, hbc_ne]
            have h2 : (b, c) ∉ ({(a, c)} : Finset (Pair m)) := by simp [hab_ne.symm]
            simp only [tri, prod_insert h1, prod_insert h2, prod_singleton, fK, matchColor, colors]
            rw [← bitAnd, ← bitAnd]
            have heq_c : (p_pair (vmap a (x a), vmap b (x b)) = col a b ∧
                p_pair (vmap b (x b), vmap c (x c)) = col b c ∧
                p_pair (vmap a (x a), vmap c (x c)) = col a c) ↔
                ((p_pair (vmap a (x a), vmap b (x b)), p_pair (vmap b (x b), vmap c (x c)),
                  p_pair (vmap a (x a), vmap c (x c))) = (col a b, col b c, col a c)) := by
              simp
            exact congrArg bit (propext heq_c)
          rw [hB_split, abs_sub_comm]
          dsimp [F, errFn, vmap]
          ring
        simp_rw [hpt]
        exact expect_diag (W := W) (fun y => mask fK sout y * F y)
      have hEF : (𝔼 y : Draw W, F y) = portion p_pair v (blk a) (blk b) (blk c) (errFn H p_pair G)
          (col a b, col b c, col a c) := by
        exact sampleThree (W := W) hab_ne hac_ne hbc_ne (fun (ya : W a) (yb : W b) (yc : W c) =>
          bit (colors p_pair (ya.val, yb.val, yc.val) = (col a b, col b c, col a c)) *
            errFn H p_pair G (ya.val, yb.val, yc.val))
      have hgc := graphCount fK mK F sout (d := 2 * r) (by
        intro e he
        have heEp : e ∈ Ep := (mem_sdiff.mp he).1
        have heNot : e ∉ tri := (mem_sdiff.mp he).2
        have hqlt : q e.1 < q e.2 := (mem_filter.mp heEp).2.1
        have hne : e.1 ≠ e.2 := fun h => lt_irrefl _ (h ▸ hqlt)
        refine ⟨hne, ?_, fun _ _ => unitBit _, freqUnit _ _ _ _ _,
          hclean (q e.1) (hqS e.1) (q e.2) (hqS e.2) hqlt.ne (col e.1 e.2), ?_⟩
        · intro hrev
          exact lt_asymm hqlt (mem_filter.mp (mem_sdiff.mp hrev).1).2.1
        · apply sepOf hne hF_unit
          have hnot_both : ¬ ((e.1 = a ∨ e.1 = b ∨ e.1 = c) ∧ (e.2 = a ∨ e.2 = b ∨ e.2 = c)) := by
            rintro ⟨h1, h2⟩
            apply heNot
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
            · exact (hne (h1.trans h2.symm)).elim
            · rw [show e = (a, b) from Prod.ext h1 h2]; simp [tri]
            · rw [show e = (a, c) from Prod.ext h1 h2]; simp [tri]
            · exact (lt_asymm hab (h1 ▸ h2 ▸ hqlt)).elim
            · exact (hne (h1.trans h2.symm)).elim
            · rw [show e = (b, c) from Prod.ext h1 h2]; simp [tri]
            · exact (lt_asymm (hab.trans hbc) (h1 ▸ h2 ▸ hqlt)).elim
            · exact (lt_asymm hbc (h1 ▸ h2 ▸ hqlt)).elim
            · exact (hne (h1.trans h2.symm)).elim
          by_cases h1 : e.1 = a ∨ e.1 = b ∨ e.1 = c
          · right
            have h2 : e.2 ≠ a ∧ e.2 ≠ b ∧ e.2 ≠ c := by tauto
            intro y z
            dsimp [F]
            simp [update_of_ne h2.1.symm, update_of_ne h2.2.1.symm, update_of_ne h2.2.2.symm]
          · left
            have h1' : e.1 ≠ a ∧ e.1 ≠ b ∧ e.1 ≠ c := by tauto
            intro y z
            dsimp [F]
            simp [update_of_ne h1'.1.symm, update_of_ne h1'.2.1.symm, update_of_ne h1'.2.2.symm])
      have hprod_split : (∏ e ∈ sout, mK e) * mass3 p_pair v (blk a) (blk b) (blk c)
          (col a b, col b c, col a c) = P_prod := by
        dsimp [P_prod]
        rw [← hunion, prod_union hdisj]
        congr 1
        have h1 : (a, b) ∉ ({(b, c), (a, c)} : Finset (Pair m)) := by simp [hab_ne, hbc_ne]
        have h2 : (b, c) ∉ ({(a, c)} : Finset (Pair m)) := by simp [hab_ne.symm]
        simp only [tri, prod_insert h1, prod_insert h2, prod_singleton, mass3, mK]
        ring
      have h_upper := (abs_le.mp hgc).2
      rw [hEF] at h_upper
      have hprod_nn : 0 ≤ ∏ e ∈ sout, mK e := prod_nonneg fun e _ => (freqUnit _ _ _ _ _).1
      have hstep := mul_le_mul_of_nonneg_left hkeep.2.2.2.2 hprod_nn
      have hsout_card : (sout.card : ℝ) ≤ ((m ^ 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card (sdiff_subset (s := Ep) (t := tri))).trans hEp_card
      rw [hdiag]
      nlinarith
    have hCut : CutClose (Test s) (fun x => bit (actual H vmap s x))
        (fun x => G (vmap a (x a), vmap b (x b), vmap c (x c))) τ_cut := by
      have hc0 := cutCloseOfTiny htiny blk hprob_pos s hseq hab_ne hac_ne hbc_ne
      intro P hP
      refine (hc0 P hP).trans ?_
      apply div_le_div_of_nonneg_left hξ (pow_pos (div_pos hα hj_pos) 3)
      have hpa := hprob_blk a
      have hpb := hprob_blk b
      have hpc := hprob_blk c
      have hαj : 0 ≤ α / (j : ℝ) := div_nonneg hα.le hj_pos.le
      rw [pow_succ, pow_succ, pow_one]
      exact mul_le_mul (mul_le_mul hpa hpb hαj (hprob_pos a).le) hpc hαj
        (mul_nonneg (hprob_pos a).le (hprob_pos b).le)
    exact regular_of_cut hTestB hg_low hL1 hCut
  have hT_card : T.card ≤ m ^ 3 + 1 := by
    have hsub : T ⊆ (univ : Finset (Fin m)).powersetCard 3 := fun s hs =>
      mem_powersetCard.mpr ⟨subset_univ _, hT s hs⟩
    have hc := card_le_card hsub
    rw [card_powersetCard, card_univ, Fintype.card_fin] at hc
    exact hc.trans ((choose_three_le_cube m).trans (Nat.le_succ _))
  have herr_final : (T.card : ℝ) * ρ < δ_edge ^ T.card * mass B := by
    have hδ_pow : δ_edge ^ (m ^ 3 + 1) ≤ δ_edge ^ T.card :=
      pow_le_pow_of_le_one hδe.1 hδe.2 hT_card
    have hT_le : (T.card : ℝ) ≤ ((m ^ 3 + 1 : ℕ) : ℝ) := by exact_mod_cast hT_card
    have hδ_pos : 0 < δ_edge ^ (m ^ 3 + 1) := by
      have : 0 < ((m ^ 3 + 1 : ℕ) : ℝ) * θ := by positivity
      linarith
    have ht1 : (T.card : ℝ) * (θ * P_prod) ≤ (δ_edge ^ T.card / 4) * P_prod := by
      have h1 : (T.card : ℝ) * θ ≤ δ_edge ^ T.card / 4 := by
        calc
          _ ≤ ((m ^ 3 + 1 : ℕ) : ℝ) * θ := mul_le_mul_of_nonneg_right hT_le hθ.le
          _ ≤ δ_edge ^ (m ^ 3 + 1) / 4 := h_theta
          _ ≤ δ_edge ^ T.card / 4 := div_le_div_of_nonneg_right hδ_pow (by norm_num)
      have := mul_le_mul_of_nonneg_right h1 hP_pos.le
      linarith
    have ht2 : (T.card : ℝ) * (2 * ((m ^ 2 + 1 : ℕ) : ℝ) * r) ≤ (δ_edge ^ T.card / 16) * P_prod := by
      calc
        _ ≤ ((m ^ 3 + 1 : ℕ) : ℝ) * (2 * ((m ^ 2 + 1 : ℕ) : ℝ) * r) :=
          mul_le_mul_of_nonneg_right hT_le (by positivity)
        _ ≤ (δ_edge ^ (m ^ 3 + 1) / 16) * τ ^ (m ^ 2 + 1) := h_r2
        _ ≤ (δ_edge ^ T.card / 16) * P_prod :=
          mul_le_mul (div_le_div_of_nonneg_right hδ_pow (by norm_num)) hP_low (pow_nonneg hτ0.le _)
            (div_nonneg (pow_nonneg hδe.1 _) (by norm_num))
    have ht3 : (T.card : ℝ) * τ_cut < (δ_edge ^ T.card / 16) * P_prod := by
      calc
        _ ≤ ((m ^ 3 + 1 : ℕ) : ℝ) * τ_cut :=
          mul_le_mul_of_nonneg_right hT_le (div_nonneg hξ (pow_nonneg (div_nonneg hα.le hj_pos.le) 3))
        _ < (δ_edge ^ (m ^ 3 + 1) / 16) * τ ^ (m ^ 2 + 1) := h_xi
        _ ≤ (δ_edge ^ T.card / 16) * P_prod :=
          mul_le_mul (div_le_div_of_nonneg_right hδ_pow (by norm_num)) hP_low (pow_nonneg hτ0.le _)
            (div_nonneg (pow_nonneg hδe.1 _) (by norm_num))
    have hmass_prod : (δ_edge ^ T.card / 2) * P_prod ≤ δ_edge ^ T.card * mass B := by
      have := mul_le_mul_of_nonneg_left hB_low (pow_nonneg hδe.1 T.card)
      linarith
    have hpos_prod : 0 < δ_edge ^ T.card * P_prod :=
      mul_pos (hδ_pos.trans_le hδ_pow) hP_pos
    dsimp [ρ, κ]
    linarith
  exact ⟨X, inferInstance, inferInstance, vmap, B, δ_edge, ρ, hv_inj, hδe, hρ_nn, hreg, herr_final⟩

end CutAndLift

end
end Reg
end Quarter


/-! Complete extraction theorem and final assembly of Theorem 1.4 of arXiv 2305.11749v4. -/

namespace Quarter
namespace Reg

open Finset Function OMA.S_arxiv_2305_11749
open scoped BigOperators

noncomputable section

lemma host_perm {n : ℕ} (H : Edges n) (a b c a' b' c' : Fin n)
    (h : ({a, b, c} : Finset (Fin n)) = {a', b', c'}) :
    host H (a, b, c) = host H (a', b', c') := by
  unfold host; rw [h]

lemma tripleAvg_swap12 {n j : ℕ} (H : Edges n) (v : Fin n → Fin j) (a b c : Fin j) :
    tripleAvg v a b c (host H) = tripleAvg v b a c (host H) := by
  unfold tripleAvg
  rw [expect_comm]
  apply expect_congr rfl; intro y _
  apply expect_congr rfl; intro x _
  apply expect_congr rfl; intro z _
  exact host_perm H _ _ _ _ _ _ (by ext u; simp only [mem_insert, mem_singleton]; tauto)

lemma tripleAvg_swap23 {n j : ℕ} (H : Edges n) (v : Fin n → Fin j) (a b c : Fin j) :
    tripleAvg v a b c (host H) = tripleAvg v a c b (host H) := by
  unfold tripleAvg
  apply expect_congr rfl; intro x _
  rw [expect_comm]
  apply expect_congr rfl; intro z _
  apply expect_congr rfl; intro y _
  exact host_perm H _ _ _ _ _ _ (by ext u; simp only [mem_insert, mem_singleton]; tauto)

lemma tripleAvg_sort {n j : ℕ} (H : Edges n) (v : Fin n → Fin j)
    {a b c : Fin j} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : Fin j, x < y ∧ y < z ∧ ({a.val, b.val, c.val} : Finset ℕ) = {x.val, y.val, z.val} ∧
      tripleAvg v a b c (host H) = tripleAvg v x y z (host H) := by
  have h1 : a < b ∨ b < a := lt_or_gt_of_ne hab
  have h2 : a < c ∨ c < a := lt_or_gt_of_ne hac
  have h3 : b < c ∨ c < b := lt_or_gt_of_ne hbc
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact ⟨a, b, c, h1, h3, rfl, rfl⟩
  · exact ⟨a, c, b, h2, h3, by ext u; simp only [mem_insert, mem_singleton]; tauto,
      tripleAvg_swap23 H v a b c⟩
  · exact (lt_asymm (h1.trans h3) h2).elim
  · refine ⟨c, a, b, h2, h1, by ext u; simp only [mem_insert, mem_singleton]; tauto, ?_⟩
    rw [tripleAvg_swap23, tripleAvg_swap12]
  · refine ⟨b, a, c, h1, h2, by ext u; simp only [mem_insert, mem_singleton]; tauto, ?_⟩
    exact tripleAvg_swap12 H v a b c
  · exact (lt_asymm (h3.trans h1) h2).elim
  · refine ⟨b, c, a, h3, h2, by ext u; simp only [mem_insert, mem_singleton]; tauto, ?_⟩
    rw [tripleAvg_swap12, tripleAvg_swap23]
  · refine ⟨c, b, a, h3, h1, by ext u; simp only [mem_insert, mem_singleton]; tauto, ?_⟩
    rw [tripleAvg_swap12, tripleAvg_swap23, tripleAvg_swap12]

lemma slot_expect_sum {k M : ℕ} [NeZero M] (s1 s2 s3 : Fin M → Fin k) (P : Col k → Prop) :
    (𝔼 u3 : Fin M, 𝔼 u1 : Fin M, 𝔼 u2 : Fin M, bit (P (s1 u1, s2 u2, s3 u3))) =
      open scoped Classical in
      ∑ z : Col k, if P z then
        mass (fun u => s1 u = z.1) * mass (fun u => s2 u = z.2.1) * mass (fun u => s3 u = z.2.2)
      else 0 := by
  classical
  have hpt (u3 u1 u2 : Fin M) :
      bit (P (s1 u1, s2 u2, s3 u3)) =
        ∑ z : Col k, (if P z then (1 : ℝ) else 0) *
          (bit (s1 u1 = z.1) * bit (s2 u2 = z.2.1) * bit (s3 u3 = z.2.2)) := by
    rw [sum_eq_single (s1 u1, s2 u2, s3 u3)]
    · simp [bit]
    · intro z _ hne
      have : bit (s1 u1 = z.1) * bit (s2 u2 = z.2.1) * bit (s3 u3 = z.2.2) = 0 := by
        rcases z with ⟨c1, c2, c3⟩
        by_cases h1 : s1 u1 = c1
        · by_cases h2 : s2 u2 = c2
          · by_cases h3 : s3 u3 = c3
            · exact (hne (by simp [h1, h2, h3])).elim
            · simp [bit_off h3]
          · simp [bit_off h2]
        · simp [bit_off h1]
      rw [this, mul_zero]
    · simp
  simp_rw [hpt, expect_sum_comm]
  apply sum_congr rfl; intro z _
  simp_rw [← mul_expect]
  have hfac : (𝔼 u3 : Fin M, 𝔼 u1 : Fin M, 𝔼 u2 : Fin M,
      bit (s1 u1 = z.1) * bit (s2 u2 = z.2.1) * bit (s3 u3 = z.2.2)) =
      mass (fun u => s1 u = z.1) * mass (fun u => s2 u = z.2.1) * mass (fun u => s3 u = z.2.2) := by
    calc
      _ = 𝔼 u3 : Fin M, 𝔼 u1 : Fin M,
            (bit (s1 u1 = z.1) * (𝔼 u2 : Fin M, bit (s2 u2 = z.2.1))) * bit (s3 u3 = z.2.2) := by
        apply expect_congr rfl; intro u3 _
        apply expect_congr rfl; intro u1 _
        rw [← expect_mul, ← mul_expect]
      _ = 𝔼 u3 : Fin M, ((𝔼 u1 : Fin M, bit (s1 u1 = z.1)) *
            (𝔼 u2 : Fin M, bit (s2 u2 = z.2.1))) * bit (s3 u3 = z.2.2) := by
        apply expect_congr rfl; intro u3 _
        rw [← expect_mul, ← expect_mul]
      _ = _ := by rw [← mul_expect]; rfl
  rw [hfac]
  split_ifs <;> ring

lemma choose_three_ge {n : ℕ} (hn : 6 ≤ n) : (n : ℝ) ^ 3 / 24 ≤ (n.choose 3 : ℝ) := by
  have h1 : 6 * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n 2)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_choose_two] at e
    norm_num at e
    linarith
  have hn' : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith
  have h3 : (n : ℝ) ^ 3 ≤ 4 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ n by linarith)
    linarith
  linarith

set_option maxHeartbeats 1600000 in
theorem extraction (m : ℕ) : Extraction m := by
  classical
  intro ε hε N
  by_cases hbig : 1 < 1 / 4 + 2 * ε
  · let Δ := 1 / 4 + 2 * ε - 1
    have hΔ : 0 < Δ := by dsimp [Δ]; linarith
    refine ⟨Δ / 48, by positivity, 6, ?_⟩
    intro n hn H hH hU
    exfalso
    have hcard : ((H.filter (· ⊆ univ)).card : ℝ) ≤ (n.choose 3 : ℝ) := by
      have hsub : H.filter (· ⊆ univ) ⊆ (univ : Finset (Fin n)).powersetCard 3 := fun s hs =>
        mem_powersetCard.mpr ⟨subset_univ _, hH s (mem_filter.mp hs).1⟩
      have hc := card_le_card hsub
      rw [card_powersetCard, card_univ, Fintype.card_fin] at hc
      exact_mod_cast hc
    have hu := hU univ
    rw [card_univ, Fintype.card_fin] at hu
    have hch := choose_three_ge hn
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    have h1 : Δ * ((n : ℝ) ^ 3 / 24) ≤ Δ * (n.choose 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hch hΔ.le
    have h2 : (1 / 4 + 2 * ε - 1) / 48 * (n : ℝ) ^ 3 < (1 / 4 + 2 * ε - 1) * ((n : ℝ) ^ 3 / 24) := by
      nlinarith
    dsimp [Δ] at hu h1
    linarith
  have hε_le : 1 / 4 + 2 * ε ≤ 1 := not_lt.mp hbig
  let δ_edge : ℝ := ε / 8
  have hδe_pos : 0 < δ_edge := by positivity
  have hδe : δ_edge ∈ Set.Icc (0 : ℝ) 1 := ⟨hδe_pos.le, by dsimp [δ_edge]; linarith⟩
  let Tmax : ℕ := m ^ 3 + 1
  let Pmax : ℕ := m ^ 2 + 1
  let θ : ℝ := δ_edge ^ Tmax / (4 * (Tmax : ℝ))
  have hθ : 0 < θ := by positivity
  let b : ℕ := max 3 (Nat.ceil (36 / ε) + 1)
  have hb3 : 3 ≤ b := le_max_left _ _
  let _ : NeZero b := ⟨by omega⟩
  have hb_gap : 9 / (b : ℝ) < ε / 4 := by
    have hb_gt : 36 / ε < (b : ℝ) := by
      have h1 : (Nat.ceil (36 / ε) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast le_max_right 3 _
      have h2 : 36 / ε ≤ (Nat.ceil (36 / ε) : ℝ) := Nat.le_ceil _
      linarith
    have hb_pos : 0 < (b : ℝ) := by positivity
    rw [div_lt_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 4)]
    have := (div_lt_iff₀ hε).mp hb_gt
    linarith
  obtain ⟨R₀, hR₀⟩ := finiteRamsey ℕ Bool 3 (max N b)
  let R : ℕ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : R₀ ≤ R := le_max_left _ _
  let b₀ : ℕ := 16 * R ^ 2
  have hb₀_pos : 0 < b₀ := by dsimp [b₀]; positivity
  let _ : NeZero b₀ := ⟨hb₀_pos.ne'⟩
  let α : ℝ := 1 / (8 * (R : ℝ))
  have hα : 0 < α := by positivity
  let δ_tri : ℝ := min (ε / 16) (θ * ε / 16)
  have hδt : 0 < δ_tri := lt_min (by positivity) (by positivity)
  let δ_L1 : ℝ := δ_tri / (8 * (R : ℝ) ^ 3)
  have hδL : 0 < δ_L1 := by positivity
  let τ : ℕ → ℝ := fun k => ε / (64 * ((max k 1 : ℕ) : ℝ))
  have hτ_pos : ∀ k, 0 < τ k := fun k => by
    have : 0 < ((max k 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [τ]; positivity
  have hτ_le1 : ∀ k, τ k ≤ 1 := fun k => by
    have h1 : (1 : ℝ) ≤ ((max k 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right k 1
    dsimp [τ]
    rw [div_le_one (by positivity)]
    linarith
  let r : ℕ → ℝ := fun k =>
    min (ε / (256 * ((max k 1 : ℕ) : ℝ) ^ 3))
      ((δ_edge ^ Tmax * (τ k) ^ Pmax) / (32 * (Tmax : ℝ) * (Pmax : ℝ)))
  have hr_pos : ∀ k, 0 < r k := fun k => by
    have : 0 < ((max k 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have := hτ_pos k
    dsimp [r]; exact lt_min (by positivity) (by positivity)
  let η : ℕ → ℝ := fun k => r k / (8 * (R : ℝ) ^ 2 * ((max k 1 : ℕ) : ℝ))
  have hη_pos : ∀ k, 0 < η k := fun k => by
    have : 0 < ((max k 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have := hr_pos k
    dsimp [η]; positivity
  let ξ : ℕ → ℕ → ℝ := fun k j =>
    min ((ε / 16) * (α / ((max j 1 : ℕ) : ℝ)) ^ 3)
      (((δ_edge ^ Tmax * (τ k) ^ Pmax) / (32 * (Tmax : ℝ))) * (α / ((max j 1 : ℕ) : ℝ)) ^ 3)
  have hξ_pos : ∀ k j, 0 < ξ k j := fun k j => by
    have : 0 < ((max j 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have := hτ_pos k
    dsimp [ξ]; exact lt_min (by positivity) (by positivity)
  obtain ⟨K, J, hSP⟩ := strongPartition b₀ hδL η hη_pos ξ hξ_pos
  let Jmax : ℕ := max 1 ((Finset.range (K + 1)).sup J)
  have hJmax1 : 1 ≤ Jmax := le_max_left _ _
  have hJmax_pos : 0 < (Jmax : ℝ) := by exact_mod_cast hJmax1
  let μ : ℝ := (ε / 384) * ((b : ℝ) * α / (2 * (Jmax : ℝ))) ^ 3
  have hμ_pos : 0 < μ := by positivity
  let n₀ : ℕ := max b₀ (max (Nat.ceil (2 * (Jmax : ℝ) / α) + 1)
    (Nat.ceil (12 * (Jmax : ℝ) / ((b : ℝ) * α)) + 1))
  refine ⟨μ, hμ_pos, n₀, ?_⟩
  intro n hn H hH hU
  have hn_b₀ : b₀ ≤ n := (le_max_left _ _).trans hn
  have hn_pos : 0 < n := lt_of_lt_of_le hb₀_pos hn_b₀
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  obtain ⟨k, hkK, p_pair, v, G, href, hpc, hG, herr, htiny⟩ :=
    hSP (Fin n) (host H) (equipartition b₀ n) (hostUnit H)
  have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (p_pair (⟨0, hn_pos⟩, ⟨0, hn_pos⟩)).isLt
  let _ : NeZero k := ⟨hk_pos.ne'⟩
  have hJk_pos : 0 < J k := lt_of_le_of_lt (Nat.zero_le _) (v ⟨0, hn_pos⟩).isLt
  have hJk_le : J k ≤ Jmax :=
    (le_sup (f := J) (mem_range.mpr (Nat.lt_succ_of_le hkK))).trans (le_max_right _ _)
  have hk_max : max k 1 = k := max_eq_left hk_pos
  have hj_max : max (J k) 1 = J k := max_eq_left hJk_pos
  have hη_bound : 8 * (R : ℝ) ^ 2 * η k * (k : ℝ) ≤ r k := by
    have hk_r : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hR_r : 0 < (R : ℝ) := by exact_mod_cast hR1
    dsimp [η]; rw [hk_max]
    have : 8 * (R : ℝ) ^ 2 * (r k / (8 * (R : ℝ) ^ 2 * (k : ℝ))) * (k : ℝ) = r k := by field_simp
    exact this.le
  have hδL_bound : 8 * (R : ℝ) ^ 3 * δ_L1 ≤ δ_tri := by
    have hR_r : 0 < (R : ℝ) := by exact_mod_cast hR1
    dsimp [δ_L1]
    have : 8 * (R : ℝ) ^ 3 * (δ_tri / (8 * (R : ℝ) ^ 3)) = δ_tri := by field_simp
    exact this.le
  obtain ⟨a, ha_prob, ha_clean, ha_err⟩ := selectGoodBlocks hR1 hn_b₀ le_rfl href rfl
    (hr_pos k) hη_bound hδt hδL_bound hpc herr
  let S₀ : Finset ℕ := univ.image (fun i : Fin R => (a i).val)
  have hS₀_card : S₀.card = R := by
    rw [card_image_of_injective _ (fun x y h => a.injective (Fin.ext h)), card_univ, Fintype.card_fin]
  have hS₀_lt : ∀ x ∈ S₀, x < J k := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (a i).isLt
  have hS₀_mem : ∀ x (hx : x ∈ S₀), ∃ i : Fin R, a i = ⟨x, hS₀_lt x hx⟩ := by
    intro x hx
    obtain ⟨i, _, hix⟩ := mem_image.mp hx
    exact ⟨i, Fin.ext hix⟩
  let c_ram : Finset ℕ → Bool := fun s =>
    decide (∃ x y z : Fin (J k), x < y ∧ y < z ∧ s = {x.val, y.val, z.val} ∧
      1 / 4 + 3 * ε / 2 ≤ tripleAvg v x y z (host H))
  obtain ⟨S, hSS₀, hScard, col_ram, hmono⟩ := hR₀ S₀ (by omega) c_ram
  have hS_lt : ∀ x ∈ S, x < J k := fun x hx => hS₀_lt x (hSS₀ hx)
  have hS_prob : ∀ x (hx : x ∈ S), α / (J k : ℝ) ≤ prob v ⟨x, hS_lt x hx⟩ := by
    intro x hx
    obtain ⟨i, hi⟩ := hS₀_mem x (hSS₀ hx)
    rw [← hi]; exact ha_prob i
  have hS_clean : ∀ x (hx : x ∈ S), ∀ y (hy : y ∈ S), x ≠ y →
      clean p_pair v (2 * r k) ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ := by
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := hS₀_mem x (hSS₀ hx)
    obtain ⟨i', hi'⟩ := hS₀_mem y (hSS₀ hy)
    have hne : i ≠ i' := fun h => hxy (by
      have h1 : (a i).val = x := congrArg Fin.val hi
      have h2 : (a i').val = y := congrArg Fin.val hi'
      rw [← h1, ← h2, h])
    rw [← hi, ← hi']
    exact ha_clean i i' hne
  have hS_err : ∀ x (hx : x ∈ S), ∀ y (hy : y ∈ S), ∀ z (hz : z ∈ S),
      x ≠ y → x ≠ z → y ≠ z →
      tripleAvg v ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ (errFn H p_pair G) ≤ δ_tri := by
    intro x hx y hy z hz hxy hxz hyz
    obtain ⟨i1, hi1⟩ := hS₀_mem x (hSS₀ hx)
    obtain ⟨i2, hi2⟩ := hS₀_mem y (hSS₀ hy)
    obtain ⟨i3, hi3⟩ := hS₀_mem z (hSS₀ hz)
    have hx1 : (a i1).val = x := congrArg Fin.val hi1
    have hy2 : (a i2).val = y := congrArg Fin.val hi2
    have hz3 : (a i3).val = z := congrArg Fin.val hi3
    have h12 : i1 ≠ i2 := fun h => hxy (by rw [← hx1, ← hy2, h])
    have h13 : i1 ≠ i3 := fun h => hxz (by rw [← hx1, ← hz3, h])
    have h23 : i2 ≠ i3 := fun h => hyz (by rw [← hy2, ← hz3, h])
    rw [← hi1, ← hi2, ← hi3]
    exact ha_err i1 i2 i3 h12 h13 h23
  have hcol_true : col_ram = true := by
    by_contra hfalse
    have hcol_f : col_ram = false := by cases col_ram <;> simp_all
    obtain ⟨B, hBS, hBcard⟩ := exists_subset_card_eq ((le_max_right N b).trans hScard)
    let eB := B.orderEmbOfFin hBcard
    let blkB : Fin b → Fin (J k) := fun i => ⟨eB i, hS_lt (eB i) (hBS (orderEmbOfFin_mem B hBcard i))⟩
    have hblkB_inj : Injective blkB := fun i₁ i₂ h => eB.injective (congrArg Fin.val h)
    let t := Nat.floor ((α / (Jmax : ℝ)) * (n : ℝ))
    have hn1 : 2 * (Jmax : ℝ) / α < (n : ℝ) := by
      have h1 : (Nat.ceil (2 * (Jmax : ℝ) / α) + 1 : ℕ) ≤ n :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      have h2 : 2 * (Jmax : ℝ) / α ≤ (Nat.ceil (2 * (Jmax : ℝ) / α) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil (2 * (Jmax : ℝ) / α) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hn2 : 12 * (Jmax : ℝ) / ((b : ℝ) * α) < (n : ℝ) := by
      have h1 : (Nat.ceil (12 * (Jmax : ℝ) / ((b : ℝ) * α)) + 1 : ℕ) ≤ n :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hn)
      have h2 : 12 * (Jmax : ℝ) / ((b : ℝ) * α) ≤
          (Nat.ceil (12 * (Jmax : ℝ) / ((b : ℝ) * α)) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil (12 * (Jmax : ℝ) / ((b : ℝ) * α)) : ℝ) + 1) ≤ (n : ℝ) := by
        exact_mod_cast h1
      linarith
    have hαn : 2 ≤ (α / (Jmax : ℝ)) * (n : ℝ) := by
      have h1 := (div_lt_iff₀ hα).mp hn1
      rw [div_mul_eq_mul_div, le_div_iff₀ hJmax_pos]
      linarith
    have ht_low : (α / (2 * (Jmax : ℝ))) * (n : ℝ) ≤ (t : ℝ) := by
      have hfl : (α / (Jmax : ℝ)) * (n : ℝ) - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
      have hhalf : (α / (2 * (Jmax : ℝ))) * (n : ℝ) = ((α / (Jmax : ℝ)) * (n : ℝ)) / 2 := by ring
      linarith
    have ht_pos : 1 ≤ t := by
      have : (1 : ℝ) < (t : ℝ) := by
        have := Nat.sub_one_lt_floor ((α / (Jmax : ℝ)) * (n : ℝ))
        linarith
      exact_mod_cast this.le
    let _ : NeZero t := ⟨by omega⟩
    have hbt6 : 6 ≤ b * t := by
      have h1 : (6 : ℝ) ≤ (b : ℝ) * (t : ℝ) := by
        have h2 := (div_lt_iff₀ (show 0 < (b : ℝ) * α by positivity)).mp hn2
        have h3 : 6 ≤ (b : ℝ) * ((α / (2 * (Jmax : ℝ))) * (n : ℝ)) := by
          rw [show (b : ℝ) * ((α / (2 * (Jmax : ℝ))) * (n : ℝ)) =
              ((b : ℝ) * α * (n : ℝ)) / (2 * (Jmax : ℝ)) by ring]
          rw [le_div_iff₀ (by positivity)]
          linarith
        exact h3.trans (mul_le_mul_of_nonneg_left ht_low (by positivity))
      exact_mod_cast h1
    have hμ_bound : μ * (n : ℝ) ^ 3 ≤ (ε / 4) * (((b * t).choose 3) : ℝ) := by
      have hch := choose_three_ge hbt6
      have hbt_low : ((b : ℝ) * α / (2 * (Jmax : ℝ))) * (n : ℝ) ≤ ((b * t : ℕ) : ℝ) := by
        rw [Nat.cast_mul, show ((b : ℝ) * α / (2 * (Jmax : ℝ))) * (n : ℝ) =
            (b : ℝ) * ((α / (2 * (Jmax : ℝ))) * (n : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left ht_low (show (0 : ℝ) ≤ (b : ℝ) by positivity)
      have hpow : (((b : ℝ) * α / (2 * (Jmax : ℝ))) * (n : ℝ)) ^ 3 ≤ ((b * t : ℕ) : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hbt_low 3
      rw [mul_pow] at hpow
      dsimp [μ]
      have h1 : (ε / 4) * (((b * t : ℕ) : ℝ) ^ 3 / 24) ≤ (ε / 4) * ((b * t).choose 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hch (by positivity)
      have h2 : (ε / 384) * ((b : ℝ) * α / (2 * (Jmax : ℝ))) ^ 3 * (n : ℝ) ^ 3 ≤
          (ε / 4) * (((b * t : ℕ) : ℝ) ^ 3 / 24) := by
        have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ ε / 96 by positivity)
        have hpos : 0 ≤ ((b : ℝ) * α / (2 * (Jmax : ℝ))) ^ 3 * (n : ℝ) ^ 3 := by positivity
        nlinarith
      exact h2.trans h1
    have hcardB : ∀ i : Fin b, t ≤ Fintype.card (Block v (blkB i)) := by
      intro i
      have hpr := hS_prob (eB i) (hBS (orderEmbOfFin_mem B hBcard i))
      have hle_j : (α / (Jmax : ℝ)) ≤ (α / (J k : ℝ)) :=
        div_le_div_of_nonneg_left hα.le (Nat.cast_pos.mpr hJk_pos) (by exact_mod_cast hJk_le)
      have hpr' : (α / (Jmax : ℝ)) ≤ prob v (blkB i) := hle_j.trans hpr
      unfold prob at hpr'
      rw [Fintype.card_fin, le_div_iff₀ (Nat.cast_pos.mpr hn_pos)] at hpr'
      have hfl : (t : ℝ) ≤ (α / (Jmax : ℝ)) * (n : ℝ) := Nat.floor_le (by positivity)
      exact_mod_cast (hfl.trans hpr')
    have hneB : ∀ i : Fin b, Nonempty (Block v (blkB i)) := fun i =>
      Fintype.card_pos_iff.mp (lt_of_lt_of_le ht_pos (hcardB i))
    have hlowB : ∀ i₁ i₂ i₃ : Fin b, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        tripleAvg v (blkB i₁) (blkB i₂) (blkB i₃) (host H) ≤ 1 / 4 + 3 * ε / 2 := by
      intro i₁ i₂ i₃ h12 h13 h23
      obtain ⟨x, y, z, hxy, hyz, hset, heq⟩ := tripleAvg_sort H v
        (fun h => h12 (hblkB_inj h)) (fun h => h13 (hblkB_inj h)) (fun h => h23 (hblkB_inj h))
      rw [heq]
      by_contra hgt
      push Not at hgt
      have hsub : ({(blkB i₁).val, (blkB i₂).val, (blkB i₃).val} : Finset ℕ) ⊆ S :=
        insert_subset (hBS (orderEmbOfFin_mem B hBcard i₁))
          (insert_subset (hBS (orderEmbOfFin_mem B hBcard i₂))
            (singleton_subset_iff.mpr (hBS (orderEmbOfFin_mem B hBcard i₃))))
      have hc3 : ({(blkB i₁).val, (blkB i₂).val, (blkB i₃).val} : Finset ℕ).card = 3 :=
        card_eq_three.mpr ⟨_, _, _, fun h => h12 (eB.injective h),
          fun h => h13 (eB.injective h), fun h => h23 (eB.injective h), rfl⟩
      have hm := hmono _ hsub hc3
      rw [hcol_f] at hm
      have htr : c_ram {(blkB i₁).val, (blkB i₂).val, (blkB i₃).val} = true := by
        dsimp [c_ram]
        exact decide_eq_true ⟨x, y, z, hxy, hyz, hset, hgt.le⟩
      rw [htr] at hm
      exact Bool.noConfusion hm
    exact uniformCut (V := fun i => Block v (blkB i)) hH
      (p := 1 / 4 + 2 * ε) (μ := μ) (γ := ε / 4) (d := 1 / 4 + 3 * ε / 2)
      ⟨by linarith, by linarith⟩ hU (by exact_mod_cast hb3) hμ_bound
      (by linarith) (by linarith) (by linarith)
      (fun i x => x.val) (fun _ _ _ h => Subtype.ext h)
      (fun i₁ i₂ x y h => hblkB_inj (by rw [← label x, ← label y, h]))
      hcardB hlowB
  have hS_dense : ∀ x (hx : x ∈ S), ∀ y (hy : y ∈ S), ∀ z (hz : z ∈ S), x < y → y < z →
      1 / 4 + 3 * ε / 2 ≤ tripleAvg v ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ (host H) := by
    intro x hx y hy z hz hxy hyz
    have hsub : ({x, y, z} : Finset ℕ) ⊆ S :=
      insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    have hc3 : ({x, y, z} : Finset ℕ).card = 3 :=
      card_eq_three.mpr ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩
    have hm := hmono _ hsub hc3
    rw [hcol_true] at hm
    obtain ⟨x', y', z', hxy', hyz', hset, hd⟩ := of_decide_eq_true hm
    have htri : x = x'.val ∧ y = y'.val ∧ z = z'.val := by
      have h1 : x ∈ ({x'.val, y'.val, z'.val} : Finset ℕ) := hset ▸ by simp
      have h2 : y ∈ ({x'.val, y'.val, z'.val} : Finset ℕ) := hset ▸ by simp
      have h3 : z ∈ ({x'.val, y'.val, z'.val} : Finset ℕ) := hset ▸ by simp
      have h1' : x'.val ∈ ({x, y, z} : Finset ℕ) := hset.symm ▸ by simp
      have h2' : y'.val ∈ ({x, y, z} : Finset ℕ) := hset.symm ▸ by simp
      have h3' : z'.val ∈ ({x, y, z} : Finset ℕ) := hset.symm ▸ by simp
      simp only [mem_insert, mem_singleton] at h1 h2 h3 h1' h2' h3'
      have hxy'' : x'.val < y'.val := hxy'
      have hyz'' : y'.val < z'.val := hyz'
      omega
    have ex : (⟨x, hS_lt x hx⟩ : Fin (J k)) = x' := Fin.ext htri.1
    have ey : (⟨y, hS_lt y hy⟩ : Fin (J k)) = y' := Fin.ext htri.2.1
    have ez : (⟨z, hS_lt z hz⟩ : Fin (J k)) = z' := Fin.ext htri.2.2
    rw [ex, ey, ez]
    exact hd
  let M : ℕ := max 1 (Nat.ceil (24 * (k : ℝ) ^ 3 / ε) + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  let _ : NeZero M := ⟨by omega⟩
  have hM_err : 3 * (k : ℝ) ^ 3 / (M : ℝ) ≤ ε / 8 := by
    have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 24 * (k : ℝ) ^ 3 / ε ≤ (M : ℝ) := by
      have h2 : (Nat.ceil (24 * (k : ℝ) ^ 3 / ε) : ℝ) ≤ (M : ℝ) := by
        have h2n : Nat.ceil (24 * (k : ℝ) ^ 3 / ε) ≤ M :=
          (Nat.le_succ _).trans (le_max_right 1 _)
        exact_mod_cast h2n
      exact (Nat.le_ceil _).trans h2
    have h2 := (div_le_iff₀ hε).mp h1
    rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hS_ne : ∀ x (hx : x ∈ S), Nonempty (Block v ⟨x, hS_lt x hx⟩) := fun x hx =>
    probPos (lt_of_lt_of_le (div_pos hα (Nat.cast_pos.mpr hJk_pos)) (hS_prob x hx))
  let slotMap : ℕ → ℕ → Fin M → Fin k := fun x y u =>
    if h : x ∈ S ∧ y ∈ S then
      let _ := hS_ne x h.1
      let _ := hS_ne y h.2
      slot (freq p_pair v ⟨x, hS_lt x h.1⟩ ⟨y, hS_lt y h.2⟩) (freqSum _ _ _ _) u
    else ⟨0, hk_pos⟩
  let A : Reduced (Fin M) := fun s u3 u1 u2 =>
    ∃ x, ∃ hx : x ∈ S, ∃ y, ∃ hy : y ∈ S, ∃ z, ∃ hz : z ∈ S, x < y ∧ y < z ∧ s = {x, y, z} ∧
      keep H p_pair v G δ_edge (τ k) θ ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩
        (slotMap x y u1, slotMap y z u2, slotMap x z u3)
  have hA_dense : DenseReduced A S (1 / 4 + ε) := by
    intro s hs hc
    let es := s.orderEmbOfFin hc
    let x := es ⟨0, by omega⟩
    let y := es ⟨1, by omega⟩
    let z := es ⟨2, by omega⟩
    have hxy : x < y := es.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hyz : y < z := es.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hx : x ∈ S := hs (orderEmbOfFin_mem s hc _)
    have hy : y ∈ S := hs (orderEmbOfFin_mem s hc _)
    have hz : z ∈ S := hs (orderEmbOfFin_mem s hc _)
    have hs_eq : s = {x, y, z} := by
      have hsub : ({x, y, z} : Finset ℕ) ⊆ s :=
        insert_subset (orderEmbOfFin_mem s hc _)
          (insert_subset (orderEmbOfFin_mem s hc _) (singleton_subset_iff.mpr (orderEmbOfFin_mem s hc _)))
      have hc' : ({x, y, z} : Finset ℕ).card = 3 :=
        card_eq_three.mpr ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩
      exact (eq_of_subset_of_card_le hsub (by rw [hc, hc'])).symm
    let _ := hS_ne x hx
    let _ := hS_ne y hy
    let _ := hS_ne z hz
    have hA_iff (u3 u1 u2 : Fin M) : A s u3 u1 u2 ↔
        keep H p_pair v G δ_edge (τ k) θ ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩
          (slotMap x y u1, slotMap y z u2, slotMap x z u3) := by
      constructor
      · rintro ⟨x', hx', y', hy', z', hz', hxy', hyz', hseq', hk'⟩
        have hset : ({x, y, z} : Finset ℕ) = {x', y', z'} := hs_eq.symm.trans hseq'
        have htri : x = x' ∧ y = y' ∧ z = z' := by
          have h1 : x ∈ ({x', y', z'} : Finset ℕ) := hset ▸ by simp
          have h2 : y ∈ ({x', y', z'} : Finset ℕ) := hset ▸ by simp
          have h3 : z ∈ ({x', y', z'} : Finset ℕ) := hset ▸ by simp
          have h1' : x' ∈ ({x, y, z} : Finset ℕ) := hset.symm ▸ by simp
          have h2' : y' ∈ ({x, y, z} : Finset ℕ) := hset.symm ▸ by simp
          have h3' : z' ∈ ({x, y, z} : Finset ℕ) := hset.symm ▸ by simp
          simp only [mem_insert, mem_singleton] at h1 h2 h3 h1' h2' h3'
          omega
        rcases htri with ⟨rfl, rfl, rfl⟩
        exact hk'
      · intro hk'
        exact ⟨x, hx, y, hy, z, hz, hxy, hyz, hs_eq, hk'⟩
    change 1 / 4 + ε ≤ 𝔼 u3 : Fin M, 𝔼 u1 : Fin M, 𝔼 u2 : Fin M, bit (A s u3 u1 u2)
    have hrew : (𝔼 u3 : Fin M, 𝔼 u1 : Fin M, 𝔼 u2 : Fin M, bit (A s u3 u1 u2)) =
        𝔼 u3 : Fin M, 𝔼 u1 : Fin M, 𝔼 u2 : Fin M,
          bit (keep H p_pair v G δ_edge (τ k) θ ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩
            (slotMap x y u1, slotMap y z u2, slotMap x z u3)) := by
      apply expect_congr rfl; intro u3 _
      apply expect_congr rfl; intro u1 _
      apply expect_congr rfl; intro u2 _
      exact congrArg bit (propext (hA_iff u3 u1 u2))
    rw [hrew, slot_expect_sum]
    have hq1 (c : Fin k) : |mass (fun u : Fin M => slotMap x y u = c) -
        freq p_pair v ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ c| ≤ 1 / (M : ℝ) := by
      simp only [slotMap, dif_pos (And.intro hx hy)]
      exact slot_approx (fun c' => (freqUnit _ _ _ _ c').1) (freqSum _ _ _ _) c
    have hq2 (c : Fin k) : |mass (fun u : Fin M => slotMap y z u = c) -
        freq p_pair v ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ c| ≤ 1 / (M : ℝ) := by
      simp only [slotMap, dif_pos (And.intro hy hz)]
      exact slot_approx (fun c' => (freqUnit _ _ _ _ c').1) (freqSum _ _ _ _) c
    have hq3 (c : Fin k) : |mass (fun u : Fin M => slotMap x z u = c) -
        freq p_pair v ⟨x, hS_lt x hx⟩ ⟨z, hS_lt z hz⟩ c| ≤ 1 / (M : ℝ) := by
      simp only [slotMap, dif_pos (And.intro hx hz)]
      exact slot_approx (fun c' => (freqUnit _ _ _ _ c').1) (freqSum _ _ _ _) c
    have hsum_diff :
        (∑ w : Col k, if keep H p_pair v G δ_edge (τ k) θ ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ w then
          mass3 p_pair v ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ w else 0) -
        3 * (k : ℝ) ^ 3 / (M : ℝ) ≤
        ∑ w : Col k, if keep H p_pair v G δ_edge (τ k) θ ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ w then
          mass (fun u => slotMap x y u = w.1) * mass (fun u => slotMap y z u = w.2.1) *
            mass (fun u => slotMap x z u = w.2.2) else 0 := by
      have hterm (w : Col k) :
          (if keep H p_pair v G δ_edge (τ k) θ ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ w then
            mass3 p_pair v ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ w else 0) - 3 / (M : ℝ) ≤
          if keep H p_pair v G δ_edge (τ k) θ ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ w then
            mass (fun u => slotMap x y u = w.1) * mass (fun u => slotMap y z u = w.2.1) *
              mass (fun u => slotMap x z u = w.2.2) else 0 := by
        split_ifs
        · have hd := prod3_diff (mass_mem _) (mass_mem _)
            (freqUnit _ _ _ _ _) (freqUnit _ _ _ _ _) (hq1 w.1) (hq2 w.2.1) (hq3 w.2.2)
          have h1 := (abs_le.mp hd).1
          have h3m : 3 * (1 / (M : ℝ)) = 3 / (M : ℝ) := by ring
          unfold mass3; linarith
        · have : 0 ≤ 3 / (M : ℝ) := by positivity
          linarith
      have hsum := sum_le_sum fun w (_ : w ∈ univ) => hterm w
      rw [sum_sub_distrib] at hsum
      have hc3 : (∑ _w : Col k, (3 / (M : ℝ))) = 3 * (k : ℝ) ^ 3 / (M : ℝ) := by
        simp [Col, Triple, Fintype.card_prod, pow_succ]; ring
      linarith
    have htiny_tri :
        |tripleAvg v ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ (host H) -
          tripleAvg v ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ G| ≤ ε / 16 := by
      have hpx := lt_of_lt_of_le (div_pos hα (Nat.cast_pos.mpr hJk_pos)) (hS_prob x hx)
      have hpy := lt_of_lt_of_le (div_pos hα (Nat.cast_pos.mpr hJk_pos)) (hS_prob y hy)
      have hpz := lt_of_lt_of_le (div_pos hα (Nat.cast_pos.mpr hJk_pos)) (hS_prob z hz)
      have ht0 := tinyOnBlock htiny v ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩
        hpx hpy hpz (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
      have heq_sub : (𝔼 a' : Block v ⟨x, hS_lt x hx⟩, 𝔼 b' : Block v ⟨y, hS_lt y hy⟩,
          𝔼 c' : Block v ⟨z, hS_lt z hz⟩,
            (host H (a', b', c') - G (a', b', c')) * bit (True ∧ True ∧ True)) =
          tripleAvg v ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ (host H) -
          tripleAvg v ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩ G := by
        unfold tripleAvg
        simp only [and_self, bit_on trivial, mul_one, expect_sub_distrib]
      rw [heq_sub] at ht0
      refine ht0.trans ?_
      have hαj : 0 < α / (J k : ℝ) := div_pos hα (Nat.cast_pos.mpr hJk_pos)
      have hprod : (α / (J k : ℝ)) ^ 3 ≤
          prob v ⟨x, hS_lt x hx⟩ * prob v ⟨y, hS_lt y hy⟩ * prob v ⟨z, hS_lt z hz⟩ := by
        rw [pow_succ, pow_succ, pow_one]
        exact mul_le_mul (mul_le_mul (hS_prob x hx) (hS_prob y hy) hαj.le hpx.le)
          (hS_prob z hz) hαj.le (mul_nonneg hpx.le hpy.le)
      have h1 : ξ k (J k) / (prob v ⟨x, hS_lt x hx⟩ * prob v ⟨y, hS_lt y hy⟩ * prob v ⟨z, hS_lt z hz⟩) ≤
          ξ k (J k) / (α / (J k : ℝ)) ^ 3 :=
        div_le_div_of_nonneg_left (hξ_pos k (J k)).le (pow_pos hαj 3) hprod
      have h2 : ξ k (J k) ≤ (ε / 16) * (α / (J k : ℝ)) ^ 3 := by
        dsimp [ξ]; rw [hj_max]; exact min_le_left _ _
      exact h1.trans ((div_le_iff₀ (pow_pos hαj 3)).mpr h2)
    have hkm := keptMassLower ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩
      (hr_pos k).le hθ hδe_pos.le (hτ_pos k).le
      (hS_clean x hx y hy hxy.ne) (hS_clean y hy z hz hyz.ne)
      (hS_err x hx y hy z hz hxy.ne (hxy.trans hyz).ne hyz.ne)
      htiny_tri (hS_dense x hx y hy z hz hxy hyz)
    have hb_dt1 : δ_tri ≤ ε / 16 := min_le_left _ _
    have hb_dt2 : δ_tri / θ ≤ ε / 16 := (div_le_iff₀ hθ).mpr (by
      have := min_le_right (ε / 16) (θ * ε / 16); linarith)
    have hb_tau : 3 * (k : ℝ) * τ k ≤ 3 * ε / 64 := by
      have hk_r : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      dsimp [τ]; rw [hk_max]
      have : 3 * (k : ℝ) * (ε / (64 * (k : ℝ))) = 3 * ε / 64 := by field_simp
      exact this.le
    have hb_rk : 4 * (k : ℝ) ^ 3 * r k ≤ ε / 64 := by
      have hk_r : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hr1 : r k ≤ ε / (256 * (k : ℝ) ^ 3) := by
        dsimp [r]; rw [hk_max]; exact min_le_left _ _
      have := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 4 * (k : ℝ) ^ 3 by positivity)
      have heq : 4 * (k : ℝ) ^ 3 * (ε / (256 * (k : ℝ) ^ 3)) = ε / 64 := by field_simp; ring
      linarith
    dsimp [δ_edge] at hkm
    linarith
  refine ⟨S, (le_max_left N b).trans hScard, Fin M, inferInstance, inferInstance, A, hA_dense, ?_⟩
  intro T hT hM
  have hA_elim : ∀ x (hx : x ∈ S), ∀ y (hy : y ∈ S), ∀ z (hz : z ∈ S), x < y → y < z →
      ∀ u3 u1 u2, A {x, y, z} u3 u1 u2 →
        keep H p_pair v G δ_edge (τ k) θ ⟨x, hS_lt x hx⟩ ⟨y, hS_lt y hy⟩ ⟨z, hS_lt z hz⟩
          (slotMap x y u1, slotMap y z u2, slotMap x z u3) := by
    intro x hx y hy z hz hxy hyz u3 u1 u2 hAx
    rcases hAx with ⟨x', hx', y', hy', z', hz', hxy', hyz', hset, hk'⟩
    have htri : x = x' ∧ y = y' ∧ z = z' := by
      have h1 : x ∈ ({x', y', z'} : Finset ℕ) := hset ▸ by simp
      have h2 : y ∈ ({x', y', z'} : Finset ℕ) := hset ▸ by simp
      have h3 : z ∈ ({x', y', z'} : Finset ℕ) := hset ▸ by simp
      have h1' : x' ∈ ({x, y, z} : Finset ℕ) := hset.symm ▸ by simp
      have h2' : y' ∈ ({x, y, z} : Finset ℕ) := hset.symm ▸ by simp
      have h3' : z' ∈ ({x, y, z} : Finset ℕ) := hset.symm ▸ by simp
      simp only [mem_insert, mem_singleton] at h1 h2 h3 h1' h2' h3'
      omega
    rcases htri with ⟨rfl, rfl, rfl⟩
    exact hk'
  have h_theta : ((m ^ 3 + 1 : ℕ) : ℝ) * θ ≤ δ_edge ^ (m ^ 3 + 1) / 4 := by
    have hTp : (0 : ℝ) < ((m ^ 3 + 1 : ℕ) : ℝ) := by positivity
    dsimp [θ, Tmax]
    have : ((m ^ 3 + 1 : ℕ) : ℝ) * (δ_edge ^ (m ^ 3 + 1) / (4 * ((m ^ 3 + 1 : ℕ) : ℝ))) =
        δ_edge ^ (m ^ 3 + 1) / 4 := by field_simp
    exact this.le
  have hr_right : r k ≤ (δ_edge ^ Tmax * (τ k) ^ Pmax) / (32 * (Tmax : ℝ) * (Pmax : ℝ)) :=
    min_le_right _ _
  have h_r2 : ((m ^ 3 + 1 : ℕ) : ℝ) * (2 * ((m ^ 2 + 1 : ℕ) : ℝ) * r k) ≤
      (δ_edge ^ (m ^ 3 + 1) / 16) * (τ k) ^ (m ^ 2 + 1) := by
    have hTp : (0 : ℝ) < (Tmax : ℝ) := by dsimp [Tmax]; positivity
    have hPp : (0 : ℝ) < (Pmax : ℝ) := by dsimp [Pmax]; positivity
    have h1 := mul_le_mul_of_nonneg_left hr_right (show 0 ≤ (Tmax : ℝ) * (2 * (Pmax : ℝ)) by positivity)
    have heq : (Tmax : ℝ) * (2 * (Pmax : ℝ)) *
        ((δ_edge ^ Tmax * (τ k) ^ Pmax) / (32 * (Tmax : ℝ) * (Pmax : ℝ))) =
        (δ_edge ^ Tmax / 16) * (τ k) ^ Pmax := by field_simp; ring
    dsimp [Tmax, Pmax] at h1 heq ⊢
    linarith
  have h_r1 : 2 * ((m ^ 2 + 1 : ℕ) : ℝ) * r k ≤ (τ k) ^ (m ^ 2 + 1) / 2 := by
    have h1 : (1 : ℝ) ≤ ((m ^ 3 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (m ^ 3)
    have h2 : 2 * ((m ^ 2 + 1 : ℕ) : ℝ) * r k ≤
        ((m ^ 3 + 1 : ℕ) : ℝ) * (2 * ((m ^ 2 + 1 : ℕ) : ℝ) * r k) :=
      le_mul_of_one_le_left (by positivity) h1
    have h3 : δ_edge ^ (m ^ 3 + 1) ≤ 1 := pow_le_one₀ hδe.1 hδe.2
    have h4 : (δ_edge ^ (m ^ 3 + 1) / 16) * (τ k) ^ (m ^ 2 + 1) ≤ (τ k) ^ (m ^ 2 + 1) / 2 := by
      have hp : 0 ≤ (τ k) ^ (m ^ 2 + 1) := pow_nonneg (hτ_pos k).le _
      nlinarith
    exact h2.trans (h_r2.trans h4)
  have h_xi : ((m ^ 3 + 1 : ℕ) : ℝ) * (ξ k (J k) / (α / (J k : ℝ)) ^ 3) <
      (δ_edge ^ (m ^ 3 + 1) / 16) * (τ k) ^ (m ^ 2 + 1) := by
    have hαj : 0 < (α / (J k : ℝ)) ^ 3 := pow_pos (div_pos hα (Nat.cast_pos.mpr hJk_pos)) 3
    have hξr : ξ k (J k) ≤ ((δ_edge ^ Tmax * (τ k) ^ Pmax) / (32 * (Tmax : ℝ))) * (α / (J k : ℝ)) ^ 3 := by
      dsimp [ξ]; rw [hj_max]; exact min_le_right _ _
    have hdiv : ξ k (J k) / (α / (J k : ℝ)) ^ 3 ≤
        (δ_edge ^ Tmax * (τ k) ^ Pmax) / (32 * (Tmax : ℝ)) := (div_le_iff₀ hαj).mpr hξr
    have hTp : (0 : ℝ) < (Tmax : ℝ) := by dsimp [Tmax]; positivity
    have h1 := mul_le_mul_of_nonneg_left hdiv hTp.le
    have heq : (Tmax : ℝ) * ((δ_edge ^ Tmax * (τ k) ^ Pmax) / (32 * (Tmax : ℝ))) =
        (δ_edge ^ Tmax / 32) * (τ k) ^ Pmax := by field_simp
    have hpos : 0 < δ_edge ^ Tmax * (τ k) ^ Pmax := mul_pos (pow_pos hδe_pos _) (pow_pos (hτ_pos k) _)
    dsimp [Tmax, Pmax] at h1 heq hpos ⊢
    linarith
  exact liftCertificate hJk_pos hG hδe (hτ_pos k) (hτ_le1 k) hθ (hr_pos k)
    (hξ_pos k (J k)).le hα hS_lt hS_prob hS_clean htiny slotMap A hA_elim
    h_theta h_r1 h_r2 h_xi hT hM

end
end Reg

open OMA.S_arxiv_2305_11749 in
theorem quarter_main :
    ∀ (m : ℕ) (F : Edges m), IsTripleSystem F → ¬ FitsTwoColors F → FitsSixColors F →
      UniformTuran F = (1 : ℝ) / 4 :=
  fun m _ ht hn hs => criterion ht hn hs (selection m) (Reg.extraction m)

end Quarter

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_11749.main := Quarter.quarter_main
