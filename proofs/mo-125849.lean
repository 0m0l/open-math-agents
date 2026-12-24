import OMAStatements.S_mo_125849
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_125849

namespace Cheeger125849

variable {N : ℕ}

lemma sum_eq (f : Fin N → ℚ) : finSumRat N f = ∑ i, f i := by
  induction N with
  | zero => simp [finSumRat]
  | succ n ih =>
    rw [finSumRat, ih, Fin.sum_univ_castSucc]
    rfl

lemma crossing (C : ReversibleChain N) (S : Fin N → Bool)
    (x y : Fin N) (p : List (Fin N)) (hp : IsChainPath C x y p)
    (hx : S x = true) (hy : S y = false) :
    ∃ u v, S u = true ∧ S v = false ∧ 0 < ergodicFlow C u v ∧ edgeInPath u v p = true := by
  induction p generalizing x with
  | nil => simp [IsChainPath] at hp
  | cons a tail ih =>
    cases tail with
    | nil =>
      rw [IsChainPath] at hp
      rw [← hp.1, hp.2, hy] at hx
      contradiction
    | cons b rest =>
      rw [IsChainPath] at hp
      rw [← hp.1] at hx
      cases hb : S b with
      | false => exact ⟨a, b, hx, hb, hp.2.1, by simp [edgeInPath]⟩
      | true =>
        obtain ⟨u, v, hu, hv, hQ, he⟩ := ih b hp.2.2 hb
        exact ⟨u, v, hu, hv, hQ, by rw [edgeInPath]; simp [he]⟩

lemma swapPairs (f : Fin N → Fin N → Fin N → Fin N → ℚ) :
    (∑ x, ∑ y, ∑ u, ∑ v, f x y u v) = ∑ u, ∑ v, ∑ x, ∑ y, f x y u v := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (a b : Fin N × Fin N) => f a.1 a.2 b.1 b.2))

lemma canonicalPaths :
    (∀ (N : Nat) (C : ReversibleChain N) (paths : Fin N → Fin N → List (Fin N)) (rho : Rat),
      HasCongestionBound C paths rho →
      ∀ S : Fin N → Bool, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 →
        (1 : Rat) / (2 * rho) ≤ cheegerRatio C S) := by
  intro n C paths rho h S hs hhalf
  let demand (x y : Fin n) := (if S x then C.pi x else 0) * (if S y then 0 else C.pi y)
  let charge (u v x y : Fin n) : ℚ :=
    if S u = true ∧ S v = false ∧ 0 < ergodicFlow C u v then
      if edgeInPath u v (paths x y) then C.pi x * C.pi y else 0
    else 0
  have nonneg (u v x y : Fin n) : 0 ≤ charge u v x y := by
    unfold charge
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (C.pi_nonneg x) (C.pi_nonneg y)
  have cover (x y : Fin n) : demand x y ≤ ∑ u, ∑ v, charge u v x y := by
    have h0 : 0 ≤ ∑ u, ∑ v, charge u v x y :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => nonneg u v x y
    by_cases hx : S x = true
    · cases hy : S y with
      | true => simpa [demand, hy] using h0
      | false =>
        obtain ⟨u, v, hu, hv, hq, he⟩ := crossing C S x y _ (h.2.1 x y) hx hy
        calc
          demand x y = charge u v x y := by simp [demand, charge, hx, hy, hu, hv, hq, he]
          _ ≤ ∑ w, charge u w x y :=
            Finset.single_le_sum (fun w _ => nonneg u w x y) (Finset.mem_univ v)
          _ ≤ ∑ z, ∑ w, charge z w x y :=
            Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun w _ => nonneg z w x y)
              (Finset.mem_univ u)
    · simpa [demand, hx] using h0
  have cap (u v : Fin n) : (∑ x, ∑ y, charge u v x y) ≤
      rho * (if S u then (if !S v then ergodicFlow C u v else 0) else 0) := by
    have hq : 0 ≤ ergodicFlow C u v := mul_nonneg (C.pi_nonneg u) (C.K_nonneg u v)
    by_cases ha : S u = true ∧ S v = false ∧ 0 < ergodicFlow C u v
    · simp only [charge, if_pos ha]
      simpa [ha.1, ha.2.1, edgeLoad, sum_eq] using h.2.2 u v ha.2.2
    · simp only [charge, if_neg ha, Finset.sum_const_zero]
      exact mul_nonneg h.1.le (by split_ifs <;> first | exact hq | exact le_rfl)
  have complement : (∑ y, if S y then 0 else C.pi y) = 1 - setMeasure C S := by
    rw [eq_sub_iff_add_eq, setMeasure, sum_eq, ← Finset.sum_add_distrib, ← C.pi_sum, sum_eq]
    exact Finset.sum_congr rfl fun y _ => by cases S y <;> simp
  have bound : setMeasure C S * (1 - setMeasure C S) ≤ rho * cutFlow C S := by
    calc
      _ = ∑ x, ∑ y, demand x y := by
        rw [← complement, setMeasure, sum_eq, Finset.sum_mul]
        simp only [demand, Finset.mul_sum]
      _ ≤ ∑ x, ∑ y, ∑ u, ∑ v, charge u v x y :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => cover x y
      _ = ∑ u, ∑ v, ∑ x, ∑ y, charge u v x y := swapPairs (fun x y u v => charge u v x y)
      _ ≤ rho * cutFlow C S := by
        simp only [cutFlow, sum_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        have hc := Finset.sum_le_sum (s := Finset.univ) fun v _ => cap u v
        cases hu : S u <;> simpa [hu, Finset.mul_sum] using hc
  rw [cheegerRatio, div_le_div_iff₀ (mul_pos (by norm_num) h.1) hs]
  linarith [mul_le_mul_of_nonneg_left hhalf hs.le]

lemma flow_nonneg (C : ReversibleChain N) (x y : Fin N) : 0 ≤ ergodicFlow C x y :=
  mul_nonneg (C.pi_nonneg x) (C.K_nonneg x y)

lemma cut_nonneg (C : ReversibleChain N) (S : Fin N → Bool) : 0 ≤ cutFlow C S := by
  simp only [cutFlow, sum_eq]
  refine Finset.sum_nonneg fun x _ => ?_
  split
  · exact Finset.sum_nonneg fun y _ => by split; exacts [flow_nonneg C x y, le_rfl]
  · exact le_rfl

-- Centering at any constant costs the squared distance from the mean.
lemma centeredMoment (C : ReversibleChain N) (f : Fin N → ℚ) (m : ℚ) :
    (∑ x, C.pi x * (f x - m)^2) = variance C f + (mean C f - m)^2 := by
  have hpi := C.pi_sum
  rw [sum_eq] at hpi
  have hm : ∑ x, C.pi x * f x = mean C f := (sum_eq _).symm
  let a := mean C f
  calc
    _ = ∑ x, (C.pi x * (f x - a) * (f x - a) +
        C.pi x * f x * (2 * (a - m)) + C.pi x * (m^2 - a^2)) :=
      Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, hpi, hm, variance, sum_eq]
      dsimp [a]
      ring

lemma indicatorVariance (C : ReversibleChain N) (S : Fin N → Bool) :
    variance C (fun x => if S x then 1 else 0) = setMeasure C S * (1 - setMeasure C S) := by
  have h := centeredMoment C (fun x => if S x then 1 else 0) 0
  have hm : mean C (fun x => if S x then 1 else 0) = setMeasure C S := by
    simp [mean, setMeasure, mul_ite]
  rw [hm] at h
  have hs : (∑ x, C.pi x * ((if S x then 1 else 0) - (0 : ℚ))^2) = setMeasure C S := by
    rw [setMeasure, sum_eq]
    exact Finset.sum_congr rfl fun x _ => by cases S x <;> simp
  rw [hs] at h
  linarith

lemma indicatorEnergy (C : ReversibleChain N) (S : Fin N → Bool) :
    dirichletForm C (fun x => if S x then 1 else 0) = cutFlow C S := by
  let b (x y : Fin N) : ℚ := if S x then (if !S y then ergodicFlow C x y else 0) else 0
  have hb : (∑ x, ∑ y, b x y) = cutFlow C S := by
    simp only [cutFlow, sum_eq]
    exact Finset.sum_congr rfl fun x _ => by cases h : S x <;> simp [b, h]
  let g (x : Fin N) : ℚ := if S x then 1 else 0
  have edge (x y : Fin N) :
      ergodicFlow C x y * (g x - g y) * (g x - g y) = b x y + b y x := by
    have hr : ergodicFlow C x y = ergodicFlow C y x := C.reversible x y
    cases hx : S x <;> cases hy : S y <;> simp [b, g, hx, hy, hr]
  change dirichletForm C g = _
  simp only [dirichletForm, sum_eq, edge, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => b y x), hb]
  ring

lemma indicatorUpper (C : ReversibleChain N) (S : Fin N → Bool)
    (hp : 0 < setMeasure C S) (hh : setMeasure C S ≤ 1 / 2) :
    let g : Fin N → ℚ := fun x => if S x then 1 else 0
    0 < variance C g ∧ dirichletForm C g ≤ 2 * cheegerRatio C S * variance C g := by
  dsimp only
  rw [indicatorVariance, indicatorEnergy]
  refine ⟨mul_pos hp (by linarith), ?_⟩
  rw [cheegerRatio, ← mul_assoc, mul_assoc 2, div_mul_cancel₀ _ hp.ne']
  linarith [mul_le_mul_of_nonneg_left hh (cut_nonneg C S)]

-- The least observed value whose strict upper tail has mass at most half.
lemma weightedMedian (C : ReversibleChain N) (f : Fin N → ℚ) :
    ∃ m : ℚ, setMeasure C (fun x => decide (m < f x)) ≤ 1 / 2 ∧
      setMeasure C (fun x => decide (f x < m)) ≤ 1 / 2 := by
  have hpi := C.pi_sum
  rw [sum_eq] at hpi
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hpi
    norm_num at hpi
  let tail (t : ℚ) := setMeasure C (fun x => decide (t < f x))
  let good := Finset.univ.filter (fun x => tail (f x) ≤ 1 / 2)
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ f hne
  have hgood : a ∈ good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hz (x : Fin N) : ¬ f a < f x := not_lt.mpr (ha x (Finset.mem_univ _))
    simp [tail, setMeasure, sum_eq, hz]
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image good f ⟨a, hgood⟩
  refine ⟨f b, (Finset.mem_filter.mp hb).2, ?_⟩
  let below := Finset.univ.filter (fun x => f x < f b)
  by_cases hl : below.Nonempty
  · obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image below f hl
    have hcb := (Finset.mem_filter.mp hc).2
    have hc' : 1 / 2 < tail (f c) := by
      by_contra! h
      exact hcb.not_ge (hmin c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have heq : setMeasure C (fun x => decide (f x < f b)) + tail (f c) = 1 := by
      unfold tail
      simp only [setMeasure, sum_eq, decide_eq_true_eq]
      rw [← Finset.sum_add_distrib, ← hpi]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : f x < f b
      · have hxc := hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        simp [hx, not_lt.mpr hxc]
      · simp [hx, lt_of_lt_of_le hcb (le_of_not_gt hx)]
    linarith
  · have hz (x : Fin N) : ¬ f x < f b :=
      fun hx => hl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    simp [setMeasure, sum_eq, hz]

-- Double-count edges here, just as in twice the Dirichlet form.
def variation (C : ReversibleChain N) (f : Fin N → ℚ) : ℚ :=
  ∑ x, ∑ y, ergodicFlow C x y * |f x - f y|

-- Removing a constant layer from the positive support preserves edge order.
lemma peelEdge (a b t : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hta : 0 < a → t ≤ a) (htb : 0 < b → t ≤ b) :
    let i : ℚ := if 0 < a then 1 else 0
    let j : ℚ := if 0 < b then 1 else 0
    |a - b| = |(a - t*i) - (b - t*j)| + t * (i - j) * (i - j) := by
  rcases ha.eq_or_lt with rfl | ha <;> rcases hb.eq_or_lt with rfl | hb
  · simp
  · simp [hb, abs_of_nonneg hb.le, abs_of_nonpos (sub_nonpos.mpr (htb hb))]
  · simp [ha, abs_of_nonneg ha.le, abs_of_nonneg (sub_nonneg.mpr (hta ha))]
  · simp [ha, hb, sub_sub_sub_cancel_right]

def supportCut (g : Fin N → ℚ) (x : Fin N) : Bool := decide (0 < g x)

def peel (g : Fin N → ℚ) (t : ℚ) (x : Fin N) : ℚ :=
  g x - t * (if 0 < g x then 1 else 0)

lemma peelMean (C : ReversibleChain N) (g : Fin N → ℚ) (t : ℚ) :
    mean C g = mean C (peel g t) + t * setMeasure C (supportCut g) := by
  simp only [mean, setMeasure, sum_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : 0 < g x <;> simp [supportCut, peel, h]
  ring

lemma peelVariation (C : ReversibleChain N) (g : Fin N → ℚ) (t : ℚ)
    (hg : ∀ x, 0 ≤ g x) (ht : ∀ x, 0 < g x → t ≤ g x) :
    variation C g = variation C (peel g t) + 2 * t * cutFlow C (supportCut g) := by
  rw [← indicatorEnergy, dirichletForm, ← mul_assoc, show 2 * t * (1 / 2) = t by ring]
  simp only [variation, sum_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [peel, supportCut, decide_eq_true_eq]
  rw [peelEdge (g x) (g y) t (hg x) (hg y) (ht x) (ht y)]
  ring

lemma supportMono (C : ReversibleChain N) {f g : Fin N → ℚ}
    (h : ∀ x, 0 < f x → 0 < g x) :
    setMeasure C (supportCut f) ≤ setMeasure C (supportCut g) := by
  simp only [setMeasure, sum_eq, supportCut, decide_eq_true_eq]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : 0 < f x
  · simp [hx, h x hx]
  · simp only [if_neg hx]
    split
    · exact C.pi_nonneg x
    · exact le_rfl

lemma smallCutBound (C : ReversibleChain N) (Phi : ℚ)
    (h : ∀ S, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 → Phi ≤ cheegerRatio C S)
    (S : Fin N → Bool) (hh : setMeasure C S ≤ 1 / 2) :
    Phi * setMeasure C S ≤ cutFlow C S := by
  have hn : 0 ≤ setMeasure C S := by
    rw [setMeasure, sum_eq]
    exact Finset.sum_nonneg fun x _ => by split; exacts [C.pi_nonneg x, le_rfl]
  rcases hn.eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact cut_nonneg C S
  · exact (le_div_iff₀ hp).mp (h S hp hh)

lemma coarea (C : ReversibleChain N) (Phi : ℚ)
    (h : ∀ S, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 → Phi ≤ cheegerRatio C S)
    (g : Fin N → ℚ) (hg : ∀ x, 0 ≤ g x)
    (hh : setMeasure C (supportCut g) ≤ 1 / 2) :
    2 * Phi * mean C g ≤ variation C g := by
  generalize hs : Finset.univ.filter (fun x => 0 < g x) = s
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s g hne
      have mem (x) : x ∈ s ↔ 0 < g x := by simp [← hs]
      have ha' := (mem a).mp ha
      have ht (x) (hx : 0 < g x) := hmin x ((mem x).mpr hx)
      have hn (x) : 0 ≤ peel g (g a) x := by
        by_cases hx : 0 < g x
        · simpa [peel, hx] using sub_nonneg.mpr (ht x hx)
        · simpa [peel, hx] using hg x
      have sub (x) (hx : 0 < peel g (g a) x) : 0 < g x := by
        by_contra h0
        simp [peel, h0] at hx
      have shrink : Finset.univ.filter (fun x => 0 < peel g (g a) x) ⊂ s := by
        refine ⟨fun x hx => (mem x).mpr (sub x (Finset.mem_filter.mp hx).2), ?_⟩
        intro hsub
        have := hsub ha
        simp [peel, ha'] at this
      have prev := ih _ shrink (peel g (g a)) hn ((supportMono C sub).trans hh) rfl
      rw [peelMean C g (g a), peelVariation C g (g a) hg ht]
      linarith only [prev, mul_le_mul_of_nonneg_left
        (smallCutBound C Phi h _ hh) ha'.le]
    · have hz (x) : g x = 0 :=
        (hg x).eq_or_lt.resolve_right (fun hx => hne ⟨x, by simp [← hs, hx]⟩) |>.symm
      simp [variation, mean, sum_eq, hz]

-- Quadratic (Young) form of Cauchy–Schwarz, scaled by Phi.
-- This version uses no square roots or division by the second moment.
lemma edgeCS (a b Phi : ℚ) :
    Phi * |a^2 - b^2| ≤ (a-b)^2 + Phi^2 / 2 * (a^2 + b^2) := by
  rcases le_total 0 (a^2 - b^2) with h | h
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg (2*(a-b) - Phi*(a+b)), sq_nonneg (Phi*(a-b))]
  · rw [abs_of_nonpos h]
    linarith only [sq_nonneg (2*(a-b) + Phi*(a+b)), sq_nonneg (Phi*(a-b))]

lemma flowMean (C : ReversibleChain N) (g : Fin N → ℚ) :
    (∑ x, ∑ y, ergodicFlow C x y * (g x + g y)) = 2 * mean C g := by
  have row : (∑ x, ∑ y, ergodicFlow C x y * g x) = mean C g := by
    rw [mean, sum_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hk := C.K_row_sum x
    rw [sum_eq] at hk
    simp only [ergodicFlow, ← Finset.sum_mul, ← Finset.mul_sum, hk, mul_one]
  have col : (∑ x, ∑ y, ergodicFlow C x y * g y) = mean C g := by
    rw [Finset.sum_comm, ← row]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
      congrArg (· * g y) (C.reversible x y)
  simp only [mul_add, Finset.sum_add_distrib, row, col, two_mul]

lemma variationCS (C : ReversibleChain N) (g : Fin N → ℚ) (Phi : ℚ) :
    Phi * variation C (fun x => g x ^ 2) ≤
      2 * dirichletForm C g + Phi^2 * mean C (fun x => g x ^ 2) := by
  have he : 2 * dirichletForm C g =
      ∑ x, ∑ y, ergodicFlow C x y * (g x - g y) * (g x - g y) := by
    rw [dirichletForm, ← mul_assoc]
    simp [sum_eq]
  have hm := flowMean C (fun x => g x ^ 2)
  calc
    _ ≤ 2 * dirichletForm C g + Phi^2 / 2 *
        (∑ x, ∑ y, ergodicFlow C x y * (g x ^ 2 + g y ^ 2)) := by
      rw [he]
      simp only [variation, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (edgeCS (g x) (g y) Phi) (flow_nonneg C x y)]
    _ = _ := by rw [hm]; ring

lemma oneSided (C : ReversibleChain N) (Phi : ℚ) (hp : 0 ≤ Phi)
    (h : ∀ S, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 → Phi ≤ cheegerRatio C S)
    (g : Fin N → ℚ) (hg : ∀ x, 0 ≤ g x)
    (hh : setMeasure C (supportCut g) ≤ 1 / 2) :
    Phi * Phi / 2 * mean C (fun x => g x ^ 2) ≤ dirichletForm C g := by
  have hs : setMeasure C (supportCut fun x => g x ^ 2) ≤ 1 / 2 := by
    refine (supportMono C (g := g) ?_).trans hh
    intro x hx
    exact (hg x).lt_of_ne fun hz => by simp [← hz] at hx
  have hv := coarea C Phi h (fun x => g x ^ 2) (fun _ => sq_nonneg _) hs
  linarith only [mul_le_mul_of_nonneg_left hv hp, variationCS C g Phi]

lemma splitSquare (a : ℚ) : (max a 0)^2 + (max (-a) 0)^2 = a^2 := by
  rcases le_total 0 a with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

lemma splitEdge (a b : ℚ) :
    (max a 0 - max b 0)^2 + (max (-a) 0 - max (-b) 0)^2 ≤ (a-b)^2 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · simp [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.mpr ha),
      max_eq_right (neg_nonpos.mpr hb)]
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.mpr ha),
      max_eq_left (neg_nonneg.mpr hb)]
    linarith only [mul_nonpos_of_nonneg_of_nonpos ha hb]
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.mpr ha),
      max_eq_right (neg_nonpos.mpr hb)]
    linarith only [mul_nonpos_of_nonpos_of_nonneg ha hb]
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.mpr ha),
      max_eq_left (neg_nonneg.mpr hb)]
    exact le_of_eq (by ring)

def upperPart (f : Fin N → ℚ) (m : ℚ) (x : Fin N) := max (f x - m) 0
def lowerPart (f : Fin N → ℚ) (m : ℚ) (x : Fin N) := max (-(f x - m)) 0

lemma splitVariance (C : ReversibleChain N) (f : Fin N → ℚ) (m : ℚ) :
    variance C f ≤ mean C (fun x => upperPart f m x ^ 2) +
      mean C (fun x => lowerPart f m x ^ 2) := by
  calc
    _ ≤ ∑ x, C.pi x * (f x - m)^2 := by
      rw [centeredMoment]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by
      simp only [mean, sum_eq, ← Finset.sum_add_distrib, ← mul_add,
        upperPart, lowerPart, splitSquare]

lemma splitEnergy (C : ReversibleChain N) (f : Fin N → ℚ) (m : ℚ) :
    dirichletForm C (upperPart f m) + dirichletForm C (lowerPart f m) ≤
      dirichletForm C f := by
  simp only [dirichletForm, sum_eq, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have hs := splitEdge (f x - m) (f y - m)
  rw [sub_sub_sub_cancel_right] at hs
  simpa only [upperPart, lowerPart, mul_add, pow_two, mul_assoc] using
    mul_le_mul_of_nonneg_left hs (flow_nonneg C x y)

lemma cheegerLower (C : ReversibleChain N) (Phi : ℚ) (hp : 0 ≤ Phi)
    (h : ∀ S, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 → Phi ≤ cheegerRatio C S)
    (f : Fin N → ℚ) :
    Phi * Phi / 2 * variance C f ≤ dirichletForm C f := by
  obtain ⟨m, hu, hl⟩ := weightedMedian C f
  have hU : supportCut (upperPart f m) = fun x => decide (m < f x) := by
    funext x
    simp [supportCut, upperPart]
  have hL : supportCut (lowerPart f m) = fun x => decide (f x < m) := by
    funext x
    simp [supportCut, lowerPart]
  rw [← hU] at hu
  rw [← hL] at hl
  have up := oneSided C Phi hp h (upperPart f m) (fun _ => le_max_right _ _) hu
  have lo := oneSided C Phi hp h (lowerPart f m) (fun _ => le_max_right _ _) hl
  have hfactor : 0 ≤ Phi * Phi / 2 := div_nonneg (mul_self_nonneg _) (by norm_num)
  apply (mul_le_mul_of_nonneg_left (splitVariance C f m) hfactor).trans
  rw [mul_add]
  exact (add_le_add up lo).trans (splitEnergy C f m)

lemma twoSidedCheeger :
    (∀ (N : Nat) (C : ReversibleChain N),
      (∀ S : Fin N → Bool, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 →
        let indS : Fin N → Rat := fun x => if S x then 1 else 0
        0 < variance C indS ∧
        dirichletForm C indS ≤ 2 * cheegerRatio C S * variance C indS) ∧
      (∀ Phi : Rat, 0 ≤ Phi →
        (∀ S : Fin N → Bool, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 →
          Phi ≤ cheegerRatio C S) →
        ∀ f : Fin N → Rat,
          (Phi * Phi / 2) * variance C f ≤ dirichletForm C f)) := by
  intro n C
  exact ⟨indicatorUpper C, cheegerLower C⟩

section Product

variable {M n : ℕ}

lemma prod_eq (f : Fin n → ℚ) : finProdRat n f = ∏ i, f i := by
  induction n with
  | zero => simp [finProdRat]
  | succ n ih =>
    rw [finProdRat, ih, Fin.prod_univ_castSucc]
    rfl

abbrev digit (hM : 0 < M) (x : Fin (M ^ n)) := baseDigit M n hM x

lemma digit_eq (hM : 0 < M) (x : Fin (M ^ n)) :
    digit hM x = finFunctionFinEquiv.symm x := by
  funext i
  apply Fin.ext
  rfl

lemma digit_encode (hM : 0 < M) (f : Fin n → Fin M) :
    digit hM (finFunctionFinEquiv f) = f := by
  rw [digit_eq, Equiv.symm_apply_apply]

lemma sumDigits (hM : 0 < M) (f : Fin n → Fin M → ℚ) :
    (∑ x : Fin (M ^ n), ∏ j, f j (digit hM x j)) = ∏ j, ∑ a, f j a := by
  rw [← finFunctionFinEquiv.sum_comp (fun x : Fin (M ^ n) => ∏ j, f j (digit hM x j))]
  simp only [digit_encode]
  exact (Fintype.prod_sum f).symm

lemma prodNN {s : Finset (Fin n)} {f : Fin n → ℚ} (hf : ∀ j, 0 ≤ f j) :
    0 ≤ ∏ j ∈ s, f j :=
  Finset.prod_induction f (fun z => 0 ≤ z) (fun _ _ => mul_nonneg) zero_le_one (fun j _ => hf j)

lemma prodPiSum (hM : 0 < M) (C : ReversibleChain M) :
    finSumRat (M ^ n) (prodPi M n hM C.pi) = 1 := by
  have hp := C.pi_sum
  rw [sum_eq] at hp
  rw [sum_eq]
  simp only [prodPi, prod_eq]
  rw [sumDigits hM (fun _ : Fin n => C.pi)]
  simp [hp]

abbrev agreeOff (hM : 0 < M) (i : Fin n) (u v : Fin (M ^ n)) :=
  ∀ j : Fin n, j ≠ i → digit hM u j = digit hM v j

def stepK (hM : 0 < M) (C : ReversibleChain M) (i : Fin n) (u v : Fin (M ^ n)) : ℚ :=
  if agreeOff hM i u v then C.K (digit hM u i) (digit hM v i) else 0

lemma stepNN (hM : 0 < M) (C : ReversibleChain M) (i : Fin n) (u v : Fin (M ^ n)) :
    0 ≤ stepK hM C i u v := by
  unfold stepK
  split
  · exact C.K_nonneg _ _
  · exact le_rfl

lemma stepRow (hM : 0 < M) (C : ReversibleChain M) (i : Fin n) (u : Fin (M ^ n)) :
    ∑ v, stepK hM C i u v = 1 := by
  let f (j : Fin n) (b : Fin M) : ℚ :=
    if j = i then C.K (digit hM u i) b else if digit hM u j = b then 1 else 0
  have hf (v : Fin (M ^ n)) : stepK hM C i u v = ∏ j, f j (digit hM v j) := by
    unfold stepK
    split
    next he =>
      rw [Finset.prod_eq_single i]
      · simp [f]
      · intro j _ hji
        simp [f, hji, he j hji]
      · simp
    next he =>
      unfold agreeOff at he
      push Not at he
      obtain ⟨j, hji, hne⟩ := he
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f, hji, hne])).symm
  simp_rw [hf]
  rw [sumDigits hM f]
  refine Finset.prod_eq_one fun j _ => ?_
  by_cases hj : j = i
  · simpa [f, hj, sum_eq] using C.K_row_sum (digit hM u i)
  · simp [f, hj]

lemma kernelSum (hM : 0 < M) (C : ReversibleChain M) (u v : Fin (M ^ n)) :
    prodKernel M n hM C.K u v = (1 / (n : ℚ)) * ∑ i, stepK hM C i u v := by
  rw [prodKernel, sum_eq]
  rfl

def restPi (hM : 0 < M) (C : ReversibleChain M) (i : Fin n) (u : Fin (M ^ n)) : ℚ :=
  ∏ j ∈ Finset.univ.erase i, C.pi (digit hM u j)

lemma splitPi (hM : 0 < M) (C : ReversibleChain M) (i : Fin n) (u : Fin (M ^ n)) :
    prodPi M n hM C.pi u = restPi hM C i u * C.pi (digit hM u i) := by
  rw [prodPi, prod_eq]
  exact (Finset.prod_erase_mul _ (fun j => C.pi (digit hM u j)) (Finset.mem_univ i)).symm

lemma stepBalance (hM : 0 < M) (C : ReversibleChain M) (i : Fin n) (u v : Fin (M ^ n)) :
    prodPi M n hM C.pi u * stepK hM C i u v =
    prodPi M n hM C.pi v * stepK hM C i v u := by
  have symm : agreeOff hM i v u ↔ agreeOff hM i u v :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  unfold stepK
  simp only [symm]
  split
  next h =>
    have hr : restPi hM C i u = restPi hM C i v :=
      Finset.prod_congr rfl fun j hj => congrArg C.pi (h j (Finset.mem_erase.mp hj).1)
    rw [splitPi hM C i u, splitPi hM C i v, hr, mul_assoc, mul_assoc,
      C.reversible (digit hM u i) (digit hM v i)]
  · simp

def coordinateChain (hM : 0 < M) (hn : 0 < n) (C : ReversibleChain M) :
    ReversibleChain (M ^ n) where
  K := prodKernel M n hM C.K
  pi := prodPi M n hM C.pi
  K_nonneg := by
    intro u v
    rw [kernelSum hM C]
    exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ => stepNN hM C i u v)
  K_row_sum := by
    intro u
    rw [sum_eq]
    simp_rw [kernelSum hM C]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hn' : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    simp [stepRow, hn'.ne']
  pi_nonneg := by
    intro x
    rw [prodPi, prod_eq]
    exact prodNN fun _ => C.pi_nonneg _
  pi_sum := prodPiSum hM C
  reversible := by
    intro u v
    rw [kernelSum hM C, kernelSum hM C, mul_left_comm, mul_left_comm (prodPi M n hM C.pi v)]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℚ => 1 / (n : ℚ) * z)
      (stepBalance hM C i u v)

-- Every vertex has positive mass once paths exist between all pairs.
lemma pathMass (C : ReversibleChain M) (paths : Fin M → Fin M → List (Fin M))
    (hp : ∀ x y, IsChainPath C x y (paths x y)) (x : Fin M) : 0 < C.pi x := by
  by_contra! hz
  have hx := le_antisymm hz (C.pi_nonneg x)
  have hall (y : Fin M) : C.pi y = 0 := by
    have h := hp x y
    generalize paths x y = p at h
    match p with
      | [] => simp [IsChainPath] at h
      | [a] =>
        rw [IsChainPath] at h
        rw [← h.2, h.1, hx]
      | a :: b :: t =>
        rw [IsChainPath] at h
        have he := h.2.1
        simp [ergodicFlow, h.1, hx] at he
  have hsum := C.pi_sum
  simp [sum_eq, hall] at hsum

-- Paths with an extra invariant on every edge. Prepending a lifted path
-- reuses its last vertex as the first vertex of the existing suffix.
def Routed (D : ReversibleChain N) (ok : Fin N → Fin N → Prop) (x y : Fin N) : Prop :=
  ∃ p, IsChainPath D x y p ∧ ∀ u v, edgeInPath u v p = true → ok u v

lemma routeCons (D : ReversibleChain N) (ok : Fin N → Fin N → Prop) (x y z : Fin N)
    (hxy : 0 < ergodicFlow D x y) (ho : ok x y) (ht : Routed D ok y z) :
    Routed D ok x z := by
  obtain ⟨p, hp, he⟩ := ht
  cases p with
  | nil => simp [IsChainPath] at hp
  | cons a t =>
    have ha : a = y := by cases t <;> rw [IsChainPath] at hp <;> exact hp.1
    subst a
    refine ⟨x :: y :: t, ?_, ?_⟩
    · rw [IsChainPath]
      exact ⟨rfl, hxy, hp⟩
    · intro u v h
      rw [edgeInPath] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ho
      · exact he u v h

lemma liftRoute (C : ReversibleChain M) (D : ReversibleChain N)
    (ok : Fin N → Fin N → Prop) (e : Fin M → Fin N) (x y : Fin M) (z : Fin N)
    (p : List (Fin M)) (hp : IsChainPath C x y p)
    (hl : ∀ a b, 0 < ergodicFlow C a b → edgeInPath a b p = true →
      0 < ergodicFlow D (e a) (e b) ∧ ok (e a) (e b))
    (ht : Routed D ok (e y) z) : Routed D ok (e x) z := by
  induction p generalizing x with
  | nil => simp [IsChainPath] at hp
  | cons a t ih =>
    cases t with
    | nil =>
      rw [IsChainPath] at hp
      rw [← hp.1, hp.2]
      exact ht
    | cons b t =>
      rw [IsChainPath] at hp
      rw [← hp.1]
      obtain ⟨hflow, hok⟩ := hl a b hp.2.1 (by simp [edgeInPath])
      apply routeCons D ok _ _ _ hflow hok
      exact ih b hp.2.2 fun c d hq he => hl c d hq (by rw [edgeInPath]; simp [he])

lemma stepFlowPos (hM : 0 < M) (hn : 0 < n) (C : ReversibleChain M)
    (hp : ∀ a, 0 < C.pi a) (i : Fin n) (u v : Fin (M ^ n))
    (ha : agreeOff hM i u v) (hq : 0 < ergodicFlow C (digit hM u i) (digit hM v i)) :
    0 < ergodicFlow (coordinateChain hM hn C) u v := by
  have hk : 0 < stepK hM C i u v := by
    rw [stepK, if_pos ha]
    exact pos_of_mul_pos_right hq (hp _).le
  have hsum := Finset.sum_pos' (s := Finset.univ)
    (fun j _ => stepNN hM C j u v) ⟨i, Finset.mem_univ _, hk⟩
  change 0 < prodPi M n hM C.pi u * prodKernel M n hM C.K u v
  rw [prodPi, prod_eq, kernelSum hM C]
  refine mul_pos ?_ (mul_pos (div_pos zero_lt_one (Nat.cast_pos.mpr hn)) hsum)
  exact Finset.prod_induction _ (fun z : ℚ => 0 < z) (fun _ _ => mul_pos)
    zero_lt_one (fun _ _ => hp _)

-- At stage i, the prefix already equals y and the suffix still equals x.
def mixed (hM : 0 < M) (x y : Fin (M ^ n)) (k : ℕ) (j : Fin n) :=
  if j.val < k then digit hM y j else digit hM x j

def usesStage (hM : 0 < M) (C : ReversibleChain M)
    (paths : Fin M → Fin M → List (Fin M)) (x y u v : Fin (M ^ n)) (i : Fin n) : Prop :=
  agreeOff hM i u v ∧
  0 < ergodicFlow C (digit hM u i) (digit hM v i) ∧
  edgeInPath (digit hM u i) (digit hM v i) (paths (digit hM x i) (digit hM y i)) = true ∧
  ∀ j, j ≠ i → mixed hM x y i.val j = digit hM u j

lemma coordinateRoute (hM : 0 < M) (hn : 0 < n) (C : ReversibleChain M)
    (paths : Fin M → Fin M → List (Fin M)) (hp : ∀ a b, IsChainPath C a b (paths a b))
    (x y : Fin (M ^ n)) :
    Routed (coordinateChain hM hn C) (fun u v => ∃ i, usesStage hM C paths x y u v i) x y := by
  let atStage (k : ℕ) := finFunctionFinEquiv (mixed hM x y k)
  let ok := fun u v => ∃ i, usesStage hM C paths x y u v i
  have hstart : atStage 0 = x := by
    apply finFunctionFinEquiv.symm.injective
    unfold atStage
    rw [Equiv.symm_apply_apply, ← digit_eq hM]
    funext j
    simp [mixed]
  have hend : atStage n = y := by
    change finFunctionFinEquiv _ = _
    apply finFunctionFinEquiv.symm.injective
    rw [Equiv.symm_apply_apply, ← digit_eq hM]
    funext j
    simp [mixed, j.isLt]
  have route (k : ℕ) (hk : k ≤ n) :
      Routed (coordinateChain hM hn C) ok (atStage k) y := by
    induction hk using Nat.decreasingInduction with
    | self =>
      rw [hend]
      exact ⟨[y], by simp [IsChainPath], by simp [edgeInPath]⟩
    | of_succ k hk ih =>
      let i : Fin n := ⟨k, hk⟩
      let e (a : Fin M) := finFunctionFinEquiv
        (fun j : Fin n => if j = i then a else mixed hM x y k j)
      have ei (a) : digit hM (e a) i = a := by simp [e, digit_encode]
      have ej (a) (j : Fin n) (hj : j ≠ i) : digit hM (e a) j = mixed hM x y k j := by
        simp [e, digit_encode, hj]
      have ex : e (digit hM x i) = atStage k := by
        unfold e atStage
        congr 1
        funext j
        by_cases hj : j = i
        · subst j
          simp [mixed, i]
        · simp [hj]
      have ey : e (digit hM y i) = atStage (k + 1) := by
        unfold e atStage
        congr 1
        funext j
        by_cases hj : j = i
        · subst j
          simp [mixed, i]
        · have hn' : j.val ≠ k := fun he => hj (Fin.ext he)
          have hlt : j.val < k + 1 ↔ j.val < k := by omega
          simp [mixed, hj, hlt]
      rw [← ex]
      rw [← ey] at ih
      refine liftRoute C _ ok e _ _ y _ (hp (digit hM x i) (digit hM y i)) ?_ ih
      intro a b hab he
      have ha : agreeOff hM i (e a) (e b) :=
        fun j hj => (ej a j hj).trans (ej b j hj).symm
      have hq : 0 < ergodicFlow C (digit hM (e a) i) (digit hM (e b) i) := by
        rw [ei, ei]
        exact hab
      exact ⟨stepFlowPos hM hn C (pathMass C paths hp) i _ _ ha hq,
        i, ha, hq, by rw [ei, ei]; exact he, fun j hj => (ej a j hj).symm⟩
  simpa only [hstart] using route 0 (Nat.zero_le _)

lemma sumDigitPairs (hM : 0 < M) (f : Fin n → Fin M → Fin M → ℚ) :
    (∑ x : Fin (M ^ n), ∑ y : Fin (M ^ n), ∏ j, f j (digit hM x j) (digit hM y j)) =
    ∏ j, ∑ a, ∑ b, f j a b := by
  have inner (x : Fin (M ^ n)) :
      (∑ y : Fin (M ^ n), ∏ j, f j (digit hM x j) (digit hM y j)) =
        ∏ j, ∑ b, f j (digit hM x j) b :=
    sumDigits hM (fun j => f j (digit hM x j))
  simp_rw [inner]
  exact sumDigits hM (fun j a => ∑ b, f j a b)

-- A stage charges one factor per coordinate. Away from i, one endpoint
-- is prescribed by u and the other has unrestricted stationary mass.
def traffic (hM : 0 < M) (C : ReversibleChain M)
    (paths : Fin M → Fin M → List (Fin M)) (u v : Fin (M ^ n)) (i j : Fin n)
    (a b : Fin M) : ℚ :=
  if j = i then
    if edgeInPath (digit hM u i) (digit hM v i) (paths a b) then C.pi a * C.pi b else 0
  else if j.val < i.val then C.pi a * (if b = digit hM u j then C.pi b else 0)
  else (if a = digit hM u j then C.pi a else 0) * C.pi b

lemma trafficSum (hM : 0 < M) (C : ReversibleChain M)
    (paths : Fin M → Fin M → List (Fin M)) (u v : Fin (M ^ n)) (i j : Fin n) (hj : j ≠ i) :
    (∑ a, ∑ b, traffic hM C paths u v i j a b) = C.pi (digit hM u j) := by
  have hp := C.pi_sum
  rw [sum_eq] at hp
  by_cases h : j.val < i.val <;>
    simp [traffic, hj, h, ← Finset.mul_sum, ← Finset.sum_mul, hp]

def stageCharge (hM : 0 < M) (C : ReversibleChain M)
    (paths : Fin M → Fin M → List (Fin M)) (u v : Fin (M ^ n)) (i : Fin n)
    (x y : Fin (M ^ n)) : ℚ :=
  if agreeOff hM i u v ∧ 0 < ergodicFlow C (digit hM u i) (digit hM v i) then
    ∏ j, traffic hM C paths u v i j (digit hM x j) (digit hM y j)
  else 0

lemma stageNN (hM : 0 < M) (C : ReversibleChain M)
    (paths : Fin M → Fin M → List (Fin M)) (u v : Fin (M ^ n)) (i : Fin n)
    (x y : Fin (M ^ n)) : 0 ≤ stageCharge hM C paths u v i x y := by
  unfold stageCharge
  split
  · refine prodNN fun j => ?_
    unfold traffic
    split_ifs <;> first | exact mul_nonneg (C.pi_nonneg _) (C.pi_nonneg _) | simp
  · exact le_rfl

lemma stageExact (hM : 0 < M) (C : ReversibleChain M)
    (paths : Fin M → Fin M → List (Fin M)) (x y u v : Fin (M ^ n)) (i : Fin n)
    (h : usesStage hM C paths x y u v i) :
    stageCharge hM C paths u v i x y = prodPi M n hM C.pi x * prodPi M n hM C.pi y := by
  obtain ⟨ha, hq, he, hm⟩ := h
  rw [stageCharge, if_pos ⟨ha, hq⟩, prodPi, prodPi, prod_eq, prod_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  change traffic hM C paths u v i j (digit hM x j) (digit hM y j) =
    C.pi (digit hM x j) * C.pi (digit hM y j)
  by_cases hj : j = i
  · subst j
    simp [traffic, he]
  · have hfix := hm j hj
    unfold mixed at hfix
    by_cases hlt : j.val < i.val
    · rw [if_pos hlt] at hfix
      simp [traffic, hj, hlt, hfix]
    · rw [if_neg hlt] at hfix
      simp [traffic, hj, hlt, hfix]

lemma stageBound (hM : 0 < M) (C : ReversibleChain M)
    (paths : Fin M → Fin M → List (Fin M)) (rho : ℚ) (h : HasCongestionBound C paths rho)
    (u v : Fin (M ^ n)) (i : Fin n) :
    (∑ x, ∑ y, stageCharge hM C paths u v i x y) ≤
      rho * (prodPi M n hM C.pi u * stepK hM C i u v) := by
  by_cases ha : agreeOff hM i u v ∧ 0 < ergodicFlow C (digit hM u i) (digit hM v i)
  · simp only [stageCharge, if_pos ha]
    let w (j : Fin n) := ∑ a, ∑ b, traffic hM C paths u v i j a b
    have hoff : (∏ j ∈ Finset.univ.erase i, w j) = restPi hM C i u :=
      Finset.prod_congr rfl fun j hj => trafficSum hM C paths u v i j (Finset.mem_erase.mp hj).1
    have hi : w i = edgeLoad C paths (digit hM u i) (digit hM v i) := by
      simp [w, traffic, edgeLoad, sum_eq]
    rw [sumDigitPairs hM (traffic hM C paths u v i)]
    change (∏ j, w j) ≤ _
    rw [← Finset.prod_erase_mul _ w (Finset.mem_univ i), hoff, hi,
      splitPi hM C i u, stepK, if_pos ha.1]
    have hr : 0 ≤ restPi hM C i u := prodNN fun _ => C.pi_nonneg _
    apply (mul_le_mul_of_nonneg_left (h.2.2 _ _ ha.2) hr).trans
    unfold ergodicFlow
    exact le_of_eq (by ring)
  · simp only [stageCharge, if_neg ha, Finset.sum_const_zero]
    rw [prodPi, prod_eq]
    exact mul_nonneg h.1.le (mul_nonneg (prodNN fun _ => C.pi_nonneg _) (stepNN hM C i u v))

lemma coordinateLoad (hM : 0 < M) (hn : 0 < n) (C : ReversibleChain M)
    (paths : Fin M → Fin M → List (Fin M)) (rho : ℚ) (h : HasCongestionBound C paths rho)
    (p : Fin (M ^ n) → Fin (M ^ n) → List (Fin (M ^ n)))
    (he : ∀ x y u v, edgeInPath u v (p x y) = true → ∃ i, usesStage hM C paths x y u v i)
    (u v : Fin (M ^ n)) :
    edgeLoad (coordinateChain hM hn C) p u v ≤
      (n : ℚ) * rho * ergodicFlow (coordinateChain hM hn C) u v := by
  let q := stageCharge hM C paths u v
  simp only [edgeLoad, sum_eq]
  calc
    _ ≤ ∑ x, ∑ y, ∑ i, q i x y := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ q i x y := stageNN hM C paths u v i x y
      split
      next hxy =>
        obtain ⟨i, hi⟩ := he x y u v hxy
        exact (stageExact hM C paths x y u v i hi).symm.le.trans
          (Finset.single_le_sum nn (Finset.mem_univ i))
      · exact Finset.sum_nonneg nn
    _ = ∑ i, ∑ x, ∑ y, q i x y := by
      have inner (x) : (∑ y, ∑ i, q i x y) = ∑ i, ∑ y, q i x y := Finset.sum_comm
      simp_rw [inner]
      exact Finset.sum_comm
    _ ≤ ∑ i, rho * (prodPi M n hM C.pi u * stepK hM C i u v) :=
      Finset.sum_le_sum fun i _ => stageBound hM C paths rho h u v i
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      change _ = (n : ℚ) * rho * (prodPi M n hM C.pi u * prodKernel M n hM C.K u v)
      rw [kernelSum hM C]
      have hn' : (0 : ℚ) < n := Nat.cast_pos.mpr hn
      have cancel : (n : ℚ) * (1 / n) = 1 := mul_one_div_cancel hn'.ne'
      calc
        _ = (n : ℚ) * (1 / n) * (rho * (prodPi M n hM C.pi u * ∑ i, stepK hM C i u v)) := by
          rw [cancel, one_mul]
        _ = _ := by ring

lemma productChain :
    (∀ (M n : Nat) (hM : 0 < M) (_hn : 0 < n) (C : ReversibleChain M),
      ∃ Cprod : ReversibleChain (M ^ n),
        Cprod.K = prodKernel M n hM C.K ∧
        Cprod.pi = prodPi M n hM C.pi ∧
        (∀ (paths : Fin M → Fin M → List (Fin M)) (rho : Rat),
          HasCongestionBound C paths rho →
          ∃ prodPaths : Fin (M ^ n) → Fin (M ^ n) → List (Fin (M ^ n)),
            HasCongestionBound Cprod prodPaths ((n : Rat) * rho) ∧
            (∀ S : Fin (M ^ n) → Bool, 0 < setMeasure Cprod S → setMeasure Cprod S ≤ 1 / 2 →
              (1 : Rat) / (2 * (n : Rat) * rho) ≤ cheegerRatio Cprod S))) := by
  intro M n hM hn C
  refine ⟨coordinateChain hM hn C, rfl, rfl, ?_⟩
  intro paths rho h
  have routes := coordinateRoute hM hn C paths h.2.1
  unfold Routed at routes
  choose p hp using routes
  have bound : HasCongestionBound (coordinateChain hM hn C) p ((n : ℚ) * rho) := by
    refine ⟨mul_pos (Nat.cast_pos.mpr hn) h.1, fun x y => (hp x y).1, ?_⟩
    intro u v _
    exact coordinateLoad hM hn C paths rho h p (fun x y => (hp x y).2) u v
  refine ⟨p, bound, ?_⟩
  intro S hs hh
  rw [mul_assoc 2]
  exact canonicalPaths _ _ p _ bound S hs hh

end Product

section Examples

variable {m n : ℕ}

-- A monotone route never crosses the same cut in opposite directions.
def adjacent (u v : Fin m) : Prop := u.val + 1 = v.val ∨ v.val + 1 = u.val

def sourceSide (u v x : Fin m) : Bool :=
  if u.val < v.val then decide (x.val ≤ u.val) else decide (u.val ≤ x.val)

def lineEdge (x y u v : Fin m) : Prop :=
  (u.val + 1 = v.val ∧ x.val ≤ u.val ∧ v.val ≤ y.val) ∨
  (v.val + 1 = u.val ∧ y.val ≤ v.val ∧ u.val ≤ x.val)

lemma lineRoute (C : ReversibleChain m)
    (h : ∀ u v, adjacent u v → 0 < ergodicFlow C u v) (x y : Fin m) :
    Routed C (lineEdge x y) x y := by
  have go (d : ℕ) (z : Fin m) (hd : z.val - y.val + (y.val - z.val) ≤ d)
      (hz : x.val ≤ z.val ∧ z.val ≤ y.val ∨ y.val ≤ z.val ∧ z.val ≤ x.val) :
      Routed C (lineEdge x y) z y := by
    induction d generalizing z with
    | zero =>
      have he : z = y := Fin.ext (by omega)
      subst z
      exact ⟨[y], by simp [IsChainPath], by simp [edgeInPath]⟩
    | succ d ih =>
      rcases lt_trichotomy z.val y.val with hlt | he | hgt
      · let w : Fin m := ⟨z.val + 1, by omega⟩
        have hw : w.val = z.val + 1 := rfl
        exact routeCons C _ z w y (h z w (.inl rfl)) (.inl ⟨rfl, by omega, by omega⟩)
          (ih w (by omega) (by omega))
      · have he' := Fin.ext he
        subst z
        exact ⟨[y], by simp [IsChainPath], by simp [edgeInPath]⟩
      · let w : Fin m := ⟨z.val - 1, by omega⟩
        have hw : w.val + 1 = z.val := by dsimp [w]; omega
        exact routeCons C _ z w y (h z w (.inr hw)) (.inr ⟨hw, by omega, by omega⟩)
          (ih w (by omega) (by omega))
  exact go _ x le_rfl (by omega)

lemma lineLoad (C : ReversibleChain m) (p : Fin m → Fin m → List (Fin m))
    (he : ∀ x y u v, edgeInPath u v (p x y) = true → lineEdge x y u v)
    (u v : Fin m) : edgeLoad C p u v ≤ 1 / 4 := by
  let S := sourceSide u v
  have hc : (∑ y, if S y then 0 else C.pi y) = 1 - setMeasure C S := by
    rw [eq_sub_iff_add_eq, setMeasure, sum_eq, ← Finset.sum_add_distrib, ← C.pi_sum, sum_eq]
    exact Finset.sum_congr rfl fun y _ => by cases S y <;> simp
  calc
    _ ≤ (∑ x, if S x then C.pi x else 0) * ∑ y, if S y then 0 else C.pi y := by
      rw [Finset.sum_mul]
      simp only [edgeLoad, sum_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : edgeInPath u v (p x y) = true
      · have h := he x y u v hxy
        unfold lineEdge at h
        have hx : S x = true := by unfold S sourceSide; split <;> simp <;> omega
        have hy : S y = false := by unfold S sourceSide; split <;> simp <;> omega
        simp [hxy, hx, hy]
      · rw [if_neg hxy]
        split_ifs <;> first | exact mul_nonneg (C.pi_nonneg _) (C.pi_nonneg _) | simp
    _ = setMeasure C S * (1 - setMeasure C S) := by rw [hc, setMeasure, sum_eq]
    _ ≤ _ := by linarith only [sq_nonneg (setMeasure C S - 1 / 2)]

lemma lineCongestion (C : ReversibleChain m) (rho : ℚ) (hr : 0 < rho)
    (h : ∀ u v, adjacent u v → 1 / 4 ≤ rho * ergodicFlow C u v) :
    ∃ p, HasCongestionBound C p rho := by
  have pos (u v : Fin m) (ha : adjacent u v) : 0 < ergodicFlow C u v :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (h u v ha)) hr.le
  have routes := lineRoute C pos
  unfold Routed at routes
  choose p hp using routes
  have he := fun x y => (hp x y).2
  refine ⟨p, hr, fun x y => (hp x y).1, ?_⟩
  intro u v hq
  by_cases ha : adjacent u v
  · exact (lineLoad C p he u v).trans (h u v ha)
  · have hno (x y) : ¬ edgeInPath u v (p x y) = true := by
      intro huv
      rcases he x y u v huv with h' | h'
      · exact ha (.inl h'.1)
      · exact ha (.inr h'.1)
    simpa [edgeLoad, sum_eq, hno] using (mul_pos hr hq).le

def flipChain : ReversibleChain 2 where
  K := twoPointKernel
  pi := uniformPi 2
  K_nonneg := by decide
  K_row_sum := by
    intro x
    rw [sum_eq, Fin.sum_univ_two]
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> norm_num [twoPointKernel]
  pi_nonneg := by intro x; norm_num [uniformPi]
  pi_sum := by rw [sum_eq, Fin.sum_univ_two]; norm_num [uniformPi]
  reversible := by intro x y; simp [uniformPi, twoPointKernel, eq_comm]

lemma flipBound : ∃ p, HasCongestionBound flipChain p (1 / 2) := by
  apply lineCongestion _ _ (by norm_num)
  intro u v h
  have hne : u ≠ v := by unfold adjacent at h; omega
  change 1 / 4 ≤ (1 / 2 : ℚ) * (uniformPi 2 u * twoPointKernel u v)
  norm_num [uniformPi, twoPointKernel, hne]

def halfCube (i : Fin n) (x : Fin (2 ^ n)) : Bool :=
  decide (digit (M := 2) (by omega) x i = 0)

lemma halfMass (Q : ReversibleChain (2 ^ n))
    (hp : Q.pi = prodPi 2 n (by omega) (uniformPi 2)) (i : Fin n) :
    setMeasure Q (halfCube i) = 1 / 2 := by
  have ht : 0 < (2 : ℕ) := by omega
  let f (j : Fin n) (a : Fin 2) := if j = i ∧ a ≠ 0 then (0 : ℚ) else uniformPi 2 a
  have h (x : Fin (2 ^ n)) :
      (if halfCube i x then Q.pi x else 0) = ∏ j, f j (digit ht x j) := by
    by_cases hx : digit ht x i = 0
    · rw [if_pos (show halfCube i x = true from decide_eq_true hx), hp, prodPi, prod_eq]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst j
        simp [f, uniformPi, hx]
      · simp [f, uniformPi, hj]
    · rw [if_neg (show ¬ halfCube i x = true by simp [halfCube, hx])]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hx])).symm
  rw [setMeasure, sum_eq]
  simp_rw [h]
  rw [sumDigits ht f, Finset.prod_eq_single i]
  · norm_num [Fin.sum_univ_two, f, uniformPi]
  · intro j _ hj
    norm_num [Fin.sum_univ_two, f, uniformPi, hj]
  · simp

lemma halfRatio (Q : ReversibleChain (2 ^ n))
    (hk : Q.K = prodKernel 2 n (by omega) twoPointKernel)
    (hp : Q.pi = prodPi 2 n (by omega) (uniformPi 2)) (i : Fin n) :
    cheegerRatio Q (halfCube i) = 1 / (n : ℚ) := by
  have ht : 0 < (2 : ℕ) := by omega
  have exit (x : Fin (2 ^ n)) (hx : halfCube i x = true) (y : Fin (2 ^ n)) :
      (if !halfCube i y then ergodicFlow Q x y else 0) =
        Q.pi x * (1 / (n : ℚ)) * stepK ht flipChain i x y := by
    have hx0 : digit ht x i = 0 := of_decide_eq_true hx
    by_cases hy : digit ht y i = 0
    · have hz : stepK ht flipChain i x y = 0 := by
        simp [stepK, flipChain, twoPointKernel, hx0, hy]
      simp [hz, halfCube, hy]
    · have hy' : (!halfCube i y) = true := by simp [halfCube, hy]
      rw [if_pos hy', ergodicFlow, hk]
      change Q.pi x * prodKernel 2 n ht flipChain.K x y = _
      rw [kernelSum ht flipChain, Finset.sum_eq_single i, mul_assoc]
      · intro j _ hj
        have hne : ¬ agreeOff ht j x y :=
          fun h => hy ((h i hj.symm).symm.trans hx0)
        exact if_neg hne
      · simp
  have hc : cutFlow Q (halfCube i) = setMeasure Q (halfCube i) * (1 / (n : ℚ)) := by
    rw [cutFlow, setMeasure, sum_eq, sum_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hx : halfCube i x with
    | false => simp
    | true =>
      simp only [if_true, sum_eq, exit x hx, ← Finset.mul_sum, stepRow, mul_one]
  rw [cheegerRatio, hc, halfMass Q hp i, mul_comm, mul_div_cancel_right₀ _ (by norm_num)]

lemma intervalRow (x : Fin m) : finSumRat m (intervalKernel m x) = 1 := by
  let l : Fin m := ⟨x.val - 1, by omega⟩
  let r : Fin m := ⟨min (x.val + 1) (m - 1), by omega⟩
  have h (y : Fin m) : intervalKernel m x y =
      (if y = l then (1/2 : ℚ) else 0) + (if y = r then (1/2 : ℚ) else 0) := by
    have hl : (if y.val + 1 = x.val then (1/2 : ℚ) else 0) +
        (if x.val = 0 ∧ y.val = 0 then (1/2 : ℚ) else 0) =
        (if y = l then (1/2 : ℚ) else 0) := by
      simp only [Fin.ext_iff, l]
      split_ifs <;> first | omega | ring
    have hr : (if x.val + 1 = y.val then (1/2 : ℚ) else 0) +
        (if x.val + 1 = m ∧ y.val + 1 = m then (1/2 : ℚ) else 0) =
        (if y = r then (1/2 : ℚ) else 0) := by
      simp only [Fin.ext_iff, r]
      split_ifs <;> first | omega | ring
    rw [← hl, ← hr, intervalKernel]
    ring
  rw [sum_eq]
  simp_rw [h]
  norm_num [Finset.sum_add_distrib]

def intervalChain (hm : 2 ≤ m) : ReversibleChain m where
  K := intervalKernel m
  pi := uniformPi m
  K_nonneg := by
    intro x y
    unfold intervalKernel
    split_ifs <;> norm_num
  K_row_sum := intervalRow
  pi_nonneg := fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  pi_sum := by
    have hm' : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
    rw [sum_eq]
    simp [uniformPi, hm'.ne']
  reversible := by
    intro x y
    simp only [uniformPi, intervalKernel, and_comm, add_comm]

lemma intervalNeighbor (u v : Fin m) (h : adjacent u v) :
    intervalKernel m u v = 1 / 2 := by
  unfold adjacent at h
  have h0 : ¬ (u.val = 0 ∧ v.val = 0) := by omega
  have h1 : ¬ (u.val + 1 = m ∧ v.val + 1 = m) := by omega
  rw [intervalKernel, if_neg h0, if_neg h1]
  rcases h with h | h
  · have hn : v.val + 1 ≠ u.val := by omega
    rw [if_neg hn, if_pos h]
    ring
  · have hn : u.val + 1 ≠ v.val := by omega
    rw [if_neg hn, if_pos h]
    ring

lemma intervalBound (hm : 2 ≤ m) :
    ∃ p, HasCongestionBound (intervalChain hm) p ((m : ℚ) / 2) := by
  have hm' : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
  refine lineCongestion _ _ (by linarith) ?_
  intro u v h
  change 1 / 4 ≤ (m : ℚ) / 2 * (uniformPi m u * intervalKernel m u v)
  rw [intervalNeighbor u v h, uniformPi]
  linarith only [mul_one_div_cancel hm'.ne']

def prefixCut (k : ℕ) (x : Fin m) := decide (x.val < k)

lemma prefixMass (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ m) :
    setMeasure (intervalChain hm) (prefixCut k) = (k : ℚ) / m := by
  simp only [setMeasure, sum_eq, intervalChain, prefixCut, decide_eq_true_eq, uniformPi]
  induction k with
  | zero => simp
  | succ k ih =>
    let a : Fin m := ⟨k, hk⟩
    have h (x : Fin m) :
        (if x.val < k + 1 then (1 : ℚ) / m else 0) =
        (if x.val < k then (1 : ℚ) / m else 0) + (if x = a then (1 : ℚ) / m else 0) := by
      simp only [Fin.ext_iff, a]
      split_ifs <;> first | omega | ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, ih (by omega)]
    simp [add_div]

lemma prefixFlow (hm : 2 ≤ m) (k : ℕ) (hk : 0 < k) (hkm : k < m) :
    cutFlow (intervalChain hm) (prefixCut k) = (1 : ℚ) / m * (1 / 2) := by
  let a : Fin m := ⟨k-1, by omega⟩
  let b : Fin m := ⟨k, hkm⟩
  have ha : a.val + 1 = k := by dsimp [a]; omega
  have hb : b.val = k := rfl
  have off (x y : Fin m) (hx : x.val < k) (hy : k ≤ y.val) (h : x ≠ a ∨ y ≠ b) :
      ergodicFlow (intervalChain hm) x y = 0 := by
    have hne : x.val + 1 ≠ y.val := by
      intro hxy
      exact h.elim (fun he => he (Fin.ext (by omega))) (fun he => he (Fin.ext (by omega)))
    change uniformPi m x * intervalKernel m x y = 0
    rw [intervalKernel, if_neg (by omega), if_neg hne, if_neg (by omega), if_neg (by omega)]
    ring
  have inside (x : Fin m) : prefixCut k x = true ↔ x.val < k := by simp [prefixCut]
  have outside (y : Fin m) : (!prefixCut k y) = true ↔ k ≤ y.val := by simp [prefixCut]
  simp only [cutFlow, sum_eq, inside, outside]
  rw [Finset.sum_eq_single a]
  · rw [if_pos (by omega), Finset.sum_eq_single b]
    · rw [if_pos (by omega)]
      exact congrArg ((1 : ℚ) / m * ·) (intervalNeighbor a b (.inl (by omega)))
    · intro y _ hy
      split
      next h => exact off a y (by omega) h (.inr hy)
      · rfl
    · simp
  · intro x _ hx
    split
    next h =>
      refine Finset.sum_eq_zero fun y _ => ?_
      split
      next h' => exact off x y h h' (.inl hx)
      · rfl
    · rfl
  · simp

lemma halfInterval (hm : 2 ≤ m) :
    ∃ S : Fin m → Bool, 0 < setMeasure (intervalChain hm) S ∧
      setMeasure (intervalChain hm) S ≤ 1 / 2 ∧ cheegerRatio (intervalChain hm) S ≤ 2 / m := by
  let k := m / 2
  have hk : 0 < k := by dsimp [k]; omega
  have hkm : k < m := by dsimp [k]; omega
  have h2 : 2 * (k : ℚ) ≤ m := by exact_mod_cast (show 2 * k ≤ m by dsimp [k]; omega)
  have h4 : (m : ℚ) ≤ 4 * k := by exact_mod_cast (show m ≤ 4 * k by dsimp [k]; omega)
  have hm' : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
  have hp := div_pos (Nat.cast_pos (α := ℚ) |>.mpr hk) hm'
  refine ⟨prefixCut k, ?_⟩
  rw [cheegerRatio, prefixMass hm k hkm.le, prefixFlow hm k hk hkm]
  refine ⟨hp, (div_le_iff₀ hm').mpr (by linarith), ?_⟩
  rw [div_le_div_iff₀ hp hm']
  calc
    _ = (1 : ℚ) / 2 := by
      rw [mul_right_comm, one_div, inv_mul_cancel₀ hm'.ne', one_mul]
    _ ≤ _ := by rw [← mul_div_assoc, le_div_iff₀ hm']; linarith

lemma applications :
    ((∀ (n : Nat) (_hn : 0 < n),
      ∃ Q : ReversibleChain (2 ^ n),
        Q.K = prodKernel 2 n (by omega) twoPointKernel ∧
        Q.pi = prodPi 2 n (by omega) (uniformPi 2) ∧
        (∀ S : Fin (2 ^ n) → Bool, 0 < setMeasure Q S → setMeasure Q S ≤ 1 / 2 →
          (1 : Rat) / (n : Rat) ≤ cheegerRatio Q S) ∧
        (∃ S₀ : Fin (2 ^ n) → Bool,
          setMeasure Q S₀ = 1 / 2 ∧ cheegerRatio Q S₀ = (1 : Rat) / (n : Rat))) ∧
     (∀ (m : Nat) (hm : 2 ≤ m),
      ∃ P : ReversibleChain m,
        P.K = intervalKernel m ∧
        P.pi = uniformPi m ∧
        (∀ S : Fin m → Bool, 0 < setMeasure P S → setMeasure P S ≤ 1 / 2 →
          (1 : Rat) / (m : Rat) ≤ cheegerRatio P S) ∧
        (∃ S₀ : Fin m → Bool,
          0 < setMeasure P S₀ ∧ setMeasure P S₀ ≤ 1 / 2 ∧
          cheegerRatio P S₀ ≤ (2 : Rat) / (m : Rat)) ∧
        (∀ (n : Nat) (_hn : 0 < n),
          ∃ Pn : ReversibleChain (m ^ n),
            Pn.K = prodKernel m n (by omega) P.K ∧
            Pn.pi = prodPi m n (by omega) P.pi ∧
            (∀ S : Fin (m ^ n) → Bool, 0 < setMeasure Pn S → setMeasure Pn S ≤ 1 / 2 →
              (1 : Rat) / ((n : Rat) * (m : Rat)) ≤ cheegerRatio Pn S) ∧
            (∀ f : Fin (m ^ n) → Rat,
              ((1 : Rat) / (2 * (n : Rat) * (n : Rat) * (m : Rat) * (m : Rat))) * variance Pn f ≤
                dirichletForm Pn f)))) := by
  constructor
  · intro n hn
    obtain ⟨Q, hk, hp, lift⟩ := productChain 2 n (by omega) hn flipChain
    obtain ⟨p, hb⟩ := flipBound
    obtain ⟨_, _, hcut⟩ := lift p _ hb
    let i : Fin n := ⟨0, hn⟩
    refine ⟨Q, hk, hp, ?_, halfCube i, halfMass Q hp i, halfRatio Q hk hp i⟩
    intro S hs hh
    have h := hcut S hs hh
    rw [show 2 * (n : ℚ) * (1 / 2) = n by ring] at h
    exact h
  · intro m hm
    obtain ⟨p, hb⟩ := intervalBound hm
    refine ⟨intervalChain hm, rfl, rfl, ?_, halfInterval hm, ?_⟩
    · intro S hs hh
      have h := canonicalPaths m _ p _ hb S hs hh
      rw [show 2 * ((m : ℚ) / 2) = m by ring] at h
      exact h
    intro n hn
    obtain ⟨P, hk, hp, lift⟩ := productChain m n (by omega) hn (intervalChain hm)
    obtain ⟨_, _, hcut⟩ := lift p _ hb
    rw [show 2 * (n : ℚ) * ((m : ℚ) / 2) = (n : ℚ) * m by ring] at hcut
    refine ⟨P, hk, hp, hcut, ?_⟩
    intro f
    have hPhi : 0 ≤ (1 : ℚ) / ((n : ℚ) * m) :=
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have h := (twoSidedCheeger _ P).2 _ hPhi hcut f
    rw [show (1 : ℚ) / ((n : ℚ) * m) * (1 / ((n : ℚ) * m)) / 2 =
        1 / (2 * (n : ℚ) * n * m * m) by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring] at h
    exact h

end Examples

end Cheeger125849

theorem OMA.solution : type_of% @OMA.S_mo_125849.main := by
  exact ⟨Cheeger125849.canonicalPaths, Cheeger125849.twoSidedCheeger,
    Cheeger125849.productChain, Cheeger125849.applications⟩
