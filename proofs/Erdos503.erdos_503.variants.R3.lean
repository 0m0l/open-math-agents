import FormalConjectures.ErdosProblems.«503»
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Croft's bound for isosceles sets in three dimensions
(https://doi.org/10.1112/plms/s3-12.1.400). The equidistant decomposition
follows Yi (https://arxiv.org/abs/2611.05421). The three-dimensional
two-distance bound uses Gram determinants and a finite rational
polynomial certificate. A regular q14 with its center and two poles
attains the bound.
-/

open scoped BigOperators EuclideanGeometry
open Finset Module

namespace IsoscelesMoments

private def dot {K : Type*} [Fintype K] (x y : K → ℝ) : ℝ := ∑ k, x k * y k

private def rad {K : Type*} [Fintype K] (x : K → ℝ) : ℝ := ∑ k, (x k)^2

private def d2 {K : Type*} [Fintype K] (x y : K → ℝ) : ℝ := ∑ k, (x k - y k)^2

private theorem q117 {K : Type*} [Fintype K] (x y : K → ℝ) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem d2_eq {K : Type*} [Fintype K] (x y : K → ℝ) :
    d2 x y = rad x + rad y - 2 * dot x y := by
  unfold d2 rad dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private def kernel {K : Type*} [Fintype K] (a b : ℝ) (x y : K → ℝ) : ℝ :=
  (d2 x y - a) * (d2 x y - b)

theorem weights_zero {I K : Type*} [Fintype I] [Fintype K] (p : I → K → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hD : ∀ i j, i ≠ j → (∑ k, (p i k - p j k)^2) = a ∨ (∑ k, (p i k - p j k)^2) = b)
    (w : I → ℝ) (h0 : ∑ i, w i = 0)
    (h1 : ∀ k, ∑ i, w i * p i k = 0)
    (h2 : ∀ k l, ∑ i, w i * (p i k * p i l) = 0) :
    ∀ i, w i = 0 := by
  classical
  have hlin (q : K → ℝ) : ∑ i, w i * dot q (p i) = 0 := by
    unfold dot
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    calc
      _ = ∑ i, q k * (w i * p i k) := Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by rw [← Finset.mul_sum, h1, mul_zero]
  have hrad : ∑ i, w i * rad (p i) = 0 := by
    unfold rad
    simp_rw [Finset.mul_sum, pow_two]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun k _ => h2 k k)
  have hsq (q : K → ℝ) : ∑ i, w i * (dot q (p i))^2 = 0 := by
    calc
      _ = ∑ i, ∑ k, ∑ l, (q k * q l) * (w i * (p i k * p i l)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold dot
        rw [pow_two, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = ∑ k, ∑ l, ∑ i, (q k * q l) * (w i * (p i k * p i l)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
      _ = 0 := by simp only [← Finset.mul_sum, h2, mul_zero, Finset.sum_const_zero]
  let A := ∑ i, w i * (rad (p i))^2
  let C (k : K) := ∑ i, w i * (rad (p i) * p i k)
  have hCross (q : K → ℝ) :
      (∑ i, w i * (rad (p i) * dot q (p i))) = dot q C := by
    calc
      _ = ∑ i, ∑ k, q k * (w i * (rad (p i) * p i k)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold dot
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by
        rw [Finset.sum_comm]
        unfold dot
        simp only [← Finset.mul_sum, C]
  have hexpand (q z : K → ℝ) (u : ℝ) :
      u * kernel a b q z =
        ((rad q - a) * (rad q - b)) * u +
        (2 * rad q - a - b) * (u * rad z) +
        (2 * (a+b) - 4 * rad q) * (u * dot q z) +
        4 * (u * (dot q z)^2) +
        u * (rad z)^2 +
        (-4) * (u * (rad z * dot q z)) := by
    unfold kernel
    rw [d2_eq]
    ring
  have hrow (q : K → ℝ) : ∑ j, w j * kernel a b q (p j) = A + (-4) * dot q C := by
    simp_rw [hexpand]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h0, hrad, hlin, hsq,
      hCross, mul_zero, zero_add, A]
  have hdiag (i : I) :
      ∑ j, w j * kernel a b (p i) (p j) = w i * (a*b) := by
    rw [Finset.sum_eq_single i]
    · simp [kernel, d2]
    · intro j _ hji
      rcases hD i j (Ne.symm hji) with h | h <;> simp [kernel, d2, h]
    · simp
  have hW (i : I) : w i * (w i * (a*b)) = A * w i + (-4) * (w i * dot C (p i)) := by
    rw [(hdiag i).symm.trans (hrow (p i)), q117 (p i) C]
    ring
  have hsum : ∑ i, w i * (w i * (a*b)) = 0 := by
    simp_rw [hW]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h0, hlin, mul_zero, add_zero]
  have hnonneg (i : I) : 0 ≤ w i * (w i * (a*b)) := by
    rw [← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (mul_nonneg ha.le hb.le)
  intro i
  have hzero : w i * (w i * (a*b)) = 0 :=
    congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum) i
  rcases mul_eq_zero.mp hzero with hz | hz
  · exact hz
  · exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero ha.ne' hb.ne')

end IsoscelesMoments

namespace IsoscelesTwoDistances

private def q42 {K : Type*} (x : K → ℝ) : Sym2 K → ℝ :=
  Sym2.lift ⟨fun k l => x k * x l, fun _ _ => mul_comm _ _⟩

private def q61 {K : Type*} (x : K → ℝ) : K ⊕ Sym2 K → ℝ
  | .inl k => x k
  | .inr q => q42 x q

private def q41 {K : Type*} (x : K → ℝ) : Option (K ⊕ Sym2 K) → ℝ
  | none => 1
  | some j => q61 x j

private def q30 {I K : Type*} [Fintype I] (p : I → K → ℝ) : Prop :=
  ∀ w : I → ℝ, (∑ i, w i = 0) →
    (∀ k, ∑ i, w i * p i k = 0) →
    (∀ k l, ∑ i, w i * (p i k * p i l) = 0) → ∀ i, w i = 0

private lemma q38 {I J : Type*} [Fintype I] {v : I → J → ℝ} {w : I → ℝ}
    (h : ∑ i, w i • v i = 0) (j : J) : ∑ i, w i * v i j = 0 := by
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h j

private lemma q85 {I K : Type*} [Fintype I] (p : I → K → ℝ)
    (criterion : q30 p) : LinearIndependent ℝ (fun i => q41 (p i)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  apply criterion w
  · simpa [q41] using q38 hw none
  · intro k
    simpa only [q41, q61] using q38 hw (some (Sum.inl k))
  · intro k l
    simpa only [q41, q61, q42, Sym2.lift_mk] using
      q38 hw (some (Sum.inr s(k, l)))

private lemma q68 {I K : Type*} [Fintype I] [Fintype K] (p : I → K → ℝ)
    {r : ℝ} (hr : r ≠ 0) (hSphere : ∀ i, ∑ k, p i k ^ 2 = r)
    (criterion : q30 p) : LinearIndependent ℝ (fun i => q61 (p i)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have h2 (k l : K) : ∑ i, w i * (p i k * p i l) = 0 := by
    simpa only [q61, q42, Sym2.lift_mk] using q38 hw (Sum.inr s(k, l))
  have hR : (∑ i, w i) * r = 0 := by
    calc
      _ = ∑ i, w i * (∑ k, p i k ^ 2) := by rw [Finset.sum_mul]; simp_rw [hSphere]
      _ = ∑ k, ∑ i, w i * (p i k * p i k) := by
        simp_rw [Finset.mul_sum, pow_two]
        exact Finset.sum_comm
      _ = 0 := by simp [h2]
  apply criterion w ((mul_eq_zero.1 hR).resolve_right hr) _ h2
  intro k
  simpa only [q61] using q38 hw (Sum.inl k)

private lemma q87 (d : ℕ) :
    Fintype.card (Fin d ⊕ Sym2 (Fin d)) + 1 = (d + 2).choose 2 := by
  rw [Fintype.card_sum, Sym2.card, Fintype.card_fin]
  rw [show d + 2 = (d + 1) + 1 by omega, Nat.choose_succ_succ' (d + 1) 1, Nat.choose_one_right]
  change d + (d + 1).choose 2 + 1 = d + 1 + (d + 1).choose 2
  omega

private def q23 {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :=
  x k - c k

private lemma q66 {d : ℕ} (c x y : EuclideanSpace ℝ (Fin d)) :
    (∑ k, (q23 c x k - q23 c y k) ^ 2) = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  apply Finset.sum_congr rfl
  intro k _
  simp only [q23, Real.dist_eq, sq_abs]
  ring

private lemma q34 {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = a ∨ dist x y = b)
    (c : EuclideanSpace ℝ (Fin d)) :
    q30 (fun i : S => q23 c i) := by
  apply IsoscelesMoments.weights_zero (fun i : S => q23 c i) (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  intro i j hij
  rw [q66]
  rcases h i i.property j j.property (fun he => hij (Subtype.ext he)) with hd | hd
  · exact Or.inl (congrArg (· ^ 2) hd)
  · exact Or.inr (congrArg (· ^ 2) hd)

theorem general {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = a ∨ dist x y = b) :
    S.card ≤ (d + 2).choose 2 := by
  classical
  let p (i : S) : Fin d → ℝ := q23 0 i.val
  have hp : q30 p := q34 ha hb h 0
  have hI := q85 p hp
  have hCard := hI.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, q87] at hCard
  simpa using hCard

theorem sphericalGeneral {d : ℕ} (hDim : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = a ∨ dist x y = b)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hSphere : ∀ x ∈ S, dist x c = r) :
    S.card + 1 ≤ (d + 2).choose 2 := by
  classical
  by_cases hr : r = 0
  · subst r
    have hCard : S.card ≤ 1 := Finset.card_le_one_iff.2 fun hx hy =>
      (dist_eq_zero.1 (hSphere _ hx)).trans (dist_eq_zero.1 (hSphere _ hy)).symm
    have hChoose : 2 ≤ (d + 2).choose 2 := by
      exact (show 2 ≤ (3 : ℕ).choose 2 by decide).trans
        (Nat.choose_le_choose 2 (Nat.add_le_add_right hDim 2))
    omega
  have hRadius (i : S) : ∑ k, q23 c i k ^ 2 = r ^ 2 := by
    calc
      _ = ∑ k, (q23 c i k - q23 c c k) ^ 2 := by simp [q23]
      _ = dist (i : EuclideanSpace ℝ (Fin d)) c ^ 2 := q66 c i c
      _ = r ^ 2 := by rw [hSphere i i.property]
  have hI := q68 (fun i : S => q23 c i) (pow_ne_zero 2 hr) hRadius
    (q34 ha hb h c)
  have hCard := hI.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hCard
  rw [← q87 d]
  simpa using Nat.add_le_add_right hCard 1

end IsoscelesTwoDistances

namespace GeneralIsosceles


section Coloring

open Finset SimpleGraph

variable {α β : Type*}

private def Used (D : α → α → β) (S : Finset α) (c : β) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ D x y = c

private def q9 (D : α → α → β) (S : Finset α) : Prop :=
  ∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S → D x y = D y z ∨ D y z = D z x ∨ D z x = D x y

private def q17 (D : α → α → β) (hsym : ∀ x y, D x y = D y x) (S : Finset α)
    (c : β) : SimpleGraph S where
  Adj x y := x ≠ y ∧ D x.val y.val = c
  symm := ⟨fun _ _ h => ⟨h.1.symm, (hsym _ _).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma q15 {D : α → α → β} {hsym : ∀ x y, D x y = D y x}
    {S : Finset α} {c : β} {x y : S} (h : ¬ (q17 D hsym S c).Reachable x y) :
    D x.val y.val ≠ c := by
  intro he
  have hne : x ≠ y := fun heq => h (heq ▸ SimpleGraph.Reachable.rfl)
  exact h (show (q17 D hsym S c).Adj x y from ⟨hne, he⟩).reachable

private lemma q3 {D : α → α → β} {hsym : ∀ x y, D x y = D y x}
    {S : Finset α} {c : β} (hn : q9 D S) {x y z : S}
    (hxy : ¬ (q17 D hsym S c).Reachable x y)
    (hyz : (q17 D hsym S c).Reachable y z) :
    D x.val y.val = D x.val z.val := by
  obtain ⟨w⟩ := hyz
  induction w with
  | nil => rfl
  | @cons y t z he w ih =>
    have hxt : ¬ (q17 D hsym S c).Reachable x t :=
      fun h => hxy (h.trans he.reachable.symm)
    have h1 := q15 hxy
    have h2 := q15 hxt
    have hcol : D y.val t.val = c := he.2
    have hNo := hn x.property y.property t.property
    rw [hcol, hsym t.val x.val] at hNo
    exact (hNo.resolve_left h1 |>.resolve_left (Ne.symm h2)).symm.trans (ih hxt)

private lemma q83 [DecidableEq α] (D : α → α → β)
    (hsym : ∀ x y, D x y = D y x) (S : Finset α) :
    q9 D S → ∀ a b c : β, a ≠ b → a ≠ c → b ≠ c →
      Used D S a → Used D S b → Used D S c →
      ∃ e, Used D S e ∧ ¬ (q17 D hsym S e).Preconnected := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hn a b c hab hac hbc hA hB hC
    by_contra hnd
    have conn {d : β} (hD : Used D S d) : (q17 D hsym S d).Preconnected := by
      by_contra h
      exact hnd ⟨d, hD, h⟩
    have hA' := hA
    obtain ⟨v, hv, w, hw, hvw, _⟩ := hA'
    let sv : S := ⟨v, hv⟩
    let sw : S := ⟨w, hw⟩
    let hNontrivial : Nontrivial S := ⟨⟨sv, sw, fun he => hvw (congrArg Subtype.val he)⟩⟩
    let T := S.erase v
    let lift (u : T) : S := ⟨u.val, Finset.mem_of_mem_erase u.property⟩
    have hT : T ⊂ S :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.erase_subset _ _, fun h =>
        (Finset.notMem_erase v S) ((show S ⊆ T from h.ge) hv)⟩
    have htn : q9 D T := by
      intro x y z hx hy hz
      exact hn (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) (Finset.mem_of_mem_erase hz)
    have incident {d : β} (hd : Used D S d) : ∃ u : T, D v u.val = d := by
      obtain ⟨u, hu⟩ := (conn hd).exists_adj_of_nontrivial sv
      have hne : u.val ≠ v := fun h => hu.1 (Subtype.ext h.symm)
      exact ⟨⟨u.val, Finset.mem_erase.2 ⟨hne, u.property⟩⟩, hu.2⟩
    have stillUsed {d : β} (hd : Used D S d) : Used D T d := by
      by_contra hnil
      obtain ⟨e, hne, he⟩ : ∃ e, e ≠ d ∧ Used D S e := by
        by_cases h : a = d
        · exact ⟨b, fun h' => hab (h.trans h'.symm), hB⟩
        · exact ⟨a, h, hA⟩
      obtain ⟨u, hu⟩ := incident he
      obtain ⟨z, hz⟩ := (conn hd).exists_adj_of_nontrivial (lift u)
      by_cases h : z.val = v
      · have hz' : D u.val z.val = d := hz.2
        rw [h, hsym u.val v, hu] at hz'
        exact hne hz'
      · have hn' : u.val ≠ z.val := fun heq => hz.1 (Subtype.ext heq)
        exact hnil ⟨u.val, u.property, z.val, Finset.mem_erase.2 ⟨h, z.property⟩, hn', hz.2⟩
    obtain ⟨e, he, hend⟩ := ih T hT htn a b c hab hac hbc (stillUsed hA) (stillUsed hB) (stillUsed hC)
    let G := q17 D hsym T e
    have heS : Used D S e := by
      obtain ⟨x, hx, y, hy, hxy, heq⟩ := he
      exact ⟨x, Finset.mem_of_mem_erase hx, y, Finset.mem_of_mem_erase hy, hxy, heq⟩
    obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x y : T, ¬ G.Reachable x y := by
      change ¬ (∀ x y : T, G.Reachable x y) at hend
      push Not at hend
      exact hend
    have touches (x : T) : ∃ u : T, G.Reachable x u ∧ D v u.val = e := by
      let Z : Set S := {u | ∃ hu : u.val ∈ T, G.Reachable x ⟨u.val, hu⟩}
      have hxZ : lift x ∈ Z := ⟨x.property, SimpleGraph.Reachable.rfl⟩
      have hvZ : sv ∉ Z := fun ⟨h, _⟩ => Finset.notMem_erase v S h
      obtain ⟨p⟩ := conn heS (lift x) sv
      obtain ⟨d, _, hdZ, hnZ⟩ := p.exists_boundary_dart Z hxZ hvZ
      obtain ⟨hdT, hr⟩ := hdZ
      have hv' : d.snd.val = v := by
        by_contra hx
        have hu : d.snd.val ∈ T := Finset.mem_erase.2 ⟨hx, d.snd.property⟩
        have ha : G.Adj ⟨d.fst.val, hdT⟩ ⟨d.snd.val, hu⟩ :=
          ⟨fun heq => d.adj.1 (Subtype.ext (congrArg (fun z : T => z.val) heq)), d.adj.2⟩
        exact hnZ ⟨hu, hr.trans ha.reachable⟩
      have hcol : D d.fst.val d.snd.val = e := d.adj.2
      rw [hv', hsym d.fst.val v] at hcol
      exact ⟨⟨d.fst.val, hdT⟩, hr, hcol⟩
    have cross {x y : T} (hx : D v x.val ≠ e) (hxy : ¬ G.Reachable x y) :
        D x.val y.val = D v x.val := by
      obtain ⟨z, hyz, hz⟩ := touches y
      have hxz : ¬ G.Reachable x z := fun h => hxy (h.trans hyz.symm)
      have hne := q15 hxz
      have hcol := hn hv (lift x).property (lift z).property
      change D v x.val = D x.val z.val ∨ D x.val z.val = D z.val v ∨ D z.val v = D v x.val at hcol
      rw [hsym z.val v, hz] at hcol
      exact (q3 htn hxy hyz).trans
        (hcol.resolve_right (not_or_intro hne (Ne.symm hx))).symm
    have eqColors {x y : T} (hx : D v x.val ≠ e) (hy : D v y.val ≠ e) :
        D v x.val = D v y.val := by
      by_cases hr : G.Reachable x y
      · have hOut : ∃ z : T, ¬ G.Reachable x z := by
          by_cases h : G.Reachable x x₀
          · exact ⟨y₀, fun hy => hxy₀ (h.symm.trans hy)⟩
          · exact ⟨x₀, h⟩
        obtain ⟨z, hz⟩ := hOut
        have hyz : ¬ G.Reachable y z := fun h => hz (hr.trans h)
        have hzx : ¬ G.Reachable z x := fun h => hz h.symm
        calc
          D v x.val = D x.val z.val := (cross hx hz).symm
          _ = D z.val x.val := hsym _ _
          _ = D z.val y.val := q3 htn hzx hr
          _ = D y.val z.val := hsym _ _
          _ = D v y.val := cross hy hyz
      · have h' : ¬ G.Reachable y x := fun h => hr h.symm
        exact (cross hx hr).symm.trans ((hsym _ _).trans (cross hy h'))
    have same {d f : β} (hd : Used D S d) (hf : Used D S f) (hd' : d ≠ e) (hf' : f ≠ e) :
        d = f := by
      obtain ⟨x, hx⟩ := incident hd
      obtain ⟨y, hy⟩ := incident hf
      have hx' : D v x.val ≠ e := fun h => hd' (hx.symm.trans h)
      have hy' : D v y.val ≠ e := fun h => hf' (hy.symm.trans h)
      exact hx.symm.trans ((eqColors hx' hy').trans hy)
    by_cases hae : a = e
    · exact hbc (same hB hC (fun h => hab (hae.trans h.symm)) (fun h => hac (hae.trans h.symm)))
    by_cases hbe : b = e
    · exact hac (same hA hC hae (fun h => hbc (hbe.trans h.symm)))
    · exact hab (same hA hB hae hbe)


private lemma q67 [DecidableEq α] (D : α → α → β)
    (hsym : ∀ x y, D x y = D y x) (S : Finset α) (hn : q9 D S)
    {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : Used D S a) (hb : Used D S b) (hc : Used D S c) :
    ∃ X ⊆ S, 2 ≤ X.card ∧ (S \ X).Nonempty ∧
      ∀ y ∈ S \ X, ∀ x ∈ X, ∀ x' ∈ X, D y x = D y x' := by
  classical
  obtain ⟨d, hd, hdisc⟩ := q83 D hsym S hn a b c hab hac hbc ha hb hc
  obtain ⟨u, hu, v, hv, hne, huv⟩ := hd
  let G := q17 D hsym S d
  let u₀ : S := ⟨u, hu⟩
  let v₀ : S := ⟨v, hv⟩
  let X := S.filter fun x => ∃ h : x ∈ S, G.Reachable u₀ ⟨x, h⟩
  have hX : X ⊆ S := Finset.filter_subset _ _
  have memX (x : S) : x.val ∈ X ↔ G.Reachable u₀ x := by
    simp [X, x.property]
  have huv' : G.Adj u₀ v₀ := ⟨fun h => hne (congrArg Subtype.val h), huv⟩
  have huX := (memX u₀).2 SimpleGraph.Reachable.rfl
  have hvX := (memX v₀).2 huv'.reachable
  have hs : (S \ X).Nonempty := by
    by_contra hn'
    have hAll (x : S) : G.Reachable u₀ x := by
      by_contra he
      exact hn' ⟨x.val, Finset.mem_sdiff.2 ⟨x.property, fun h => he ((memX x).1 h)⟩⟩
    exact hdisc (fun x y => (hAll x).symm.trans (hAll y))
  refine ⟨X, hX, ?_, hs, ?_⟩
  · have hh := Finset.one_lt_card.2 ⟨u, huX, v, hvX, hne⟩
    omega
  · intro y hy x hx x' hx'
    obtain ⟨hyS, hyX⟩ := Finset.mem_sdiff.1 hy
    let y₀ : S := ⟨y, hyS⟩
    let x₀ : S := ⟨x, hX hx⟩
    let x₁ : S := ⟨x', hX hx'⟩
    have hyu : ¬ G.Reachable y₀ u₀ := fun h => hyX ((memX y₀).2 h.symm)
    have hux := (memX x₀).1 hx
    have hux' := (memX x₁).1 hx'
    exact (q3 hn hyu hux).symm.trans
      (q3 hn hyu hux')

end Coloring

private def q13 {E : Type*} [MetricSpace E] (S : Finset E) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = a ∨ dist x y = b

private def q24 {E : Type*} [MetricSpace E] (X Y : Finset E) : Prop :=
  ∀ y ∈ Y, ∀ x ∈ X, ∀ x' ∈ X, dist y x = dist y x'

private lemma q47 {D : α → α → β} {S T : Finset α}
    (h : q9 D S) (hT : T ⊆ S) : q9 D T :=
  fun _ _ _ hx hy hz => h (hT hx) (hT hy) (hT hz)

private lemma q51 {E : Type*} [MetricSpace E] [DecidableEq E] (S : Finset E)
    (hn : q9 dist S) :
    q13 S ∨ ∃ X ⊆ S, 2 ≤ X.card ∧ (S \ X).Nonempty ∧ q24 X (S \ X) := by
  classical
  by_cases h : ∃ a b c : ℝ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Used dist S a ∧
      Used dist S b ∧ Used dist S c
  · obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := h
    exact Or.inr (q67 dist dist_comm S hn hab hac hbc ha hb hc)
  left
  have positive {a : ℝ} (ha : Used dist S a) : 0 < a := by
    obtain ⟨x, _, y, _, hxy, rfl⟩ := ha
    exact dist_pos.2 hxy
  by_cases hA : ∃ a : ℝ, Used dist S a
  · obtain ⟨a, ha⟩ := hA
    by_cases hB : ∃ b : ℝ, a ≠ b ∧ Used dist S b
    · obtain ⟨b, hab, hb⟩ := hB
      refine ⟨a, b, positive ha, positive hb, ?_⟩
      intro x hx y hy hxy
      by_contra! hdist
      exact h ⟨a, b, dist x y, hab, Ne.symm hdist.1, Ne.symm hdist.2,
        ha, hb, x, hx, y, hy, hxy, rfl⟩
    · refine ⟨a, a, positive ha, positive ha, ?_⟩
      intro x hx y hy hxy
      exact Or.inl (by
        by_contra he
        exact hB ⟨dist x y, Ne.symm he, x, hx, y, hy, hxy, rfl⟩)
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro x hx y hy hxy
    exact (hA ⟨dist x y, x, hx, y, hy, hxy, rfl⟩).elim

private lemma q27 {E : Type*} [MetricSpace E] [DecidableEq E] (S : Finset E)
    (hn : q9 dist S) :
    q13 S ∨ ∃ X ⊆ S, 2 ≤ X.card ∧ (S \ X).Nonempty ∧ q24 X (S \ X) ∧
      q13 X := by
  classical
  let Good (X : Finset E) := X ⊆ S ∧ 2 ≤ X.card ∧ (S \ X).Nonempty ∧ q24 X (S \ X)
  rcases q51 S hn with h | h
  · exact Or.inl h
  have H : ∃ n, ∃ X : Finset E, X.card = n ∧ Good X := by
    obtain ⟨X, hX⟩ := h
    exact ⟨X.card, X, rfl, hX⟩
  obtain ⟨X, hcard, hXS, hXcard, hY, hcross⟩ := Nat.find_spec H
  refine Or.inr ⟨X, hXS, hXcard, hY, hcross, ?_⟩
  rcases q51 X (q47 hn hXS) with hX | ⟨Z, hZX, hZcard, hXZ, hzCross⟩
  · exact hX
  have hZS : Z ⊆ S := hZX.trans hXS
  have hSmall : Z.card < X.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨hZX, ?_⟩
    rintro rfl
    simp at hXZ
  have hZY : (S \ Z).Nonempty := by
    obtain ⟨x, hx⟩ := hY
    obtain ⟨hxS, hxX⟩ := Finset.mem_sdiff.1 hx
    exact ⟨x, Finset.mem_sdiff.2 ⟨hxS, fun hxZ => hxX (hZX hxZ)⟩⟩
  have hCross : q24 Z (S \ Z) := by
    intro y hy x hx x' hx'
    obtain ⟨hyS, hyZ⟩ := Finset.mem_sdiff.1 hy
    by_cases hyX : y ∈ X
    · exact hzCross y (Finset.mem_sdiff.2 ⟨hyX, hyZ⟩) x hx x' hx'
    · exact hcross y (Finset.mem_sdiff.2 ⟨hyS, hyX⟩) x (hZX hx) x' (hZX hx')
  have hle : Nat.find H ≤ Z.card := Nat.find_min' H ⟨Z, rfl, hZS, hZcard, hZY, hCross⟩
  omega


section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def q2 (S : Finset E) (o : E) : Submodule ℝ E :=
  Submodule.span ℝ ((fun x : E => x - o) '' (S : Set E))

private lemma q12 {S : Finset E} {o x : E} (hx : x ∈ S) :
    x - o ∈ q2 S o :=
  Submodule.subset_span ⟨x, hx, rfl⟩

private lemma q22 {x o y : E} (h : dist y x = dist y o) :
    ‖x - o‖ ^ 2 = 2 * inner ℝ (x - o) (y - o) := by
  have hd : ‖(x - o) - (y - o)‖ = ‖y - o‖ := by
    rw [show (x - o) - (y - o) = x - y by abel, ← dist_eq_norm, dist_comm, h, dist_eq_norm]
  have hs := congrArg (fun t : ℝ => t ^ 2) hd
  rw [norm_sub_sq_real] at hs
  linarith only [hs]

private lemma q16 {X Y : Finset E} {o q : E} (ho : o ∈ X) (hq : q ∈ Y)
    (h : q24 X Y) : q2 Y q ≤ (q2 X o)ᗮ := by
  apply Submodule.span_le.2
  rintro _ ⟨y, hy, rfl⟩
  apply ((q2 X o).mem_orthogonal (y - q)).2
  intro u hu
  change u ∈ Submodule.span ℝ ((fun x : E => x - o) '' (X : Set E)) at hu
  refine Submodule.span_induction (p := fun v _ => inner ℝ v (y - q) = 0) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x, hx, rfl⟩
    have hyx := q22 (h y hy x hx o ho)
    have hqx := q22 (h q hq x hx o ho)
    rw [show y - q = (y - o) - (q - o) by abel, inner_sub_right]
    linarith only [hyx, hqx]
  · simp
  · intro u v _ _ hu hv
    rw [inner_add_left, hu, hv, add_zero]
  · intro t u _ hu
    simp [inner_smul_left, hu]

variable [FiniteDimensional ℝ E]

private lemma q79 {X : Finset E} {o : E} (h : 2 ≤ X.card) :
    0 < finrank ℝ (q2 X o) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < X.card)
  obtain ⟨x, hx, hxo⟩ : ∃ x ∈ X, x ≠ o := by
    by_cases he : a = o
    · exact ⟨b, hb, fun hbo => hab (he.trans hbo.symm)⟩
    · exact ⟨a, ha, he⟩
  apply Module.finrank_pos_iff_exists_ne_zero.2
  refine ⟨⟨x - o, q12 hx⟩, fun he => hxo ?_⟩
  exact sub_eq_zero.1 (congrArg (fun v : q2 X o => (v : E)) he)

private def q39 (S : Finset E) (o : E) (x : S) : q2 S o :=
  ⟨x.val - o, q12 x.property⟩

private noncomputable def q64 (S : Finset E) (o : E) :
    S ↪ EuclideanSpace ℝ (Fin (finrank ℝ (q2 S o))) where
  toFun x := (stdOrthonormalBasis ℝ (q2 S o)).repr (q39 S o x)
  inj' := by
    intro x y h
    have he := (stdOrthonormalBasis ℝ (q2 S o)).repr.injective h
    apply Subtype.ext
    exact sub_left_inj.mp (congrArg (fun v : q2 S o => (v : E)) he)

private lemma q53 (S : Finset E) (o : E) (x y : S) :
    dist (q64 S o x) (q64 S o y) = dist x.val y.val := by
  change dist ((stdOrthonormalBasis ℝ (q2 S o)).repr (q39 S o x))
    ((stdOrthonormalBasis ℝ (q2 S o)).repr (q39 S o y)) = _
  rw [LinearIsometryEquiv.dist_map]
  change dist (x.val - o) (y.val - o) = _
  rw [dist_eq_norm, dist_eq_norm, show (x.val - o) - (y.val - o) = x.val - y.val by abel]

private noncomputable def q46 (S : Finset E) (o : E) :
    Finset (EuclideanSpace ℝ (Fin (finrank ℝ (q2 S o)))) :=
  S.attach.map (q64 S o)

@[simp] private lemma q18 (S : Finset E) (o : E) : (q46 S o).card = S.card := by
  simp [q46]

private lemma q52 {S : Finset E} (o : E) (h : q9 dist S) :
    q9 dist (q46 S o) := by
  intro x y z hx hy hz
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hy
  obtain ⟨z, _, rfl⟩ := Finset.mem_map.1 hz
  simpa only [q53] using h x.property y.property z.property

private lemma q28 {S : Finset E} (o : E) (h : q13 S) :
    q13 (q46 S o) := by
  obtain ⟨a, b, ha, hb, hdist⟩ := h
  refine ⟨a, b, ha, hb, ?_⟩
  intro x hx y hy hxy
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hy
  rw [q53]
  exact hdist x.val x.property y.val y.property (fun he => hxy (congrArg _ (Subtype.ext he)))

private lemma q40 (S : Finset E) (o y : E)
    (h : ∀ x ∈ S, dist y x = dist y o) :
    ∃ c r, ∀ x ∈ q46 S o, dist x c = r := by
  let P := q2 S o
  let c := P.orthogonalProjectionOnto (y - o)
  refine ⟨(stdOrthonormalBasis ℝ P).repr c, ‖(c : E)‖, ?_⟩
  intro x hx
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 hx
  change dist ((stdOrthonormalBasis ℝ P).repr (q39 S o x))
    ((stdOrthonormalBasis ℝ P).repr c) = _
  rw [LinearIsometryEquiv.dist_map]
  change dist (x.val - o) (c : E) = ‖(c : E)‖
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have hz := P.inner_right_of_mem_orthogonal (q12 x.property)
    (P.sub_starProjection_mem_orthogonal (y - o))
  rw [inner_sub_right] at hz
  change inner ℝ (x.val - o) (y - o) - inner ℝ (x.val - o) (c : E) = 0 at hz
  rw [norm_sub_sq_real]
  linarith only [hz, q22 (h x.val x.property)]

end Geometry

private lemma q115 (a b : ℕ) :
    (a + 2).choose 2 + (b + 2).choose 2 ≤ (a + b + 2).choose 2 + 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h₁ : (b + 2 + 1).choose 2 = b + 2 + (b + 2).choose 2 := by
      rw [Nat.choose_succ_succ' (b + 2) 1, Nat.choose_one_right]
    have h₂ : (a + b + 2 + 1).choose 2 = a + b + 2 + (a + b + 2).choose 2 := by
      rw [Nat.choose_succ_succ' (a + b + 2) 1, Nat.choose_one_right]
    have h₃ : a + (b + 1) + 2 = a + b + 2 + 1 := by omega
    have h₄ : b + 1 + 2 = b + 2 + 1 := by omega
    rw [h₃, h₄]
    omega


private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma q62 {E : Type} [MetricSpace E] (S : Finset E)
    (hIso : (S : Set E).IsIsosceles) : q9 dist S := by
  intro x y z hx hy hz
  by_cases hxy : x = y
  · subst y
    exact Or.inr (Or.inl (dist_comm x z))
  by_cases hyz : y = z
  · subst z
    exact Or.inr (Or.inr (dist_comm y x))
  by_cases hxz : x = z
  · subst z
    exact Or.inl (dist_comm x y)
  exact hIso.2 hx hy hz hxy hyz hxz

private theorem q106
    (d : ℕ) (S : Finset (Space d)) (hn : q9 dist S) :
    S.card ≤ (d + 2).choose 2 := by
  classical
  suffices H : ∀ (k d : ℕ) (S : Finset (Space d)), S.card = k →
      q9 dist S → S.card ≤ (d + 2).choose 2 by
    exact H S.card d S rfl hn
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro d S hcard hn
    rcases q27 S hn with hS | ⟨X, hXS, hX, hY, hCross, hTwo⟩
    · obtain ⟨a, b, ha, hb, h⟩ := hS
      exact IsoscelesTwoDistances.general ha hb h
    let Y := S \ X
    have hYS : Y ⊆ S := Finset.sdiff_subset
    obtain ⟨o, ho⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨q, hq⟩ := hY
    let P := q2 X o
    let Q := q2 Y q
    let a := finrank ℝ P
    let b := finrank ℝ Q
    have hSum : a + b ≤ d := by
      calc
        a + b ≤ a + finrank ℝ Pᗮ :=
          Nat.add_le_add_left (Submodule.finrank_mono (q16 ho hq hCross)) a
        _ = d := P.finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
    have hCover := Finset.card_sdiff_add_card_eq_card hXS
    change Y.card + X.card = S.card at hCover
    have hA : X.card + 1 ≤ (a + 2).choose 2 := by
      obtain ⟨c, r, hSphere⟩ := q40 X o q (fun x hx => hCross q hq x hx o ho)
      have ha : 1 ≤ a := q79 hX
      rw [← q18 X o]
      obtain ⟨u, v, hu, hv, h⟩ := q28 o hTwo
      exact IsoscelesTwoDistances.sphericalGeneral ha hu hv h c r hSphere
    have hB : Y.card ≤ (b + 2).choose 2 := by
      have hLt : Y.card < k := by omega
      rw [← q18 Y q]
      exact ih Y.card hLt b (q46 Y q) (q18 Y q) (q52 q (q47 hn hYS))
    have hChoose := q115 a b
    have hMono : (a + b + 2).choose 2 ≤ (d + 2).choose 2 :=
      Nat.choose_le_choose 2 (Nat.add_le_add_right hSum 2)
    omega

end GeneralIsosceles

namespace ThreeDistanceCertificate

private abbrev Coeffs := List ℚ

private def q0 (t : ℝ) : Coeffs → ℝ
  | [] => 0
  | c :: p => (c : ℝ) + t * q0 t p

private def q19 : Coeffs → Coeffs → Coeffs
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: q19 p q

private def q8 (c : ℚ) (p : Coeffs) : Coeffs := p.map (c * ·)

private def q76 (n : ℕ) (p : Coeffs) : Coeffs := List.replicate n 0 ++ p

private def q43 : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a :: p, q => q19 (q8 a q) (0 :: q43 p q)

private def q44 : Coeffs → Coeffs
  | [] => []
  | c :: p =>
    match q44 p with
    | [] => if c = 0 then [] else [c]
    | d :: q => c :: d :: q

private def q75 : Coeffs → Coeffs
  | [] => []
  | c :: p => if c = 0 then q75 p else c :: p

private def q7 : Coeffs → Coeffs × ℚ
  | [] => ([], 0)
  | c :: p => let (q, r) := q7 p; (r :: q, c + r)

private def q86 : ℕ → Coeffs → Coeffs
  | 0, p => p
  | n + 1, p =>
    if (q7 p).2 = 0 then q86 n (q44 (q7 p).1) else p

private def q48 (p : Coeffs) : Coeffs :=
  let q := q86 5 (q75 (q44 p))
  q8 (q.getLastD 1)⁻¹ q

private lemma q72 (t : ℝ) (p q : Coeffs) :
    q0 t (q19 p q) = q0 t p + q0 t q := by
  induction p generalizing q with
  | nil => simp [q19, q0]
  | cons a p ih =>
    cases q with
    | nil => simp [q19, q0]
    | cons b q => simp [q19, q0, ih, Rat.cast_add]; ring

private lemma q31 (t : ℝ) (c : ℚ) (p : Coeffs) :
    q0 t (q8 c p) = (c : ℝ) * q0 t p := by
  induction p with
  | nil => simp [q0, q8]
  | cons a p ih =>
    change (↑(c * a) : ℝ) + t * q0 t (q8 c p) = _
    rw [Rat.cast_mul, ih, q0]
    ring

private lemma q114 (t : ℝ) (n : ℕ) (p : Coeffs) :
    q0 t (q76 n p) = t ^ n * q0 t p := by
  induction n with
  | zero => simp [q76]
  | succ n ih =>
    change (↑(0 : ℚ) : ℝ) + t * q0 t (q76 n p) = _
    rw [Rat.cast_zero, zero_add, ih, pow_succ']
    ring

private lemma q111 (t : ℝ) (p q : Coeffs) :
    q0 t (q43 p q) = q0 t p * q0 t q := by
  induction p with
  | nil => simp [q0, q43]
  | cons a p ih =>
    rw [q43, q72, q31, q0, ih, q0]
    simp only [Rat.cast_zero, zero_add]
    ring

private lemma q94 (t : ℝ) (p : Coeffs) :
    q0 t (q44 p) = q0 t p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases he : q44 p with
    | nil =>
      have hp : q0 t p = 0 := by simpa [he, q0] using ih.symm
      by_cases ha : a = 0 <;> simp [q44, he, ha, q0, hp]
    | cons d q =>
      have hp : q0 t (d :: q) = q0 t p := by simpa only [he] using ih
      simp only [q44, he]
      change (a : ℝ) + t * q0 t (d :: q) = (a : ℝ) + t * q0 t p
      rw [hp]

private lemma q99 {t : ℝ} (ht : t ≠ 0) (p : Coeffs)
    (h : q0 t p = 0) : q0 t (q75 p) = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [q75]
    split
    · rename_i he
      simp only [q0, he, Rat.cast_zero, zero_add] at h
      exact ih ((mul_eq_zero.1 h).resolve_left ht)
    · exact h

private lemma q95 (t : ℝ) (p : Coeffs) :
    q0 t p = (t - 1) * q0 t (q7 p).1 + ((q7 p).2 : ℝ) := by
  induction p with
  | nil => simp [q0, q7]
  | cons a p ih =>
    rw [q0, ih]
    change (↑a : ℝ) + t * ((t - 1) * q0 t (q7 p).1 + ((q7 p).2 : ℝ)) =
      (t - 1) * ((↑(q7 p).2 : ℝ) + t * q0 t (q7 p).1) +
        (↑(a + (q7 p).2) : ℝ)
    rw [Rat.cast_add]
    ring

private lemma q101 {t : ℝ} (ht : t ≠ 1) (n : ℕ) (p : Coeffs)
    (h : q0 t p = 0) : q0 t (q86 n p) = 0 := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    rw [q86]
    split
    · rename_i he
      apply ih
      rw [q94]
      rw [q95, he, Rat.cast_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 ht)
    · exact h

private lemma q103 {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (p : Coeffs)
    (h : q0 t p = 0) : q0 t (q48 p) = 0 := by
  unfold q48
  rw [q31, q101 ht1 5 _ (q99 ht0 _ ((q94 t p).trans h)),
    mul_zero]

private def q55 (p q : Coeffs) : Coeffs :=
  q44 (q19 (q8 (q.getLastD 0) p)
    (q76 (p.length - q.length) (q8 (-p.getLastD 0) q)))

private def q4 : Coeffs → Bool
  | [a] => a != 0
  | _ => false

private lemma q45 {t : ℝ} {p : Coeffs} (h : q4 p = true)
    (he : q0 t p = 0) : False := by
  rcases p with _ | ⟨a, _ | ⟨b, p⟩⟩
  · simp [q4] at h
  · have ha : a = 0 := by exact_mod_cast (show (a : ℝ) = 0 by simpa [q0] using he)
    simp [q4, ha] at h
  · simp [q4] at h

private def q37 : ℕ → Coeffs → Coeffs → Bool
  | 0, _, _ => false
  | n + 1, p, q =>
    if q4 p || q4 q then true
    else if p.length < q.length then q37 n q p
    else if q = [] then false
    else q37 n (q55 p q) q

private lemma q102 {t : ℝ} {p q : Coeffs}
    (hp : q0 t p = 0) (hq : q0 t q = 0) :
    q0 t (q55 p q) = 0 := by
  rw [q55, q94, q72, q31, q114, q31, hp, hq]
  ring

private lemma q82 {t : ℝ} (n : ℕ) (p q : Coeffs) (h : q37 n p q = true)
    (hp : q0 t p = 0) (hq : q0 t q = 0) : False := by
  induction n generalizing p q with
  | zero => cases h
  | succ n ih =>
    by_cases hp' : q4 p = true
    · exact q45 hp' hp
    by_cases hq' : q4 q = true
    · exact q45 hq' hq
    have hpN : q4 p = false := Bool.eq_false_iff.2 hp'
    have hqN : q4 q = false := Bool.eq_false_iff.2 hq'
    simp only [q37, hpN, hqN, Bool.false_or, Bool.false_eq_true, if_false] at h
    split at h
    · exact ih _ _ h hq hp
    · split at h
      · cases h
      · exact ih _ _ h (q102 hp hq) hq


private def q36 (p q : Coeffs) : Coeffs := q19 p (q8 (-1) q)

private lemma q110 (t : ℝ) (p q : Coeffs) :
    q0 t (q36 p q) = q0 t p - q0 t q := by
  rw [q36, q72, q31]
  norm_num
  ring

def q5 (p : Fin 8) (k : Fin 3) : Bool := p.val.testBit k.val

def value (t : ℝ) (b : Bool) : ℝ := if b then t else 1

private def q59 (b : Bool) : Coeffs := if b then [0, 1] else [1]

private lemma q113 (t : ℝ) (b : Bool) : q0 t (q59 b) = value t b := by
  cases b <;> simp [q0, q59, value]

def residual (x₀ x₁ y₀ y₁ v : ℝ) : ℝ :=
  3 * v - (2 * x₀ * y₀ - x₀ * y₁ - x₁ * y₀ + 2 * x₁ * y₁)

private def q35 (x₀ x₁ y₀ y₁ v : Coeffs) : Coeffs :=
  q36 (q8 3 v)
    (q19 (q36 (q36 (q8 2 (q43 x₀ y₀)) (q43 x₀ y₁))
      (q43 x₁ y₀)) (q8 2 (q43 x₁ y₁)))

private lemma q105 (t : ℝ) (x₀ x₁ y₀ y₁ v : Coeffs) :
    q0 t (q35 x₀ x₁ y₀ y₁ v) =
      residual (q0 t x₀) (q0 t x₁) (q0 t y₀) (q0 t y₁) (q0 t v) := by
  simp only [q35, q110, q31, q72, q111, residual]
  norm_num
  ring

private def q54 (i j : Fin 8) (b : Bool) : Coeffs :=
  let x := fun k => q59 (q5 i k)
  let y := fun k => q59 (q5 j k)
  let u₀ := q19 [1] (q36 (x 0) (x 1))
  let u₁ := q19 [1] (q36 (x 0) (x 2))
  let v₀ := q19 [1] (q36 (y 0) (y 1))
  let v₁ := q19 [1] (q36 (y 0) (y 2))
  let rxx := q35 u₀ u₁ u₀ u₁ (q8 2 (x 0))
  let ryy := q35 v₀ v₁ v₀ v₁ (q8 2 (y 0))
  let rxy := q35 u₀ u₁ v₀ v₁ (q36 (q19 (x 0) (y 0)) (q59 b))
  q36 (q43 rxy rxy) (q43 rxx ryy)

def q10 (x y : Fin 3 → ℝ) (d : ℝ) : ℝ :=
  let u₀ := 1 + (x 0 - x 1)
  let u₁ := 1 + (x 0 - x 2)
  let v₀ := 1 + (y 0 - y 1)
  let v₁ := 1 + (y 0 - y 2)
  let rxx := residual u₀ u₁ u₀ u₁ (2 * x 0)
  let ryy := residual v₀ v₁ v₀ v₁ (2 * y 0)
  let rxy := residual u₀ u₁ v₀ v₁ (x 0 + y 0 - d)
  rxy * rxy - rxx * ryy

private lemma q116 (t : ℝ) (i j : Fin 8) (b : Bool) :
    q0 t (q54 i j b) =
      q10 (fun k => value t (q5 i k))
        (fun k => value t (q5 j k)) (value t b) := by
  simp only [q54, q10, q110, q111, q105, q72, q31,
    q113, q0, Rat.cast_ofNat, Rat.cast_one, mul_zero, add_zero]

private def q11 : Fin 19 → Coeffs :=
  ![[1], [-8/3, 1], [-9/4, 1], [-7/12, 1], [-4/9, 1], [-3/8, 1],
    [1/2, -17/8, 1], [3/4, -3, 1], [1, -13/4, 1], [4/3, -4, 1],
    [7/4, -4, 1], [12, -8, 1], [-8, 24, -12, 1], [-4, 16, -8, 1],
    [-1/4, 2, -4, 1], [3/4, -1, -2, 1], [1, -1, -9/4, 1],
    [-3, 6, 7, -6, 1], [1, -10, 23, -10, 1]]

private def q6 (p q : Fin 8) (b : Bool) : Fin 19 :=
  let rows : Fin 8 → Fin 8 → Fin 19 × Fin 19 :=
    ![![(0,1), (1,7), (1,7), (7,9), (1,7), (7,9), (7,9), (9,5)],
      ![(1,7), (7,2), (11,17), (17,13), (11,17), (17,13), (6,15), (15,8)],
      ![(1,7), (11,17), (7,2), (17,13), (11,17), (6,15), (17,13), (15,8)],
      ![(7,9), (17,13), (17,13), (10,8), (6,15), (12,18), (12,18), (16,14)],
      ![(1,7), (11,17), (11,17), (6,15), (7,2), (17,13), (17,13), (15,8)],
      ![(7,9), (17,13), (6,15), (12,18), (17,13), (10,8), (12,18), (16,14)],
      ![(7,9), (6,15), (17,13), (12,18), (17,13), (12,18), (10,8), (16,14)],
      ![(9,5), (15,8), (15,8), (16,14), (15,8), (16,14), (16,14), (3,4)]]
  if b then (rows p q).2 else (rows p q).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem q49 :
    ∀ (p q : Fin 8) (b : Bool),
      q11 (q6 p q b) = q48 (q54 p q b) := by
  decide +kernel

private def group (i : Fin 19) : Fin 19 := if i = 12 then 11 else if i = 18 then 17 else i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem q98 : ∀ i j : Fin 19, group i ≠ group j →
    q37 14 (q11 i) (q11 j) = true := by
  decide +kernel

private abbrev q63 (r : Fin 19) (i j : Fin 8) : Prop :=
  group (q6 i j false) = r ∨ group (q6 i j true) = r

abbrev q74 (i j k l : Fin 8) : Prop :=
  ¬(i = j ∧ i = k) ∧ ¬(i = j ∧ i = l) ∧ ¬(i = k ∧ i = l) ∧ ¬(j = k ∧ j = l)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem q93 : ∀ (r : Fin 19) (i j k l : Fin 8), r ≠ 0 →
    q74 i j k l → q63 r i j → q63 r i k → q63 r i l →
    q63 r j k → q63 r j l → q63 r k l → False := by
  decide +kernel

def q33 (t : ℝ) (i j : Fin 8) : Prop :=
  ∃ b : Bool, q10 (fun k => value t (q5 i k))
    (fun k => value t (q5 j k)) (value t b) = 0

theorem q118 {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) {i j k l : Fin 8}
    (hRep : q74 i j k l)
    (hij : q33 t i j) (hik : q33 t i k) (hil : q33 t i l)
    (hjk : q33 t j k) (hjl : q33 t j l) (hkl : q33 t k l) : False := by
  have root {i j : Fin 8} {e : Bool}
      (he : q10 (fun k => value t (q5 i k))
        (fun k => value t (q5 j k)) (value t e) = 0) :
      q0 t (q11 (q6 i j e)) = 0 := by
    rw [q49]
    apply q103 ht0 ht1
    rwa [q116]
  obtain ⟨e, he⟩ := hij
  let p := q6 i j e
  have hp : q0 t (q11 p) = 0 := root he
  have hpN : group p ≠ 0 := by
    intro h
    have heq : p = 0 := by
      unfold group at h
      split at h <;> simp_all
      split at h <;> simp_all
    rw [heq] at hp
    norm_num [q11, q0] at hp
  have sameGroup {u v : Fin 8} (h : q33 t u v) : q63 (group p) u v := by
    obtain ⟨e, he⟩ := h
    have hr := root he
    have heq : group p = group (q6 u v e) := by
      by_contra hne
      exact q82 14 _ _ (q98 _ _ hne) hp hr
    cases e
    · exact Or.inl heq.symm
    · exact Or.inr heq.symm
  exact q93 _ _ _ _ _ hpN hRep (sameGroup ⟨e, he⟩)
    (sameGroup hik) (sameGroup hil) (sameGroup hjk) (sameGroup hjl) (sameGroup hkl)

end ThreeDistanceCertificate

namespace ThreeDistanceGeometry

open ThreeDistanceCertificate

private def q109 (a b c d e f g : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 1, a, c; 1, 2, b, d; a, b, e, g; c, d, g, f]

private lemma q89 (a b c d e f g h i : ℝ) :
    Matrix.det !![a,b,c;d,e,f;g,h,i] =
      a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g := by
  rw [Matrix.det_fin_three]
  rfl

set_option maxHeartbeats 1500000 in
private lemma q108 (a b c d e f g : ℝ) :
    3 * (q109 a b c d e f g).det =
      residual a b a b e * residual c d c d f - residual a b c d g ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change 3 * (((-1 : ℝ) ^ (0 : ℕ)) * 2 * Matrix.det !![2,b,d;b,e,g;d,g,f] +
    (((-1 : ℝ) ^ (1 : ℕ)) * 1 * Matrix.det !![1,b,d;a,e,g;c,g,f] +
    (((-1 : ℝ) ^ (2 : ℕ)) * a * Matrix.det !![1,2,d;a,b,g;c,d,f] +
    ((-1 : ℝ) ^ (3 : ℕ)) * c * Matrix.det !![1,2,b;a,b,e;c,d,g]))) = _
  simp only [q89, ThreeDistanceCertificate.residual]
  ring

private lemma q57 (o x y : ℝ³) :
    2 * inner ℝ (x - o) (y - o) = dist x o ^ 2 + dist y o ^ 2 - dist x y ^ 2 := by
  have h := norm_sub_sq_real (x - o) (y - o)
  rw [show (x - o) - (y - o) = x - y by abel, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at h
  linarith only [h]

private noncomputable def q1 (A : ℝ) (x y : ℝ³) : ℝ := dist x y ^ 2 / A

private lemma q92 (A : ℝ) (o x y : ℝ³) :
    2 / A * inner ℝ (x - o) (y - o) =
      q1 A x o + q1 A y o - q1 A x y := by
  rw [show 2 / A * inner ℝ (x - o) (y - o) = (2 * inner ℝ (x - o) (y - o)) / A by ring,
    q57]
  unfold q1
  ring

private def anchor (o a b : ℝ³) : Fin 3 → ℝ³ := ![o, a, b]

private lemma q112 {o a b : ℝ³} {A : ℝ} (hA : A ≠ 0)
    (ha : dist a o ^ 2 = A) (hb : dist b o ^ 2 = A) (hab : dist a b ^ 2 = A)
    (x y : ℝ³) :
    q10 (fun i => q1 A x (anchor o a b i))
      (fun i => q1 A y (anchor o a b i)) (q1 A x y) = 0 := by
  let v : Fin 4 → ℝ³ := ![a - o, b - o, x - o, y - o]
  have hdet : (Matrix.gram ℝ v).det = 0 := by
    by_contra! hn
    have hc := (Matrix.linearIndependent_of_det_gram_ne_zero hn).fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hc
    omega
  let δ := q1 A
  have hδa : δ a o = 1 := by simp [δ, q1, ha, hA]
  have hδb : δ b o = 1 := by simp [δ, q1, hb, hA]
  have hδab : δ a b = 1 := by simp [δ, q1, hab, hA]
  have hSym (u w : ℝ³) : δ u w = δ w u := by
    unfold δ q1
    rw [dist_comm]
  have hSelf (u : ℝ³) : δ u u = 0 := by simp [δ, q1]
  have heq :
      (2 / A) • Matrix.gram ℝ v =
        q109 (1 + (δ x o - δ x a)) (1 + (δ x o - δ x b))
          (1 + (δ y o - δ y a)) (1 + (δ y o - δ y b)) (2 * δ x o) (2 * δ y o)
          (δ x o + δ y o - δ x y) := by
    have hEntry (u w : ℝ³) :
        (2 / A) * inner ℝ (u - o) (w - o) = δ u o + δ w o - δ u w :=
      q92 A o u w
    ext i j
    fin_cases i <;> fin_cases j
    · change (2 / A) * inner ℝ (a - o) (a - o) = 2
      rw [hEntry, hSelf a, hδa]
      ring
    · change (2 / A) * inner ℝ (a - o) (b - o) = 1
      rw [hEntry, hδab, hδa, hδb]
      ring
    · change (2 / A) * inner ℝ (a - o) (x - o) = 1 + (δ x o - δ x a)
      rw [hEntry, hSym a x, hδa]
      ring
    · change (2 / A) * inner ℝ (a - o) (y - o) = 1 + (δ y o - δ y a)
      rw [hEntry, hSym a y, hδa]
      ring
    · change (2 / A) * inner ℝ (b - o) (a - o) = 1
      rw [hEntry, hSym b a, hδab, hδa, hδb]
      ring
    · change (2 / A) * inner ℝ (b - o) (b - o) = 2
      rw [hEntry, hSelf b, hδb]
      ring
    · change (2 / A) * inner ℝ (b - o) (x - o) = 1 + (δ x o - δ x b)
      rw [hEntry, hSym b x, hδb]
      ring
    · change (2 / A) * inner ℝ (b - o) (y - o) = 1 + (δ y o - δ y b)
      rw [hEntry, hSym b y, hδb]
      ring
    · change (2 / A) * inner ℝ (x - o) (a - o) = 1 + (δ x o - δ x a)
      rw [hEntry, hδa]
      ring
    · change (2 / A) * inner ℝ (x - o) (b - o) = 1 + (δ x o - δ x b)
      rw [hEntry, hδb]
      ring
    · change (2 / A) * inner ℝ (x - o) (x - o) = 2 * δ x o
      rw [hEntry, hSelf x]
      ring
    · change (2 / A) * inner ℝ (x - o) (y - o) = δ x o + δ y o - δ x y
      rw [hEntry]
    · change (2 / A) * inner ℝ (y - o) (a - o) = 1 + (δ y o - δ y a)
      rw [hEntry, hδa]
      ring
    · change (2 / A) * inner ℝ (y - o) (b - o) = 1 + (δ y o - δ y b)
      rw [hEntry, hδb]
      ring
    · change (2 / A) * inner ℝ (y - o) (x - o) = δ x o + δ y o - δ x y
      rw [hEntry, hSym y x]
      ring
    · change (2 / A) * inner ℝ (y - o) (y - o) = 2 * δ y o
      rw [hEntry, hSelf y]
      ring
  have hdet' : ((2 / A) • Matrix.gram ℝ v).det = 0 := by rw [Matrix.det_smul, hdet, mul_zero]
  rw [heq] at hdet'
  have hres := q108 (1 + (δ x o - δ x a)) (1 + (δ x o - δ x b))
    (1 + (δ y o - δ y a)) (1 + (δ y o - δ y b)) (2 * δ x o) (2 * δ y o)
    (δ x o + δ y o - δ x y)
  rw [hdet', mul_zero] at hres
  have h0 : anchor o a b 0 = o := rfl
  have h1 : anchor o a b 1 = a := rfl
  have h2 : anchor o a b 2 = b := rfl
  simp only [q10, h0, h1, h2, ← pow_two]
  change ThreeDistanceCertificate.residual (1 + (δ x o - δ x a)) (1 + (δ x o - δ x b))
      (1 + (δ y o - δ y a)) (1 + (δ y o - δ y b)) (δ x o + δ y o - δ x y) ^ 2 -
    ThreeDistanceCertificate.residual (1 + (δ x o - δ x a)) (1 + (δ x o - δ x b))
      (1 + (δ x o - δ x a)) (1 + (δ x o - δ x b)) (2 * δ x o) *
    ThreeDistanceCertificate.residual (1 + (δ y o - δ y a)) (1 + (δ y o - δ y b))
      (1 + (δ y o - δ y a)) (1 + (δ y o - δ y b)) (2 * δ y o) = 0
  linarith only [hres]

private lemma q84 {o a b : ℝ³} {A : ℝ} (hA : 0 < A)
    (ha : dist a o ^ 2 = A) (hb : dist b o ^ 2 = A) (hab : dist a b ^ 2 = A) :
    LinearIndependent ℝ (![a - o, b - o] : Fin 2 → ℝ³) := by
  have h01 := q57 o a b
  have h10 := q57 o b a
  rw [dist_comm b a, ha, hb, hab] at h10
  rw [ha, hb, hab] at h01
  have hEq : Matrix.gram ℝ (![a - o, b - o] : Fin 2 → ℝ³) = !![A, A / 2; A / 2, A] := by
    ext i j
    fin_cases i <;> fin_cases j
    · change inner ℝ (a - o) (a - o) = A
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, ha]
    · change inner ℝ (a - o) (b - o) = A / 2
      linarith only [h01]
    · change inner ℝ (b - o) (a - o) = A / 2
      linarith only [h10]
    · change inner ℝ (b - o) (b - o) = A
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hb]
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  rw [hEq, Matrix.det_fin_two_of]
  have hs : 0 < A ^ 2 := sq_pos_of_pos hA
  nlinarith only [hs]

end ThreeDistanceGeometry

namespace ThreeDistanceGeometry

open GeneralIsosceles ThreeDistanceCertificate

private lemma q20 (S C : Finset ℝ³) {o : ℝ³} (ho : o ∈ S)
    (hC : C ⊆ S.erase o) (hCard : 3 ≤ C.card) {r s : ℝ}
    (hD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = r ∨ dist x y = s)
    (hStar : ∀ x ∈ C, dist x o = r) :
    ∃ x y z, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      dist z x = dist y x ∧ dist y z = dist y x := by
  classical
  obtain ⟨U, hUC, hU⟩ := Finset.exists_subset_card_eq hCard
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 hU
  have hu : u ∈ C := hUC (by simp)
  have hv : v ∈ C := hUC (by simp)
  have hw : w ∈ C := hUC (by simp)
  obtain ⟨huo, huS⟩ := Finset.mem_erase.1 (hC hu)
  obtain ⟨hvo, hvS⟩ := Finset.mem_erase.1 (hC hv)
  obtain ⟨hwo, hwS⟩ := Finset.mem_erase.1 (hC hw)
  by_cases h₁ : dist u v = r
  · exact ⟨o, u, v, ho, huS, hvS, Ne.symm huo, Ne.symm hvo, huv,
      (hStar v hv).trans (hStar u hu).symm, h₁.trans (hStar u hu).symm⟩
  by_cases h₂ : dist u w = r
  · exact ⟨o, u, w, ho, huS, hwS, Ne.symm huo, Ne.symm hwo, huw,
      (hStar w hw).trans (hStar u hu).symm, h₂.trans (hStar u hu).symm⟩
  by_cases h₃ : dist v w = r
  · exact ⟨o, v, w, ho, hvS, hwS, Ne.symm hvo, Ne.symm hwo, hvw,
      (hStar w hw).trans (hStar v hv).symm, h₃.trans (hStar v hv).symm⟩
  have h₁' := (hD u huS v hvS huv).resolve_left h₁
  have h₂' := (hD u huS w hwS huw).resolve_left h₂
  have h₃' := (hD v hvS w hwS hvw).resolve_left h₃
  exact ⟨u, v, w, huS, hvS, hwS, huv, huw, hvw,
    (dist_comm w u).trans (h₂'.trans ((dist_comm v u).trans h₁').symm),
    h₃'.trans ((dist_comm v u).trans h₁').symm⟩

private lemma q73 (S : Finset ℝ³) (hCard : 7 ≤ S.card) {r s : ℝ}
    (hD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = r ∨ dist x y = s) :
    ∃ o a b, o ∈ S ∧ a ∈ S ∧ b ∈ S ∧ o ≠ a ∧ o ≠ b ∧ a ≠ b ∧
      dist b o = dist a o ∧ dist a b = dist a o := by
  classical
  obtain ⟨o, ho⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  let U := (S.erase o).filter fun x => dist x o = r
  let V := (S.erase o) \ U
  have hU : U ⊆ S.erase o := Finset.filter_subset _ _
  have hV : V ⊆ S.erase o := Finset.sdiff_subset
  have hSum := Finset.card_sdiff_add_card_eq_card hU
  change V.card + U.card = (S.erase o).card at hSum
  have hErase := Finset.card_erase_add_one ho
  by_cases hu : 3 ≤ U.card
  · exact q20 S U ho hU hu hD fun x hx => (Finset.mem_filter.1 hx).2
  have hv : 3 ≤ V.card := by omega
  apply q20 S V ho hV hv (r := s) (s := r)
  · exact fun x hx y hy hxy => (hD x hx y hy hxy).symm
  · intro x hx
    obtain ⟨hxo, hxS⟩ := Finset.mem_erase.1 (hV hx)
    refine (hD x hxS o ho hxo).resolve_left ?_
    exact fun he => (Finset.mem_sdiff.1 hx).2 (Finset.mem_filter.2 ⟨hV hx, he⟩)

private lemma q60 {o a b : ℝ³} {A : ℝ} (hA : 0 < A)
    (ha : dist a o ^ 2 = A) (hb : dist b o ^ 2 = A) (hab : dist a b ^ 2 = A) :
    2 ≤ finrank ℝ (q2 ({o, a, b} : Finset ℝ³) o) := by
  classical
  let v : Fin 2 → ℝ³ := ![a - o, b - o]
  have hV : LinearIndependent ℝ v := q84 hA ha hb hab
  have hle : Submodule.span ℝ (Set.range v) ≤ q2 ({o, a, b} : Finset ℝ³) o := by
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change a - o ∈ q2 ({o, a, b} : Finset ℝ³) o
      exact q12 (by simp)
    · change b - o ∈ q2 ({o, a, b} : Finset ℝ³) o
      exact q12 (by simp)
  have hr := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hV, Fintype.card_fin] at hr

private lemma q69 {B P : Finset ℝ³} {o : ℝ³} (ho : o ∈ B)
    (hDim : 2 ≤ finrank ℝ (q2 B o)) (hCross : q24 P B)
    (hP : q13 P) : P.card ≤ 2 := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  let a := finrank ℝ (q2 P q)
  have hOrth := q16 hq ho hCross
  have hRank := Submodule.finrank_mono hOrth
  have hSum := (q2 P q).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hSum
  have ha : a ≤ 1 := by dsimp [a]; omega
  obtain ⟨u, v, hu, hv, h⟩ := q28 q hP
  by_cases hZero : a = 0
  · have hC := IsoscelesTwoDistances.general hu hv h
    change (q46 P q).card ≤ (a + 2).choose 2 at hC
    rw [q18, hZero] at hC
    exact hC.trans (by decide)
  have hOne : a = 1 := by omega
  obtain ⟨c, r, hSphere⟩ := q40 P q o (fun x hx => hCross o ho x hx q hq)
  have hC := IsoscelesTwoDistances.sphericalGeneral (show 1 ≤ a by omega) hu hv h c r hSphere
  change (q46 P q).card + 1 ≤ (a + 2).choose 2 at hC
  rw [q18, hOne] at hC
  change P.card + 1 ≤ 3 at hC
  omega

private def q58 (v : Fin 3 → Bool) : Fin 8 :=
  ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0), by
    split <;> split <;> split <;> decide⟩

private lemma q81 :
    ∀ (v : Fin 3 → Bool) (k : Fin 3), q5 (q58 v) k = v k := by
  decide +kernel

private lemma q70 {S : Finset ℝ³} (hS : q13 S) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = a ∨ dist x y = b := by
  obtain ⟨a, b, ha, hb, h⟩ := hS
  by_cases he : a = b
  · refine ⟨a, a + 1, ha, by positivity, by linarith, ?_⟩
    intro x hx y hy hxy
    exact Or.inl ((h x hx y hy hxy).elim id (fun hh => hh.trans he.symm))
  · exact ⟨a, b, ha, hb, he, h⟩

private theorem q50 (S : Finset ℝ³) (hS : q13 S) : S.card ≤ 6 := by
  classical
  by_contra! hCard
  obtain ⟨r₁, r₂, hr₁, hr₂, hDiff, hDist⟩ := q70 hS
  obtain ⟨o, a, b, ho, ha, hb, hoa, hob, hab, hEqB, hEqAB⟩ :=
    q73 S (by omega) hDist
  let r := dist a o
  obtain ⟨s, hr, hs, hrs, hD⟩ :
      ∃ s : ℝ, 0 < r ∧ 0 < s ∧ r ≠ s ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = r ∨ dist x y = s := by
    rcases hDist a ha o ho (Ne.symm hoa) with h | h
    · change r = r₁ at h
      rw [h]
      exact ⟨r₂, hr₁, hr₂, hDiff, hDist⟩
    · change r = r₂ at h
      rw [h]
      exact ⟨r₁, hr₂, hr₁, Ne.symm hDiff, fun x hx y hy hxy => (hDist x hx y hy hxy).symm⟩
  let A := r ^ 2
  let t := s ^ 2 / A
  have hA : 0 < A := sq_pos_of_pos hr
  have ht₀ : t ≠ 0 := div_ne_zero (pow_ne_zero _ hs.ne') hA.ne'
  have ht₁ : t ≠ 1 := by
    intro h
    have h' : s ^ 2 = r ^ 2 := by
      change s ^ 2 / A = 1 at h
      simpa using (div_eq_iff hA.ne').1 h
    exact hrs ((sq_eq_sq₀ hs.le hr.le).1 h').symm
  let B : Finset ℝ³ := {o, a, b}
  let T := S \ B
  have hBS : B ⊆ S := by simp [B, Finset.insert_subset_iff, ho, ha, hb]
  have hTS : T ⊆ S := Finset.sdiff_subset
  have hBcard : B.card = 3 := Finset.card_eq_three.2 ⟨o, a, b, hoa, hob, hab, rfl⟩
  have hCover := Finset.card_sdiff_add_card_eq_card hBS
  change T.card + B.card = S.card at hCover
  obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ T.card by omega)
  let w (i : Fin 4) : ℝ³ := (U.equivFinOfCardEq hUcard).symm i
  have hw (i : Fin 4) : w i ∈ T := hUT ((U.equivFinOfCardEq hUcard).symm i).property
  have hw_inj : Function.Injective w :=
    Subtype.val_injective.comp (U.equivFinOfCardEq hUcard).symm.injective
  have hAnchor (i : Fin 3) : anchor o a b i ∈ B := by
    fin_cases i
    · change o ∈ B; simp [B]
    · change a ∈ B; simp [B]
    · change b ∈ B; simp [B]
  have hSurj {x : ℝ³} (hx : x ∈ B) : ∃ i : Fin 3, anchor o a b i = x := by
    change x ∈ ({o, a, b} : Finset ℝ³) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hδ {x y : ℝ³} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
      q1 A x y = 1 ∨ q1 A x y = t := by
    rcases hD x hx y hy hxy with h | h
    · exact Or.inl (by simp [q1, h, ← show A = r ^ 2 from rfl, hA.ne'])
    · exact Or.inr (by simp [q1, h, t])
  let p (i : Fin 4) : Fin 8 :=
    q58 (fun j => decide (q1 A (w i) (anchor o a b j) = t))
  have hPat (i : Fin 4) (j : Fin 3) :
      q1 A (w i) (anchor o a b j) = value t (q5 (p i) j) := by
    have hne : w i ≠ anchor o a b j :=
      fun he => (Finset.mem_sdiff.1 (hw i)).2 (he.symm ▸ hAnchor j)
    have hn := hδ (hTS (hw i)) (hBS (hAnchor j)) hne
    change _ = value t (q5 (q58 _) j)
    rw [q81]
    rcases hn with h | h
    · simp [value, h, Ne.symm ht₁]
    · simp [value, h]
  have hBsq : dist b o ^ 2 = A := by rw [hEqB]
  have hABsq : dist a b ^ 2 = A := by rw [hEqAB]
  have hDim := q60 hA rfl hBsq hABsq
  have hPairs {i j : Fin 4} (hij : i ≠ j) : q33 t (p i) (p j) := by
    have h := q112 hA.ne' rfl hBsq hABsq (w i) (w j)
    have h₁ : (fun k => q1 A (w i) (anchor o a b k)) =
        fun k => value t (q5 (p i) k) := funext (hPat i)
    have h₂ : (fun k => q1 A (w j) (anchor o a b k)) =
        fun k => value t (q5 (p j) k) := funext (hPat j)
    rw [h₁, h₂] at h
    rcases hδ (hTS (hw i)) (hTS (hw j)) (hw_inj.ne hij) with h' | h'
    · exact ⟨false, by rwa [h'] at h⟩
    · exact ⟨true, by rwa [h'] at h⟩
  have hRep {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ¬(p i = p j ∧ p i = p k) := by
    rintro ⟨hij', hik'⟩
    let P : Finset ℝ³ := {w i, w j, w k}
    have hCardP : P.card = 3 :=
      Finset.card_eq_three.2 ⟨w i, w j, w k, hw_inj.ne hij, hw_inj.ne hik, hw_inj.ne hjk, rfl⟩
    have hPT : P ⊆ T := by simp [P, Finset.insert_subset_iff, hw]
    have hPdist : q13 P := ⟨r, s, hr, hs, fun x hx y hy hxy =>
      hD x (hTS (hPT hx)) y (hTS (hPT hy)) hxy⟩
    have hCross : q24 P B := by
      intro y hy x hx z hz
      obtain ⟨l, rfl⟩ := hSurj hy
      rw [dist_comm (anchor o a b l) x, dist_comm (anchor o a b l) z]
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).1
      apply (div_left_inj' hA.ne').1
      change q1 A x (anchor o a b l) = q1 A z (anchor o a b l)
      have same (v : ℝ³) (hv : v ∈ P) :
          q1 A v (anchor o a b l) = value t (q5 (p i) l) := by
        change v ∈ ({w i, w j, w k} : Finset ℝ³) at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hPat i l
        · rw [hPat j l, ← hij']
        · rw [hPat k l, ← hik']
      exact (same x hx).trans (same z hz).symm
    have hcap := q69 (show o ∈ B by simp [B]) hDim hCross hPdist
    omega
  exact q118 ht₀ ht₁
    ⟨hRep (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2) (by decide),
      hRep (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3) (by decide),
      hRep (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3) (by decide),
      hRep (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3) (by decide)⟩
    (hPairs (by decide)) (hPairs (by decide)) (hPairs (by decide))
    (hPairs (by decide)) (hPairs (by decide)) (hPairs (by decide))


theorem finite_upper (S : Finset ℝ³) (hS : (S : Set ℝ³).IsIsosceles) : S.card ≤ 8 := by
  classical
  have hn := q62 S hS
  rcases q27 S hn with hOne | ⟨X, hXS, hX, hY, hCross, hTwo⟩
  · exact (q50 S hOne).trans (by decide)
  let Y := S \ X
  have hYS : Y ⊆ S := Finset.sdiff_subset
  obtain ⟨o, ho⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨q, hq⟩ := hY
  let P := q2 X o
  let Q := q2 Y q
  let a := finrank ℝ P
  let b := finrank ℝ Q
  have hSum : a + b ≤ 3 := by
    calc
      a + b ≤ a + finrank ℝ Pᗮ :=
        Nat.add_le_add_left (Submodule.finrank_mono (q16 ho hq hCross)) a
      _ = 3 := P.finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
  have hCover := Finset.card_sdiff_add_card_eq_card hXS
  change Y.card + X.card = S.card at hCover
  have hA : 1 ≤ a := q79 hX
  have hAcard : X.card + 1 ≤ (a + 2).choose 2 := by
    obtain ⟨c, r, hSphere⟩ := q40 X o q (fun x hx => hCross q hq x hx o ho)
    rw [← q18 X o]
    obtain ⟨u, v, hu, hv, h⟩ := q28 o hTwo
    exact IsoscelesTwoDistances.sphericalGeneral hA hu hv h c r hSphere
  have hBcard : Y.card ≤ (b + 2).choose 2 := by
    rw [← q18 Y q]
    exact q106 b (q46 Y q) (q52 q (q47 hn hYS))
  have hCases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases hCases with h | h | h
  · rw [h] at hAcard
    have hB' := hBcard.trans (Nat.choose_le_choose 2 (show b + 2 ≤ 4 by omega))
    change X.card + 1 ≤ 3 at hAcard
    change Y.card ≤ 6 at hB'
    omega
  · rw [h] at hAcard
    have hB' := hBcard.trans (Nat.choose_le_choose 2 (show b + 2 ≤ 3 by omega))
    change X.card + 1 ≤ 6 at hAcard
    change Y.card ≤ 3 at hB'
    omega
  · have hX' := q50 X hTwo
    have hB' := hBcard.trans (Nat.choose_le_choose 2 (show b + 2 ≤ 2 by omega))
    change Y.card ≤ 1 at hB'
    omega

end ThreeDistanceGeometry

namespace SpatialIsosceles

private noncomputable def root : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma root_primitive : IsPrimitiveRoot root 5 :=
  Complex.isPrimitiveRoot_exp 5 (by decide)

private lemma q32 : ‖root‖ = 1 := by
  have h : ‖root‖ ^ 5 = 1 := by rw [← norm_pow, root_primitive.pow_eq_one, norm_one]
  have hp : 0 ≤ ‖root‖ := norm_nonneg _
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · have hh := pow_lt_pow_left₀ hlt hp (by decide : 5 ≠ 0)
    rw [h, one_pow] at hh
    exact (lt_irrefl _) hh
  · have hh := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 1) (by decide : 5 ≠ 0)
    rw [h, one_pow] at hh
    exact (lt_irrefl _) hh

private lemma q96 (k : ℕ) (x y : ℂ) :
    dist (root ^ k * x) (root ^ k * y) = dist x y := by
  simp [dist_eq_norm, ← mul_sub, norm_pow, q32]

private lemma q65 (k : ℕ) (hk : k ≤ 5) :
    dist (1 : ℂ) (root ^ (5 - k)) = dist 1 (root ^ k) := by
  rw [← q96 k 1 (root ^ (5 - k)), mul_one, ← pow_add, Nat.add_sub_of_le hk,
    root_primitive.pow_eq_one, dist_comm]

private lemma q56 (i j : Fin 5) (hne : i ≠ j) :
    dist (root ^ i.val) (root ^ j.val) = dist (1 : ℂ) root ∨
      dist (root ^ i.val) (root ^ j.val) = dist 1 (root ^ 2) := by
  wlog hle : i.val ≤ j.val generalizing i j
  · rw [dist_comm]
    exact this j i hne.symm (by omega)
  have hlt : i.val < j.val := lt_of_le_of_ne hle fun h => hne (Fin.ext h)
  have hshift : dist (root ^ i.val) (root ^ j.val) = dist 1 (root ^ (j.val - i.val)) := by
    have h := q96 i.val 1 (root ^ (j.val - i.val))
    rwa [mul_one, ← pow_add, Nat.add_sub_of_le hle] at h
  rw [hshift]
  have hj := j.isLt
  have hcases : j.val - i.val = 1 ∨ j.val - i.val = 2 ∨
      j.val - i.val = 3 ∨ j.val - i.val = 4 := by omega
  rcases hcases with h | h | h | h
  · left
    rw [h, pow_one]
  · exact Or.inr (by rw [h])
  · right
    rw [h]
    exact q65 2 (by decide)
  · left
    rw [h]
    simpa only [pow_one] using q65 1 (by decide)

private noncomputable def q14 : Option (Fin 5) → ℂ
  | none => 0
  | some i => root ^ i.val

private lemma q80 : Function.Injective q14 := by
  have hne (i : Fin 5) : root ^ i.val ≠ 0 := by
    intro h
    have hm := congrArg norm h
    simp [norm_pow, q32] at hm
  rintro (i | i) (j | j) h
  · rfl
  · exact ((hne j) h.symm).elim
  · exact ((hne i) h).elim
  · exact congrArg some (Fin.ext (root_primitive.pow_inj i.isLt j.isLt h))

private lemma q91 (i j k : Option (Fin 5))
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    IsIsosceles (q14 i) (q14 j) (q14 k) := by
  cases i <;> cases j <;> cases k
  · exact (hij rfl).elim
  · exact (hij rfl).elim
  · exact (hik rfl).elim
  · unfold IsIsosceles
    right
    right
    simp [q14, dist_zero_left, dist_zero_right, norm_pow, q32]
  · exact (hjk rfl).elim
  · unfold IsIsosceles
    left
    simp [q14, dist_zero_left, dist_zero_right, norm_pow, q32]
  · unfold IsIsosceles
    right
    left
    simp [q14, dist_zero_left, dist_zero_right, norm_pow, q32]
  · rename_i i j k
    have h1 := q56 i j (fun h => hij (congrArg some h))
    have h2 := q56 j k (fun h => hjk (congrArg some h))
    have h3 := q56 k i (fun h => hik (congrArg some h.symm))
    simp only [IsIsosceles, q14]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      first | exact Or.inl (h1.trans h2.symm) | exact Or.inr (Or.inl (h2.trans h3.symm)) |
        exact Or.inr (Or.inr (h3.trans h1.symm))


private noncomputable def q21 (z : ℂ) : ℝ³ :=
  WithLp.toLp 2 ![z.re, z.im, 0]

private noncomputable def pole (s : Bool) : ℝ³ :=
  WithLp.toLp 2 ![0, 0, if s then 1 else -1]

private lemma q78 (x y : ℝ³) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  change (x 0 - y 0)^2 + ((x 1 - y 1)^2 + (x 2 - y 2)^2) = _
  ring

private lemma q77 (z w : ℂ) : dist (q21 z) (q21 w) = dist z w := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [q78, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp [q21, Complex.sub_re, Complex.sub_im, pow_two]

private lemma q25 (z : ℂ) (s : Bool) :
    dist (q21 z) (pole s) ^ 2 = ‖z‖ ^ 2 + 1 := by
  rw [q78, Complex.sq_norm, Complex.normSq_apply]
  change (z.re - 0)^2 + (z.im - 0)^2 + (0 - (if s then 1 else -1))^2 = _
  cases s <;> norm_num <;> ring

private lemma q107 (z : ℂ) (a b : Bool) :
    dist (q21 z) (pole a) = dist (q21 z) (pole b) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((q25 z a).trans (q25 z b).symm)

private lemma q71 {x y z : ℝ³} (h : IsIsosceles x y z) : IsIsosceles y x z := by
  unfold IsIsosceles at h ⊢
  rw [dist_comm y x, dist_comm x z, dist_comm z y]
  rcases h with h | h | h
  · exact Or.inr (Or.inr h.symm)
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm

private lemma q26 {x y z : ℝ³} (h : IsIsosceles x y z) : IsIsosceles y z x := by
  unfold IsIsosceles at h ⊢
  tauto

private noncomputable def q29 (i : Option (Fin 5)) : ℝ³ := q21 (q14 i)

private lemma q100 (i j : Option (Fin 5)) (s : Bool) (hij : i ≠ j) :
    IsIsosceles (q29 i) (q29 j) (pole s) := by
  cases i <;> cases j
  · exact (hij rfl).elim
  · rename_i j
    refine Or.inr (Or.inr ?_)
    rw [dist_comm (pole s), q29, q29, q77]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [q25]
    simp [q14, dist_zero_left, norm_pow, q32]
  · rename_i i
    refine Or.inl ?_
    rw [q29, q29, q77]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [q25]
    simp [q14, dist_zero_right, norm_pow, q32]
  · rename_i i j
    refine Or.inr (Or.inl ?_)
    rw [dist_comm (pole s), q29, q29]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [q25, q25]
    simp [q14, norm_pow, q32]

private lemma q90 (i : Option (Fin 5)) (a b : Bool) :
    IsIsosceles (q29 i) (pole a) (pole b) := by
  refine Or.inr (Or.inr ?_)
  rw [dist_comm (pole b)]
  exact q107 (q14 i) b a

private noncomputable def point : Option (Fin 5) ⊕ Bool → ℝ³
  | .inl i => q29 i
  | .inr s => pole s

private lemma q88 : Function.Injective q29 := by
  intro i j hh
  apply q80
  apply dist_eq_zero.mp
  rw [← q77]
  exact dist_eq_zero.mpr hh

private lemma q97 : Function.Injective point := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (q88 h)
    | inr s =>
      have hh := congrArg (fun p : ℝ³ => p 2) h
      change (0 : ℝ) = (if s then 1 else -1) at hh
      cases s <;> norm_num at hh
  | inr s =>
    cases j with
    | inl j =>
      have hh := congrArg (fun p : ℝ³ => p 2) h
      change (if s then (1 : ℝ) else -1) = 0 at hh
      cases s <;> norm_num at hh
    | inr t =>
      have hh := congrArg (fun p : ℝ³ => p 2) h
      change (if s then (1 : ℝ) else -1) = (if t then 1 else -1) at hh
      cases s <;> cases t
      · rfl
      · norm_num at hh
      · norm_num at hh
      · rfl

private lemma q104 (i j k : Option (Fin 5) ⊕ Bool)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    IsIsosceles (point i) (point j) (point k) := by
  cases i <;> cases j <;> cases k
  · rename_i i j k
    simpa only [point, q29, IsIsosceles, q77] using
      q91 i j k (fun h => hij (congrArg Sum.inl h))
        (fun h => hjk (congrArg Sum.inl h)) (fun h => hik (congrArg Sum.inl h))
  · rename_i i j k
    exact q100 i j k (fun h => hij (congrArg Sum.inl h))
  · rename_i i j k
    exact q26 (q71 (q100 i k j (fun h => hik (congrArg Sum.inl h))))
  · rename_i i j k
    exact q90 i j k
  · rename_i i j k
    exact q26 (q26 (q100 j k i (fun h => hjk (congrArg Sum.inl h))))
  · rename_i i j k
    exact q71 (q90 j i k)
  · rename_i i j k
    exact q26 (q90 k i j)
  · rename_i i j k
    cases i <;> cases j <;> cases k <;> simp_all

private theorem centered_pentagon_with_poles :
    ∃ A : Set ℝ³, A.ncard = 8 ∧ A.IsIsosceles := by
  refine ⟨Set.range point, ?_, ⟨⟨point (.inl none), ⟨.inl none, rfl⟩⟩, ?_⟩⟩
  · rw [Set.ncard_range_of_injective q97, Nat.card_eq_fintype_card]
    simp
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hi hj hk
    exact q104 i j k (fun h => hi (congrArg point h))
      (fun h => hj (congrArg point h)) (fun h => hk (congrArg point h))

end SpatialIsosceles

theorem OMA.solution : type_of% @Erdos503.erdos_503.variants.R3 := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hcard, hA⟩ := SpatialIsosceles.centered_pentagon_with_poles
    exact ⟨A, hA, hcard⟩
  · rintro k ⟨A, hA, rfl⟩
    by_cases hf : A.Finite
    · rw [Set.ncard_eq_toFinset_card _ hf]
      exact ThreeDistanceGeometry.finite_upper hf.toFinset (by simpa using hA)
    · rw [Set.Infinite.ncard hf]
      exact Nat.zero_le _