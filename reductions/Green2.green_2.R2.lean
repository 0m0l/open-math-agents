import FormalConjectures.GreensOpenProblems.«2»

-- Credit: @yuka30240
/-!
# Green 2 via selection on valuation levels and accumulation of exclusions

H1 is a finite weighted selection estimate. Choose the largest candidate
on the lowest occupied 2-adic level. Charge discarded candidates on
this level to themselves and each conflicting higher candidate to its
sum with the chosen integer. The latter charges are above all the former
ones. Each level has at most as many host elements as there are exits
under doubling. The estimate holds for arbitrary subsets of a positive host.

H2 is the remaining local problem. It only concerns positive hosts of
specified sizes, with the exit estimate required on every relatively
sum-closed subset. Its target has order (log |Y|)^99 log log |Y|.
Candidates may have a small deletion of relative size at most m^(-d).
The exponent d is free to be any sufficiently useful fixed integer.

The accumulation follows the order argument of Sanders, The Erdos-Moser
Sum-free Set Problem, section 3, doi:10.4153/S0008414X1900049X. We keep
a single set of exclusions across successive rounds. This gives the
finite growth ratio 1+(k+1)e for a deletion tolerance 1/e independently
of the number of rounds. The proof chooses m rounds and restores the
full exponent 100, including the required leading constant.
-/

namespace OMA.R_Green2_green_2_R2
open Finset Filter

/-- A candidate set can be charged to the doubling exits of its host,
with one unit of capacity per selected point. -/
def H1 : Prop :=
  ∀ X Y : Finset ℤ, X ⊆ Y → (∀ y ∈ Y, 0 < y) →
    ∃ S ⊆ X, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ Y) ∧
      X.card ≤ S.card * (Y.filter fun z => z + z ∉ Y).card

/-- A local robust bound on the hosts left after testing all relatively
sum-closed subsets for a shortage of doubling exits. -/
def H2 : Prop :=
  ∃ d : ℕ, ∀ᶠ r : ℕ in atTop,
    let m := 2^r
    let k := (10*(d+200)*r)^100*m^99
    ∀ j : ℕ, m ≤ j → j < m+m → ∀ X Y : Finset ℤ, X ⊆ Y →
      (∀ y ∈ Y, 0 < y) → Y.card = (m^(d+200))^j →
      (Y \ X).card * m^d ≤ Y.card →
      (∀ Z ⊆ Y, (∀ a ∈ Z, ∀ b ∈ Z, a+b ∈ Y → a+b ∈ Z) →
        (X ∩ Z).card ≤ (k-1) * (Z.filter fun z => z+z ∉ Y).card) →
      ∃ S ⊆ X, S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a+b ∉ Y

/-- Take a specified number of the largest elements. -/
lemma upperPart (A : Finset ℤ) {n : ℕ} (hn : n ≤ A.card) :
    ∃ Y ⊆ A, Y.card = n ∧ ∀ x ∈ Y, ∀ z ∈ A, x < z → z ∈ Y := by
  induction n with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ n ih =>
    obtain ⟨Y, hY, hs, ht⟩ := ih (by omega)
    have hn' : (A \ Y).Nonempty := card_pos.mp (by
      rw [card_sdiff_of_subset hY]
      omega)
    obtain ⟨a, ha, hm⟩ := exists_max_image (A \ Y) id hn'
    obtain ⟨haA, hnY⟩ := mem_sdiff.mp ha
    refine ⟨insert a Y, insert_subset haA hY, by rw [card_insert_of_notMem hnY, hs], ?_⟩
    intro x hx z hz hxz
    apply mem_insert_of_mem
    rcases mem_insert.mp hx with rfl | hxY
    · by_contra hz'
      exact hxz.not_ge (hm z (mem_sdiff.mpr ⟨hz, hz'⟩))
    · exact ht x hxY z hz hxz

/-- The geometric ratio only depends on the local target and the deletion
tolerance. Keep one set of already excluded elements across the rounds. -/
lemma accumulate {A : Finset ℤ} (hp : ∀ a ∈ A, 0 < a)
    {k m t b e : ℕ} (hs : b ^ (t + m) ≤ A.card) (hb : (k+1)*e+1 ≤ b)
    (get : ∀ j : ℕ, t ≤ j → j < t+m → ∀ X Y : Finset ℤ,
      X ⊆ Y → Y ⊆ A → Y.card = b^j → (Y \ X).card * e ≤ Y.card →
      ∃ T ⊆ X, T.card = k ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x+y ∉ Y) :
    ∃ S ⊆ A, S.card = m*k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∉ A := by
  classical
  have hb1 : 1 ≤ b := by omega
  have loop (i : ℕ) (hi : i ≤ m) :
      ∃ S ⊆ A, S.card = i*k ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∉ A) ∧
        ∃ F : Finset ℤ, S ⊆ F ∧ F.card * e ≤ b^(t+i) ∧
          ∀ x ∈ S, ∀ z ∈ A, x+z ∈ A → z ∈ F := by
    induction i with
    | zero =>
      refine ⟨∅, empty_subset _, by simp, by simp, ∅, Subset.rfl, by simp, by simp⟩
    | succ i ih =>
      obtain ⟨S, hS, hsc, hss, F, hsf, hfc, hcross⟩ := ih (by omega)
      obtain ⟨Y, hY, hyc, htop⟩ := upperPart A
        ((Nat.pow_le_pow_right hb1 (show t+i ≤ t+m by omega)).trans hs)
      let X := Y \ F
      have hX : X ⊆ Y := sdiff_subset
      have hx : (Y \ X).card * e ≤ Y.card := by
        have sub : Y \ X ⊆ F := fun x h => by
          obtain ⟨hy, hx⟩ := mem_sdiff.mp h
          by_contra hn
          exact hx (mem_sdiff.mpr ⟨hy, hn⟩)
        rw [hyc]
        exact (Nat.mul_le_mul_right e (card_le_card sub)).trans hfc
      obtain ⟨T, hT, htc, htt⟩ := get (t+i) (by omega) (by omega) X Y hX hY hyc hx
      have hTY := hT.trans hX
      have hTA := hTY.trans hY
      have hdis : Disjoint S T := disjoint_left.mpr fun _ h1 h2 =>
        (mem_sdiff.mp (hT h2)).2 (hsf h1)
      have hc (a : ℤ) (ha : a ∈ S) (x : ℤ) (h : x ∈ T) : a+x ∉ A :=
        fun hz => (mem_sdiff.mp (hT h)).2 (hcross a ha x (hTA h) hz)
      have up (x : ℤ) (h : x ∈ T) (z : ℤ) (hz : z ∈ A) (hxz : x+z ∈ A) :
          x+z ∈ Y := htop x (hTY h) _ hxz (lt_add_of_pos_right x (hp z hz))
      let W := (T ×ˢ Y).image fun p => p.2 - p.1
      refine ⟨S ∪ T, union_subset hS hTA, ?_, ?_, F ∪ (Y ∪ W),
        union_subset_union hsf (hTY.trans subset_union_left), ?_, ?_⟩
      · rw [card_union_of_disjoint hdis, hsc, htc, Nat.succ_mul]
      · intro x hx' y hy hne
        rcases mem_union.mp hx' with hxS | hxT <;> rcases mem_union.mp hy with hyS | hyT
        · exact hss x hxS y hyS hne
        · exact hc x hxS y hyT
        · rw [add_comm]
          exact hc y hyS x hxT
        · exact fun h => htt x hxT y hyT hne (up x hxT y (hTA hyT) h)
      · have hW : W.card ≤ k * Y.card := by
          refine card_image_le.trans ?_
          rw [card_product, htc]
        have card : (F ∪ (Y ∪ W)).card ≤ F.card + (Y.card + k*Y.card) :=
          (card_union_le _ _).trans (Nat.add_le_add_left
            ((card_union_le _ _).trans (Nat.add_le_add_left hW _)) _)
        rw [Nat.add_succ, pow_succ, ← hyc]
        rw [← hyc] at hfc
        calc
          _ ≤ (F.card + (Y.card + k*Y.card)) * e := Nat.mul_le_mul_right _ card
          _ = F.card * e + Y.card * ((k+1)*e) := by ring
          _ ≤ Y.card + Y.card * ((k+1)*e) := Nat.add_le_add_right hfc _
          _ = Y.card * ((k+1)*e+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hb
      · intro x hx' z hz hxz
        rcases mem_union.mp hx' with hxS | hxT
        · exact mem_union_left _ (hcross x hxS z hz hxz)
        · apply mem_union_right
          apply mem_union_right
          exact mem_image.mpr ⟨(x, x+z), mem_product.mpr ⟨hxT, up x hxT z hz hxz⟩,
            show x+z-x=z by omega⟩
  obtain ⟨S, hS, hc, hf, _⟩ := loop m le_rfl
  exact ⟨S, hS, hc, hf⟩

lemma lowerSize {A S : Finset ℤ} (h : S ⊆ A)
    (free : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∉ A) :
    S.card ≤ Green2.maxRestrictedSumAvoidingSubsetSize A := by
  unfold Green2.maxRestrictedSumAvoidingSubsetSize
  apply le_sup (f := Finset.card)
  refine mem_filter.mpr ⟨mem_powerset.mpr h, disjoint_left.mpr ?_⟩
  intro z hz
  unfold Finset.restrictedSumset at hz
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hz
  obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
  exact free x hx y hy hne

lemma bothSigns {A : Finset ℤ} {q m : ℕ} (hm : 4*m ≤ A.card)
    (get : ∀ B : Finset ℤ, (∀ x ∈ B, 0 < x) → m ≤ B.card →
      ∃ S ⊆ B, S.card = q ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∉ B) :
    q ≤ Green2.maxRestrictedSumAvoidingSubsetSize A := by
  let P := A.filter fun z => 0 < z
  let N := A.filter fun z => z < 0
  by_cases hp : m ≤ P.card
  · have hpos (x : ℤ) (hx : x ∈ P) : 0 < x := (mem_filter.mp hx).2
    obtain ⟨S, hS, hc, hf⟩ := get P hpos hp
    rw [← hc]
    apply lowerSize (hS.trans (filter_subset _ _))
    intro x hx y hy hne hmem
    exact hf x hx y hy hne (mem_filter.mpr ⟨hmem, add_pos (hpos x (hS hx)) (hpos y (hS hy))⟩)
  · have hn : m ≤ N.card := by
      have hu : A ⊆ (P ∪ N) ∪ {0} := by
        intro x hx
        rcases lt_trichotomy x 0 with hx' | hx' | hx'
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, hx'⟩))
        · exact mem_union_right _ (mem_singleton.mpr hx')
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, hx'⟩))
      have hc := (card_le_card hu).trans (card_union_le _ _)
      rw [card_singleton] at hc
      have := card_union_le P N
      omega
    let B := N.image Neg.neg
    have hsize : m ≤ B.card := by
      rw [show B.card = N.card from card_image_of_injective N neg_injective]
      exact hn
    have hneg (x : ℤ) (hx : x ∈ B) : -x ∈ A ∧ 0 < x := by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hyA, hy0⟩ := mem_filter.mp hy
      exact ⟨by simpa using hyA, by omega⟩
    obtain ⟨S, hS, hc, hf⟩ := get B (fun x hx => (hneg x hx).2) hsize
    rw [← hc, ← card_image_of_injective S neg_injective]
    apply lowerSize
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact (hneg x (hS hx)).1
    · intro u hu v hv huv huvA
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      have hx0 := (hneg x (hS hx)).2
      have hy0 := (hneg y (hS hy)).2
      exact hf x hx y hy (fun he => huv (congrArg Neg.neg he))
        (mem_image.mpr ⟨-x + -y, mem_filter.mpr ⟨huvA, by omega⟩, by omega⟩)

lemma getScale {D N n : ℕ} (hd : 1 ≤ D) (hN1 : 1 ≤ N)
    (hn : 2^(2 + N*D*(2^N+2^N)) ≤ n) :
    ∃ r : ℕ, N ≤ r ∧ 4 * ((2^r)^D)^(2^r+2^r) ≤ n ∧
      n < 2^(10*D*r*2^r) := by
  let P := fun r : ℕ => 2^(2 + r*D*(2^r+2^r)) ≤ n
  have bound (r : ℕ) (hr : P r) : r < n := by
    have hpos : 1 ≤ 2^r+2^r := by have := Nat.lt_two_pow_self (n := r); omega
    have h : r ≤ r*D*(2^r+2^r) := by
      simpa only [mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (le_refl r) hd) hpos
    exact Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show r ≤ 2 + r*D*(2^r+2^r) by omega)).trans hr)
  have hN : P N := hn
  let r := Nat.findGreatest P n
  have hNr : N ≤ r := Nat.le_findGreatest (bound N hN).le hN
  have hP : P r := Nat.findGreatest_spec (bound N hN).le hN
  refine ⟨r, ?_⟩
  have hr := hN1.trans hNr
  have hnext : n < 2^(2+(r+1)*D*(2^(r+1)+2^(r+1))) :=
    Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (n := n)
      (show r < r+1 by omega) (bound r hP))
  refine ⟨hNr, ?_, hnext.trans_le (Nat.pow_le_pow_right (by decide) ?_)⟩
  · change 2^(2 + r*D*(2^r+2^r)) ≤ n at hP
    rw [pow_add, pow_mul 2 (r*D), pow_mul] at hP
    exact hP
  · rw [pow_succ]
    have hm : 1 ≤ D*2^r := Nat.mul_pos hd (by positivity)
    have h : D*2^r ≤ D*r*2^r := by
      simpa using Nat.mul_le_mul_right (2^r) (Nat.mul_le_mul_left D hr)
    nlinarith

lemma squareAtMostExp {r : ℕ} (hr : 4 ≤ r) : r*r ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ]
    nlinarith

lemma ratioBound {d r : ℕ} (hd : 10*(d+200) ≤ r) :
    ((10*(d+200)*r)^100*(2^r)^99 + 1) * (2^r)^d + 1 ≤ (2^r)^(d+200) := by
  let m := 2^r
  have hr : r < m := Nat.lt_two_pow_self
  have hm : 3 ≤ m := by omega
  have hsize : 10*(d+200)*r ≤ m :=
    (Nat.mul_le_mul_right r hd).trans (squareAtMostExp (by omega))
  have low : (10*(d+200)*r)^100*m^99 ≤ m^199 := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize 100)).trans ?_
    rw [← pow_add]
  have hplus : (10*(d+200)*r)^100*m^99 + 2 ≤ m^200 := by
    have h : 1 ≤ m^199 := one_le_pow₀ (by omega : 1 ≤ m)
    have hh := Nat.mul_le_mul_left (m^199) hm
    rw [show m^200 = m^199*m from pow_succ m 199]
    omega
  have hp : 1 ≤ m^d := Nat.one_le_pow _ _ (by omega)
  have h := Nat.mul_le_mul_right (m^d) hplus
  rw [Nat.add_mul _ 2, ← pow_add, Nat.add_comm 200] at h
  change ((10*(d+200)*r)^100*m^99 + 1)*m^d + 1 ≤ m^(d+200)
  rw [Nat.add_mul _ 1, one_mul]
  omega

lemma logScale {n u m : ℕ} (hn : 0 < n) (h : n < 2^(u*m)) :
    (Real.log (n : ℝ))^100 ≤ ((m*(u^100*m^99) : ℕ) : ℝ) := by
  have hlog : Real.log (n : ℝ) ≤ (u:ℝ)*m := by
    have ht : (n:ℝ) ≤ 2^(u*m) := by exact_mod_cast h.le
    refine (Real.log_le_log (by positivity) ht).trans ?_
    rw [Real.log_pow, Nat.cast_mul]
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  refine (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hn)) hlog 100).trans_eq ?_
  push_cast
  rw [mul_pow, show (m:ℝ)^100 = m^99*m by rw [← pow_succ]]
  ring

theorem main : H1 → H2 → type_of% @Green2.green_2 := by
  intro select hlocal
  obtain ⟨d, hd⟩ := hlocal
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hd.and (eventually_ge_atTop (10*(d+200))))
  have hN1 : 1 ≤ N := by have := (hN N le_rfl).2; omega
  refine eventually_atTop.2 ⟨2^(2 + N*(d+200)*(2^N+2^N)), ?_⟩
  intro n hn A hA
  obtain ⟨r, hr, hlo, hhi⟩ := getScale (D := d+200) (by omega) hN1 hn
  have hnp : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨hget, hlarge⟩ := hN r hr
  let m := 2^r
  let k := (10*(d+200)*r)^100*m^99
  refine (logScale hnp hhi).trans (Nat.cast_le.mpr ?_)
  rw [← hA] at hlo
  refine bothSigns hlo ?_
  intro B hB hs
  refine accumulate (k := k) (t := m) (m := m) (e := m^d) hB hs (ratioBound hlarge) ?_
  intro j hj hj' X Y hXY hY hcard hdel
  have hpos (y : ℤ) (hy : y ∈ Y) := hB y (hY hy)
  by_contra hnok
  apply hnok
  apply hget j hj hj' X Y hXY hpos hcard hdel
  intro Z hZ hclosed
  obtain ⟨S, hS, hf, hcost⟩ := select (X ∩ Z) Z inter_subset_right (fun z hz => hpos z (hZ hz))
  have hlt : S.card < k := by
    by_contra! hbig
    obtain ⟨U, hU, hc⟩ := exists_subset_card_eq hbig
    apply hnok
    refine ⟨U, (hU.trans hS).trans inter_subset_left, hc, ?_⟩
    intro a ha b hb hne hsum
    exact hf a (hU ha) b (hU hb) hne
      (hclosed a (mem_inter.mp (hS (hU ha))).2 b (mem_inter.mp (hS (hU hb))).2 hsum)
  have he : Z.filter (fun z => z+z ∉ Z) ⊆ Z.filter (fun z => z+z ∉ Y) := by
    intro z hz
    obtain ⟨hzZ, hh⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hzZ, fun h => hh (hclosed z hzZ z hzZ h)⟩
  exact hcost.trans (Nat.mul_le_mul (show S.card ≤ k-1 by omega) (card_le_card he))

end OMA.R_Green2_green_2_R2
