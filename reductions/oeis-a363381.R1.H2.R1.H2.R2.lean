import OMAReductions.R_oeis_a363381_R1_H2_R1

/-!
# A diameter bound for Young's prime-square tilings

Write D for the sum of the coordinate diameters of the prototype.
The four directed axes form a smaller system than the full orientation
group. Each column of the placement matrix has a degree budget determined
by the corresponding unused width of the board. If a horizontal extremum
is missed then the determinant is divisible by the p-th cyclotomic
polynomial, so these budgets give 2D ≤ 3(p−1).

This rules out all larger boxes before splitting the remaining work.
For D ≤ p−1, the bounding box has at most the semiperimeter of a bar.
For p ≤ D ≤ 3(p−1)/2, the tile has to be disconnected. A spanning tree
of a connected p-cell tile would need at least D unit edges.

Based on the opposite-edge target by @ajghergich. The polynomial argument
takes inspiration from @JinhyeokYun's orientation determinant in R2.
-/

namespace OMA.R_oeis_a363381_R1_H2_R1_H2_R2
open OMA.S_oeis_a363381 Finset Polynomial

/-- If neither coordinate spans the board, find a box larger in
semiperimeter than the p-cell bar. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ P : Finset Cell, IsPattern p P →
    (∀ a ∈ P, ∀ b ∈ P, a.1-b.1 < (p:ℤ)-1 ∧ a.2-b.2 < (p:ℤ)-1) →
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
      (p:ℤ) ≤ (a.1-b.1) + (c.2-d.2)

/-- The gap between the semiperimeter of a bar and the determinant bound
contains no feasible larger box. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ P : Finset Cell, IsPattern p P →
    (∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
      (p:ℤ) ≤ (a.1-b.1) + (c.2-d.2)) →
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
      3*((p:ℤ)-1) < 2*((a.1-b.1)+(c.2-d.2))

section Algebra
open Matrix

theorem det_degree {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℤ[X]}
    (d : I → ℕ) (h : ∀ r c, (M r c).natDegree ≤ d c) :
    M.det.natDegree ≤ ∑ i, d i := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  exact (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans
    (sum_le_sum fun i _ => h (σ i) i))

-- The proof uses the adjugate argument of the existing reduction for
-- Young's problem, with one axis and four projections replacing the group.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a363381.R2.lean
theorem projection {I : Type} [Fintype I] [DecidableEq I] {p : ℕ}
    (hp : p.Prime) {M : Matrix I I ℤ[X]} (hn : M.det ≠ 0)
    {T : I → ℤ[X]} (h : M *ᵥ T = fun _ => (p:ℤ[X]) * ∑ i ∈ range p, X^i)
    {j : I} (ht : T j ≠ 0) (hd : (T j).natDegree < p-1) :
    p-1 ≤ M.det.natDegree := by
  letI : Fact p.Prime := ⟨hp⟩
  have he : M *ᵥ T = cyclotomic p ℤ • (fun _ => (p:ℤ[X]) : I → ℤ[X]) := by
    rw [h]
    ext i : 1
    simp only [Pi.smul_apply,smul_eq_mul,cyclotomic_prime,mul_comm]
  have hx := congrFun (congrArg (fun v => M.adjugate *ᵥ v) he) j
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul] at hx
  have hdiv : cyclotomic p ℤ ∣ T j * M.det := by
    rw [mul_comm]
    exact ⟨_,hx⟩
  have hdeg : (cyclotomic p ℤ).natDegree = p-1 := by
    rw [natDegree_cyclotomic,Nat.totient_prime hp]
  have hnot : ¬cyclotomic p ℤ ∣ T j := by
    intro hh
    have := natDegree_le_of_dvd hh ht
    omega
  have hcop := (cyclotomic.irreducible hp.pos).isRelPrime_iff_not_dvd.mpr hnot
  have hdv : cyclotomic p ℤ ∣ M.det := hcop.dvd_of_dvd_mul_left hdiv
  rw [← hdeg]
  exact natDegree_le_of_dvd hdv hn

/-- An odd sum of permutations of the four directions preserving opposite
pairs is nonsingular, as can be seen by reducing modulo two. -/
theorem nonsing {p : ℕ} (hp : Odd p) (g : Fin p → Bool × Bool → Bool × Bool)
    (hflip : ∀ i a b, g i (a, !b) = ((g i (a, b)).1, !(g i (a, b)).2))
    (hswap : ∀ i a b, (g i (!a, b)).1 = !(g i (a, b)).1) :
    Matrix.det (fun r c => ∑ i : Fin p, if g i r = c then (1 : ℤ) else 0) ≠ 0 := by
  intro hdet
  let A : Matrix (Bool × Bool) (Bool × Bool) ℤ :=
    fun r c => ∑ i : Fin p, if g i r = c then 1 else 0
  have hd : (A.map (fun z => (z : ZMod 2))).det = 0 := by
    rw [← Int.cast_det, show A.det = 0 from hdet, Int.cast_zero]
  obtain ⟨v, hne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have row (a b : Bool) : ∑ i : Fin p, v (g i (a, b)) = 0 := by
    have h := congrFun hv (a, b)
    change ∑ j : Bool × Bool, ((∑ i : Fin p, if g i (a,b) = j then (1:ℤ) else 0 : ℤ) : ZMod 2) * v j = 0 at h
    simp only [Int.cast_sum, Int.cast_ite,
      Int.cast_one, Int.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul] at h
    rw [Finset.sum_comm] at h
    simpa only [Fintype.sum_ite_eq] using h
  have oddSum (x : ZMod 2) : ∑ _ : Fin p, x = x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hp.natCast_zmod_two, one_mul]
  have same {x y : ZMod 2} (h : x + y = 0) : x = y :=
    (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two y)
  -- On the two axes the kernel equations force a constant, hence zero.
  have axes (w : Bool → ZMod 2)
      (hw : ∀ a, ∑ i : Fin p, w (g i (a, false)).1 = 0) (a : Bool) : w a = 0 := by
    have he : w false = w true := by
      apply same
      calc
        _ = ∑ _ : Fin p, (w false + w true) := (oddSum _).symm
        _ = ∑ i : Fin p, (w (g i (false, false)).1 + w (g i (true, false)).1) := by
          apply Finset.sum_congr rfl
          intro i _
          have ht : (g i (true, false)).1 = !(g i (false, false)).1 := hswap i false false
          rw [ht]
          cases (g i (false, false)).1
          · rfl
          · exact add_comm _ _
        _ = 0 := by rw [Finset.sum_add_distrib, hw, hw, zero_add]
    have hc (b : Bool) : w b = w true := by
      cases b
      · exact he
      · rfl
    calc
      w a = w true := hc a
      _ = ∑ _ : Fin p, w true := (oddSum _).symm
      _ = ∑ i : Fin p, w (g i (false, false)).1 :=
        Finset.sum_congr rfl fun i _ => (hc _).symm
      _ = 0 := hw false
  -- Add opposite rows to descend to the two axes.
  have paired : ∀ a, v (a, false) + v (a, true) = 0 := by
    apply axes (fun a => v (a, false) + v (a, true))
    intro a
    calc
      _ = ∑ i : Fin p, (v (g i (a, false)) + v (g i (a, true))) := by
        apply Finset.sum_congr rfl
        intro i _
        have ht : g i (a, true) = ((g i (a, false)).1, !(g i (a, false)).2) :=
          hflip i a false
        rw [ht]
        cases g i (a, false) with
        | mk x b =>
          cases b
          · rfl
          · exact add_comm _ _
      _ = 0 := by rw [Finset.sum_add_distrib, row, row, zero_add]
  have sign (r : Bool × Bool) : v r = v (r.1, false) := by
    obtain ⟨a, b⟩ := r
    cases b
    · rfl
    · exact (same (paired a)).symm
  -- The vector itself now descends to the axes.
  apply hne
  funext r
  refine (sign r).trans (axes (fun a => v (a, false)) ?_ r.1)
  intro a
  exact (Finset.sum_congr rfl fun i _ => (sign (g i (a, false))).symm).trans (row a false)

theorem certificate {p : ℕ} (hp : p.Prime) (hodd : Odd p) {α : Type} (P : Finset α)
    (g : Fin p → Bool × Bool → Bool × Bool)
    (hflip : ∀ i a b, g i (a, !b) = ((g i (a, b)).1, !(g i (a, b)).2))
    (hswap : ∀ i a b, (g i (!a, b)).1 = !(g i (a, b)).1)
    (f : Bool × Bool → α → ℕ) (o : Bool × Bool → Fin p → ℕ)
    (d : Bool × Bool → ℕ) (j : Bool × Bool)
    (hcard : P.card = p)
    (hf : ∀ c, ∀ z ∈ P, f c z ≤ d c)
    (ho : ∀ r i, o r i ≤ p-1-d (g i r))
    (hj : d j < p-1)
    (hs : ∀ r, (∑ i, ∑ z ∈ P, (X:ℤ[X])^(o r i + f (g i r) z)) =
        (p:ℤ[X]) * ∑ k ∈ range p, X^k) :
    p-1 ≤ ∑ c, (p-1-d c) := by
  let T (c : Bool × Bool) := ∑ z ∈ P, (X:ℤ[X])^(f c z)
  let M : Matrix (Bool × Bool) (Bool × Bool) ℤ[X] :=
    fun r c => ∑ i : Fin p, if g i r = c then X^(o r i) else 0
  have hn : M.det ≠ 0 := by
    intro h
    have e : (evalRingHom (1:ℤ)).mapMatrix M =
        fun r c => ∑ i : Fin p, if g i r = c then (1:ℤ) else 0 := by
      ext r c
      change evalRingHom (1:ℤ) (∑ i, if g i r = c then X^(o r i) else 0) = _
      simp [map_sum, apply_ite (evalRingHom (1:ℤ))]
    apply nonsing hodd g hflip hswap
    rw [← e, ← RingHom.map_det, h, map_zero]
  have ht : T j ≠ 0 := by
    intro h
    have hu : evalRingHom (1:ℤ) (T j) = (p:ℤ) := by simp [T,hcard]
    rw [h, map_zero] at hu
    exact hp.ne_zero (by omega)
  have he : M *ᵥ T = fun _ => (p:ℤ[X]) * ∑ k ∈ range p, X^k := by
    funext r
    rw [mulVec_apply_eq_sum, ← hs r]
    simp only [M, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq, T, Finset.mul_sum, pow_add]
  have hd : (T j).natDegree < p-1 := by
    refine lt_of_le_of_lt ?_ hj
    apply natDegree_sum_le_of_forall_le
    intro z hz
    rw [natDegree_X_pow]
    exact hf j z hz
  refine (projection hp hn he ht hd).trans (det_degree (fun c => p-1-d c) ?_)
  intro r c
  apply natDegree_sum_le_of_forall_le
  intro i _
  by_cases h : g i r = c
  · subst c
    rw [if_pos rfl, natDegree_X_pow]
    exact ho r i
  · simp [h]

end Algebra

/- If the tile does not meet both vertical sides, its two coordinate
diameters together are at most three halves of the board diameter. -/
set_option maxHeartbeats 2000000 in
theorem width {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {P : Finset Cell} (hP : IsPattern p P)
    (hn : ¬ ((∃ x ∈ P, x.1 = 0) ∧ (∃ x ∈ P, x.1 = (p:ℤ)-1))) :
    ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
      2*((a.1-b.1)+(c.2-d.2)) ≤ 3*((p:ℤ)-1) := by
  let axis (r : Bool × Bool) (z : Cell) : ℤ :=
    let t := if r.1 then z.2 else z.1
    if r.2 then -t else t

  let face (p : ℕ) (r : Bool × Bool) (z : Cell) : ℤ :=
    axis r z + (if r.2 then (p:ℤ)-1 else 0)

  have bounds {p : ℕ} (r : Bool × Bool) {z : Cell} (hz : z ∈ board p) :
      0 ≤ face p r z ∧ face p r z ≤ (p:ℤ)-1 := by
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    have hx : x < p := mem_range.mp (mem_product.mp hxy).1
    have hy : y < p := mem_range.mp (mem_product.mp hxy).2
    obtain ⟨a,b⟩ := r
    cases a <;> cases b <;> simp [face,axis] <;> omega

  let source (m : Motion) (r : Bool × Bool) : Bool × Bool :=
    (m.swap ^^ r.1, r.2 ^^ (if r.1 then m.negy else m.negx))

  have flip (m : Motion) (a b : Bool) :
      source m (a,!b) = ((source m (a,b)).1, !(source m (a,b)).2) := by
    obtain ⟨s,x,y⟩ := m
    cases a <;> cases b <;> cases x <;> cases y <;> rfl

  have swap (m : Motion) (a b : Bool) :
      (source m (!a,b)).1 = !(source m (a,b)).1 := by
    obtain ⟨s,x,y⟩ := m
    cases s <;> cases a <;> rfl

  have transport (p : ℕ) (r : Bool × Bool) (m : Motion) (v z : Cell) :
      face p r (m.move z + v) = axis (source m r) z + face p r v := by
    obtain ⟨a,b⟩ := r
    obtain ⟨s,x,y⟩ := m
    cases a <;> cases b <;> cases s <;> cases x <;> cases y <;>
      simp [face, Motion.move, axis, source] <;> omega

  /- Project a tiling onto any of the four directed axes. Each distance
  from the corresponding edge occurs exactly once in each of the p lines. -/
  have projectBoard {p : ℕ} {P : Finset Cell} (m : Fin p → Motion) (v : Fin p → Cell)
      (hin : ∀ j, copy P (m j) (v j) ⊆ board p)
      (hd : ∀ j j', j ≠ j' → copy P (m j) (v j) ∩ copy P (m j') (v j') = ∅)
      (hc : ∀ x, x ∈ board p → ∃ j, x ∈ copy P (m j) (v j)) (r : Bool × Bool) :
      (∑ i, ∑ z ∈ P, (X : ℤ[X]) ^ (face p r ((m i).move z + v i)).toNat) =
        (p : ℤ[X]) * ∑ k ∈ range p, X ^ k := by
    have inj (q : Motion) (w : Cell) : Function.Injective (fun z => q.move z + w) := by
      intro x y h
      have he : q.move x = q.move y := add_right_cancel h
      obtain ⟨s, a, b⟩ := q
      cases s <;> cases a <;> cases b <;>
        simpa [Motion.move, Prod.ext_iff, and_comm] using he
    let tiles := fun i => copy P (m i) (v i)
    have disj : Set.PairwiseDisjoint (↑(univ : Finset (Fin p))) tiles := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hxy : x ∈ copy P (m i) (v i) ∩ copy P (m j) (v j) := mem_inter.mpr ⟨hx, hy⟩
      rw [hd i j hij] at hxy
      exact notMem_empty x hxy
    have cover : univ.biUnion tiles = board p := by
      ext x
      rw [mem_biUnion]
      constructor
      · rintro ⟨i, _, hx⟩
        exact hin i hx
      · intro hx
        obtain ⟨i, hi⟩ := hc x hx
        exact ⟨i, mem_univ _, hi⟩
    calc
      _ = ∑ z ∈ board p, (X : ℤ[X]) ^ (face p r z).toNat := by
        rw [← cover, Finset.sum_biUnion disj]
        apply Finset.sum_congr rfl
        intro i _
        unfold tiles copy
        rw [Finset.sum_image (inj (m i) (v i)).injOn]
      _ = _ := by
        have line (b : Bool) :
            (∑ _ ∈ range p, ∑ k ∈ range p,
              (X : ℤ[X]) ^ ((if b then -(k : ℤ) else (k : ℤ)) +
                (if b then (p : ℤ) - 1 else 0)).toNat) =
              (p : ℤ[X]) * ∑ k ∈ range p, X ^ k := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]
          apply congrArg (fun q : ℤ[X] => (p : ℤ[X]) * q)
          cases b
          · simp
          · refine Eq.trans ?_ (Finset.sum_range_reflect (fun j => (X : ℤ[X]) ^ j) p)
            apply Finset.sum_congr rfl
            intro k _
            change (X : ℤ[X]) ^ (-(k : ℤ) + ((p : ℤ) - 1)).toNat = X ^ (p - 1 - k)
            exact congrArg (fun j : ℕ => (X : ℤ[X]) ^ j) (by omega)
        have castInj : Function.Injective (fun z : ℕ × ℕ => ((z.1 : ℤ), (z.2 : ℤ))) := by
          rintro ⟨a, b⟩ ⟨c, d⟩
          simp
        rw [board, Finset.sum_image castInj.injOn]
        change (∑ z ∈ range p ×ˢ range p,
          (X : ℤ[X]) ^ (face p r ((z.1 : ℤ), (z.2 : ℤ))).toNat) = _
        obtain ⟨a, b⟩ := r
        cases a
        · rw [Finset.sum_product_right]
          exact line b
        · rw [Finset.sum_product]
          exact line b
  obtain ⟨card,sub,m,v,inside,disjoint,cover⟩ := hP
  have ne : P.Nonempty := card_pos.mp (card.symm ▸ hp.pos)
  have hex (r : Bool × Bool) := exists_min_image P (axis r) ne
  choose t ht hm using hex
  let L (r : Bool × Bool) := axis r (t r)
  let D (r : Bool × Bool) := (-L (r.1,true) - L (r.1,false)).toNat
  let f (r : Bool × Bool) (z : Cell) := (axis r z - L r).toNat
  let g (i : Fin p) (r : Bool × Bool) := source (m i) r
  let o (r : Bool × Bool) (i : Fin p) := (L (g i r) + face p r (v i)).toNat
  have opp (a b : Bool) (z : Cell) : axis (a,!b) z = -axis (a,b) z := by
    cases b <;> simp [axis]
  have maxpt (a b : Bool) : axis (a,b) (t (a,!b)) = -L (a,!b) := by
    simp only [L, opp, neg_neg]
  have dia (a b : Bool) : D (a,b) = (-L (a,!b) - L (a,b)).toNat := by
    cases b
    · rfl
    · change (-L (a,true) - L (a,false)).toNat = (-L (a,false) - L (a,true)).toNat
      omega
  have hf : ∀ r, ∀ z ∈ P, f r z ≤ D r := by
    rintro ⟨a,b⟩ z hz
    have h : L (a,!b) ≤ axis (a,!b) z := hm _ z hz
    rw [opp] at h
    rw [dia]
    unfold f
    omega
  have top (a b : Bool) : f (a,b) (t (a,!b)) = D (a,b) := by
    unfold f
    rw [maxpt,dia]
  have bd (r : Bool × Bool) (i : Fin p) (z : Cell) (hz : z ∈ P) :
      0 ≤ axis (g i r) z + face p r (v i) ∧
        axis (g i r) z + face p r (v i) ≤ (p:ℤ)-1 := by
    have h := bounds r (inside i (show (m i).move z + v i ∈ copy P (m i) (v i)
      from mem_image_of_mem _ hz))
    rw [transport] at h
    exact h
  have offset (r : Bool × Bool) (i : Fin p) (z : Cell) (hz : z ∈ P) :
      o r i + f (g i r) z = (face p r ((m i).move z + v i)).toNat := by
    have h : 0 ≤ L (g i r) + face p r (v i) := (bd r i _ (ht (g i r))).1
    have h' : L (g i r) ≤ axis (g i r) z := hm _ z hz
    rw [transport]
    change (L (g i r) + face p r (v i)).toNat + (axis (g i r) z - L (g i r)).toNat =
      (axis (g i r) z + face p r (v i)).toNat
    omega
  have ho (r : Bool × Bool) (i : Fin p) : o r i ≤ p-1-D (g i r) := by
    let u := ((g i r).1, !(g i r).2)
    have h := offset r i _ (ht u)
    have h' : f (g i r) (t u) = D (g i r) := top (g i r).1 (g i r).2
    rw [h'] at h
    have hb := bounds r (inside i (show (m i).move (t u) + v i ∈ copy P (m i) (v i)
      from mem_image_of_mem _ (ht u)))
    omega
  have bh (x : Cell) (hx : x ∈ P) :
      0 ≤ x.1 ∧ x.1 ≤ (p:ℤ)-1 ∧ 0 ≤ x.2 ∧ x.2 ≤ (p:ℤ)-1 := by
    have hx' := bounds (false,false) (sub hx)
    have hy' := bounds (true,false) (sub hx)
    simp [face,axis] at hx' hy'
    omega
  have ex : D (false,false) = ((t (false,true)).1 - (t (false,false)).1).toNat := by
    simp [D,L,axis]
  have ey : D (true,false) = ((t (true,true)).2 - (t (true,false)).2).toNat := by
    simp [D,L,axis]
  have hj : D (false,false) < p-1 := by
    rw [ex]
    have hu := bh _ (ht (false,true))
    have hl := bh _ (ht (false,false))
    have hp2 := hp.two_le
    by_contra! h
    exact hn ⟨⟨_,ht (false,false),by omega⟩,⟨_,ht (false,true),by omega⟩⟩
  have hy : D (true,false) ≤ p-1 := by
    rw [ey]
    have hu := bh _ (ht (true,true))
    have hl := bh _ (ht (true,false))
    omega
  have bound := certificate hp hodd P g (fun i => flip (m i)) (fun i => swap (m i))
    f o D (false,false) card hf ho hj (by
      intro r
      rw [← projectBoard m v inside disjoint cover r]
      refine sum_congr rfl fun i _ => sum_congr rfl fun z hz => ?_
      rw [offset r i z hz])
  rw [Fintype.sum_prod_type] at bound
  simp only [Fintype.sum_bool] at bound
  have he (a : Bool) : D (a,true) = D (a,false) := rfl
  simp only [he] at bound
  intro a ha b hb c hc d hd
  have xa := hm (false,true) a ha
  have xb := hm (false,false) b hb
  have yc := hm (true,true) c hc
  have yd := hm (true,false) d hd
  simp [axis] at xa xb yc yd
  omega

theorem main : H1 → H2 → OMA.R_oeis_a363381_R1_H2_R1.H2 := by
  intro compact gap p hp ho P hP
  by_contra missed
  have small : ∀ a ∈ P, ∀ b ∈ P, a.1-b.1 < (p:ℤ)-1 ∧ a.2-b.2 < (p:ℤ)-1 := by
    have box (z : Cell) (hz : z ∈ P) :
        0 ≤ z.1 ∧ z.1 < (p:ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p:ℤ) := by
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (hP.2.1 hz)
      have hx : x < p := mem_range.mp (mem_product.mp hxy).1
      have hy : y < p := mem_range.mp (mem_product.mp hxy).2
      simp [hx,hy]
    intro a ha b hb
    have ba := box a ha
    have bb := box b hb
    constructor
    · by_contra! h
      exact missed (Or.inl ⟨⟨b,hb,by omega⟩,⟨a,ha,by omega⟩⟩)
    · by_contra! h
      exact missed (Or.inr ⟨⟨b,hb,by omega⟩,⟨a,ha,by omega⟩⟩)
  obtain ⟨a,ha,b,hb,c,hc,d,hd,h⟩ := gap p hp ho P hP (compact p hp ho P hP small)
  exact h.not_ge (width hp ho hP (fun hx => missed (Or.inl hx)) a ha b hb c hc d hd)

end OMA.R_oeis_a363381_R1_H2_R1_H2_R2
