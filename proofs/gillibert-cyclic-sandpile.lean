import OMAStatements.S_gillibert_cyclic_sandpile

/-!
Cyclic sandpile conjecture (Gillibert).
Credit: @Hiphex

The main idea is to recover symmetry from the critical group using degree-two
rigidity. An integer principal divisor whose positive mass is at most two is
zero on a graph with all nontrivial edge cuts of size at least three. This
forces graph automorphisms to commute if the critical group is cyclic. A
transitive abelian automorphism group then yields a square-zero Laplacian in
characteristic two; the non-vertex-transitive edge-transitive case instead
has twin neighbors. The remaining degree-two bipartite case uses an
incidence-rank bound. Cyclicity bounds the nullity of every characteristic-p
Laplacian by two. The reverse implication is by spanning-tree bridge cuts.
-/

/-! Cut identities -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def crossing (S T : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ T, if G.Adj u v then 1 else 0

noncomputable def boundary (S : Finset V) : ℕ := crossing G S (Finset.univ \ S)

lemma lap_apply {R : Type*} [NonAssocRing R] (f : V → R) (u : V) :
    (G.lapMatrix R *ᵥ f) u = ∑ v : V, if G.Adj u v then f u - f v else 0 := by
  rw [G.lapMatrix_mulVec_apply, G.degree_eq_sum_if_adj (R := R), Finset.sum_mul]
  rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  split <;> simp_all

lemma sum_internal {R : Type*} [NonAssocRing R] (f : V → R) (S : Finset V) :
    (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then f u - f v else 0) = 0 := by
  let s : R := ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then f u else 0
  have h : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then f v else 0) = s := by
    unfold s
    rw [Finset.sum_comm]
    congr 1
    funext u
    apply Finset.sum_congr rfl
    intro v hv
    simp [G.adj_comm v u]
  have h' (u v : V) : (if G.Adj u v then f u - f v else 0) =
      (if G.Adj u v then f u else 0) - (if G.Adj u v then f v else 0) := by split <;> simp_all
  simp_rw [h', Finset.sum_sub_distrib]
  change s - _ = 0
  rw [h, sub_self]

lemma sum_cut {R : Type*} [NonAssocRing R] (f : V → R) (S : Finset V) :
    (∑ u ∈ S, (G.lapMatrix R *ᵥ f) u) =
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, if G.Adj u v then f u - f v else 0 := by
  simp_rw [lap_apply G]
  have h (u : V) : (∑ v : V, if G.Adj u v then f u - f v else 0) =
      (∑ v ∈ S, if G.Adj u v then f u - f v else 0) +
      (∑ v ∈ Finset.univ \ S, if G.Adj u v then f u - f v else 0) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_sdiff.mp hy).2 hx) : Disjoint S (Finset.univ \ S)), Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  simp_rw [h, Finset.sum_add_distrib, sum_internal G, zero_add]

lemma sum_lap_zero {R : Type*} [NonAssocRing R] (f : V → R) :
    (∑ u, (G.lapMatrix R *ᵥ f) u) = 0 := by
  rw [sum_cut G f Finset.univ]
  simp

lemma boundary_le_sum_lap (f : V → ℤ) (S : Finset V)
    (h : ∀ u ∈ S, ∀ v ∉ S, f v < f u) :
    (boundary G S : ℤ) ≤ ∑ u ∈ S, (G.lapMatrix ℤ *ᵥ f) u := by
  rw [sum_cut G]
  unfold boundary crossing
  push_cast
  apply Finset.sum_le_sum
  intro u hu
  apply Finset.sum_le_sum
  intro v hv
  by_cases hadj : G.Adj u v
  · simp [hadj]
    have := h u hu v (Finset.mem_sdiff.mp hv).2
    omega
  · simp [hadj]

end Sandpile


/-! Submodularity and positive edge cuts -/
open scoped BigOperators
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma boundary_expand (S : Finset V) : boundary G S =
    ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S ∧ G.Adj u v then 1 else 0 := by
  classical
  unfold boundary crossing
  calc
    _ = ∑ u : V, if u ∈ S then (∑ v ∈ Finset.univ \ S, if G.Adj u v then 1 else 0) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases h : u ∈ S
      · simp only [h, true_and, if_true]
        rw [show Finset.univ \ S = Finset.univ.filter (· ∉ S) by ext v; simp, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v hv
        by_cases h' : v ∈ S <;> simp [h']
      · simp [h]

lemma boundary_submod (S T : Finset V) :
    boundary G (S ∩ T) + boundary G (S ∪ T) ≤ boundary G S + boundary G T := by
  simp only [boundary_expand G, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  apply Finset.sum_le_sum
  intro v hv
  by_cases a : u ∈ S <;> by_cases b : u ∈ T <;> by_cases c : v ∈ S <;>
    by_cases d : v ∈ T <;> simp [a,b,c,d]

lemma boundary_complement (S : Finset V) : boundary G (Finset.univ \ S) = boundary G S := by
  simp only [boundary_expand G, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : G.Adj u v <;> by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [h,hu,hv,G.adj_comm v u]

lemma boundary_iso (S : Finset V) (φ : G ≃g G) :
    boundary G (S.map φ.toEquiv.toEmbedding) = boundary G S := by
  classical
  simp only [boundary_expand G]
  calc
    _ = ∑ u : V, ∑ v : V, if φ u ∈ S.map φ.toEquiv.toEmbedding ∧
        φ v ∉ S.map φ.toEquiv.toEmbedding ∧ G.Adj (φ u) (φ v) then 1 else 0 := by
      rw [← Equiv.sum_comp φ.toEquiv]
      congr 1
      funext u
      exact (Equiv.sum_comp φ.toEquiv _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      have hu' : φ u ∈ S.map φ.toEquiv.toEmbedding ↔ u ∈ S := by
        constructor
        · intro h
          obtain ⟨a, ha, he⟩ := Finset.mem_map.mp h
          exact (φ.toEquiv.injective he) ▸ ha
        · intro h
          exact Finset.mem_map.mpr ⟨_, h, rfl⟩
      have hv' : φ v ∈ S.map φ.toEquiv.toEmbedding ↔ v ∈ S := by
        constructor
        · intro h
          obtain ⟨a, ha, he⟩ := Finset.mem_map.mp h
          exact (φ.toEquiv.injective he) ▸ ha
        · intro h
          exact Finset.mem_map.mpr ⟨_, h, rfl⟩
      simp only [hu', hv', φ.map_adj_iff]

lemma boundary_pos (hG : G.Connected) (S : Finset V) (hS : S.Nonempty)
    (hT : S ≠ Finset.univ) : 0 < boundary G S := by
  by_contra! hh
  have hz : boundary G S = 0 := by omega
  have hadj (u v : V) (h : G.Adj u v) : u ∈ S ↔ v ∈ S := by
    have h' (a b : V) (hab : G.Adj a b) (ha : a ∈ S) (hb : b ∉ S) : False := by
      have h1 : (if a ∈ S ∧ b ∉ S ∧ G.Adj a b then 1 else 0 : ℕ) ≤ boundary G S := by
        rw [boundary_expand G]
        exact le_trans (Finset.single_le_sum (f := fun v => if a ∈ S ∧ v ∉ S ∧ G.Adj a v then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
          (Finset.single_le_sum (f := fun u => ∑ v : V, if u ∈ S ∧ v ∉ S ∧ G.Adj u v then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
      simp [ha,hb,hab,hz] at h1
    exact ⟨fun hu => by by_contra hv; exact h' u v h hu hv,
      fun hv => by by_contra hu; exact h' v u h.symm hv hu⟩
  obtain ⟨u, hu⟩ := hS
  have hr (v : V) : v ∈ S := by
    obtain ⟨p⟩ := hG u v
    induction p with
    | nil => exact hu
    | cons h p ih => exact ih ((hadj _ _ h).mp hu)
  exact hT (Finset.eq_univ_of_forall hr)

end Sandpile


/-! Rational Laplacian rank -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def delta {R : Type*} [Zero R] [One R] (v : V) : V → R := fun w => if w = v then 1 else 0

lemma sum_delta {R : Type*} [AddCommMonoid R] [One R] (v : V) : ∑ w : V, delta (R := R) v w = 1 := by
  simp [delta]

noncomputable def sumLinear (R : Type*) [Semiring R] : (V → R) →ₗ[R] R :=
  ∑ v : V, LinearMap.proj v

@[simp] lemma sumLinear_apply {R : Type*} [Semiring R] (f : V → R) : sumLinear R f = ∑ v, f v := by
  simp [sumLinear, LinearMap.sum_apply]

noncomputable def constLinear (R : Type*) [Semiring R] : R →ₗ[R] (V → R) where
  toFun r := fun _ => r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ker_lap_rational (hG : G.Connected) (r : V) :
    LinearMap.ker ((G.lapMatrix ℚ).mulVecLin) = LinearMap.range (constLinear (V := V) ℚ) := by
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · intro hf
    have hzero : Matrix.toLinearMap₂' ℚ (G.lapMatrix ℚ) f f = 0 := by
      rw [Matrix.toLinearMap₂'_apply', hf]
      simp
    have hclose := (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_adj ℚ f).mp hzero
    refine ⟨f r, ?_⟩
    funext v
    change f r = f v
    obtain ⟨p⟩ := hG r v
    induction p with
    | nil => rfl
    | cons h p ih => exact (hclose _ _ h).trans ih
  · rintro ⟨c,rfl⟩
    ext v
    simp [lap_apply G, constLinear]

lemma rational_solve (hG : G.Connected) (r : V) (D : V → ℚ) (hD : ∑ v, D v = 0) :
    ∃ f : V → ℚ, G.lapMatrix ℚ *ᵥ f = D := by
  let L := (G.lapMatrix ℚ).mulVecLin
  let S := sumLinear (V := V) ℚ
  have hker : Module.finrank ℚ L.ker = 1 := by
    change Module.finrank ℚ (LinearMap.ker ((G.lapMatrix ℚ).mulVecLin)) = 1
    rw [ker_lap_rational G hG r, LinearMap.finrank_range_of_inj]
    · simp
    · intro x y h
      exact congrFun h r
  have hsurj : Function.Surjective S := by
    intro c
    use c • delta (R := ℚ) r
    simp [S, sumLinear_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_delta]
  have hSrange : Module.finrank ℚ S.range = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    simp
  have hsub : L.range ≤ S.ker := by
    rintro _ ⟨f,rfl⟩
    simp [L, S, sum_lap_zero G]
  have hL := L.finrank_range_add_finrank_ker
  have hS := S.finrank_range_add_finrank_ker
  rw [hker] at hL
  rw [hSrange] at hS
  have heq := Submodule.eq_of_le_of_finrank_le hsub (by omega : Module.finrank ℚ S.ker ≤ Module.finrank ℚ L.range)
  have hmem : D ∈ L.range := by rw [heq, LinearMap.mem_ker]; simpa [S] using hD
  exact hmem

end Sandpile


/-! Integer solutions by clearing denominators -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma clear_den (f : V → ℚ) : ∃ (n : ℕ) (g : V → ℤ), 0 < n ∧
    ∀ v, (g v : ℚ) = (n : ℚ) * f v := by
  classical
  let n : ℕ := ∏ v, (f v).den
  let g : V → ℤ := fun v => (f v).num * (∏ w ∈ Finset.univ.erase v, (f w).den : ℕ)
  refine ⟨n, g, ?_, ?_⟩
  · exact Finset.prod_pos fun v _ => (f v).den_pos
  · intro v
    have he : n = (f v).den * ∏ w ∈ Finset.univ.erase v, (f w).den := (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm
    rw [he]
    dsimp [g]
    push_cast
    have hn : ((f v).den : ℚ) ≠ 0 := by exact_mod_cast (f v).den_ne_zero
    have hm : ((f v).den : ℚ) * f v = (f v).num := by
      calc
        _ = ((f v).den : ℚ) * ((f v).num / (f v).den) := congrArg _ (f v).num_div_den.symm
        _ = _ := by field_simp
    rw [mul_assoc, mul_comm (∏ w ∈ Finset.univ.erase v, ((f w).den : ℚ)) (f v), ← mul_assoc, hm]


lemma integral_solve (hG : G.Connected) (r : V) (D : V → ℤ) (hD : ∑ v, D v = 0) :
    ∃ (n : ℕ) (g : V → ℤ), 0 < n ∧ G.lapMatrix ℤ *ᵥ g = n • D := by
  have hD' : ∑ v, (D v : ℚ) = 0 := by exact_mod_cast hD
  obtain ⟨f,hf⟩ := rational_solve G hG r (fun v => (D v : ℚ)) hD'
  obtain ⟨n,g,hn,hg⟩ := clear_den f
  refine ⟨n,g,hn,?_⟩
  funext u
  rw [lap_apply G]
  have hfu := congrFun hf u
  rw [lap_apply G] at hfu
  apply Int.cast_injective (α := ℚ)
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have hh (v : V) : ((if G.Adj u v then g u - g v else 0 : ℤ) : ℚ) =
      (n : ℚ) * (if G.Adj u v then f u - f v else 0) := by
    split <;> simp_all [hg, mul_sub]
  -- cast commutes with the cut expression
  simp only [Int.cast_sum, hh, ← Finset.mul_sum, hfu]

end Sandpile


/-! Critical group and degree-two rigidity -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev L := (G.lapMatrix ℤ).mulVecLin
abbrev Q := (V → ℤ) ⧸ LinearMap.range (L G)
abbrev K := AddCommGroup.torsion (Q G)

noncomputable def q : (V → ℤ) →ₗ[ℤ] Q G := (LinearMap.range (L G)).mkQ

lemma q_lap (f : V → ℤ) : q G (G.lapMatrix ℤ *ᵥ f) = 0 := by
  change Submodule.Quotient.mk ((L G) f) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨f,rfl⟩

lemma q_torsion (hG : G.Connected) (r : V) (D : V → ℤ) (hD : ∑ v, D v = 0) :
    q G D ∈ K G := by
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
  obtain ⟨n,g,hn,hg⟩ := integral_solve G hG r D hD
  refine ⟨n,hn,?_⟩
  rw [← map_nsmul, ← hg]
  exact q_lap G g

noncomputable def degreeQ : Q G →ₗ[ℤ] ℤ :=
  (LinearMap.range (L G)).liftQ (sumLinear ℤ) (by
    rintro _ ⟨f,rfl⟩
    simp [sum_lap_zero G])

@[simp] lemma degreeQ_q (D : V → ℤ) : degreeQ G (q G D) = ∑ v, D v := by
  simp [degreeQ,q]

lemma torsion_degreeQ_zero (x : K G) : degreeQ G x = 0 := by
  obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion _).mp x.property)
  have h := congrArg (degreeQ G) hz
  simp only [map_nsmul, map_zero, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn.ne')

noncomputable def diff (hG : G.Connected) (u v : V) : K G :=
  ⟨q G (delta u - delta v), q_torsion G hG u _ (by simp [Finset.sum_sub_distrib, sum_delta])⟩

@[simp] lemma diff_val (hG : G.Connected) (u v : V) : (diff G hG u v : Q G) = q G (delta u - delta v) := rfl

lemma small_effective_rigid (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 3 ≤ boundary G S)
    (a b c d : V) (he : q G (delta a + delta b - (delta c + delta d)) = 0) :
    (delta (R := ℤ) a + delta b) = delta c + delta d := by
  have hmem : delta a + delta b - (delta c + delta d) ∈ LinearMap.range (L G) :=
    (Submodule.Quotient.mk_eq_zero _).mp he
  obtain ⟨f,hf⟩ := hmem
  have hnon : Nonempty V := ⟨a⟩
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset V) f Finset.univ_nonempty
  let S := Finset.univ.filter fun v => f v = f w
  have hS : S.Nonempty := ⟨w,by simp [S]⟩
  by_cases hfull : S = Finset.univ
  · have hc (v : V) : f v = f w := by simpa [S] using (hfull ▸ Finset.mem_univ v : v ∈ S)
    have hz : (L G) f = 0 := by
      funext v
      simp [lap_apply G, hc]
    exact sub_eq_zero.mp (hf ▸ hz)
  · have hlt (u : V) (hu : u ∈ S) (v : V) (hv : v ∉ S) : f v < f u := by
      have hu' : f u = f w := by simpa [S] using hu
      have hv' : f v ≠ f w := by simpa [S] using hv
      exact hu' ▸ lt_of_le_of_ne (hmax v (Finset.mem_univ _)) hv'
    have hlow := boundary_le_sum_lap G f S hlt
    have hh : (∑ u ∈ S, (G.lapMatrix ℤ *ᵥ f) u) = ∑ u ∈ S, (delta a + delta b - (delta c + delta d) : V → ℤ) u := by rw [← hf]; rfl
    rw [hh] at hlow
    have hupper : (∑ u ∈ S, (delta a + delta b - (delta c + delta d) : V → ℤ) u) ≤ 2 := by
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, delta, Finset.sum_ite_eq']
      split <;> split <;> split <;> split <;> omega
    have := hcut S hS hfull
    omega

end Sandpile


/-! Symmetric graphs have large cuts -/
open scoped BigOperators
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma boundary_rows (S : Finset V) : boundary G S =
    ∑ u ∈ S, (G.neighborFinset u \ S).card := by
  unfold boundary crossing
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp [and_comm]

lemma row_lower (S : Finset V) (u : V) (hu : u ∈ S) :
    G.degree u ≤ (G.neighborFinset u \ S).card + (S.card - 1) := by
  have hs : G.neighborFinset u ∩ S ⊆ S.erase u := by
    intro v hv
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
    exact Finset.mem_erase.mpr ⟨hv.1.ne.symm, hv.2⟩
  have hcard := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem hu] at hcard
  have he := Finset.card_inter_add_card_sdiff (G.neighborFinset u) S
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at *
  omega

lemma boundary_ge_degree_if_independent (S : Finset V) (u : V) (hu : u ∈ S)
    (hi : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) : G.degree u ≤ boundary G S := by
  rw [boundary_rows G]
  have he : G.neighborFinset u \ S = G.neighborFinset u := by
    ext v
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    exact ⟨And.left, fun hv => ⟨hv, fun hvs => hi u hu v hvs hv⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← he]
  exact Finset.single_le_sum (f := fun v => (G.neighborFinset v \ S).card) (fun _ _ => Nat.zero_le _) hu

lemma min_cut_three (hG : G.Connected)
    (hSym : (∀ u v : V, ∃ φ : G ≃g G, φ u = v) ∨
      (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = f))
    (hd : ∀ u : V, 3 ≤ G.degree u) :
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 3 ≤ boundary G S := by
  classical
  intro S hS hSp
  by_contra! hsmall
  let p : ℕ → Prop := fun n => ∃ T : Finset V, T.Nonempty ∧ T ≠ Finset.univ ∧ boundary G T = n
  have hex : ∃ n, p n := ⟨_,S,hS,hSp,rfl⟩
  let lam := Nat.find hex
  obtain ⟨T,hT,hTp,hTc⟩ := Nat.find_spec hex
  have hlam : lam ≤ 2 := by have := Nat.find_min' hex (show p (boundary G S) from ⟨S,hS,hSp,rfl⟩); omega
  let q : ℕ → Prop := fun n => ∃ A : Finset V, A.Nonempty ∧ A ≠ Finset.univ ∧ boundary G A = lam ∧ A.card = n
  have hq : ∃ n, q n := ⟨_,T,hT,hTp,hTc,rfl⟩
  obtain ⟨A,hA,hAp,hAc,hAmin⟩ := Nat.find_spec hq
  have hmincut (B : Finset V) (hB : B.Nonempty) (hBp : B ≠ Finset.univ) : lam ≤ boundary G B := Nat.find_min' hex ⟨B,hB,hBp,rfl⟩
  have hmincard (B : Finset V) (hB : B.Nonempty) (hBp : B ≠ Finset.univ) (hBc : boundary G B = lam) : A.card ≤ B.card := by
    rw [hAmin]
    exact Nat.find_min' hq ⟨B,hB,hBp,hBc,rfl⟩
  have hAhalf : A.card + A.card ≤ Fintype.card V := by
    have hB : (Finset.univ \ A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hh
      apply hAp
      refine Finset.eq_univ_of_forall fun v => ?_
      by_contra h
      have hh' : v ∈ Finset.univ \ A := by simp [h]
      simpa [hh] using hh'
    have hBp : Finset.univ \ A ≠ Finset.univ := by
      obtain ⟨v,hv⟩ := hA
      intro hh
      have : v ∈ Finset.univ \ A := hh.symm ▸ Finset.mem_univ v
      exact (Finset.mem_sdiff.mp this).2 hv
    have h := hmincard _ hB hBp (by rw [boundary_complement G,hAc])
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ] at h
    omega
  have htranslate (φ : G ≃g G) : A.map φ.toEquiv.toEmbedding = A ∨ Disjoint A (A.map φ.toEquiv.toEmbedding) := by
    let B := A.map φ.toEquiv.toEmbedding
    have hBc : boundary G B = lam := by simp [B,boundary_iso G,hAc]
    have hBcard : B.card = A.card := Finset.card_map _
    by_cases hdis : Disjoint A B
    · exact Or.inr hdis
    · left
      have hI : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdis
      have hU : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
      have hIp : A ∩ B ≠ Finset.univ := by
        intro h; apply hAp; exact Finset.eq_univ_of_forall fun v => (Finset.mem_inter.mp (h.symm ▸ Finset.mem_univ v)).1
      have hUp : A ∪ B ≠ Finset.univ := by
        intro h
        have he := Finset.card_union_add_card_inter A B
        rw [h,Finset.card_univ,hBcard] at he
        have hp := Finset.card_pos.mpr hI
        omega
      have hIc := hmincut _ hI hIp
      have hUc := hmincut _ hU hUp
      have hsub := boundary_submod G A B
      rw [hAc,hBc] at hsub
      have hIe : boundary G (A ∩ B) = lam := by omega
      have hcard := hmincard _ hI hIp hIe
      have hAI : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard
      have hAB : A ⊆ B := by intro v hv; exact (Finset.mem_inter.mp (hAI.symm ▸ hv)).2
      exact (Finset.eq_of_subset_of_card_le hAB (by rw [hBcard])).symm
  -- Finish the two transitivity cases using the block property.
  have hpos := boundary_pos G hG A hA hAp
  rw [hAc] at hpos
  obtain ⟨u,hu⟩ := hA
  have hx : ∃ a ∈ A, ∃ b ∉ A, G.Adj a b := by
    by_contra! h
    have hz : boundary G A = 0 := by
      rw [boundary_rows G]
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.card_eq_zero]
      exact Finset.eq_empty_iff_forall_notMem.mpr fun b hb => h a ha b (Finset.mem_sdiff.mp hb).2 ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hb).1)
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := hx
  rcases hSym with hVT | hET
  · have hrow (v : V) (hv : v ∈ A) : 1 ≤ (G.neighborFinset v \ A).card := by
      obtain ⟨φ,hφ⟩ := hVT a v
      have hvm : v ∈ A.map φ.toEquiv.toEmbedding := Finset.mem_map.mpr ⟨a,ha,hφ⟩
      have hmap : A.map φ.toEquiv.toEmbedding = A := by
        rcases htranslate φ with h | h; exact h
        exact False.elim (Finset.disjoint_left.mp h hv hvm)
      have hnot : φ b ∉ A := by
        intro hh
        rw [← hmap] at hh
        obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hh
        exact hb (φ.toEquiv.injective he ▸ hw)
      have hAdj : G.Adj v (φ b) := hφ ▸ φ.map_adj_iff.mpr hab
      exact Finset.card_pos.mpr ⟨φ b, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hAdj,hnot⟩⟩
    have hcard : A.card ≤ lam := by
      rw [← hAc,boundary_rows G]
      have hh := Finset.sum_le_sum (s := A) (f := fun _ => 1) hrow
      simpa using hh
    have hlow := row_lower G A a ha
    have hlow' := row_lower G A u hu
    have hrowa : (G.neighborFinset a \ A).card ≤ lam := by
      rw [← hAc,boundary_rows G]
      exact Finset.single_le_sum (f := fun v => (G.neighborFinset v \ A).card) (fun _ _ => Nat.zero_le _) ha
    by_cases hOne : A.card = 1
    · have := hd a
      omega
    · have hTwo : A.card = 2 := by have := Finset.card_pos.mpr (show A.Nonempty from ⟨u,hu⟩); omega
      have hrow2 (v : V) (hv : v ∈ A) : 2 ≤ (G.neighborFinset v \ A).card := by
        have := row_lower G A v hv
        have := hd v
        omega
      have hh := Finset.sum_le_sum (s := A) (f := fun _ => 2) hrow2
      rw [← boundary_rows G,hAc] at hh
      simp [hTwo] at hh
      omega

  · have hi (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A) : ¬G.Adj x y := by
      intro hxy
      obtain ⟨φ,hφ⟩ := hET s(x,y) (by simpa using hxy) s(a,b) (by simpa using hab)
      have hp : s(φ x,φ y) = s(a,b) := hφ
      have ha' : a ∈ A.map φ.toEquiv.toEmbedding := by
        have hh : a = φ x ∨ a = φ y := by
          have : a ∈ s(φ x,φ y) := hp.symm ▸ (by simp : a ∈ s(a,b))
          simpa using this
        rcases hh with h | h
        · exact Finset.mem_map.mpr ⟨x,hx,h.symm⟩
        · exact Finset.mem_map.mpr ⟨y,hy,h.symm⟩
      have hb' : b ∈ A.map φ.toEquiv.toEmbedding := by
        have hh : b = φ x ∨ b = φ y := by
          have : b ∈ s(φ x,φ y) := hp.symm ▸ (by simp : b ∈ s(a,b))
          simpa using this
        rcases hh with h | h
        · exact Finset.mem_map.mpr ⟨x,hx,h.symm⟩
        · exact Finset.mem_map.mpr ⟨y,hy,h.symm⟩
      rcases htranslate φ with he | he
      · exact hb (he ▸ hb')
      · exact Finset.disjoint_left.mp he ha ha'
    have := boundary_ge_degree_if_independent G A a ha hi
    have := hd a
    omega

end Sandpile


/-! Automorphisms on the critical group -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def permLinear (R : Type*) [Semiring R] (φ : G ≃g G) : (V → R) →ₗ[R] (V → R) where
  toFun f := fun v => f (φ.symm v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma perm_apply {R : Type*} [Semiring R] (φ : G ≃g G) (f : V → R) (v : V) :
    permLinear G R φ f v = f (φ.symm v) := rfl

lemma perm_delta {R : Type*} [Semiring R] (φ : G ≃g G) (v : V) :
    permLinear G R φ (delta v) = delta (φ v) := by
  funext w
  simp only [perm_apply,delta]
  have he : φ.symm w = v ↔ w = φ v := by
    change φ.toEquiv.symm w = v ↔ w = φ.toEquiv v
    exact φ.toEquiv.symm_apply_eq
  simp only [he]

lemma perm_lap {R : Type*} [CommRing R] (φ : G ≃g G) (f : V → R) :
    permLinear G R φ (G.lapMatrix R *ᵥ f) = G.lapMatrix R *ᵥ (permLinear G R φ f) := by
  funext v
  simp only [perm_apply,lap_apply G]
  calc
    _ = ∑ w : V, if G.Adj (φ.symm v) (φ.symm w) then f (φ.symm v) - f (φ.symm w) else 0 := (Equiv.sum_comp φ.toEquiv.symm _).symm
    _ = _ := by simp only [φ.symm.map_adj_iff]

noncomputable def permQ (φ : G ≃g G) : Q G →ₗ[ℤ] Q G :=
  (LinearMap.range (L G)).mapQ (LinearMap.range (L G)) (permLinear G ℤ φ) (by
    rintro _ ⟨f,rfl⟩
    refine ⟨permLinear G ℤ φ f,?_⟩
    exact (perm_lap G φ f).symm)

@[simp] lemma permQ_q (φ : G ≃g G) (D : V → ℤ) :
    permQ G φ (q G D) = q G (permLinear G ℤ φ D) := rfl

lemma permQ_preserves (φ : G ≃g G) (x : Q G) (hx : x ∈ K G) : permQ G φ x ∈ K G := by
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hx ⊢
  obtain ⟨n,hn,hz⟩ := hx
  exact ⟨n,hn,by rw [← map_nsmul,hz,map_zero]⟩

noncomputable def permK (φ : G ≃g G) : K G →+ K G where
  toFun x := ⟨permQ G φ x,permQ_preserves G φ x x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

lemma permK_diff (φ : G ≃g G) (hG : G.Connected) (u v : V) :
    permK G φ (diff G hG u v) = diff G hG (φ u) (φ v) := by
  apply Subtype.ext
  change permQ G φ (q G (delta u - delta v)) = q G (delta (φ u) - delta (φ v))
  rw [permQ_q, map_sub, perm_delta, perm_delta]

lemma cyclic_commute (h : IsAddCyclic (K G)) (φ ψ : G ≃g G) (x : K G) :
    permK G φ (permK G ψ x) = permK G ψ (permK G φ x) := by
  obtain ⟨g,hg⟩ := h.exists_zsmul_surjective
  obtain ⟨m, rfl⟩ := hg x
  obtain ⟨a,ha⟩ := hg (permK G φ g)
  obtain ⟨b,hb⟩ := hg (permK G ψ g)
  change a • g = permK G φ g at ha
  change b • g = permK G ψ g at hb
  simp only [map_zsmul, ← ha, ← hb, smul_smul]
  congr 1
  ring

lemma iso_commute (hG : G.Connected) (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 3 ≤ boundary G S)
    (h : IsAddCyclic (K G)) (φ ψ : G ≃g G) (u : V) : φ (ψ u) = ψ (φ u) := by
  by_contra hne
  let v := ψ.symm (φ.symm (ψ (φ u)))
  have hv : φ (ψ v) = ψ (φ u) := by
    change φ.toEquiv (ψ.toEquiv (ψ.toEquiv.symm (φ.toEquiv.symm _))) = _
    simp
  have huv : u ≠ v := by intro e; exact hne (e ▸ hv)
  have hEq := cyclic_commute G h φ ψ (diff G hG u v)
  simp only [permK_diff] at hEq
  have hh := congrArg Subtype.val hEq
  simp only [diff_val, map_sub] at hh
  have hq : q G (delta (φ (ψ u)) + delta (ψ (φ v)) - (delta (ψ (φ u)) + delta (φ (ψ v)))) = 0 := by
    rw [map_sub,map_add,map_add]
    apply sub_eq_zero.mpr
    exact sub_eq_sub_iff_add_eq_add.mp hh
  have hell := small_effective_rigid G hcut _ _ _ _ hq
  have heval := congrFun hell (φ (ψ u))
  have hneq₂ : φ (ψ u) ≠ φ (ψ v) := fun h' => huv (ψ.toEquiv.injective (φ.toEquiv.injective h'))
  simp [delta,hne,hneq₂] at heval
  split at heval <;> omega

end Sandpile


/-! Harmonic nullity bound -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {F : Type*} [Field F]

noncomputable def evalInt (f : V → F) : (V → ℤ) →ₗ[ℤ] F where
  toFun D := ∑ v, (D v : F) * f v
  map_add' D E := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c D := by
    simp [Int.cast_mul, zsmul_eq_mul, mul_assoc, Finset.mul_sum]

lemma evalInt_lap (f : V → F) (hf : G.lapMatrix F *ᵥ f = 0) (D : V → ℤ) :
    evalInt f (G.lapMatrix ℤ *ᵥ D) = 0 := by
  have hc : (fun v => ((G.lapMatrix ℤ *ᵥ D) v : F)) = G.lapMatrix F *ᵥ (fun v => (D v : F)) := by
    funext v
    rw [lap_apply G,lap_apply G]
    push_cast
    apply Finset.sum_congr rfl
    intro w hw
    split <;> simp_all
  change (fun v => ((G.lapMatrix ℤ *ᵥ D) v : F)) ⬝ᵥ f = 0
  rw [hc, dotProduct_comm, dotProduct_mulVec, ← (G.isSymm_lapMatrix F).eq, vecMul_transpose, hf]
  simp

noncomputable def evalQ (f : V → F) (hf : G.lapMatrix F *ᵥ f = 0) : Q G →ₗ[ℤ] F :=
  (LinearMap.range (L G)).liftQ (evalInt f) (by
    rintro _ ⟨g,rfl⟩
    exact evalInt_lap G f hf g)

@[simp] lemma evalQ_q (f : V → F) (hf : G.lapMatrix F *ᵥ f = 0) (D : V → ℤ) :
    evalQ G f hf (q G D) = ∑ v, (D v : F) * f v := rfl

lemma evalQ_diff (hG : G.Connected) (f : V → F) (hf : G.lapMatrix F *ᵥ f = 0) (u v : V) :
    evalQ G f hf (diff G hG u v) = f u - f v := by
  change evalQ G f hf (q G (delta u - delta v)) = _
  rw [map_sub,map_sub,evalQ_q,evalQ_q]
  simp [delta, ite_mul]

abbrev Harmonic (F : Type*) [Field F] := ((G.lapMatrix F).mulVecLin).ker

noncomputable def pairEval (r : V) (D : V → ℤ) : Harmonic G F →ₗ[F] F × F :=
  ((LinearMap.proj r).comp (Harmonic G F).subtype).prod
    ((∑ v : V, (D v : F) • LinearMap.proj v).comp (Harmonic G F).subtype)

lemma pairEval_apply (r : V) (D : V → ℤ) (f : Harmonic G F) :
    pairEval G r D f = (f.val r, ∑ v, (D v : F) * f.val v) := by
  simp [pairEval,LinearMap.sum_apply]

lemma harmonic_rank_le_two (hG : G.Connected) (r : V) (hcyc : IsAddCyclic (K G)) :
    Module.finrank F (Harmonic G F) ≤ 2 := by
  obtain ⟨g,hg⟩ := hcyc.exists_zsmul_surjective
  obtain ⟨D,hD⟩ := Submodule.Quotient.mk_surjective _ (g : Q G)
  have hD' : q G D = (g : Q G) := hD
  let P : Harmonic G F →ₗ[F] F × F := pairEval G r D
  have hker : P.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hh := LinearMap.mem_ker.mp hf
    have h' : (f.val r, ∑ v, (D v : F) * f.val v) = 0 := by simpa [P,pairEval_apply] using hh
    have hr : f.val r = 0 := congrArg Prod.fst h'
    have hd : ∑ v, (D v : F) * f.val v = 0 := congrArg Prod.snd h'
    have hL : G.lapMatrix F *ᵥ f.val = 0 := f.property
    have hev : evalQ G f.val hL g = 0 := by rw [← hD',evalQ_q]; exact hd
    apply Subtype.ext
    funext v
    obtain ⟨n,hn⟩ := hg (diff G hG v r)
    have hz : evalQ G f.val hL (diff G hG v r) = 0 := by
      rw [← hn]
      change evalQ G f.val hL (n • (g : Q G)) = 0
      rw [map_zsmul,hev,zsmul_zero]
    rw [evalQ_diff G hG f.val hL, hr, sub_zero] at hz
    exact hz
  have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
  simpa using hle

end Sandpile


/-! Edge orbit structure -/
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def orbit (u v : V) : Prop := ∃ φ : G ≃g G, φ u = v

lemma orbit_refl (u : V) : orbit G u u := ⟨SimpleGraph.Iso.refl,rfl⟩
lemma orbit_symm {u v : V} (h : orbit G u v) : orbit G v u := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ.symm, φ.toEquiv.symm_apply_eq.mpr hφ.symm⟩
lemma orbit_trans {u v w : V} (h : orbit G u v) (h' : orbit G v w) : orbit G u w := by
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨ψ,hψ⟩ := h'
  exact ⟨φ.trans ψ, (congrArg ψ hφ).trans hψ⟩

lemma edge_map_pairs (hET : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = f)
    {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) :
    ∃ φ : G ≃g G, (φ u = x ∧ φ v = y) ∨ (φ u = y ∧ φ v = x) := by
  obtain ⟨φ,hφ⟩ := hET s(u,v) (by simpa using huv) s(x,y) (by simpa using hxy)
  refine ⟨φ,?_⟩
  change s(φ u,φ v) = s(x,y) at hφ
  simpa [Sym2.mk_eq_mk_iff] using hφ

lemma et_same_orbit_implies_vt (hG : G.Connected)
    (hET : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = f)
    {u v : V} (huv : G.Adj u v) (h : orbit G u v) : ∀ x y : V, orbit G x y := by
  have hEdge (x y : V) (hxy : G.Adj x y) : orbit G x y := by
    obtain ⟨φ, hφ⟩ := edge_map_pairs G hET huv hxy
    rcases hφ with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact orbit_trans G (orbit_symm G ⟨φ,h1⟩) (orbit_trans G h ⟨φ,h2⟩)
    · exact orbit_symm G (orbit_trans G (orbit_symm G ⟨φ,h1⟩) (orbit_trans G h ⟨φ,h2⟩))
  intro x y
  obtain ⟨p⟩ := hG x y
  induction p with
  | nil => exact orbit_refl G _
  | cons h p ih => exact orbit_trans G (hEdge _ _ h) ih

lemma et_nonvt_bipartition (hG : G.Connected)
    (hET : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = f)
    (hnVT : ¬ ∀ x y : V, orbit G x y) {u v : V} (huv : G.Adj u v) :
    (∀ x : V, orbit G u x ∨ orbit G v x) ∧
    (∀ x : V, ¬ (orbit G u x ∧ orbit G v x)) ∧
    (∀ x y : V, G.Adj x y → (orbit G u x ↔ orbit G v y)) := by
  have hn : ¬ orbit G u v := fun h => hnVT (et_same_orbit_implies_vt G hG hET huv h)
  have hDis (x : V) : ¬ (orbit G u x ∧ orbit G v x) := fun h => hn (orbit_trans G h.1 (orbit_symm G h.2))
  have hEdge (x y : V) (h : G.Adj x y) : (orbit G u x ∧ orbit G v y) ∨ (orbit G u y ∧ orbit G v x) := by
    obtain ⟨φ,hφ⟩ := edge_map_pairs G hET huv h
    rcases hφ with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨⟨φ,h1⟩,⟨φ,h2⟩⟩
    · exact Or.inr ⟨⟨φ,h1⟩,⟨φ,h2⟩⟩
  refine ⟨?_,hDis,?_⟩
  · intro x
    obtain ⟨p⟩ := hG x u
    cases p with
    | nil => exact Or.inl (orbit_refl G _)
    | cons h p =>
      rcases hEdge _ _ h with h' | h'
      · exact Or.inl h'.1
      · exact Or.inr h'.2
  · intro x y h
    rcases hEdge _ _ h with h' | h'
    · exact ⟨fun _ => h'.2,fun _ => h'.1⟩
    · exact ⟨fun hx => False.elim (hDis x ⟨hx,h'.2⟩),fun hy => False.elim (hDis y ⟨h'.1,hy⟩)⟩

lemma et_twin_neighbors (hG : G.Connected)
    (hET : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = f)
    (hnVT : ¬ ∀ x y : V, orbit G x y)
    (hc : ∀ φ ψ : G ≃g G,∀ u, φ (ψ u) = ψ (φ u))
    {u u' v : V} (huv : G.Adj u v) (hu'v : G.Adj u' v) : ∀ x, G.Adj u x ↔ G.Adj u' x := by
  have hdir (a b c : V) (hac : G.Adj a c) (hbc : G.Adj b c) (x : V) (hax : G.Adj a x) : G.Adj b x := by
    obtain ⟨φ,hφ⟩ := edge_map_pairs G hET hac hbc
    have hφ' : φ a = b ∧ φ c = c := by
      rcases hφ with hh | hh
      · exact hh
      · exact False.elim (hnVT (et_same_orbit_implies_vt G hG hET hac ⟨φ,hh.1⟩))
    obtain ⟨ψ,hψ⟩ := edge_map_pairs G hET hac hax
    have hψ' : ψ a = a ∧ ψ c = x := by
      rcases hψ with hh | hh
      · exact hh
      · exact False.elim (hnVT (et_same_orbit_implies_vt G hG hET hac (orbit_symm G ⟨ψ,hh.2⟩)))
    have hfix : φ x = x := by
      calc
        _ = φ (ψ c) := congrArg φ hψ'.2.symm
        _ = ψ (φ c) := hc _ _ _
        _ = _ := by rw [hφ'.2,hψ'.2]
    have h := φ.map_adj_iff.mpr hax
    rwa [hφ'.1,hfix] at h
  exact fun x => ⟨hdir u u' v huv hu'v x,hdir u' u v hu'v huv x⟩

end Sandpile


/-! Characteristic-two Laplacian -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma eq_aut_of_at_root (r : V) (hVT : ∀ u v : V, ∃ φ : G ≃g G, φ u = v)
    (hc : ∀ φ ψ : G ≃g G, ∀ u, φ (ψ u) = ψ (φ u))
    (φ ψ : G ≃g G) (h : φ r = ψ r) : φ = ψ := by
  ext v
  obtain ⟨τ,hτ⟩ := hVT r v
  rw [← hτ,hc φ τ,h,hc ψ τ]

lemma vt_involutive (r : V) (hVT : ∀ u v : V, ∃ φ : G ≃g G, φ u = v)
    (hc : ∀ φ ψ : G ≃g G, ∀ u, φ (ψ u) = ψ (φ u)) :
    ∀ φ : G ≃g G, ∀ v, φ (φ v) = v := by
  classical
  choose τ hτ using hVT r
  have huniq (φ : G ≃g G) : τ (φ r) = φ := eq_aut_of_at_root G r hVT hc _ _ (hτ _)
  let inv : V → V := fun v => (τ v).symm r
  have hinv (v : V) : τ (inv v) = (τ v).symm := huniq _
  have hself (v : V) : inv (inv v) = v := by
    change (τ (inv v)).symm r = v
    rw [hinv]
    exact hτ v
  have hmap (u v : V) : G.Adj (inv u) (inv v) ↔ G.Adj u v := by
    have h1 : (τ u).symm ((τ v).symm u) = inv v := by
      change (τ u).symm ((τ v).symm u) = (τ v).symm r
      rw [hc]
      have he : (τ u).symm u = r := (τ u).toEquiv.symm_apply_eq.mpr (hτ u).symm
      rw [he]
    have h2 : (τ u).symm ((τ v).symm v) = inv u := by
      change (τ u).symm ((τ v).symm v) = (τ u).symm r
      have he : (τ v).symm v = r := (τ v).toEquiv.symm_apply_eq.mpr (hτ v).symm
      rw [he]
    rw [G.adj_comm (inv u) (inv v), ← h1, ← h2, (τ u).symm.map_adj_iff, (τ v).symm.map_adj_iff]
  let ι : G ≃g G := {toEquiv := ⟨inv,inv,hself,hself⟩, map_rel_iff' := hmap _ _}
  have hroot : inv r = r := by
    change (τ r).symm r = r
    have he : τ r = SimpleGraph.Iso.refl := eq_aut_of_at_root G r hVT hc _ _ (hτ r)
    rw [he]
    rfl
  have hId : ι = SimpleGraph.Iso.refl := eq_aut_of_at_root G r hVT hc _ _ hroot
  have hI (v : V) : inv v = v := congrArg (fun x : G ≃g G => x v) hId
  intro φ v
  have hφ : φ.symm r = φ r := by simpa [inv,huniq] using hI (φ r)
  have hφ' : φ.symm = φ := eq_aut_of_at_root G r hVT hc _ _ hφ
  calc
    φ (φ v) = φ.symm (φ v) := congrArg (fun ψ : G ≃g G => ψ (φ v)) hφ'.symm
    _ = v := φ.toEquiv.symm_apply_apply v

lemma squarezero_vt (r : V) (hVT : ∀ u v : V, ∃ φ : G ≃g G, φ u = v)
    (hc : ∀ φ ψ : G ≃g G, ∀ u, φ (ψ u) = ψ (φ u)) :
    ∀ f : V → ZMod 2, G.lapMatrix (ZMod 2) *ᵥ (G.lapMatrix (ZMod 2) *ᵥ f) = 0 := by
  classical
  choose τ hτ using hVT r
  have hinv := vt_involutive G r hVT hc
  have hneighbors (v : V) : G.neighborFinset v = (G.neighborFinset r).map (τ v).toEquiv.toEmbedding := by
    ext w
    constructor
    · intro hw
      have hadj := (G.mem_neighborFinset _ _).mp hw
      refine Finset.mem_map.mpr ⟨(τ v).symm w, (G.mem_neighborFinset _ _).mpr ?_, ?_⟩
      · have h' := (τ v).symm.map_adj_iff.mpr hadj
        have he : (τ v).symm v = r := (τ v).toEquiv.symm_apply_eq.mpr (hτ v).symm
        rwa [he] at h'
      · exact (τ v).toEquiv.apply_symm_apply w
    · intro hw
      obtain ⟨s,hs,he⟩ := Finset.mem_map.mp hw
      have hadj : G.Adj ((τ v) r) ((τ v) s) := (τ v).map_adj_iff.mpr ((G.mem_neighborFinset _ _).mp hs)
      change (τ v) s = w at he
      rw [hτ v,he] at hadj
      exact (G.mem_neighborFinset _ _).mpr hadj
  let M : V → Module.End (ZMod 2) (V → ZMod 2) := fun s => LinearMap.id - permLinear G (ZMod 2) (τ s)
  have hm (s : V) : M s * M s = 0 := by
    apply LinearMap.ext
    intro f
    funext v
    have h : (τ s).symm ((τ s).symm v) = v := hinv _ _
    simp [M,Module.End.mul_apply,LinearMap.sub_apply,perm_apply,h]
    calc
      _ = (2 : ZMod 2) * (f v - f ((τ s).symm v)) := by ring
      _ = _ := by have htwo : (2 : ZMod 2) = 0 := by decide
                  simp [htwo]
  have hcomm (s t : V) : Commute (M s) (M t) := by
    apply Commute.eq
    ext f v
    simp [M,Module.End.mul_apply,LinearMap.sub_apply,perm_apply,hc (τ t).symm (τ s).symm]
    abel
  have hsquare (S : Finset V) : (∑ s ∈ S, M s) * (∑ s ∈ S, M s) = 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert s S hs ih =>
      rw [Finset.sum_insert hs, add_mul, mul_add, mul_add, hm,ih,zero_add,add_zero]
      have he : Commute (M s) (∑ t ∈ S, M t) := by
        apply Commute.sum_right
        intro t ht
        exact hcomm _ _
      rw [he.eq]
      ext f v
      simp [CharTwo.add_self_eq_zero]
  have hL : (G.lapMatrix (ZMod 2)).mulVecLin = ∑ s ∈ G.neighborFinset r, M s := by
    apply LinearMap.ext
    intro f
    funext v
    simp only [Matrix.mulVecLin_apply, G.lapMatrix_mulVec_apply,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.id_apply,Pi.sub_apply,M,perm_apply]
    rw [hneighbors v, Finset.sum_map]
    have hd : G.degree v = G.degree r := (congrArg (fun w : V => G.degree w) (hτ v).symm).trans (show G.degree ((τ v) r) = G.degree r from (τ v).degree_eq r)
    rw [hd, Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    congr 1
    simp only [Finset.sum_apply, perm_apply]
    apply Finset.sum_congr rfl
    intro s hs
    have he : (τ s).symm v = τ s v := by
      apply (τ s).toEquiv.injective
      change (τ s).toEquiv ((τ s).toEquiv.symm v) = τ s (τ s v)
      rw [Equiv.apply_symm_apply,hinv]
    rw [he]
    apply congrArg f
    change (τ v) s = (τ s) v
    calc
      _ = (τ v) ((τ s) r) := congrArg (τ v) (hτ s).symm
      _ = (τ s) ((τ v) r) := hc _ _ _
      _ = _ := congrArg (τ s) (hτ v)
  intro f
  have hh := hsquare (G.neighborFinset r)
  rw [← hL] at hh
  exact congrArg (fun L : Module.End (ZMod 2) (V → ZMod 2) => L f) hh

end Sandpile


/-! Vertex-transitive high-degree case -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

set_option maxHeartbeats 2000000 in
lemma noncyclic_vt_three (hG : G.Connected) (r : V)
    (hVT : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) (hd : ∀ v : V, 3 ≤ G.degree v) :
    ¬ IsAddCyclic (K G) := by
  intro hcyc
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hcut := min_cut_three G hG (Or.inl hVT) hd
  have hc := iso_commute G hG hcut hcyc
  have hsq := squarezero_vt G r hVT hc
  let T := (G.lapMatrix (ZMod 2)).mulVecLin
  have hsub : T.range ≤ T.ker := by
    rintro _ ⟨f,rfl⟩
    exact hsq f
  have hbound := harmonic_rank_le_two (F := ZMod 2) G hG r hcyc
  change Module.finrank (ZMod 2) T.ker ≤ 2 at hbound
  have hle := Submodule.finrank_mono hsub
  have hsum := T.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  have hcard : Fintype.card V = 4 := by
    have h := G.degree_lt_card_verts r
    have h' := hd r
    omega
  have hd3 (v : V) : G.degree v = 3 := by have := hd v; have := G.degree_lt_card_verts v; omega
  have huni (v : V) : G.IsUniversal v := (G.degree_eq_card_sub_one v).mp (by rw [hcard,hd3])
  have hconst : T.range ≤ (constLinear (V := V) (ZMod 2)).range := by
    rintro _ ⟨f,rfl⟩
    refine ⟨∑ v, f v,?_⟩
    funext v
    change (∑ w, f w) = (G.lapMatrix (ZMod 2) *ᵥ f) v
    rw [G.lapMatrix_mulVec_apply,hd3, (G.neighborFinset_eq_erase_univ v).mpr (huni v)]
    have he := Finset.sum_erase_add (Finset.univ : Finset V) f (Finset.mem_univ v)
    rw [← he]
    have hthree : (3 : ZMod 2) = 1 := by decide
    change _ = (3 : ZMod 2) * f v - _
    rw [hthree,one_mul]
    rw [CharTwo.sub_eq_add,add_comm]
  have h1 : Module.finrank (ZMod 2) T.range ≤ 1 := by
    have h' := Submodule.finrank_mono hconst
    rwa [LinearMap.finrank_range_of_inj (show Function.Injective (constLinear (V := V) (ZMod 2)) from fun _ _ h => congrFun h r),Module.finrank_self] at h'
  omega

end Sandpile


/-! Edge-transitive high-degree case -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {F : Type*} [Field F]

set_option maxHeartbeats 2000000 in
lemma lap_twins (u v : V) (ht : ∀ w, G.Adj u w ↔ G.Adj v w)
    (hd : (G.degree u : F) = 0) (hd' : (G.degree v : F) = 0) :
    G.lapMatrix F *ᵥ (delta u - delta v) = 0 := by
  funext w
  rw [G.lapMatrix_mulVec_apply]
  simp only [Pi.sub_apply,Finset.sum_sub_distrib, delta,Finset.sum_ite_eq']
  have hmem : u ∈ G.neighborFinset w ↔ v ∈ G.neighborFinset w := by
    simp only [SimpleGraph.mem_neighborFinset]
    rw [G.adj_comm w u,G.adj_comm w v]
    exact ht w
  have he : (if u ∈ G.neighborFinset w then (1 : F) else 0) = if v ∈ G.neighborFinset w then 1 else 0 := by simp [hmem]
  rw [he,sub_self,sub_zero]
  by_cases hwu : w = u
  · subst w; simp [hd]
  · by_cases hwv : w = v
    · subst w; simp [hd']
    · simp [hwu,hwv]

set_option maxHeartbeats 2000000 in
lemma harmonic_three (r u v w : V) (hru : r ≠ u) (hrv : r ≠ v) (hrw : r ≠ w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : G.lapMatrix F *ᵥ (delta u - delta w) = 0)
    (hv : G.lapMatrix F *ᵥ (delta v - delta w) = 0) :
    3 ≤ Module.finrank F (Harmonic G F) := by
  let U : Harmonic G F := ⟨delta u - delta w, hu⟩
  let W : Harmonic G F := ⟨delta v - delta w, hv⟩
  let C : Harmonic G F := ⟨fun _ => 1,G.lapMatrix_mulVec_const_eq_zero⟩
  let P : F × F × F →ₗ[F] Harmonic G F := {
    toFun := fun x => x.1 • C + x.2.1 • U + x.2.2 • W
    map_add' := by intro x y; simp [add_smul]; abel
    map_smul' := by intro a x; simp [smul_add,mul_smul] }
  have hp : Function.Injective P := by
    intro x y h
    have he := congrArg Subtype.val h
    have hval (z : V) : x.1 + x.2.1 * (delta u z - delta w z) + x.2.2 * (delta v z - delta w z) =
        y.1 + y.2.1 * (delta u z - delta w z) + y.2.2 * (delta v z - delta w z) := by
      simpa [P,C,U,W] using congrFun he z
    have h1 := hval r
    simp [delta,hru,hrv,hrw] at h1
    have h2 := hval u
    simp [delta,huv,huw,h1] at h2
    have h3 := hval v
    simp [delta,huv.symm,hvw,h1] at h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hdim := LinearMap.finrank_le_finrank_of_injective hp
  simpa using hdim

set_option maxHeartbeats 2000000 in
lemma noncyclic_et_three_nonvt (hG : G.Connected)
    (hET : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = f)
    (hnVT : ¬ ∀ u v, orbit G u v) (hd : ∀ v, 3 ≤ G.degree v) : ¬ IsAddCyclic (K G) := by
  intro hcyc
  have hcut := min_cut_three G hG (Or.inr hET) hd
  have hc := iso_commute G hG hcut hcyc
  obtain ⟨r⟩ := hG.nonempty
  have hcard : 2 < (G.neighborFinset r).card := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hd r
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := Finset.two_lt_card.mp hcard
  have hur := (G.mem_neighborFinset _ _).mp hu
  have hvr := (G.mem_neighborFinset _ _).mp hv
  have hwr := (G.mem_neighborFinset _ _).mp hw
  have htuw := et_twin_neighbors G hG hET hnVT hc hur.symm hwr.symm
  have htvw := et_twin_neighbors G hG hET hnVT hc hvr.symm hwr.symm
  have heuw : G.degree u = G.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp only [SimpleGraph.mem_neighborFinset]
    exact htuw x
  have hevw : G.degree v = G.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp only [SimpleGraph.mem_neighborFinset]
    exact htvw x
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show G.degree w ≠ 1 from by have := hd w; omega)
  letI : Fact p.Prime := ⟨hp⟩
  have hz : (G.degree w : ZMod p) = 0 := by exact (ZMod.natCast_eq_zero_iff _ _).mpr hpd
  have hU := lap_twins (F := ZMod p) G u w htuw (by rw [heuw];exact hz) hz
  have hV := lap_twins (F := ZMod p) G v w htvw (by rw [hevw];exact hz) hz
  have hh := harmonic_three G r u v w hur.ne hvr.ne hwr.ne huv huw hvw hU hV
  have hh' := harmonic_rank_le_two (F := ZMod p) G hG r hcyc
  omega

end Sandpile


/-! Small degree and cycle-count bound -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def OneCycle : Prop := ∀ (u v : V) (c : G.Walk u u) (d : G.Walk v v), c.IsCycle → d.IsCycle →
    ∀ e : Sym2 V, e ∈ c.edges ↔ e ∈ d.edges

lemma delete_cycle_edge_tree (hG : G.Connected) (hcard : G.edgeFinset.card ≤ Fintype.card V)
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ c.edges) :
    (G.deleteEdges {e}).IsTree := by
  classical
  have hem := c.edges_subset_edgeSet he
  have hnb : ¬ G.IsBridge e := fun hb => ((SimpleGraph.isBridge_iff_forall_cycle_notMem hem).mp hb c hc) he
  obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
  have hcon := hG.connected_delete_edge_of_not_isBridge hnb
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hcon,?_⟩
  have hle := hcon.card_vert_le_card_edgeSet_add_one
  have heq : Nat.card (G.deleteEdges {s(a,b)}).edgeSet = G.edgeFinset.card - 1 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    have hfs : (G.deleteEdges {s(a,b)}).edgeFinset = G.edgeFinset.erase s(a,b) := by
      ext z
      simp [SimpleGraph.edgeSet_deleteEdges,and_comm]
    rw [hfs,Finset.card_erase_of_mem (by simpa using hem)]

  change Nat.card (G.deleteEdges {s(a,b)}).edgeSet + 1 = Nat.card V
  rw [heq,Nat.card_eq_fintype_card] at hle ⊢
  have hp : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(a,b),by simpa using hem⟩
  omega

lemma at_most_one_of_card (hG : G.Connected) (hcard : G.edgeFinset.card ≤ Fintype.card V) : OneCycle G := by
  intro u v c d hc hd e
  have hd' (u v : V) (c : G.Walk u u) (d : G.Walk v v) (hc : c.IsCycle) (hd : d.IsCycle) (he : e ∈ c.edges) : e ∈ d.edges := by
    by_contra hn
    have ht := delete_cycle_edge_tree G hG hcard c hc he
    have he' : ∀ f ∈ d.edges, f ∉ ({e} : Set (Sym2 V)) := by intro f hf; simp; intro h; exact hn (h ▸ hf)
    exact ht.isAcyclic (d.toDeleteEdges {e} he') (hd.toDeleteEdges G _ he')
  exact ⟨hd' u v c d hc hd, hd' v u d c hd hc⟩

lemma one_cycle_degree_two (hG : G.Connected) (hd : ∀ v, G.degree v ≤ 2) : OneCycle G := by
  apply at_most_one_of_card G hG
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (f := fun v => G.degree v) (g := fun _ => 2) (fun v _ => hd v)
  rw [G.sum_degrees_eq_twice_card_edges] at h
  simp at h
  omega

end Sandpile


/-! Bipartite counting -/
open scoped BigOperators
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma et_bipart_finite (hG : G.Connected)
    (hET : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = f)
    (hnVT : ¬ ∀ x y : V, orbit G x y) {u v : V} (huv : G.Adj u v) :
    ∃ S T : Finset V, S ∪ T = Finset.univ ∧ Disjoint S T ∧ u ∈ S ∧ v ∈ T ∧
      G.IsBipartiteWith (↑S : Set V) (↑T : Set V) ∧
      (∀ x ∈ S, G.degree x = G.degree u) ∧ (∀ x ∈ T, G.degree x = G.degree v) := by
  classical
  let S := Finset.univ.filter (orbit G u)
  let T := Finset.univ.filter (orbit G v)
  obtain ⟨hcov,hdis,hop⟩ := et_nonvt_bipartition G hG hET hnVT huv
  have hU : S ∪ T = Finset.univ := Finset.eq_univ_of_forall fun x => by simpa [S,T] using hcov x
  have hD : Disjoint S T := Finset.disjoint_left.mpr fun x hx hx' => hdis x ⟨by simpa [S] using hx,by simpa [T] using hx'⟩
  refine ⟨S,T,hU,hD,by simpa [S] using orbit_refl G u,by simpa [T] using orbit_refl G v,?_,?_,?_⟩
  · constructor
    · exact Finset.disjoint_coe.mpr hD
    · intro x y hxy
      simp only [Finset.mem_coe,S,T,Finset.mem_filter,Finset.mem_univ,true_and]
      rcases hcov x with hxs | hxt
      · exact Or.inl ⟨hxs,(hop x y hxy).mp hxs⟩
      · exact Or.inr ⟨hxt,(hop y x hxy.symm).mpr hxt⟩
  · intro x hx
    obtain ⟨φ,hφ⟩ : orbit G u x := by simpa [S] using hx
    exact (congrArg (fun w : V => G.degree w) hφ.symm).trans (φ.degree_eq u)
  · intro x hx
    obtain ⟨φ,hφ⟩ : orbit G v x := by simpa [T] using hx
    exact (congrArg (fun w : V => G.degree w) hφ.symm).trans (φ.degree_eq v)

lemma bipart_count (S T : Finset V) (hU : S ∪ T = Finset.univ) (hD : Disjoint S T)
    (hB : G.IsBipartiteWith (↑S : Set V) (↑T : Set V)) (a b : ℕ)
    (ha : ∀ x ∈ S, G.degree x = a) (hb : ∀ x ∈ T, G.degree x = b) :
    G.edgeFinset.card = S.card * a ∧ G.edgeFinset.card = T.card * b ∧ Fintype.card V = S.card + T.card := by
  refine ⟨?_,?_,?_⟩
  · rw [← G.isBipartiteWith_sum_degrees_eq_card_edges hB, Finset.sum_const_nat ha]
  · rw [← G.isBipartiteWith_sum_degrees_eq_card_edges' hB, Finset.sum_const_nat hb]
  · rw [← Finset.card_union_of_disjoint hD,hU,Finset.card_univ]

end Sandpile


/-! Low-degree edge-transitive case -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

set_option maxHeartbeats 2000000 in
noncomputable def extendByZero (S : Finset V) (F : Type*) [Field F] : (S → F) →ₗ[F] (V → F) where
  toFun f v := if hv : v ∈ S then f ⟨v,hv⟩ else 0
  map_add' f g := by funext v; by_cases hv : v ∈ S <;> simp [hv]
  map_smul' c f := by funext v; by_cases hv : v ∈ S <;> simp [hv]

set_option maxHeartbeats 2000000 in
@[simp] lemma extend_mem (S : Finset V) {F : Type*} [Field F] (f : S → F) (v : S) :
    extendByZero S F f v = f v := by simp [extendByZero]

set_option maxHeartbeats 2000000 in
@[simp] lemma extend_notmem (S : Finset V) {F : Type*} [Field F] (f : S → F) (v : V) (hv : v ∉ S) :
    extendByZero S F f v = 0 := by simp [extendByZero,hv]

set_option maxHeartbeats 2000000 in
noncomputable def restrictFin (T : Finset V) (F : Type*) [Field F] : (V → F) →ₗ[F] (T → F) where
  toFun f t := f t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 2000000 in
lemma two_side_noncyclic (hG : G.Connected) (S T : Finset V) (hU : S ∪ T = Finset.univ)
    (hD : Disjoint S T) (hB : G.IsBipartiteWith (↑S : Set V) (↑T : Set V))
    (hS : ∀ x ∈ S, G.degree x = 2) (ht : T.Nonempty) (hc : T.card < S.card) :
    ¬ IsAddCyclic (K G) := by
  classical
  intro hcyc
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let F := ZMod 2
  let A := (G.lapMatrix F).mulVecLin
  let E := extendByZero S F
  let B := (restrictFin T F).comp (A.comp E)
  have hlocal (f : S → F) (x : V) (hx : x ∈ S) : (A (E f)) x = 0 := by
    change (G.lapMatrix F *ᵥ (E f)) x = 0
    rw [G.lapMatrix_mulVec_apply,hS x hx]
    have h2 : (2 : F) = 0 := by decide
    change (2 : F) * E f x - _ = 0
    rw [h2,zero_mul]
    have hsum : ∑ y ∈ G.neighborFinset x, E f y = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      have hyT : y ∈ T := hB.mem_of_mem_adj hx ((G.mem_neighborFinset x y).mp hy)
      exact extend_notmem S f y (fun hyS => Finset.disjoint_left.mp hD hyS hyT)
    rw [hsum,sub_self]
  have hsum (f : S → F) : (sumLinear F) (B f) = 0 := by
    rw [sumLinear_apply]
    change (∑ t : T, A (E f) t) = 0
    rw [Finset.univ_eq_attach,Finset.sum_attach]
    have h := sum_lap_zero G (E f)
    change (∑ v : V, A (E f) v) = 0 at h
    rw [← hU,Finset.sum_union hD] at h
    have hz : (∑ x ∈ S, A (E f) x) = 0 := Finset.sum_eq_zero (hlocal f)
    rw [hz,zero_add] at h
    exact h
  obtain ⟨r,hr⟩ := ht
  let t : T := ⟨r,hr⟩
  let C := sumLinear (V := T) F
  have hle : B.range ≤ C.ker := by
    rintro _ ⟨f,rfl⟩
    exact hsum f
  have hsurj : Function.Surjective C := by
    intro c
    refine ⟨c • delta t,?_⟩
    change sumLinear F (c • delta t) = c
    rw [sumLinear_apply]
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum, sum_delta,mul_one]
  have hdimC := C.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self,Module.finrank_pi, Fintype.card_coe] at hdimC
  have hdimB := B.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_coe] at hdimB
  have hmono := Submodule.finrank_mono hle
  have hker : 2 ≤ Module.finrank F B.ker := by omega
  let J : B.ker →ₗ[F] Harmonic G F := {
    toFun := fun f => ⟨E f.val, by
      change A (E f.val) = 0
      funext x
      have hx : x ∈ S ∨ x ∈ T := by simpa [← hU] using (Finset.mem_univ x : x ∈ (Finset.univ : Finset V))
      rcases hx with hx | hx
      · exact hlocal _ _ hx
      · have h := congrFun (LinearMap.mem_ker.mp f.property) ⟨x,hx⟩
        exact h⟩
    map_add' := by intro x y; apply Subtype.ext; exact E.map_add _ _
    map_smul' := by intro c x; apply Subtype.ext; exact E.map_smul _ _ }
  let oneH : Harmonic G F := ⟨fun _ => 1,G.lapMatrix_mulVec_const_eq_zero⟩
  let P : F × B.ker →ₗ[F] Harmonic G F := {
    toFun := fun x => x.1 • oneH + J x.2
    map_add' := by intro x y; simp [add_smul]; abel
    map_smul' := by intro c x; simp [smul_add,mul_smul] }
  have hPinj : Function.Injective P := by
    intro x y he
    have heq := congrArg Subtype.val he
    have heq' (v : V) : x.1 + E x.2.val v = y.1 + E y.2.val v := by simpa [P,J,oneH] using congrFun heq v
    have hr' : r ∉ S := fun h => Finset.disjoint_left.mp hD h hr
    have h1 := heq' r
    simp [E,extend_notmem S _ r hr'] at h1
    have h2 : x.2 = y.2 := by
      apply Subtype.ext
      funext v
      have hv := heq' v
      rw [h1] at hv
      have hh := add_left_cancel hv
      simpa [E] using hh
    exact Prod.ext h1 h2
  have hp := LinearMap.finrank_le_finrank_of_injective hPinj
  rw [Module.finrank_prod,Module.finrank_self] at hp
  have hbound := harmonic_rank_le_two (F := F) G hG r hcyc
  omega

set_option maxHeartbeats 2000000 in
lemma et_low_case (hG : G.Connected)
    (hET : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = f)
    (hnVT : ¬ ∀ u v, orbit G u v) (hcyc : IsAddCyclic (K G))
    (u : V) (hu : G.degree u ≤ 2) : OneCycle G := by
  classical
  by_cases hSmall : ∀ x, G.degree x ≤ 2
  · exact one_cycle_degree_two G hG hSmall
  push_neg at hSmall
  obtain ⟨w,hw⟩ := hSmall
  have hne : u ≠ w := by rintro rfl; omega
  have hup : 0 < G.degree u := (hG u w).degree_pos_left hne
  obtain ⟨v,hv⟩ := G.degree_pos_iff_nonempty.mp hup
  change G.Adj u v at hv
  obtain ⟨S,T,hU,hD,huS,hvT,hB,ha,hb⟩ := et_bipart_finite G hG hET hnVT hv
  have hcard := bipart_count G S T hU hD hB _ _ ha hb
  have hhigh : 3 ≤ G.degree v := by
    have hw' : w ∈ S ∨ w ∈ T := by rw [← Finset.mem_union,hU]; exact Finset.mem_univ _
    rcases hw' with h | h
    · have := ha _ h; omega
    · have := hb _ h; omega
  by_cases hu1 : G.degree u = 1
  · apply at_most_one_of_card G hG
    rw [hcard.1,hu1,mul_one,hcard.2.2]
    omega
  have hu2 : G.degree u = 2 := by omega
  have hT2 : 2 ≤ T.card := by
    have hsub : G.neighborFinset u ⊆ T := by
      intro x hx
      exact hB.mem_of_mem_adj huS ((G.mem_neighborFinset u x).mp hx)
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree,hu2] at hle
    exact hle
  have hST : T.card < S.card := by
    have h1 := hcard.1
    have h2 := hcard.2.1
    rw [hu2] at h1
    have h3 : 3 * T.card ≤ T.card * G.degree v := by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ hhigh
    omega
  exact False.elim (two_side_noncyclic G hG S T hU hD hB (fun x hx => (ha x hx).trans hu2) ⟨v,hvT⟩ hST hcyc)

set_option maxHeartbeats 2000000 in
lemma symmetric_cyclic_onecycle (hG : G.Connected)
    (hSym : (∀ u v : V, ∃ φ : G ≃g G, φ u = v) ∨
      (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = f))
    (hcyc : IsAddCyclic (K G)) : OneCycle G := by
  classical
  obtain ⟨r⟩ := hG.nonempty
  by_cases hVT : ∀ u v, orbit G u v
  · by_cases hh : ∀ u, 3 ≤ G.degree u
    · exact False.elim (noncyclic_vt_three G hG r hVT hh hcyc)
    · push_neg at hh
      obtain ⟨a,ha⟩ := hh
      apply one_cycle_degree_two G hG
      intro x
      obtain ⟨φ,hφ⟩ := hVT a x
      have he := (congrArg (fun w : V => G.degree w) hφ.symm).trans (φ.degree_eq a)
      omega
  have hET := hSym.resolve_left hVT
  by_cases hh : ∀ u, 3 ≤ G.degree u
  · exact False.elim (noncyclic_et_three_nonvt G hG hET hVT hh hcyc)
  · push_neg at hh
    obtain ⟨u,hu⟩ := hh
    exact et_low_case G hG hET hVT hcyc u (by omega)

end Sandpile


/-! Tree and bridge cuts -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

set_option maxHeartbeats 2000000 in
lemma bridge_cut_delta {u v : V} (huv : G.Adj u v) (hb : G.IsBridge s(u,v)) :
    ∃ f : V → ℤ, G.lapMatrix ℤ *ᵥ f = delta u - delta v := by
  classical
  let H := G.deleteEdges {s(u,v)}
  let S : Set V := {x | H.Reachable u x}
  let f : V → ℤ := fun x => if x ∈ S then 1 else 0
  refine ⟨f,?_⟩
  have hu : u ∈ S := SimpleGraph.Reachable.refl u
  have hv : v ∉ S := SimpleGraph.isBridge_iff.mp hb
  have he (x y : V) (hxy : G.Adj x y) (hne : s(x,y) ≠ s(u,v)) : x ∈ S ↔ y ∈ S := by
    have hh : H.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy,by simpa using hne⟩
    exact ⟨fun hx => hx.trans hh.reachable, fun hy => hy.trans hh.symm.reachable⟩
  funext x
  rw [lap_apply G]
  have hterm (y : V) : (if G.Adj x y then f x - f y else 0) =
      ((if x = u ∧ y = v then 1 else 0) - (if x = v ∧ y = u then 1 else 0) : ℤ) := by
    by_cases hxy : G.Adj x y
    · by_cases hsame : s(x,y) = s(u,v)
      · have hcases : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by simpa [Sym2.mk_eq_mk_iff] using hsame
        rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [f,hu,hv,huv,huv.symm,huv.ne,huv.ne.symm]
      · have hn1 : ¬ (x = u ∧ y = v) := fun h => hsame (by rw [h.1,h.2])
        have hn2 : ¬ (x = v ∧ y = u) := fun h => hsame (by rw [h.1,h.2,Sym2.eq_swap])
        simp [hxy,hn1,hn2,f,he x y hxy hsame]
    · have hn1 : ¬ (x = u ∧ y = v) := fun h => hxy (h.1.symm ▸ h.2.symm ▸ huv)
      have hn2 : ¬ (x = v ∧ y = u) := fun h => hxy (h.1.symm ▸ h.2.symm ▸ huv.symm)
      simp [hxy,hn1,hn2]
  simp_rw [hterm,Finset.sum_sub_distrib]
  have hsum (a b : V) : (∑ y : V, if x = a ∧ y = b then 1 else 0 : ℤ) = delta a x := by
    by_cases h : x = a <;> simp [delta,h]
  rw [hsum,hsum]
  rfl

set_option maxHeartbeats 2000000 in
lemma lap_delete_edge {u v : V} (huv : G.Adj u v) (f : V → ℤ) :
    G.lapMatrix ℤ *ᵥ f = (G.deleteEdges {s(u,v)}).lapMatrix ℤ *ᵥ f +
      (f u - f v) • (delta u - delta v) := by
  classical
  funext x
  rw [lap_apply G]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,zsmul_eq_mul]
  rw [lap_apply (G.deleteEdges {s(u,v)})]
  have hterm (y : V) : (if G.Adj x y then f x - f y else 0) =
      (if (G.deleteEdges {s(u,v)}).Adj x y then f x - f y else 0) +
      (if x = u ∧ y = v then f u - f v else 0) - (if x = v ∧ y = u then f u - f v else 0) := by
    by_cases hxy : G.Adj x y
    · by_cases hsame : s(x,y) = s(u,v)
      · have hcases : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by simpa [Sym2.mk_eq_mk_iff] using hsame
        rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [SimpleGraph.deleteEdges_adj,huv,huv.symm,huv.ne,huv.ne.symm,Sym2.eq_swap] <;> ring
      · have hn1 : ¬ (x = u ∧ y = v) := fun h => hsame (by rw [h.1,h.2])
        have hn2 : ¬ (x = v ∧ y = u) := fun h => hsame (by rw [h.1,h.2,Sym2.eq_swap])
        simp [SimpleGraph.deleteEdges_adj,hxy,hsame,hn1,hn2]
    · have hn1 : ¬ (x = u ∧ y = v) := fun h => hxy (h.1.symm ▸ h.2.symm ▸ huv)
      have hn2 : ¬ (x = v ∧ y = u) := fun h => hxy (h.1.symm ▸ h.2.symm ▸ huv.symm)
      simp [SimpleGraph.deleteEdges_adj,hxy,hn1,hn2]
  simp_rw [hterm,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hsum (a b : V) : (∑ y : V, if x = a ∧ y = b then f u - f v else 0) = (f u - f v) * delta a x := by
    by_cases h : x = a <;> simp [delta,h]
  rw [hsum,hsum]
  change _ = (∑ y : V, if (G.deleteEdges {s(u,v)}).Adj x y then f x - f y else 0) + (f u - f v) * (delta u x - delta v x)
  ring

set_option maxHeartbeats 2000000 in
lemma delete_onecycle_tree (hG : G.Connected) (hOne : OneCycle G)
    {u v : V} (huv : G.Adj u v) {w : V} (c : G.Walk w w) (hc : c.IsCycle)
    (he : s(u,v) ∈ c.edges) : (G.deleteEdges {s(u,v)}).IsTree := by
  classical
  have hnb : ¬ G.IsBridge s(u,v) := fun hb => ((SimpleGraph.isBridge_iff_forall_cycle_notMem (by simpa using huv)).mp hb c hc) he
  refine ⟨hG.connected_delete_edge_of_not_isBridge hnb,?_⟩
  intro x p hp
  let pp := p.mapLe (G.deleteEdges_le ({s(u,v)} : Set (Sym2 V)))
  have hpp : pp.IsCycle := hp.mapLe _
  have he' : s(u,v) ∈ pp.edges := (hOne w x c pp hc hpp _).mp he
  have hem := pp.edges_subset_edgeSet he'
  have hDel : s(u,v) ∈ (G.deleteEdges {s(u,v)}).edgeSet := by
    have he'' : s(u,v) ∈ p.edges := by simpa [pp] using he'
    exact p.edges_subset_edgeSet he''
  simpa [SimpleGraph.edgeSet_deleteEdges] using hDel

end Sandpile


/-! Cyclicity of at-most-one-cycle graphs -/
open scoped BigOperators
open Matrix
namespace Sandpile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

set_option maxHeartbeats 2000000 in
lemma diff_self (hG : G.Connected) (u : V) : diff G hG u u = 0 := by
  apply Subtype.ext
  simp [diff_val]

set_option maxHeartbeats 2000000 in
lemma diff_telescoping (hG : G.Connected) (u v w : V) :
    diff G hG u v + diff G hG v w = diff G hG u w := by
  apply Subtype.ext
  change q G (delta u - delta v) + q G (delta v - delta w) = q G (delta u - delta w)
  rw [← map_add]
  congr 1
  abel

set_option maxHeartbeats 2000000 in
lemma cyclic_of_edge_generator (hG : G.Connected) (r : V) (H : SimpleGraph V)
    (hH : H.Connected) (g : K G)
    (hgen : ∀ u v : V, H.Adj u v → ∃ n : ℤ, n • g = diff G hG u v) : IsAddCyclic (K G) := by
  classical
  have hwalk (u v : V) (p : H.Walk u v) : ∃ n : ℤ, n • g = diff G hG u v := by
    induction p with
    | nil => exact ⟨0,by simp [diff_self G hG]⟩
    | @cons x y z hadj p ih =>
      obtain ⟨m,hm⟩ := hgen x y hadj
      obtain ⟨n,hn⟩ := ih
      exact ⟨m+n,by rw [add_zsmul,hm,hn,diff_telescoping G hG]⟩
  have hall (v : V) : ∃ n : ℤ, n • g = diff G hG v r := by
    obtain ⟨p⟩ := hH v r
    exact hwalk v r p
  choose k hk using hall
  refine ⟨⟨g,?_⟩⟩
  intro x
  obtain ⟨D,hD⟩ := Submodule.Quotient.mk_surjective _ (x : Q G)
  have hD' : q G D = x := hD
  have h0 : ∑ v, D v = 0 := by
    have h := torsion_degreeQ_zero G x
    rw [← hD',degreeQ_q] at h
    exact h
  have he : (∑ v : V, D v • (delta v - delta r : V → ℤ)) = D := by
    funext w
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,zsmul_eq_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h0,zero_mul,sub_zero]
    simp [delta,h0]
  have hx : ∑ v : V, D v • diff G hG v r = x := by
    apply Subtype.ext
    change (K G).subtype (∑ v : V, D v • diff G hG v r) = x.val
    rw [map_sum]
    simp only [map_zsmul]
    change (∑ v : V, D v • q G (delta v - delta r)) = x.val
    simp_rw [← map_zsmul]
    rw [← map_sum,he,hD']
  refine ⟨∑ v, D v * k v,?_⟩
  simp_rw [Finset.sum_smul,← smul_smul,hk,hx]

set_option maxHeartbeats 2000000 in
lemma cyclic_of_onecycle (hG : G.Connected) (hOne : OneCycle G) : IsAddCyclic (K G) := by
  classical
  obtain ⟨r⟩ := hG.nonempty
  by_cases hA : G.IsAcyclic
  · apply cyclic_of_edge_generator G hG r G hG 0
    intro a b hab
    have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hA hab
    obtain ⟨f,hf⟩ := bridge_cut_delta G hab hb
    refine ⟨0,?_⟩
    apply Subtype.ext
    change (0 : Q G) = q G (delta a - delta b)
    rw [← hf,q_lap]
  have hh : ∃ w : V, ∃ c : G.Walk w w, c.IsCycle := by
    by_contra! h
    apply hA
    intro v c hc
    exact h v c hc
  obtain ⟨w,c,hc⟩ := hh
  cases c with
  | nil => exact False.elim (hc.not_nil (by simp))
  | @cons _ b _ hab p =>
    let H := G.deleteEdges {s(w,b)}
    have ht : H.IsTree := delete_onecycle_tree G hG hOne hab _ hc (by simp)
    let g := diff G hG w b
    apply cyclic_of_edge_generator G hG r H ht.connected g
    intro u v huv
    have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic huv
    obtain ⟨f,hf⟩ := bridge_cut_delta H huv hb
    have he := lap_delete_edge G hab f
    change G.lapMatrix ℤ *ᵥ f = H.lapMatrix ℤ *ᵥ f + (f w - f b) • (delta w - delta b) at he
    rw [hf] at he
    have hq := congrArg (q G) he
    rw [q_lap,map_add,map_zsmul] at hq
    refine ⟨-(f w - f b),?_⟩
    apply Subtype.ext
    change (-(f w - f b)) • q G (delta w - delta b) = q G (delta u - delta v)
    rw [neg_zsmul]
    exact (eq_neg_of_add_eq_zero_left hq.symm).symm

end Sandpile

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_gillibert_cyclic_sandpile.main := by
  intro V instF instD G instAdj hG hSym
  change IsAddCyclic (Sandpile.K G) ↔ Sandpile.OneCycle G
  exact ⟨Sandpile.symmetric_cyclic_onecycle G hG hSym, Sandpile.cyclic_of_onecycle G hG⟩
