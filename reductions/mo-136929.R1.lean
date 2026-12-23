import OMAStatements.S_mo_136929

/-!
McKay's bound for cubic graphs, via the pointwise stabilizer of a vertex
and its three neighbors. The first hypothesis is uniform over all roots.
The second concerns vertex-transitive graphs. The third gives published
bounds for edge-transitive, vertex-intransitive cubic graphs.

Write m for the size of a vertex orbit. A distinguished neighbor cuts the
factor from the local action from at most six to at most two. If 3m > 2n,
counting a directed-pair orbit from both endpoints forces a neighboring
orbit to have size m/3. A third orbit is small. If the two exhaust the
vertices, then 4 divides n and the integrality of the binary logarithm
of the kernel gives the strict inequality.

The H1 estimate is sharp at order 18. A route to H1 uses the action of
the closed-star stabilizer on ordered pairs of adjacent vertices.
Give each edge the binary logarithm of its ordered-pair orbit size.
A maximum-weight spanning tree bounds the logarithm of the group order
by the sum of the numbers of nonisolated components at positive integral
weight thresholds. A component at a threshold has at least three
degree-two boundary vertices. The remaining counting problem is to
charge four vertices per component across all thresholds, with two
vertices left over. This threshold argument is a proof plan for H1.

Source: Brendan McKay, MathOverflow 136929. The use of the underlying
permutation to establish finiteness also appears in the project's
LovaszConjecture.lovasz_conjecture.R1 reduction.
-/

namespace OMA.R_mo_136929_R1

open SimpleGraph MulAction OMA.S_mo_136929

/-- Sharp bound for the kernel of the local action at a vertex. -/
def H1 : Prop := ∀ (n : ℕ), 16 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G → ∀ v : Fin n,
      4 * Nat.card (fixingSubgroup (stabilizer (G ≃g G) v) (G.neighborSet v)) ^ 4 ≤ 2 ^ n

/-- Vertex-transitive case, in terms of the stabilizer of one vertex.
See Potočnik, Spiga and Verret (arXiv:1010.2546) and McKay's finite check. -/
def H2 : Prop := ∀ (n : ℕ), 16 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G →
    (∀ x y : Fin n, y ∈ orbit (G ≃g G) x) →
      ∃ v : Fin n, (Nat.card (stabilizer (G ≃g G) v) : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 4)

/-- A semisymmetric cubic graph has at least 54 vertices and a vertex
stabilizer of order at most 384. The two bounds come from Malnič,
Marušič, Potočnik and Wang and Goldschmidt, respectively. -/
def H3 : Prop := ∀ (n : ℕ), 16 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G →
    (¬ ∀ x y : Fin n, y ∈ orbit (G ≃g G) x) →
    (∀ a b c d : Fin n, G.Adj a b → G.Adj c d → ∃ g : G ≃g G,
      (g a = c ∧ g b = d) ∨ (g a = d ∧ g b = c)) →
      54 ≤ n ∧ ∃ v : Fin n, Nat.card (stabilizer (G ≃g G) v) ≤ 384

section Counting

private theorem count_orbit {A X : Type*} [Group A] [MulAction A X] (x : X) :
    Nat.card A = (orbit A x).ncard * Nat.card (stabilizer A x) := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup A x).symm

/-- Restriction to an invariant set, followed by the first isomorphism theorem. -/
private theorem count_restriction {A X : Type*} [Group A] [MulAction A X] [Finite X]
    (s : Set X) (hs : ∀ (g : A) (x : X), x ∈ s → g • x ∈ s) :
    Nat.card A ≤ s.ncard.factorial * Nat.card (fixingSubgroup A s) := by
  classical
  let T : SubMulAction A X := ⟨s, fun g _ h => hs g _ h⟩
  let φ := MulAction.toPermHom A T
  have hker : φ.ker = fixingSubgroup A s := by
    ext g
    rw [MonoidHom.mem_ker, mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      exact congrArg Subtype.val (DFunLike.congr_fun h (⟨x, hx⟩ : T))
    · intro h
      apply Equiv.ext
      intro x
      exact Subtype.ext (h x x.property)
  have hr : Nat.card φ.range ≤ (Nat.card T).factorial := by
    rw [← Nat.card_perm]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  have ht : Nat.card T = s.ncard := Nat.card_coe_set_eq s
  rw [φ.ker.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hker]
  exact Nat.mul_le_mul_right _ (hr.trans_eq (by rw [ht]))

private theorem neighbor_invariant {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (g : stabilizer (G ≃g G) v) (x : Fin n) (hx : x ∈ G.neighborSet v) :
    g • x ∈ G.neighborSet v := by
  change G.Adj v (g.val x)
  have hg : g.val v = v := g.property
  simpa only [hg] using (g.val.map_rel_iff.mpr hx : G.Adj (g.val v) (g.val x))

private theorem local_six {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (v : Fin n) :
    Nat.card (stabilizer (G ≃g G) v) ≤
      6 * Nat.card (fixingSubgroup (stabilizer (G ≃g G) v) (G.neighborSet v)) := by
  have h := count_restriction _ (neighbor_invariant G v)
  have hcard : (G.neighborSet v).ncard = 3 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree, hc v]
  simpa [hcard, Nat.factorial] using h

private theorem local_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (v w : Fin n) (hw : G.Adj v w)
    (hfix : ∀ g : stabilizer (G ≃g G) v, g • w = w) :
    Nat.card (stabilizer (G ≃g G) v) ≤
      2 * Nat.card (fixingSubgroup (stabilizer (G ≃g G) v) (G.neighborSet v)) := by
  let S := G.neighborSet v \ {w}
  have hinv (g : stabilizer (G ≃g G) v) (x : Fin n) (hx : x ∈ S) : g • x ∈ S := by
    refine ⟨neighbor_invariant G v g x hx.1, ?_⟩
    change g • x ≠ w
    rw [← hfix g]
    exact fun h => hx.2 (smul_left_cancel _ h)
  have hker : fixingSubgroup (stabilizer (G ≃g G) v) S =
      fixingSubgroup (stabilizer (G ≃g G) v) (G.neighborSet v) := by
    ext g
    simp only [mem_fixingSubgroup_iff]
    refine ⟨fun h y hy => ?_, fun h y hy => h y hy.1⟩
    by_cases he : y = w
    · simpa [he] using hfix g
    · exact h y ⟨hy, he⟩
  have hcard : S.ncard = 2 := by
    rw [show S = G.neighborSet v \ {w} from rfl,
      Set.ncard_sdiff_singleton_of_mem (show w ∈ G.neighborSet v from hw),
      Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree, hc v]
  simpa [hcard, hker, Nat.factorial] using count_restriction S hinv

private theorem prefactor_bound {n k a : ℕ} (hn : 0 < n) (hk : 4*k+2 ≤ n)
    (hp : 3*a ≤ 4*n ∨ (4 ∣ n ∧ 2*a ≤ 3*n)) :
    (a : ℝ) * (2 : ℝ)^k < n * (2 : ℝ)^((n : ℝ)/4) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  rcases hp with h | ⟨hd,h⟩
  · have ha : (a : ℝ) ≤ (n : ℝ) * (4/3) := by
      have ha' : 3 * (a : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast h
      linarith
    have hs : (4 : ℝ)/3 < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have he : (2 : ℝ)^k * Real.sqrt 2 ≤ (2 : ℝ)^((n : ℝ)/4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hk' : 4*(k : ℝ)+2 ≤ n := by exact_mod_cast hk
      linarith
    calc
      _ ≤ ((n : ℝ) * (4/3)) * 2^k := mul_le_mul_of_nonneg_right ha hpow.le
      _ < (n : ℝ) * (2^k * Real.sqrt 2) := by
        rw [mul_comm ((2 : ℝ)^k) (Real.sqrt 2), ← mul_assoc]
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left he hn'.le
  · have ha : (a : ℝ) < (n : ℝ)*2 := by
      have h' : 2 * (a : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h
      linarith
    have hk' : 4 * (k+1) ≤ n := by omega
    have he : (2 : ℝ)^(k+1) ≤ (2 : ℝ)^((n : ℝ)/4) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : (k+1)*4 ≤ n))
    calc
      _ < ((n : ℝ)*2) * 2^k := mul_lt_mul_of_pos_right ha hpow
      _ = (n : ℝ) * 2^(k+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he hn'.le

private theorem aut_finite {V : Type*} [Finite V] (G : SimpleGraph V) : Finite (G ≃g G) :=
  Finite.of_injective (fun g : G ≃g G => g.toEquiv) fun _ _ h =>
    RelIso.ext fun x => congrArg (fun e : V ≃ V => e x) h

private theorem fixed_of_small_orbit {A X : Type*} [Group A] [MulAction A X] [Finite X]
    {p : ℕ} (hp : p.Prime) (hA : Nat.card A = p) {x : X}
    (hs : (orbit A x).ncard < p) (g : A) : g • x = x := by
  have hd : (orbit A x).ncard ∣ p := ⟨_, hA.symm.trans (count_orbit x)⟩
  have he := (Nat.dvd_prime hp).mp hd
  have h1 : (orbit A x).ncard ≤ 1 := by omega
  exact (Set.ncard_le_one (Set.toFinite _)).mp h1 _ ⟨g, rfl⟩ _ (mem_orbit_self x)

/-- An odd prime order subgroup fixing an adjacent pair fixes the other
two neighbors of either endpoint. Along walks this rules out odd primes
in the order of the closed-star stabilizer. -/
theorem star_stabilizer_card_eq_two_pow {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (hconn : G.Connected) (v : Fin n) :
    ∃ k : ℕ, Nat.card (fixingSubgroup (stabilizer (G ≃g G) v) (G.neighborSet v)) = 2 ^ k := by
  classical
  let : Finite (G ≃g G) := aut_finite G
  let K := fixingSubgroup (stabilizer (G ≃g G) v) (G.neighborSet v)
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (n := Nat.card K) Nat.card_pos.ne' ?_⟩
  intro p hp hd
  by_contra hne
  have hp2 : 2 < p := by have := hp.two_le; omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := K) p hd
  let C := Subgroup.zpowers g
  have hC : Nat.card C = p := (Nat.card_zpowers g).trans hg
  let F (x : Fin n) := ∀ f : C, f • x = x
  let S (x : Fin n) := F x ∧ ∀ y, G.Adj x y → F y
  have hv : S v := ⟨fun f => f.val.val.property,
    fun y hy f => (mem_fixingSubgroup_iff _).mp f.val.property y hy⟩
  have step {x y : Fin n} (ha : G.Adj x y) (hx : S x) : S y := by
    have hy := hx.2 y ha
    refine ⟨hy, ?_⟩
    intro z hz
    by_cases hxz : z = x
    · exact hxz ▸ hx.1
    apply fixed_of_small_orbit hp hC
    have hsub : orbit C z ⊆ G.neighborSet y \ {x} := by
      rintro _ ⟨f, rfl⟩
      have hf : G.Adj (f • y) (f • z) := f.val.val.val.map_rel_iff.mpr hz
      refine ⟨show G.Adj y (f • z) from (hy f) ▸ hf, ?_⟩
      change f • z ≠ x
      rw [← hx.1 f]
      exact fun h => hxz (smul_left_cancel _ h)
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_sdiff_singleton_of_mem (show x ∈ G.neighborSet y from ha.symm),
      ← Set.fintypeCard_eq_ncard (G.neighborSet y), G.card_neighborSet_eq_degree, hc y] at hcard
    omega
  have propagate {a b : Fin n} (walk : G.Walk a b) : S a → S b := by
    induction walk with
    | nil => exact id
    | cons ha _ ih => exact fun h => ih (step ha h)
  have hg1 : g = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    apply RelIso.ext
    intro x
    obtain ⟨walk⟩ := hconn.preconnected v x
    exact (propagate walk hv).1 ⟨g, Subgroup.mem_zpowers g⟩
  rw [hg1, orderOf_one] at hg
  omega

/-- Count a directed-pair orbit by either endpoint. -/
private theorem paired_suborbits {A X : Type*} [Group A] [Finite A] [MulAction A X]
    (x y : X) : (orbit A x).ncard * (orbit (stabilizer A x) y).ncard =
      (orbit A y).ncard * (orbit (stabilizer A y) x).ncard := by
  let e : stabilizer (stabilizer A x) y ≃ stabilizer (stabilizer A y) x :=
    { toFun := fun g => ⟨⟨g.val.val, g.property⟩, g.val.property⟩
      invFun := fun g => ⟨⟨g.val.val, g.property⟩, g.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := stabilizer (stabilizer A y) x))
  rw [mul_assoc, mul_assoc, ← Nat.card_congr e, ← count_orbit, ← count_orbit,
      Nat.card_congr e, ← count_orbit, ← count_orbit]

private theorem orbit_disjoint_of_not_mem {A X : Type*} [Group A] [MulAction A X]
    {x y : X} (h : y ∉ orbit A x) : Disjoint (orbit A x) (orbit A y) :=
  (orbit.eq_or_disjoint (G := A) x y).resolve_left fun e => h (e ▸ mem_orbit_self y)

private theorem orbit_neighbor_bounds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) {x y : Fin n} (h : G.Adj x y) :
    0 < (orbit (stabilizer (G ≃g G) x) y).ncard ∧
      (orbit (stabilizer (G ≃g G) x) y).ncard ≤ 3 := by
  refine ⟨(Set.ncard_pos (Set.toFinite _)).mpr (nonempty_orbit _), ?_⟩
  have hsub : orbit (stabilizer (G ≃g G) x) y ⊆ G.neighborSet x := by
    rintro _ ⟨g, rfl⟩
    exact neighbor_invariant G x g y h
  calc
    _ ≤ (G.neighborSet x).ncard := Set.ncard_le_ncard hsub
    _ = 3 := by rw [← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree, hc x]

/-- On three neighbors, moving each neighbor is enough for local
transitivity. One can then move between any pair of edges along a walk. -/
private theorem edge_transitive_of_moving_neighbors {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hc : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (hmov : ∀ x y : Fin n, G.Adj x y → ∃ g : stabilizer (G ≃g G) x, g • y ≠ y) :
    ∀ a b c d : Fin n, G.Adj a b → G.Adj c d → ∃ g : G ≃g G,
      (g a = c ∧ g b = d) ∨ (g a = d ∧ g b = c) := by
  have trans {x y z : Fin n} (hy : G.Adj x y) (hz : G.Adj x z) :
      z ∈ orbit (stabilizer (G ≃g G) x) y := by
    let B := stabilizer (G ≃g G) x
    have two {w} (hw : G.Adj x w) : 2 ≤ (orbit B w).ncard := by
      obtain ⟨g, hg⟩ := hmov x w hw
      by_contra! h
      exact hg ((Set.ncard_le_one (Set.toFinite _)).mp (by omega : (orbit B w).ncard ≤ 1)
        _ ⟨g, rfl⟩ _ (mem_orbit_self w))
    by_contra h
    have dj := orbit_disjoint_of_not_mem h
    have sub {w} (hw : G.Adj x w) : orbit B w ⊆ G.neighborSet x := by
      rintro _ ⟨g, rfl⟩
      exact neighbor_invariant G x g w hw
    have hsize := Set.ncard_le_ncard (Set.union_subset (sub hy) (sub hz))
    rw [Set.ncard_union_eq dj, ← Set.fintypeCard_eq_ncard (G.neighborSet x),
      G.card_neighborSet_eq_degree, hc x] at hsize
    change (orbit B y).ncard + (orbit B z).ncard ≤ 3 at hsize
    have := two hy
    have := two hz
    omega
  intro a b c d hab hcd
  let E (x y : Fin n) := ∃ g : G ≃g G,
    (g • a = x ∧ g • b = y) ∨ (g • a = y ∧ g • b = x)
  have flip {x y} : E x y → E y x := fun ⟨g, h⟩ => ⟨g, h.symm⟩
  have turn {x y z} (hy : G.Adj x y) (hz : G.Adj x z) : E x y → E x z := by
    obtain ⟨f, hf⟩ := trans hy hz
    have hfx : f.val • x = x := f.property
    change f.val • y = z at hf
    rintro ⟨g, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact ⟨f.val * g, Or.inl ⟨by rw [mul_smul, h₁, hfx], by rw [mul_smul, h₂, hf]⟩⟩
    · exact ⟨f.val * g, Or.inr ⟨by rw [mul_smul, h₁, hf], by rw [mul_smul, h₂, hfx]⟩⟩
  let P (x : Fin n) := ∀ y, G.Adj x y → E x y
  have ha : P a := fun _ h => turn hab h ⟨1, Or.inl ⟨one_smul _ _, one_smul _ _⟩⟩
  have along {u v : Fin n} (p : G.Walk u v) : P u → P v := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (fun _ h' => turn h.symm h' (flip (hu _ h)))
  obtain ⟨p⟩ := hconn.preconnected a c
  exact along p ha d hcd

private theorem crossing_orbit {n : ℕ} (G : SimpleGraph (Fin n)) (hc : G.Connected)
    (ht : ¬ ∀ x y : Fin n, y ∈ orbit (G ≃g G) x) (v : Fin n) :
    ∃ x y : Fin n, x ∈ orbit (G ≃g G) v ∧ y ∉ orbit (G ≃g G) v ∧ G.Adj x y := by
  have hout : ∃ z, z ∉ orbit (G ≃g G) v := by
    by_contra! h
    apply ht
    intro x y
    rw [orbit_eq_iff.mpr (h x)]
    exact h y
  obtain ⟨z, hz⟩ := hout
  obtain ⟨p⟩ := hc.preconnected v z
  obtain ⟨d, _, hx, hy⟩ := p.exists_boundary_dart _ (mem_orbit_self v) hz
  exact ⟨d.fst, d.snd, hx, hy, d.adj⟩

private theorem orbit_le_n {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (orbit (G ≃g G) v).ncard ≤ n := by
  simpa using (Set.ncard_le_ncard (Set.subset_univ (orbit (G ≃g G) v)))

private theorem orbit_sum_le_n {n : ℕ} {s t : Set (Fin n)} (h : Disjoint s t) :
    s.ncard + t.ncard ≤ n := by
  rw [← Set.ncard_union_eq h]
  simpa using (Set.ncard_le_ncard (Set.subset_univ (s ∪ t)))

/-- If the orbit with a distinguished neighbor occupies over two thirds
of the graph, a neighboring orbit has exactly one third of its size.
Either they exhaust the graph or every remaining orbit is small. -/
private theorem large_orbit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (ht : ¬ ∀ x y : Fin n, y ∈ orbit (G ≃g G) x) (v : Fin n)
    (hbig : 2*n < 3*(orbit (G ≃g G) v).ncard) :
    (4 ∣ n ∧ 4*(orbit (G ≃g G) v).ncard ≤ 3*n) ∨
      ∃ z : Fin n, 18*(orbit (G ≃g G) z).ncard ≤ 4*n := by
  classical
  let A := G ≃g G
  let : Finite A := aut_finite G
  obtain ⟨x, y, hx, hy, hadj⟩ := crossing_orbit G hconn ht v
  have ox : orbit A x = orbit A v := orbit_eq_iff.mpr hx
  have hd : Disjoint (orbit A v) (orbit A y) := orbit_disjoint_of_not_mem hy
  have hsum := orbit_sum_le_n hd
  obtain ⟨ha, ha'⟩ := orbit_neighbor_bounds G hc hadj
  obtain ⟨hb, hb'⟩ := orbit_neighbor_bounds G hc hadj.symm
  have hpair := paired_suborbits (A := A) x y
  rw [ox] at hpair
  have hratio : (orbit A v).ncard = 3*(orbit A y).ncard := by
    change 2*n < 3*(orbit A v).ncard at hbig
    change 0 < (orbit (stabilizer A x) y).ncard at ha
    change (orbit (stabilizer A x) y).ncard ≤ 3 at ha'
    change 0 < (orbit (stabilizer A y) x).ncard at hb
    change (orbit (stabilizer A y) x).ncard ≤ 3 at hb'
    interval_cases h₁ : (orbit (stabilizer A x) y).ncard <;>
      interval_cases h₂ : (orbit (stabilizer A y) x).ncard <;> omega
  by_cases he : orbit A v ∪ orbit A y = Set.univ
  · left
    have htotal := Set.ncard_union_eq hd
    rw [he] at htotal
    simp at htotal
    exact ⟨⟨(orbit A y).ncard, by omega⟩, by change 4*(orbit A v).ncard ≤ 3*n; omega⟩
  · right
    obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp he
    have dz : Disjoint (orbit A v ∪ orbit A y) (orbit A z) :=
      Set.disjoint_union_left.mpr
        ⟨orbit_disjoint_of_not_mem (fun h => hz (Or.inl h)),
         orbit_disjoint_of_not_mem (fun h => hz (Or.inr h))⟩
    have hsum' := orbit_sum_le_n dz
    rw [Set.ncard_union_eq hd] at hsum'
    refine ⟨z, ?_⟩
    change 18*(orbit A z).ncard ≤ 4*n
    change 2*n < 3*(orbit A v).ncard at hbig
    omega

private theorem of_local_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (x : Fin n) (h : (Nat.card (stabilizer (G ≃g G) x) : ℝ) < (2 : ℝ)^((n : ℝ)/4)) :
    (Nat.card (G ≃g G) : ℝ) < n * (2 : ℝ)^((n : ℝ)/4) := by
  rw [count_orbit (A := G ≃g G) x, Nat.cast_mul]
  have hm : ((orbit (G ≃g G) x).ncard : ℝ) ≤ n := by exact_mod_cast orbit_le_n G x
  exact mul_lt_mul' (a := ((orbit (G ≃g G) x).ncard : ℝ)) hm h (by positivity)
    (by exact_mod_cast hn)

end Counting

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_136929.main := by
  classical
  intro hroot hvert hedge n hn G _ hc h3
  have hn' : 0 < n := by omega
  have hconn : G.Connected := by
    apply (induceUnivIso G).connected_iff.mp
    have hu : {v : Fin n | v ∉ (∅ : Finset (Fin n))} = Set.univ := by ext; simp
    rw [← hu]
    exact h3.2 ∅ (by simp)
  by_cases ht : ∀ x y : Fin n, y ∈ orbit (G ≃g G) x
  · obtain ⟨v, hv⟩ := hvert n hn G hc h3 ht
    exact of_local_bound G hn' v hv
  by_cases hmov : ∀ x y : Fin n, G.Adj x y → ∃ g : stabilizer (G ≃g G) x, g • y ≠ y
  · obtain ⟨hn54, v, hv⟩ := hedge n hn G hc h3 ht (edge_transitive_of_moving_neighbors G hc hconn hmov)
    apply of_local_bound G hn' v
    have he : (2 : ℝ)^(9 : ℕ) ≤ (2 : ℝ)^((n : ℝ)/4) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (54 : ℝ) ≤ n := by exact_mod_cast hn54
      norm_num
      linarith
    have hv' : (Nat.card (stabilizer (G ≃g G) v) : ℝ) ≤ 384 := by exact_mod_cast hv
    norm_num at he
    linarith
  push Not at hmov
  obtain ⟨v, w, hadj, hfix⟩ := hmov
  have close (x : Fin n) (d : ℕ)
      (hd : Nat.card (stabilizer (G ≃g G) x) ≤
        d * Nat.card (fixingSubgroup (stabilizer (G ≃g G) x) (G.neighborSet x)))
      (hp : 3*((orbit (G ≃g G) x).ncard*d) ≤ 4*n ∨
        4 ∣ n ∧ 2*((orbit (G ≃g G) x).ncard*d) ≤ 3*n) :
      (Nat.card (G ≃g G) : ℝ) < n * (2 : ℝ)^((n : ℝ)/4) := by
    obtain ⟨k, hk⟩ := star_stabilizer_card_eq_two_pow G hc hconn x
    have hfour := hroot n hn G hc h3 x
    rw [hk] at hd hfour
    have hk' : 4*k+2 ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <| calc
      2^(4*k+2) = 4*(2^k)^4 := by rw [pow_add, Nat.mul_comm 4 k, pow_mul]; ring
      _ ≤ 2^n := hfour
    apply lt_of_le_of_lt _ (prefactor_bound hn' hk' hp)
    have h := Nat.mul_le_mul_left (orbit (G ≃g G) x).ncard hd
    rw [← count_orbit, ← mul_assoc] at h
    exact_mod_cast h
  have hv := local_two G hc v w hadj hfix
  by_cases hs : 3*(orbit (G ≃g G) v).ncard ≤ 2*n
  · exact close v 2 hv (Or.inl (by omega))
  rcases large_orbit G hc hconn ht v (by omega) with ⟨hd, hh⟩ | ⟨z, hz⟩
  · exact close v 2 hv (Or.inr ⟨hd, by omega⟩)
  · exact close z 6 (local_six G hc z) (Or.inl (by omega))

end OMA.R_mo_136929_R1
