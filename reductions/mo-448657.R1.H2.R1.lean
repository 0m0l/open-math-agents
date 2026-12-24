import OMAReductions.R_mo_448657_R1

-- Reduction mo-448657.R1.H2.R1 of step mo-448657.R1.H2
-- Credit: @kumagi

/-!
# Finite tables for the fixed point problem on Peano continua

Take a continuous parametrization of the space and sample it at grid
points i/N. Round the distances up in units of 1/N and truncate at N.
A net selector rounds both the self-map and a contraction onto the grid.
The table question has no topological hypotheses. Its quantifiers over
moduli and cutoffs are unbounded.

The argument even works without excluding spaces embeddable in the line.
-/

namespace OMA.R_mo_448657_R1_H2_R1

open scoped unitInterval

/-- The parametrization direction of Hahn–Mazurkiewicz. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X], ∃ p : I → X, Continuous p ∧ Function.Surjective p

/-- A finite obstruction for each prescribed modulus and displacement scale.

The interval grid has N+1 labels. D is a pseudometric in units of 1/N,
F a table on the labels, and Q a contraction table. The first row of Q
approximates the identity and the last row is constant. The three tests
at each scale control the ordering of the labels, F and Q respectively.
It suffices to test grids with a triple a < b < c whose endpoints are
close while b is far from both. For a fixed K all data to be tested
are finite, including the entries of D. Only the prefix of μ through
K is used. -/
def H2 : Prop :=
  ∀ μ : ℕ → ℕ, (∀ k, 8*(k+1) ≤ μ k) →
    ∀ r : ℕ, 1 ≤ r → ∃ K : ℕ, μ (4*r+3) ≤ K ∧
    let N := μ K
    ∀ (D : Fin (N+1) → Fin (N+1) → ℕ)
      (F : Fin (N+1) → Fin (N+1)) (Q : Fin (N+1) → Fin (N+1) → Fin (N+1)),
      (∀ i j, D i j ≤ N) → (∀ i, D i i = 0) → (∀ i j, D i j = D j i) →
      (∀ i j l, D i l ≤ D i j + D j l) →
      (∀ i, (K+1) * D i (Q 0 i) ≤ N) → (∀ i j, Q (Fin.last N) i = Q (Fin.last N) j) →
      (∀ k ≤ K, ∀ i j, μ k * Nat.dist i.val j.val ≤ N → (k+1) * D i j ≤ N) →
      (∀ k ≤ K, ∀ i j, μ k * D i j ≤ N → (k+1) * D (F i) (F j) ≤ N) →
      (∀ k ≤ K, ∀ a b i j, μ k * Nat.dist a.val b.val ≤ N → μ k * D i j ≤ N →
        (k+1) * D (Q a i) (Q b j) ≤ N) →
      (∃ a b c, a < b ∧ b < c ∧ 4*((r+1)*D a c) ≤ N ∧
        3*N < 4*((r+1)*D b a) ∧ N < (r+1)*D b c) →
      ∃ i, (r+1) * D i (F i) ≤ N

variable {X : Type} [MetricSpace X]

lemma scale_mono {k K : ℕ} (hk : k ≤ K) :
    (1:ℝ) / (K+1) ≤ 1 / (k+1) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)

/-- Round distances up and cap them at one. -/
lemma read_entry {N m : ℕ} (hn : 0 < N) (hm : 1 < m) {d : ℝ}
    (h : m * min N ⌈(N:ℝ) * d⌉₊ ≤ N) :
    d ≤ 1 / (m:ℝ) := by
  have hs : ⌈(N:ℝ) * d⌉₊ < N := by
    by_contra! he
    rw [min_eq_left he] at h
    exact (lt_mul_of_one_lt_left hn hm).not_ge h
  rw [min_eq_right hs.le] at h
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hq : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h' : (m:ℝ) * ↑⌈(N:ℝ) * d⌉₊ ≤ N := by exact_mod_cast h
  have he := (mul_le_mul_of_nonneg_left (Nat.le_ceil ((N:ℝ)*d)) hq.le).trans h'
  apply (le_div_iff₀ hq).mpr
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [he]

lemma write_entry {N k : ℕ} (hn : 8*(k+1) ≤ N) {d : ℝ} (hd : 0 ≤ d)
    (h : d ≤ 1 / ((k:ℝ)+1) / 2) :
    (k+1) * min N ⌈(N:ℝ)*d⌉₊ ≤ N := by
  apply le_trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  have ht : 8*((k:ℝ)+1) ≤ N := by exact_mod_cast hn
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (N:ℝ)*d by positivity)
  have hm : (2*d)*((k:ℝ)+1) ≤ 1 :=
    (le_div_iff₀ (by positivity : (0:ℝ) < k+1)).mp (by linarith only [h])
  have he := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) N)
  have hb := mul_le_mul_of_nonneg_left hc.le (show (0:ℝ) ≤ k+1 by positivity)
  have hz : ((k:ℝ)+1) * ↑⌈(N:ℝ)*d⌉₊ ≤ N := by linarith only [he, hb, ht]
  exact_mod_cast hz

lemma grid {N : ℕ} (hn : 0 < N) :
    ∃ t : Fin (N+1) → I, t 0 = 0 ∧ t (Fin.last N) = 1 ∧
      (∀ s : I, ∃ i, dist s (t i) ≤ 1 / (N:ℝ)) ∧
      (∀ m : ℕ, 0 < m → ∀ i j, m * Nat.dist i.val j.val ≤ N →
        dist (t i) (t j) ≤ 1 / (m:ℝ)) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  let t : Fin (N+1) → I := fun i => ⟨(i.val:ℝ) / N, by
    constructor
    · positivity
    · exact (div_le_one hp).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
  refine ⟨t, Subtype.ext (by simp [t]), Subtype.ext (by simp [t,hp.ne']), ?_, ?_⟩
  · intro s
    have hs := s.property
    have hle : ⌊(s:ℝ)*N⌋₊ ≤ N :=
      Nat.floor_le_of_le (mul_le_of_le_one_left hp.le hs.2)
    let i : Fin (N+1) := ⟨_, Nat.lt_succ_of_le hle⟩
    refine ⟨i, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(s:ℝ) - ↑⌊(s:ℝ)*N⌋₊ / N| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr
      (Nat.floor_le (mul_nonneg hs.1 hp.le)))), sub_le_iff_le_add, ← add_div]
    exact (le_div_iff₀ hp).mpr (by linarith only [Nat.lt_floor_add_one ((s:ℝ)*N)])
  · intro m hm i j hij
    have he : |(i.val:ℝ) - j.val| = (Nat.dist i.val j.val : ℝ) := by
      rcases le_total i.val j.val with h | h
      · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
          abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(i.val:ℝ)/N - (j.val:ℝ)/N| ≤ _
    rw [← sub_div, abs_div, he, abs_of_pos hp, div_le_div_iff₀ hp (by positivity), one_mul, mul_comm]
    exact_mod_cast hij


lemma cap_triangle (N : ℕ) (x y z : X) :
    min N ⌈(N:ℝ) * dist x z⌉₊ ≤
      min N ⌈(N:ℝ) * dist x y⌉₊ + min N ⌈(N:ℝ) * dist y z⌉₊ := by
  have h := Nat.ceil_mono (mul_le_mul_of_nonneg_left (dist_triangle x y z)
    (Nat.cast_nonneg (α := ℝ) N))
  rw [mul_add] at h
  have hh := h.trans (Nat.ceil_add_le _ _)
  omega

/-- A missing approximate fixed label forces a long excursion with close
endpoints. Use the first index where the image lies weakly to its left.
The estimates use just the ordering and map tests, without Q. -/
lemma excursion {N r : ℕ} (D : Fin (N+1) → Fin (N+1) → ℕ)
    (F : Fin (N+1) → Fin (N+1))
    (diag : ∀ i, D i i = 0)
    (tri : ∀ i j l, D i l ≤ D i j + D j l)
    (step : ∀ i j : Fin (N+1), i.val+1 = j.val → 4*((r+1)*D (F j) (F i)) ≤ N)
    (far : ∀ i, N < (r+1)*D i (F i)) :
    ∃ a b c, a < b ∧ b < c ∧ 4*((r+1)*D a c) ≤ N ∧
      3*N < 4*((r+1)*D b a) ∧ N < (r+1)*D b c := by
  let s := Finset.univ.filter fun i => F i ≤ i
  have hs : s.Nonempty :=
    ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_last _⟩⟩
  let j := s.min' hs
  have hj : F j ≤ j := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hne (x) : F x ≠ x := by
    intro hx
    have h := far x
    rw [hx, diag, mul_zero] at h
    omega
  have hj' : F j < j := lt_of_le_of_ne hj (hne j)
  let i : Fin (N+1) := ⟨j.val - 1, by omega⟩
  have hstep : i.val+1 = j.val := by dsimp [i]; omega
  have hi : i < F i := by
    by_contra! h
    have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have hle : j ≤ i := s.min'_le i hmem
    omega
  have hclose := step i j hstep
  have hfar := far i
  have ht := Nat.mul_le_mul_left (r+1) (tri i (F j) (F i))
  rw [Nat.mul_add] at ht
  have hlt : F j < i := by
    by_contra! h
    have he : F j = i := by omega
    rw [he] at hclose
    omega
  exact ⟨F j, i, F i, hlt, hi, hclose, by omega, hfar⟩

variable [CompactSpace X]

/-- At each scale a single modulus works for the curve, the self-map,
and the contraction jointly in time and space. -/
lemma common_modulus (p : I → X) (hp : Continuous p) (f : X → X) (hf : Continuous f)
    (H : I × X → X) (hh : Continuous H) (k : ℕ) :
    ∃ m : ℕ, 8*(k+1) ≤ m ∧
      (∀ a b, dist a b ≤ 1/(m:ℝ) → dist (p a) (p b) ≤ 1/((k:ℝ)+1)/8) ∧
      (∀ x y, dist x y ≤ 1/(m:ℝ) → dist (f x) (f y) ≤ 1/((k:ℝ)+1)/8) ∧
      (∀ u v, dist u v ≤ 1/(m:ℝ) → dist (H u) (H v) ≤ 1/((k:ℝ)+1)/8) := by
  let e := 1/((k:ℝ)+1)/8
  have he : 0 < e := by unfold e; positivity
  obtain ⟨a,ha,h₁⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hp) e he
  obtain ⟨b,hb,h₂⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) e he
  obtain ⟨c,hc,h₃⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hh) e he
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (lt_min ha (lt_min hb hc))
  let m := 8*(k+1) + j + 1
  have hm : 1/(m:ℝ) < min a (min b c) :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (show j+1 ≤ m by unfold m; omega))) hj
  obtain ⟨hA,hB,hC⟩ := (lt_min_iff.mp hm).imp_right lt_min_iff.mp
  exact ⟨m, by unfold m; omega, fun _ _ h => (h₁ (h.trans_lt hA)).le,
    fun _ _ h => (h₂ (h.trans_lt hB)).le, fun _ _ h => (h₃ (h.trans_lt hC)).le⟩

set_option maxHeartbeats 800000 in
/-- A finite witness to H2 forces a small displacement at a sampled point.
No continuous choice of an inverse to the parametrization is used. -/
lemma sample (finite : H2) (p : I → X) (hp : Continuous p) (onto : Function.Surjective p)
    (f : X → X) (hf : Continuous f) (H : I × X → X) (hh : Continuous H)
    (h₀ : ∀ x, H (0,x) = x) (h₁ : ∀ x y, H (1,x) = H (1,y))
    (r : ℕ) (hr : 1 ≤ r) : ∃ x, dist x (f x) ≤ 2 / ((r:ℝ)+1) := by
  classical
  choose μ hμ hcurve hmap hcontr using common_modulus p hp f hf H hh
  obtain ⟨K,hK',table⟩ := finite μ hμ r hr
  have hscale := hμ (4*r+3)
  have hK : r ≤ K := by omega
  let N := μ K
  have hn : 8*(K+1) ≤ N := hμ K
  have hn' : 0 < N := by omega
  have hm (k) : 1 < μ k := by have := hμ k; omega
  obtain ⟨t,t₀,t₁,net,time⟩ := grid hn'
  let P (i : Fin (N+1)) := p (t i)
  have cover (x : X) : ∃ i, dist x (P i) ≤ 1/((K:ℝ)+1)/8 := by
    obtain ⟨s,rfl⟩ := onto x
    obtain ⟨i,hi⟩ := net s
    exact ⟨i,hcurve K s (t i) hi⟩
  choose R close using cover
  let D (i j : Fin (N+1)) := min N ⌈(N:ℝ) * dist (P i) (P j)⌉₊
  let F i := R (f (P i))
  let Q a i := R (H (t a, P i))
  have out (k) (hk : k ≤ K) (x y : X) (hxy : dist x y ≤ 1/((k:ℝ)+1)/8) :
      (k+1) * D (R x) (R y) ≤ N := by
    apply write_entry (by omega) dist_nonneg
    have hx := close x
    have hy := close y
    have he := scale_mono hk
    linarith only [dist_triangle4_left x y (P (R x)) (P (R y)), hx, hy, he, hxy, dist_nonneg (x:=x) (y:=y)]
  have good : ∃ i, (r+1) * D i (F i) ≤ N := by
    have hd (i) : D i i = 0 := by simp [D]
    have tri (i j l) : D i l ≤ D i j + D j l := cap_triangle N (P i) (P j) (P l)
    have ord (k) (hk : k ≤ K) (i j : Fin (N+1)) (hij : μ k * Nat.dist i.val j.val ≤ N) :
        (k+1) * D i j ≤ N := by
      apply write_entry (by omega) dist_nonneg
      have he := hcurve k _ _ (time (μ k) (Nat.zero_lt_of_lt (hm k)) i j hij)
      have he' : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
      exact he.trans (by linarith only [he'])
    have stepF (k) (hk : k ≤ K) (i j) (hij : μ k * D i j ≤ N) :
        (k+1) * D (F i) (F j) ≤ N :=
      out k hk _ _ (hmap k _ _ (read_entry hn' (hm k) hij))
    by_contra! far
    apply (not_exists.mpr (fun i => not_le.mpr (far i)))
    refine table D F Q (fun i j => min_le_left _ _) hd ?_ tri ?_ ?_ ord stepF ?_ ?_
    · intro i j
      simp only [D, dist_comm (P i) (P j)]
    · intro i
      dsimp only [Q]
      rw [t₀, h₀]
      apply write_entry hn dist_nonneg
      linarith only [close (P i), dist_nonneg (x := P i) (y := P (R (P i)))]
    · intro i j
      change R (H (t (Fin.last N), P i)) = R (H (t (Fin.last N), P j))
      rw [t₁, h₁ (P i) (P j)]
    · intro k hk a b i j hab hij
      apply out k hk
      apply hcontr k
      rw [Prod.dist_eq]
      exact max_le (time _ (Nat.zero_lt_of_lt (hm k)) a b hab) (read_entry hn' (hm k) hij)
    · refine excursion D F hd tri ?_ far
      intro i j hstep
      have hclose := ord K le_rfl j i (by
        rw [Nat.dist_eq_sub_of_le_right (show i.val ≤ j.val by omega),
          show j.val - i.val = 1 by omega, mul_one])
      have hbound := stepF (4*r+3) (by omega) j i
        ((Nat.mul_le_mul_right _ (show μ (4*r+3) ≤ K+1 by omega)).trans hclose)
      rw [show 4*r+3+1 = 4*(r+1) by omega, Nat.mul_assoc] at hbound
      exact hbound
  obtain ⟨i,hi⟩ := good
  have he : dist (P i) (P (F i)) ≤ 1/((r:ℝ)+1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (read_entry hn' (show 1 < r + 1 by omega) (d := dist (P i) (P (F i))) hi)
  have hf' : dist (f (P i)) (P (F i)) ≤ 1/((K:ℝ)+1)/8 := close _
  refine ⟨P i, ?_⟩
  have ha := dist_triangle_right (P i) (f (P i)) (P (F i))
  linarith only [ha, he, hf', scale_mono hK, dist_nonneg (x:=P i) (y:=P (F i)),
    show 2 / ((r:ℝ)+1) = 2*(1/((r:ℝ)+1)) by ring]


lemma fixed_of_samples [Nonempty X] (f : X → X) (hf : Continuous f)
    (h : ∀ r : ℕ, 1 ≤ r → ∃ x, dist x (f x) ≤ 2 / ((r:ℝ)+1)) :
    ∃ x, f x = x := by
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_id.dist hf).continuousOn
  refine ⟨a, Eq.symm (dist_eq_zero.mp ?_)⟩
  by_contra hn
  have hp : 0 < dist a (f a) := lt_of_le_of_ne dist_nonneg (Ne.symm hn)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos hp)
  obtain ⟨x,hx⟩ := h (k+1) (by omega)
  have hm : dist a (f a) ≤ dist x (f x) := isMinOn_univ_iff.mp ha x
  have he : (2:ℝ) / (↑(k+1 : ℕ)+1) = 2 * (1 / (↑(k+1 : ℕ)+1)) := by ring
  linarith only [hk, hx, hm, he, scale_mono (Nat.le_succ k)]

theorem main : H1 → H2 → OMA.R_mo_448657_R1.H2 := by
  intro curve finite X _ _ _ _ _ _ f hf
  obtain ⟨p,hp,onto⟩ := curve X
  obtain ⟨y,⟨H⟩⟩ := id_nullhomotopic X
  exact fixed_of_samples f hf (sample finite p hp onto f hf H H.continuous
    (fun x => H.apply_zero x) (fun x z => (H.apply_one x).trans (H.apply_one z).symm))

end OMA.R_mo_448657_R1_H2_R1
