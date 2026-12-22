import OMAStatements.S_mo_87761
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.ByContra

namespace OMA.S_mo_87761

private theorem visitsOutside {d : ℕ} (G : SimpleGraph (Lattice d))
    (s : Set (Lattice d)) (hfinite : FiniteClustersOn G s)
    (p : ℕ → Lattice d) (hp : Function.Injective p)
    (hstep : ∀ n, G.Adj (p n) (p (n + 1))) (N : ℕ) : ∃ n ≥ N, p n ∉ s := by
  by_contra! htail
  let q (k : ℕ) : s := ⟨p (N + k), htail _ (Nat.le_add_right N k)⟩
  have hq : Function.Injective q := by
    intro j k h
    have hindex : N + j = N + k := hp (congrArg Subtype.val h)
    omega
  have hreach (k : ℕ) : (G.induce s).Reachable (q 0) (q k) := by
    induction k with
    | zero => exact .rfl
    | succ k ih =>
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      exact hstep (N + k)
  exact (Set.infinite_range_of_injective hq) ((hfinite (q 0)).subset (by
    rintro _ ⟨k, rfl⟩
    exact hreach k))

private theorem exitsAfter {α : Type*} (p : ℕ → α) (s : Set α)
    {m k : ℕ} (hmk : m ≤ k) (hm : p m ∈ s) (hk : p k ∉ s) :
    ∃ n ≥ m, p n ∈ s ∧ p (n + 1) ∉ s := by
  classical
  revert hk
  induction k, hmk using Nat.le_induction with
  | base => exact fun hk => (hk hm).elim
  | succ k hmk ih =>
    intro hk
    by_cases h : p k ∈ s
    · exact ⟨k, hmk, h, hk⟩
    · exact ih h

private theorem coordinateStep {d : ℕ} {x y : Lattice d} (h : Nearest x y) (i : Fin d) :
    x i ≤ y i + 1 ∧ y i ≤ x i + 1 := by
  obtain ⟨j, hstep, hagree⟩ := h
  by_cases hij : i = j
  · subst i
    rcases hstep with h | h <;> omega
  · have h := hagree i hij
    omega

private theorem crossings {d : ℕ} (G : SimpleGraph (Lattice d))
    (hnearest : ∀ x y, G.Adj x y → Nearest x y) (i : Fin d) (t : ℤ)
    (hleft : FiniteClustersOn G {x | x i ≤ t}) (hright : FiniteClustersOn G {x | t ≤ x i}) :
    RepeatedCoordinateCrossings G i t := by
  intro p hp hstep N
  have below (M : ℕ) : ∃ n ≥ M, p n i < t := by
    obtain ⟨n, hn, hout⟩ := visitsOutside G _ hright p hp hstep M
    exact ⟨n, hn, lt_of_not_ge hout⟩
  have above (M : ℕ) : ∃ n ≥ M, t < p n i := by
    obtain ⟨n, hn, hout⟩ := visitsOutside G _ hleft p hp hstep M
    exact ⟨n, hn, lt_of_not_ge hout⟩
  constructor
  · obtain ⟨m, hm, hbelow⟩ := below N
    obtain ⟨k, hk, habove⟩ := above m
    obtain ⟨n, hn, hin, hout⟩ := exitsAfter p {x | x i ≤ t} hk hbelow.le habove.not_ge
    change p n i ≤ t at hin
    change ¬ p (n + 1) i ≤ t at hout
    have hbound := (coordinateStep (hnearest _ _ (hstep n)) i).2
    exact ⟨m, hm, n, hn, hbelow, by omega, by omega⟩
  · obtain ⟨m, hm, habove⟩ := above N
    obtain ⟨k, hk, hbelow⟩ := below m
    obtain ⟨n, hn, hin, hout⟩ := exitsAfter p {x | t ≤ x i} hk habove.le hbelow.not_ge
    change t ≤ p n i at hin
    change ¬ t ≤ p (n + 1) i at hout
    have hbound := (coordinateStep (hnearest _ _ (hstep n)) i).1
    exact ⟨m, hm, n, hn, habove, by omega, by omega⟩

private def radius {d : ℕ} (x : Lattice d) : ℕ :=
  Finset.univ.sup fun i => (x i).natAbs

private theorem radius_le {d r : ℕ} {x : Lattice d} :
    radius x ≤ r ↔ ∀ i, (x i).natAbs ≤ r := by
  simp [radius, Finset.sup_le_iff]

private theorem natAbs_le_bounds {z : ℤ} {r : ℕ} :
    z.natAbs ≤ r ↔ -(r : ℤ) ≤ z ∧ z ≤ r := by
  rw [← Int.ofNat_le, ← Int.abs_eq_natAbs, abs_le]

private theorem radius_eq {d r : ℕ} {x : Lattice d}
    (h : ∀ i, (x i).natAbs ≤ r) (i : Fin d) (hi : (x i).natAbs = r) :
    radius x = r := by
  apply le_antisymm (radius_le.mpr h)
  exact hi ▸ Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)

private def axis {d : ℕ} (s : Fin d × Bool) (r : ℕ) : Lattice d :=
  fun i => if i = s.1 then (if s.2 then (r : ℤ) else -(r : ℤ)) else 0

@[simp] private theorem radius_axis {d : ℕ} (s : Fin d × Bool) (r : ℕ) :
    radius (axis s r) = r := by
  refine radius_eq ?_ s.1 ?_
  · intro i
    by_cases hi : i = s.1 <;> cases hs : s.2 <;> simp [axis, hi, hs]
  · cases hs : s.2 <;> simp [axis, hs]

private theorem nearest_axis {d : ℕ} (s : Fin d × Bool) (r : ℕ) :
    Nearest (axis s r) (axis s (r + 1)) := by
  refine ⟨s.1, ?_, fun j hj => by simp [axis, hj]⟩
  cases hs : s.2 <;> simp [axis, hs]

private def shellGraph {d : ℕ} (direction : ℕ → Fin d × Bool) : SimpleGraph (Lattice d) where
  Adj x y := Nearest x y ∧ (radius x = radius y ∨
    ∃ r, (x = axis (direction r) r ∧ y = axis (direction r) (r + 1)) ∨
         (y = axis (direction r) r ∧ x = axis (direction r) (r + 1)))
  symm := by
    constructor
    intro x y h
    rcases h with ⟨⟨i, hi, hj⟩, h⟩
    refine ⟨⟨i, hi.symm, fun j hji => (hj j hji).symm⟩, ?_⟩
    rcases h with h | ⟨r, h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨r, h.symm⟩
  loopless := by
    constructor
    rintro x ⟨⟨i, h, _⟩, _⟩
    omega

private theorem updateLine {d r : ℕ} (direction : ℕ → Fin d × Bool)
    (x : Lattice d) (p j : Fin d) (hpj : p ≠ j) (hp : (x p).natAbs = r)
    (hbox : ∀ i, (x i).natAbs ≤ r) (v : ℤ) (hv : v.natAbs ≤ r) :
    (shellGraph direction).Reachable x (Function.update x j v) := by
  have hr (u : ℤ) (hu : u.natAbs ≤ r) : radius (Function.update x j u) = r := by
    refine radius_eq ?_ p ?_
    · intro i
      by_cases hi : i = j
      · subst i
        simpa using hu
      · simpa [Function.update_of_ne hi] using hbox i
    · simpa [Function.update_of_ne hpj] using hp
  have step (u : ℤ) (hu : u.natAbs ≤ r) (hu' : (u + 1).natAbs ≤ r) :
      (shellGraph direction).Reachable (Function.update x j u) (Function.update x j (u + 1)) := by
    apply SimpleGraph.Adj.reachable
    refine ⟨⟨j, Or.inl (by simp), fun i hi => by simp [Function.update_of_ne hi]⟩, ?_⟩
    exact Or.inl ((hr u hu).trans (hr (u + 1) hu').symm)
  have forward (a b : ℤ) (ha : -(r : ℤ) ≤ a) (hab : a ≤ b) (hb : b ≤ (r : ℤ)) :
      (shellGraph direction).Reachable (Function.update x j a) (Function.update x j b) := by
    refine Int.leInduction (m := a) (motive := fun b _ => b ≤ (r : ℤ) →
      (shellGraph direction).Reachable (Function.update x j a) (Function.update x j b))
      (fun _ => .rfl) ?_ b hab hb
    intro b hab ih hb
    apply (ih (by omega)).trans
    apply step
    · exact natAbs_le_bounds.mpr ⟨by omega, by omega⟩
    · exact natAbs_le_bounds.mpr ⟨by omega, hb⟩
  have ha := natAbs_le_bounds.mp (hbox j)
  have hb := natAbs_le_bounds.mp hv
  rcases le_total (x j) v with h | h
  · simpa using forward (x j) v ha.1 h hb.2
  · simpa using (forward v (x j) hb.1 h ha.2).symm

private theorem sameFace {d r : ℕ} (direction : ℕ → Fin d × Bool)
    (p : Fin d) (y : Lattice d) (hy : ∀ i, (y i).natAbs ≤ r) (hp : (y p).natAbs = r)
    (x : Lattice d) (hx : ∀ i, (x i).natAbs ≤ r) (hxy : x p = y p) :
    (shellGraph direction).Reachable x y := by
  classical
  have go (s : Finset (Fin d)) : ∀ z : Lattice d, (∀ i, (z i).natAbs ≤ r) →
      z p = y p → (∀ i, i ∉ s → z i = y i) → (shellGraph direction).Reachable z y := by
    induction s using Finset.induction_on with
    | empty =>
      intro z _ _ h
      have hz : z = y := funext fun i => h i (by simp)
      subst z
      exact .rfl
    | @insert j s hjs ih =>
      intro z hz hpz h
      by_cases hj : j = p
      · subst j
        exact ih z hz hpz (fun i hi => by
          by_cases hip : i = p
          · simpa [hip] using hpz
          · exact h i (by simp [hi, hip]))
      · let w := Function.update z j (y j)
        have hzw : (shellGraph direction).Reachable z w :=
          updateLine direction z p j (Ne.symm hj) (by rwa [hpz]) hz (y j) (hy j)
        refine hzw.trans (ih w ?_ ?_ ?_)
        · intro i
          by_cases hij : i = j
          · subst i
            simpa [w] using hy j
          · simpa [w, Function.update_of_ne hij] using hz i
        · simpa [w, Function.update_of_ne (Ne.symm hj)] using hpz
        · intro i hi
          by_cases hij : i = j
          · subst i
            simp [w]
          · simpa [w, Function.update_of_ne hij] using h i (by simp [hi, hij])
  exact go Finset.univ x hx hxy (by simp)

private theorem shellConnected {d : ℕ} (hd : 2 ≤ d) (direction : ℕ → Fin d × Bool)
    (x y : Lattice d) (hxy : radius x = radius y) :
    (shellGraph direction).Reachable x y := by
  let r := radius x
  let corner : Lattice d := fun _ => (r : ℤ)
  have toCorner (z : Lattice d) (hz : radius z = r) :
      (shellGraph direction).Reachable z corner := by
    have hzbox : ∀ i, (z i).natAbs ≤ r := radius_le.mp hz.le
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨i₀, Finset.mem_univ i₀⟩ (fun i => (z i).natAbs)
    have hpr : (z p).natAbs = r := hp.symm.trans hz
    have hne : i₀ ≠ i₁ := by
      intro h
      have he := congrArg Fin.val h
      simp [i₀, i₁] at he
    obtain ⟨j, hj⟩ : ∃ j : Fin d, p ≠ j := by
      by_cases h : p = i₀
      · exact ⟨i₁, h ▸ hne⟩
      · exact ⟨i₀, h⟩
    let w := Function.update z j (r : ℤ)
    have hzw : (shellGraph direction).Reachable z w :=
      updateLine direction z p j hj hpr hzbox (r : ℤ) (by simp)
    refine hzw.trans (sameFace (r := r) direction j corner (by simp [corner]) (by simp [corner]) w ?_ ?_)
    · intro i
      by_cases hi : i = j
      · subst i
        simp [w]
      · simpa [w, Function.update_of_ne hi] using hzbox i
    · simp [w, corner]
  exact (toCorner x rfl).trans (toCorner y hxy.symm).symm

private theorem graphConnected {d : ℕ} (hd : 2 ≤ d) (direction : ℕ → Fin d × Bool) :
    (shellGraph direction).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  have go (n : ℕ) (x : Lattice d) (hx : radius x = n) :
      (shellGraph direction).Reachable 0 x := by
    induction n generalizing x with
    | zero =>
      apply shellConnected hd direction
      have hr0 : radius (0 : Lattice d) = 0 := Nat.eq_zero_of_le_zero (radius_le.mpr (by simp))
      exact hr0.trans hx.symm
    | succ n ih =>
      have h : (shellGraph direction).Adj (axis (direction n) n) (axis (direction n) (n + 1)) :=
        ⟨nearest_axis _ _, Or.inr ⟨n, Or.inl ⟨rfl, rfl⟩⟩⟩
      exact ((ih _ (radius_axis _ _)).trans h.reachable).trans
        (shellConnected hd direction _ _ ((radius_axis _ _).trans hx.symm))
  exact fun x => go _ x rfl

private theorem noCrossing {d : ℕ} (direction : ℕ → Fin d × Bool)
    (a : Fin d → ℝ) (c : ℝ) (r : ℕ) (hm : axis (direction r) r ∉ HalfSpace a c)
    (x y : HalfSpace a c) (hx : radius x.val ≤ r)
    (h : ((shellGraph direction).induce (HalfSpace a c)).Adj x y) : radius y.val ≤ r := by
  by_contra! hy
  change (shellGraph direction).Adj x.val y.val at h
  rcases h.2 with heq | ⟨n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · omega
  · rw [h₁, radius_axis] at hx
    rw [h₂, radius_axis] at hy
    have hn : n = r := by omega
    exact hm (by simpa only [← hn, ← h₁] using x.property)
  · rw [h₂, radius_axis] at hx
    rw [h₁, radius_axis] at hy
    omega

private theorem restrictedFinite {d : ℕ} (direction : ℕ → Fin d × Bool)
    (a : Fin d → ℝ) (c : ℝ) (r : ℕ) (hm : axis (direction r) r ∉ HalfSpace a c)
    (x : HalfSpace a c) (hx : radius x.val ≤ r) :
    {y | ((shellGraph direction).induce (HalfSpace a c)).Reachable x y}.Finite := by
  let G := (shellGraph direction).induce (HalfSpace a c)
  have within (y : HalfSpace a c) (h : G.Reachable x y) : radius y.val ≤ r := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact hx
    | tail _ hstep ih => exact noCrossing direction a c r hm _ _ ih hstep
  let f (y : {y | G.Reachable x y}) (i : Fin d) : Set.Icc (-(r : ℤ)) (r : ℤ) :=
    ⟨y.val.val i, natAbs_le_bounds.mp (radius_le.mp (within y.val y.property) i)⟩
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg (fun g => (g i).val) h
  -- The component injects into the product of finite integer intervals.
  let : Finite {y | G.Reachable x y} := Finite.of_injective f hf
  exact Set.toFinite _

private theorem directionStream {d : ℕ} (hd : 2 ≤ d) :
    ∃ direction : ℕ → Fin d × Bool, ∀ (s : Fin d × Bool) (M : ℕ),
      ∃ r ≥ M, direction r = s := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let : Nonempty (Fin d × Bool) := ⟨(i₀, false)⟩
  let n := Fintype.card (Fin d × Bool)
  let e : (Fin d × Bool) ≃ Fin n := Fintype.equivFin _
  have hn : 0 < n := Fintype.card_pos
  refine ⟨fun r => e.symm ⟨r % n, Nat.mod_lt _ hn⟩, ?_⟩
  intro s M
  refine ⟨n * M + (e s).val, ?_, ?_⟩
  · calc
      M = 1 * M := (one_mul M).symm
      _ ≤ n * M := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_add_right _ _
  · apply e.injective
    rw [e.apply_symm_apply]
    apply Fin.ext
    change (n * M + (e s).val) % n = (e s).val
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (e s).isLt]

private theorem assessAxis {d : ℕ} (a : Fin d → ℝ) (i : Fin d) (r : ℕ)
    (s : Bool) : (∑ j, a j * (axis (i, s) r j : ℝ)) =
      if s then a i * r else -(a i) * r := by
  cases s <;> simp [axis, apply_ite (fun z : ℤ => (z : ℝ)), mul_ite, Finset.sum_ite_eq']

private theorem construct :
    ∀ d : ℕ, 2 ≤ d → ∃ G : SimpleGraph (Lattice d), (∀ x y, G.Adj x y → Nearest x y) ∧
      G.Connected ∧ (Set.univ : Set (Lattice d)).Infinite ∧
      ∀ (a : Fin d → ℝ), a ≠ 0 → ∀ c : ℝ, FiniteClustersOn G (HalfSpace a c) := by
  intro d hd
  classical
  obtain ⟨direction, hdir⟩ := directionStream hd
  let i₀ : Fin d := ⟨0, by omega⟩
  have : Infinite (Lattice d) := Infinite.of_injective (axis (i₀, true)) (by
    intro m n h
    simpa only [radius_axis] using congrArg radius h)
  refine ⟨shellGraph direction, fun _ _ h => h.1, graphConnected hd direction,
    Set.infinite_univ, ?_⟩
  intro a ha c x
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let s : Bool := decide (0 ≤ a i)
  obtain ⟨M, hM⟩ := exists_nat_gt (c / |a i|)
  obtain ⟨r, hr, hrs⟩ := hdir (i, s) (max (radius x.val) M)
  have hxr : radius x.val ≤ r := (le_max_left _ _).trans hr
  have hMr : (M : ℝ) ≤ r := by exact_mod_cast (le_max_right (radius x.val) M).trans hr
  have hb : c < |a i| * (r : ℝ) := by
    have h := (div_lt_iff₀ (abs_pos.mpr hi)).mp (hM.trans_le hMr)
    simpa [mul_comm] using h
  apply restrictedFinite direction a c r ?_ x hxr
  rw [hrs]
  change ¬ (∑ j, a j * (axis (i, s) r j : ℝ)) ≤ c
  rw [assessAxis]
  apply not_le.mpr
  by_cases h : 0 ≤ a i
  · simpa [s, h, abs_of_nonneg h] using hb
  · simpa [s, h, abs_of_neg (lt_of_not_ge h)] using hb

end OMA.S_mo_87761

theorem OMA.solution : type_of% @OMA.S_mo_87761.main := by
  exact ⟨fun _ => OMA.S_mo_87761.crossings, OMA.S_mo_87761.construct⟩
