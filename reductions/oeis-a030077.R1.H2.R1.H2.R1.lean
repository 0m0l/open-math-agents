import OMAReductions.R_oeis_a030077_R1_H2_R1

-- Reduction oeis-a030077.R1.H2.R1.H2.R1 of step oeis-a030077.R1.H2.R1.H2
-- Credit: @winsid96

/-!
Prescribed chord lengths on a prime polygon.

We first formalize the seating couples theorem of E. Preissmann and
M. Mischler, following the first proof in Section 2 of R. Karasev and
F. Petrov, https://arxiv.org/abs/1005.1177. This supplies disjoint pairs
with arbitrary nonzero differences. One further chord absorbs vertex zero.

To keep growing the forest, reserve one short path and count the other
endpoints. If they occupy more than half the polygon, any two different
lengths offer at least one cross-path join. Either the desired length works
directly, or one can move an incident edge by adding a replacement and
cutting the marked edge. At most one isolated vertex remains after a splice.
This proves realizability through floor(3p/4) edges.

Beyond this bound we induct on submultisets. H1 asks for a jump out of a
component in a realization of some one-edge deletion. H2 concerns a jump
into the interior when both lengths are absent among the other paths'
endpoint pairs. Cutting an edge in the resulting forest gives the target.
-/
namespace PolygonPairs

open Function hiding eval
open Finset MvPolynomial

variable {p m : ℕ} [Fact p.Prime]

/-- Changing the constants in a product of affine forms cancels the top degree. -/
theorem degree_drop {I σ K : Type*} [Field K] (P Q : I → MvPolynomial σ K)
    (hp : ∀ i, (P i).totalDegree ≤ 1) (hq : ∀ i, (Q i).totalDegree ≤ 1)
    (he : ∀ i, (P i - Q i).totalDegree = 0) (s : Finset I) (hs : s.Nonempty) :
    ((∏ i ∈ s, P i) - ∏ i ∈ s, Q i).totalDegree < s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp [he]
    have hprod : (∏ i ∈ s, P i).totalDegree ≤ s.card := by
      refine (totalDegree_finsetProd s P).trans ?_
      simpa using (Finset.sum_le_sum (s := s) fun i _ => hp i)
    rw [show P a * ∏ i ∈ s, P i - Q a * ∏ i ∈ s, Q i =
        (P a - Q a) * (∏ i ∈ s, P i) +
          Q a * ((∏ i ∈ s, P i) - ∏ i ∈ s, Q i) by ring]
    refine lt_of_le_of_lt (totalDegree_add _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
      rw [he, zero_add]
      exact Nat.lt_succ_of_le hprod
    · refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
      have := hq a
      have := ih h
      omega

theorem sum_shift {I σ K : Type*} [Field K] [Fintype K] [Fintype I]
    [Fintype σ] [DecidableEq σ] (L : I → MvPolynomial σ K)
    (hl : ∀ i, (L i).totalDegree ≤ 1)
    (hc : Fintype.card I = (Fintype.card K - 1) * Fintype.card σ) (d e : I → K) :
    (∑ x : σ → K, ∏ i, (eval x (L i) + d i)) =
      ∑ x : σ → K, ∏ i, (eval x (L i) + e i) := by
  classical
  rcases isEmpty_or_nonempty I with _ | _
  · simp
  let P (b : I → K) (i : I) := L i + C (b i)
  have hP (b : I → K) (i : I) : (P b i).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le (hl i) ?_)
    simp
  have hsub (i : I) : (P d i - P e i).totalDegree = 0 := by
    simp only [P, add_sub_add_left_eq_sub, ← map_sub, totalDegree_C]
  have h := degree_drop (P d) (P e) (hP d) (hP e) hsub univ univ_nonempty
  rw [card_univ, hc] at h
  have hzero := sum_eval_eq_zero _ h
  simpa only [map_sub, map_prod, P, map_add, eval_C, sum_sub_distrib, sub_eq_zero] using hzero

/-- A weighted indicator of pairings. There are two factors per ordered pair
of indices. The diagonal factors exclude zero. The other factors detect
start/end, start/start and end/end collisions. -/
theorem pairing_weight (hp : p = 2 * m + 1) :
    ∃ W : (Fin m → ZMod p) → (Fin m → ZMod p) → ZMod p,
      (∀ d, (∑ x, W d x) = ∑ x, W 1 x) ∧
      (∀ d x, (∀ i, d i ≠ 0) →
        (W d x ≠ 0 ↔ (∀ i, x i ≠ 0) ∧ (∀ i, x i + d i ≠ 0) ∧
          Injective x ∧ Injective (fun i => x i + d i) ∧
          (∀ i j, x i + d i ≠ x j))) ∧
      (∀ x (σ : Equiv.Perm (Fin m)), W 1 (x ∘ σ) = W 1 x) := by
  classical
  let f (d x : Fin m → ZMod p) (a : Fin m × Fin m × Bool) :=
    let i := a.1
    let j := a.2.1
    if i = j then if a.2.2 then x i + d i else x i
    else if a.2.2 then x i + d i - x j
    else if i < j then x i - x j else x i + d i - (x j + d j)
  let W (d x : Fin m → ZMod p) := ∏ a, f d x a
  refine ⟨W, ?_, ?_, ?_⟩
  · intro d
    let L (a : Fin m × Fin m × Bool) : MvPolynomial (Fin m) (ZMod p) :=
      if a.1 = a.2.1 then X a.1 else X a.1 - X a.2.1
    have hL (a) : (L a).totalDegree ≤ 1 := by
      unfold L
      split
      · simp
      · exact (totalDegree_sub _ _).trans (by simp)
    have hcard : Fintype.card (Fin m × Fin m × Bool) =
        (Fintype.card (ZMod p) - 1) * Fintype.card (Fin m) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card, hp,
        Nat.add_sub_cancel]
      ring
    have hf (e x : Fin m → ZMod p) (a) : f e x a = eval x (L a) + f e 0 a := by
      obtain ⟨i, j, b⟩ := a
      simp only [f, L, Pi.zero_apply]
      split_ifs <;> simp only [map_sub, eval_X] <;> ring
    have hw (e : Fin m → ZMod p) (x) :
        W e x = ∏ a, (eval x (L a) + f e 0 a) :=
      prod_congr rfl fun a _ => hf e x a
    simp_rw [hw]
    exact sum_shift L hL hcard (f d 0) (f 1 0)
  · intro d x hd
    rw [show W d x = ∏ a, f d x a from rfl, prod_ne_zero_iff]
    simp only [mem_univ, forall_true_left]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
      · simpa [f] using h (i, i, false)
      · simpa [f] using h (i, i, true)
      · intro i j hij
        rcases lt_trichotomy i j with l | l | l
        · exact False.elim (h (i, j, false) (by simp [f, l.ne, l, hij]))
        · exact l
        · exact False.elim (h (j, i, false) (by simp [f, l.ne, l, hij]))
      · intro i j hij
        change x i + d i = x j + d j at hij
        rcases lt_trichotomy i j with l | l | l
        · exact False.elim (h (j, i, false) (by simp [f, l.ne', not_lt.mpr l.le, hij]))
        · exact l
        · exact False.elim (h (i, j, false) (by simp [f, l.ne', not_lt.mpr l.le, hij]))
      · intro i j hij
        by_cases h' : i = j
        · subst j
          exact hd i (add_left_cancel (hij.trans (add_zero _).symm))
        · exact h (i, j, true) (by simp [f, h', hij])
    · rintro ⟨hx, hy, ix, iy, hxy⟩ ⟨i, j, b⟩
      by_cases e : i = j
      · cases b <;> simp [f, e, hx, hy]
      · have h1 := ix.ne e
        have h2 : x i + d i ≠ x j + d j := iy.ne e
        by_cases l : i < j <;> cases b <;> simp [f, e, l, sub_ne_zero, h1, h2, hxy]
  · intro x σ
    let τ := Equiv.prodCongr σ (Equiv.prodCongr σ (Equiv.refl Bool))
    refine Fintype.prod_equiv τ (f 1 (x ∘ σ)) (f 1 x) ?_
    rintro ⟨i, j, b⟩
    simp [τ, f, add_sub_add_right_eq_sub]

/-- Disjoint nonzero pairs use up precisely the punctured field. -/
theorem cover_pairs (hp : p = 2 * m + 1) {x y : Fin m → ZMod p}
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (ix : Injective x) (iy : Injective y) (hxy : ∀ i j, y i ≠ x j) :
    ∀ z : ZMod p, z ≠ 0 → (∃ i, x i = z) ∨ (∃ i, y i = z) := by
  classical
  let g (a : Fin m × Bool) := if a.2 then y a.1 else x a.1
  have ig : Injective g := by
    rintro ⟨i, b⟩ ⟨j, c⟩
    cases b <;> cases c <;> simp [g, ix.eq_iff, iy.eq_iff, hxy, Ne.symm (hxy j i)]
  have h : univ.image g = univ.erase (0 : ZMod p) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨⟨i, b⟩, _, rfl⟩ := mem_image.mp hz
      cases b <;> simp [g, hx, hy]
    · rw [card_image_of_injective _ ig, card_erase_of_mem (mem_univ _)]
      simp [ZMod.card, hp]
      omega
  intro z hz
  have hz' : z ∈ univ.image g := by rw [h]; simp [hz]
  obtain ⟨⟨i, b⟩, _, e⟩ := mem_image.mp hz'
  cases b
  · exact Or.inl ⟨i, e⟩
  · exact Or.inr ⟨i, e⟩

/-- With unit differences, membership of consecutive residues alternates. -/
theorem unit_alternates (hp : p = 2 * m + 1) {x : Fin m → ZMod p}
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, x i + 1 ≠ 0)
    (ix : Injective x) (iy : Injective (fun i => x i + 1))
    (hxy : ∀ i j, x i + 1 ≠ x j) (z : ZMod p) (hz : z ≠ 0) :
    z ∈ Set.range x ↔ z - 1 ∉ Set.range x := by
  constructor
  · rintro ⟨j, rfl⟩ ⟨i, h⟩
    exact hxy i j (eq_sub_iff_add_eq.mp h)
  · intro ht
    rcases cover_pairs hp hx hy ix iy hxy z hz with h | ⟨i, h⟩
    · exact h
    · exact False.elim (ht ⟨i, eq_sub_iff_add_eq.mpr h⟩)

theorem unit_perm {x y : Fin m → ZMod p} (iy : Injective y)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (ax : ∀ z : ZMod p, z ≠ 0 → (z ∈ Set.range x ↔ z - 1 ∉ Set.range x))
    (ay : ∀ z : ZMod p, z ≠ 0 → (z ∈ Set.range y ↔ z - 1 ∉ Set.range y)) :
    ∃ σ : Equiv.Perm (Fin m), y = x ∘ σ := by
  have alt (k : ℕ) (hk : k < p) : (k : ZMod p) ∈ Set.range x ↔
      (k : ZMod p) ∈ Set.range y := by
    induction k with
    | zero => simp [Set.mem_range, hx, hy]
    | succ k ih =>
      have hn : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro e
        have v := ZMod.val_natCast_of_lt hk
        rw [e, ZMod.val_zero] at v
        omega
      rw [ax _ hn, ay _ hn, Nat.cast_succ, add_sub_cancel_right, ih (by omega)]
  have he (i : Fin m) : ∃ j, x j = y i := by
    have h := alt (y i).val (y i).val_lt
    rw [ZMod.natCast_zmod_val] at h
    exact h.mpr ⟨i, rfl⟩
  choose f hf using he
  have hf' : Injective f := by
    intro i j hij
    apply iy
    rw [← hf i, ← hf j, hij]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf'), funext fun i => (hf i).symm⟩

theorem unit_example (hp : p = 2 * m + 1) :
    ∃ x : Fin m → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, x i + 1 ≠ 0) ∧
      Injective x ∧ Injective (fun i => x i + 1) ∧ ∀ i j, x i + 1 ≠ x j := by
  let x (i : Fin m) : ZMod p := ↑(2 * i.val + 1)
  have vx (i : Fin m) : (x i).val = 2 * i.val + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  have vy (i : Fin m) : (x i + 1).val = 2 * i.val + 1 + 1 := by
    unfold x
    rw [← Nat.cast_succ]
    exact ZMod.val_natCast_of_lt (by omega)
  refine ⟨x, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    have e := vx i
    rw [h, ZMod.val_zero] at e
    omega
  · intro i h
    have e := vy i
    rw [h, ZMod.val_zero] at e
    omega
  · intro i j h
    have e := congrArg ZMod.val h
    rw [vx, vx] at e
    exact Fin.ext (by omega)
  · intro i j h
    have e : (x i + 1).val = (x j + 1).val := congrArg ZMod.val h
    rw [vy, vy] at e
    exact Fin.ext (by omega)
  · intro i j h
    have e := congrArg ZMod.val h
    rw [vy, vx] at e
    omega

/-- The seating couples theorem of Preissmann and Mischler. The finite-field
sum argument follows Karasev and Petrov, arXiv:1005.1177, §2, first proof. -/
theorem prescribed_pairs (hp : p = 2 * m + 1) (d : Fin m → ZMod p) (hd : ∀ i, d i ≠ 0) :
    ∃ x : Fin m → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, x i + d i ≠ 0) ∧
      Injective x ∧ Injective (fun i => x i + d i) ∧ ∀ i j, x i + d i ≠ x j := by
  classical
  obtain ⟨W, hsum, good, sym⟩ := pairing_weight hp
  obtain ⟨b, hb, hb', ib, ib', hbxy⟩ := unit_example hp
  have h1 (x : Fin m → ZMod p) := good 1 x (by simp)
  have hw : W 1 b ≠ 0 := (h1 b).mpr ⟨hb, hb', ib, ib', hbxy⟩
  let reindex (σ : Equiv.Perm (Fin m)) := b ∘ σ
  have inj : Injective reindex := by
    intro σ τ e
    exact Equiv.ext fun i => ib (congrFun e i)
  have outside (x) (hx : x ∉ Set.range reindex) : W 1 x = 0 := by
    by_contra h
    obtain ⟨hx0, hx1, ix, ix', hxy⟩ := (h1 x).mp h
    obtain ⟨σ, he⟩ := unit_perm ix hb hx0 (unit_alternates hp hb hb' ib ib' hbxy)
      (unit_alternates hp hx0 hx1 ix ix' hxy)
    exact hx ⟨σ, he.symm⟩
  have count : (∑ x, W 1 x) = (m.factorial : ZMod p) * W 1 b := by
    rw [← Fintype.sum_of_injective reindex inj (fun _ => W 1 b) (W 1) outside
      (fun σ => (sym b σ).symm)]
    simp [Fintype.card_perm]
  have fact : (m.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
    omega
  have nz : (∑ x, W d x) ≠ 0 := by rw [hsum, count]; exact mul_ne_zero fact hw
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  exact ⟨x, (good d x hd).mp hx⟩

theorem jump {n : ℕ} (x d : ℕ) (hx : x < n) (hd : 2 * d ≤ n) :
    min (Nat.dist x ((x + d) % n)) (n - Nat.dist x ((x + d) % n)) = d := by
  by_cases h : x + d < n
  · rw [Nat.mod_eq_of_lt h]
    simp [Nat.dist]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [Nat.dist]
    omega

/-- Realize exactly half the nonzero vertices as starts, with the given labels.
The unused vertex is zero. -/
theorem polygon_pairs (L : List ℕ) (hp : p = 2 * L.length + 1)
    (legal : ∀ d ∈ L, 0 < d ∧ d ≤ p / 2) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  ∃ F : Multiset (List (Fin p)), (∀ l ∈ F, l.length = 2) ∧ F.card = L.length ∧
    (0 : Fin p) ::ₘ F.bind vertices = univ.val ∧ F.bind labels = (L : Multiset ℕ) := by
  classical
  intro f labels vertices
  let d (i : Fin L.length) := (L.get i : ZMod p)
  have hd (i : Fin L.length) := legal _ (L.get_mem i)
  have vd (i : Fin L.length) : (d i).val = L.get i :=
    ZMod.val_natCast_of_lt (by have := hd i; omega)
  have nz (i : Fin L.length) : d i ≠ 0 := by
    intro h
    have h' := vd i
    rw [h, ZMod.val_zero] at h'
    have := hd i
    omega
  obtain ⟨b, hb, he, ib, ie, hbe⟩ := prescribed_pairs hp d nz
  let v (z : ZMod p) : Fin p := ⟨z.val, z.val_lt⟩
  let path (i : Fin L.length) := [v (b i), v (b i + d i)]
  let T : Multiset (Fin L.length) := univ.val
  have size : T.card = L.length := by simp [T]
  refine ⟨T.map path, ?_, by rw [Multiset.card_map, size], ?_, ?_⟩
  · intro l hl
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hl
    rfl
  · rw [Multiset.bind_map]
    change (0 : Fin p) ::ₘ (T.bind fun i => ({v (b i)} : Multiset (Fin p)) +
      {v (b i + d i)}) = univ.val
    rw [Multiset.bind_add, Multiset.bind_singleton, Multiset.bind_singleton]
    symm
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset univ.nodup).mpr ?_) ?_
    · intro a _
      by_cases h : a = 0
      · simp [h]
      have ha : (a.val : ZMod p) ≠ 0 := by
        intro e
        have w := ZMod.val_natCast_of_lt a.isLt
        rw [e, ZMod.val_zero] at w
        exact h (Fin.ext w.symm)
      have va : v (a.val : ZMod p) = a := Fin.ext (ZMod.val_natCast_of_lt a.isLt)
      rw [Multiset.mem_cons, Multiset.mem_add]
      right
      rcases cover_pairs hp hb he ib ie hbe _ ha with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inl (Multiset.mem_map.mpr ⟨i, mem_univ i, (congrArg v hi).trans va⟩)
      · exact Or.inr (Multiset.mem_map.mpr ⟨i, mem_univ i, (congrArg v hi).trans va⟩)
    · rw [Multiset.card_cons, Multiset.card_add, Multiset.card_map, Multiset.card_map,
        size, Finset.card_val, Finset.card_univ, Fintype.card_fin]
      omega
  · rw [Multiset.bind_map]
    have profile : (fun i => labels (path i)) = fun i => ({L.get i} : Multiset ℕ) := by
      funext i
      change ({f (v (b i)) (v (b i + d i))} : Multiset ℕ) = _
      have hf : f (v (b i)) (v (b i + d i)) = L.get i := by
        simp only [f, v, ZMod.val_add, vd]
        exact jump _ _ (b i).val_lt (by have := hd i; omega)
      rw [hf]
    rw [profile, Multiset.bind_singleton, show T = univ.val from rfl,
      Fin.univ_val_map, List.ofFn_get]

/-- The first extra chord connects zero to a matched vertex. All components
now have two or three vertices, so every component has two distinct ends. -/
theorem cover_start (L : List ℕ) (hp : p = 2 * L.length + 1)
    (legal : ∀ d ∈ L, 0 < d ∧ d ≤ p / 2) (e : ℕ) (he : 0 < e) (se : e ≤ p / 2) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  ∃ F : Multiset (List (Fin p)), (∀ l ∈ F, 2 ≤ l.length) ∧ F.card = L.length ∧
    F.bind vertices = univ.val ∧ F.bind labels = e ::ₘ (L : Multiset ℕ) := by
  classical
  intro f labels vertices
  obtain ⟨F, two, size, cover, prof⟩ := polygon_pairs L hp legal
  let a : Fin p := ⟨e, by omega⟩
  have a0 : a ≠ 0 := by intro h; exact he.ne' (congrArg Fin.val h)
  have fa : f 0 a = e := by simp [f, a, Nat.dist]; omega
  have ha : a ∈ (0 : Fin p) ::ₘ F.bind vertices := by
    rw [cover]
    exact mem_univ a
  obtain ⟨l, hl, hal⟩ := Multiset.mem_bind.mp ((Multiset.mem_cons.mp ha).resolve_left a0)
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hl
  have rest (w) (hw : w ∈ T) : 2 ≤ w.length :=
    (two w (by rw [hT]; exact Multiset.mem_cons_of_mem hw)).ge
  obtain ⟨x, y, rfl⟩ : ∃ x y, l = [x, y] := List.length_eq_two.mp (two l hl)
  have orient : ∃ b, vertices [a, b] = vertices [x, y] ∧ labels [a, b] = labels [x, y] := by
    change a ∈ ([x, y] : List (Fin p)) at hal
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hal
    rcases hal with hx | hy
    · exact ⟨y, by rw [hx], by rw [hx]⟩
    · refine ⟨x, ?_, ?_⟩
      · rw [hy]
        exact Multiset.cons_swap y x 0
      · rw [hy]
        change ({f y x} : Multiset ℕ) = {f x y}
        rw [show f y x = f x y by simp [f, Nat.dist_comm]]
  obtain ⟨b, vb, lb⟩ := orient
  refine ⟨[0, a, b] ::ₘ T, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases Multiset.mem_cons.mp hw with rfl | h
    · simp
    · exact rest w h
  · rw [hT, Multiset.card_cons] at size
    rwa [Multiset.card_cons]
  · rw [hT, Multiset.cons_bind] at cover
    rw [Multiset.cons_bind, show vertices [0, a, b] = 0 ::ₘ vertices [a, b] from rfl,
      vb, Multiset.cons_add]
    exact cover
  · rw [hT, Multiset.cons_bind] at prof
    rw [Multiset.cons_bind, show labels [0, a, b] = f 0 a ::ₘ labels [a, b] from rfl,
      lb, fa, Multiset.cons_add, prof]

theorem head_mem' {V : Type*} (z : V) {l : List V} (h : l ≠ []) : l.headD z ∈ l := by
  cases l with
  | nil => contradiction
  | cons => simp

theorem two_ends {V : Type*} (z : V) {l : List V}
    (nd : l.Nodup) (long : 2 ≤ l.length) : l.headD z ≠ l.reverse.headD z := by
  cases l with
  | nil => simp at long
  | cons a t =>
    have tn : t.reverse ≠ [] := by
      intro ht
      have hl := congrArg List.length ht
      simp at hl
      simp [hl] at long
    have last : (t.reverse ++ [a]).headD z ∈ t.reverse := by
      generalize t.reverse = u at *
      cases u with
      | nil => contradiction
      | cons => simp
    rw [List.headD_cons, List.reverse_cons]
    intro e
    exact (List.nodup_cons.mp nd).1 (e.symm ▸ List.mem_reverse.mp last)

theorem reverse_profile {V A : Type*} (f : V → V → A) (sym : ∀ x y, f x y = f y x)
    (l : List V) :
    let labels (u : List V) : Multiset A := u.zipWith f u.tail
    labels l.reverse = labels l := by
  intro labels
  cases l with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b u =>
      rw [List.reverse_cons]
      have h : labels ((b :: u).reverse ++ [a]) =
          f b a ::ₘ (labels (b :: u) + labels [a]) :=
        ChordForests.splice_labels f sym b a u []
      rw [h, show labels [a] = 0 from rfl, add_zero, sym]
      rfl

theorem orient {V A : Type*} [DecidableEq V] (z : V)
    (f : V → V → A) (sym : ∀ x y, f x y = f y x)
    (l : List V) (ne : l ≠ []) (a : V) (ha : a ∈ ({l.headD z, l.reverse.headD z} : Finset V)) :
    let labels (u : List V) : Multiset A := u.zipWith f u.tail
    ∃ t, (a :: t : List V).length = l.length ∧
      ((a :: t : List V) : Multiset V) = (l : Multiset V) ∧ labels (a :: t) = labels l := by
  intro labels
  have h (u : List V) (hu : u ≠ []) : u.headD z :: u.tail = u := by
    cases u with
    | nil => contradiction
    | cons => rfl
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨l.tail, by rw [h _ ne], by rw [h _ ne], by rw [h _ ne]⟩
  · refine ⟨l.reverse.tail, ?_⟩
    rw [h _ (by simpa using ne), List.length_reverse, Multiset.coe_reverse]
    exact ⟨rfl, rfl, reverse_profile f sym l⟩

/-- Two commuting shifts force a corner once more than half the sites
are occupied. Translate the overlap of S and S+a by b. Unless a corner
occurs, the result is disjoint from their union. -/
theorem corner {n : ℕ} [NeZero n] (S : Finset (Fin n)) (many : n < 2 * S.card)
    (a b : Fin n) :
    ∃ x ∈ S, ∃ y ∈ S, (y = x + a ∨ x = y + a) ∧ x + b ∈ S := by
  let A := S.image (Equiv.addRight a)
  let I := S ∩ A
  let J := I.image (Equiv.addRight b)
  have overlap : ¬ Disjoint (S ∪ A) J := by
    intro dis
    have h := card_le_univ ((S ∪ A) ∪ J)
    rw [card_union_of_disjoint dis, Fintype.card_fin,
      show J.card = (S ∩ A).card from card_image_of_injective _ (Equiv.addRight b).injective,
      card_union_add_card_inter,
      show A.card = S.card from card_image_of_injective _ (Equiv.addRight a).injective] at h
    omega
  obtain ⟨t, ht, hj⟩ := not_disjoint_iff.mp overlap
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
  obtain ⟨hv, hva⟩ := mem_inter.mp hv
  obtain ⟨u, hu, h⟩ := mem_image.mp hva
  change u + a = v at h
  subst v
  rcases mem_union.mp ht with h' | h'
  · exact ⟨_, hv, u, hu, Or.inr rfl, h'⟩
  · obtain ⟨w, hw, eq⟩ := mem_image.mp h'
    change w + a = u + a + b at eq
    rw [add_right_comm u a b] at eq
    exact ⟨u, hu, _, hv, Or.inl rfl, add_right_cancel eq ▸ hw⟩

theorem end_set (F : Multiset (List (Fin p))) (long : ∀ l ∈ F, 2 ≤ l.length)
    (nd : (F.bind fun l => (l : Multiset (Fin p))).Nodup) :
  let E (l : List (Fin p)) : Finset (Fin p) := {l.headD 0, l.reverse.headD 0}
  ∃ S : Finset (Fin p), S.card = 2 * F.card ∧ ∀ x, x ∈ S ↔ ∃ l ∈ F, x ∈ E l := by
  intro E
  let B (l) := (E l).val
  have step (T : Multiset (List (Fin p))) (inc : T ≤ F) :
      T.bind B ≤ T.bind (fun l => (l : Multiset (Fin p))) ∧
      (T.bind B).card = 2 * T.card := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons l T ih =>
      have hl := Multiset.mem_of_le inc (Multiset.mem_cons_self l T)
      obtain ⟨R, eq⟩ := Multiset.exists_cons_of_mem hl
      have nod : l.Nodup := by
        have h := nd
        rw [eq, Multiset.cons_bind, Multiset.nodup_add] at h
        exact h.1
      have ne : l ≠ [] := by rintro rfl; simpa using long [] hl
      have sub : B l ≤ (l : Multiset (Fin p)) := by
        apply (Multiset.le_iff_subset (E l).nodup).mpr
        intro a ha
        change a ∈ E l at ha
        simp only [E, mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact head_mem' 0 ne
        · exact List.mem_reverse.mp (head_mem' 0 (by simpa using ne))
      have size : (B l).card = 2 := card_pair (two_ends 0 nod (long l hl))
      obtain ⟨le, count⟩ := ih ((Multiset.le_cons_self _ _).trans inc)
      rw [Multiset.cons_bind, Multiset.cons_bind, Multiset.card_add, Multiset.card_cons]
      exact ⟨add_le_add sub le, by omega⟩
  obtain ⟨le, count⟩ := step F le_rfl
  refine ⟨(F.bind B).toFinset, (Multiset.toFinset_card_of_nodup
    (Multiset.nodup_of_le le nd)).trans count, ?_⟩
  intro x
  rw [Multiset.mem_toFinset, Multiset.mem_bind]
  rfl

theorem translation {n : ℕ} [NeZero n] (d : ℕ) (pos : 0 < d) (hd : 2 * d < n) :
  ∃ ρ : Equiv.Perm (Fin n), (∀ x, ρ (ρ x) ≠ x) ∧
    ∀ x, min (Nat.dist x.val (ρ x).val) (n - Nat.dist x.val (ρ x).val) = d := by
  let a : Fin n := ⟨d, by omega⟩
  let ρ := Equiv.addRight a
  refine ⟨ρ, ?_, fun x => jump _ _ x.isLt hd.le⟩
  intro x h
  change x + a + a = x at h
  rw [add_assoc] at h
  have e := congrArg Fin.val (add_left_cancel (h.trans (add_zero x).symm))
  change (d + d) % n = 0 at e
  rw [Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- Among sufficiently many nontrivial paths, at most one legal distance
can fail to occur between ends of distinct paths. This only needs disjoint
paths, so one can reserve two other components for a cut. -/
theorem two_choices (F : Multiset (List (Fin p))) (long : ∀ l ∈ F, 2 ≤ l.length)
    (nd : (F.bind fun l => (l : Multiset (Fin p))).Nodup)
    (many : p < 4 * F.card) (d e : ℕ) (hd : 0 < d ∧ 2 * d < p)
    (he : 0 < e ∧ 2 * e < p) (ne : d ≠ e) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let E (l : List (Fin p)) : Finset (Fin p) := {l.headD 0, l.reverse.headD 0}
  ∃ l k R, F = l ::ₘ k ::ₘ R ∧ ∃ x ∈ E l, ∃ y ∈ E k, f x y = d ∨ f x y = e := by
  intro f E
  obtain ⟨S, size, ends⟩ := end_set F long nd
  let a : Fin p := ⟨d, by omega⟩
  let b : Fin p := ⟨e, by omega⟩
  obtain ⟨x, hx, y, hy, step, hz⟩ := corner S (by omega) a b
  have fy : f x y = d := by
    rcases step with h | h
    · rw [h]
      exact jump _ _ x.isLt hd.2.le
    · rw [show f x y = f y x by simp [f, Nat.dist_comm], h]
      exact jump _ _ y.isLt hd.2.le
  have fz : f x (x + b) = e := jump _ _ x.isLt he.2.le
  have xy : x ≠ y := by rintro rfl; simp [f, Nat.dist] at fy; omega
  have xz : x ≠ x + b := by
    intro h
    rw [← h] at fz
    simp [f, Nat.dist] at fz
    omega
  have yz : y ≠ x + b := by intro h; rw [h] at fy; exact ne (fy.symm.trans fz)
  obtain ⟨l, hl, xl⟩ := (ends x).mp hx
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hl
  by_contra bad
  have same (u) (hu : u ∈ S) (hit : f x u = d ∨ f x u = e) : u ∈ E l := by
    obtain ⟨k, hk, uk⟩ := (ends u).mp hu
    rw [hT, Multiset.mem_cons] at hk
    rcases hk with rfl | h
    · exact uk
    · obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem h
      exact (bad ⟨l, k, R, hT, x, xl, u, uk, hit⟩).elim
  have yl := same y hy (Or.inl fy)
  have zl := same _ hz (Or.inr fz)
  change x ∈ E l at xl
  simp only [E, mem_insert, mem_singleton] at xl yl zl
  exact (show False by
    rcases xl with xh | xh <;> rcases yl with yh | yh <;> rcases zl with zh | zh <;>
      first | exact xy (xh.trans yh.symm) | exact xz (xh.trans zh.symm) |
        exact yz (yh.trans zh.symm))

theorem legal_edge {n : ℕ} (x y : Fin n) (ne : x ≠ y) :
    let e := min (Nat.dist x.val y.val) (n - Nat.dist x.val y.val)
    0 < e ∧ e ≤ n / 2 := by
  have h : x.val ≠ y.val := fun h => ne (Fin.ext h)
  simp only [Nat.dist]
  omega

theorem two_neighbors (d : ℕ) (pos : 0 < d) (hd : 2 * d < p) (x : Fin p) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  ∃ y z : Fin p, y ≠ z ∧ f x y = d ∧ f x z = d := by
  intro f
  obtain ⟨ρ, per, hρ⟩ := translation d pos hd
  refine ⟨ρ x, ρ.symm x, fun h => per x (by rw [h, ρ.apply_symm_apply]), hρ x, ?_⟩
  have h := hρ (ρ.symm x)
  rw [ρ.apply_symm_apply] at h
  simpa [f, Nat.dist_comm] using h

theorem limited_neighbors {n : ℕ} (z x u v : Fin n) (xu : x ≠ u) (xv : x ≠ v)
    (uv : u ≠ v) :
    let f (a b : Fin n) := min (Nat.dist a.val b.val) (n - Nat.dist a.val b.val)
    f z u ≠ f z x ∨ f z v ≠ f z x := by
  intro f
  have hxu : x.val ≠ u.val := fun h => xu (Fin.ext h)
  have hxv : x.val ≠ v.val := fun h => xv (Fin.ext h)
  have huv : u.val ≠ v.val := fun h => uv (Fin.ext h)
  let d := f z x
  have side (a : Fin n) (h : f z a = d) :
      a.val = (if z.val + d < n then z.val + d else z.val + d - n) ∨
      a.val = (if d ≤ z.val then z.val - d else n + z.val - d) := by
    simp only [f, Nat.dist] at h
    split_ifs <;> omega
  by_contra! h
  have hx := side x rfl
  have hu := side u h.1
  have hv := side v h.2
  grind

theorem no_triangle (large : 3 < p) (x y z : Fin p) (d : ℕ) (pos : 0 < d) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  f x y = d → f x z = d → f y z ≠ d := by
  intro f h1 h2 h3
  have ht : p = 3 * d := by
    simp only [f, Nat.dist] at h1 h2 h3
    omega
  have pr := (Fact.out : p.Prime)
  have div := pr.dvd_mul.mp (show p ∣ 3 * d by rw [← ht])
  rcases div with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  · have := Nat.le_of_dvd pos h
    omega

/-- A path on at most three sites cannot contain both neighbors of
each of its endpoints at the specified distance. -/
theorem escape (large : 3 < p) (l : List (Fin p)) (ne : l ≠ [])
    (small : l.length ≤ 3) (d : ℕ) (pos : 0 < d) (hd : 2 * d < p) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let E (l : List (Fin p)) : Finset (Fin p) := {l.headD 0, l.reverse.headD 0}
  ∃ x ∈ E l, ∃ z ∉ l, f x z = d := by
  intro f E
  by_contra bad
  have need (x) (hx : x ∈ E l) :
      ∃ y ∈ l, ∃ z ∈ l, y ≠ z ∧ y ≠ x ∧ z ≠ x ∧ f x y = d ∧ f x z = d := by
    obtain ⟨y, z, yz, hy, hz⟩ := two_neighbors d pos hd x
    refine ⟨y, by by_contra h; exact bad ⟨x, hx, y, h, hy⟩, z,
      by by_contra h; exact bad ⟨x, hx, z, h, hz⟩, yz, ?_, ?_, hy, hz⟩
    · rintro rfl
      simp [Nat.dist] at hy
      omega
    · rintro rfl
      simp [Nat.dist] at hz
      omega
  cases l with
  | nil => contradiction
  | cons a t =>
    have first := need a (by simp [E])
    cases t with
    | nil => simp at first
    | cons b t =>
      cases t with
      | nil => simp at first
      | cons c t =>
        have ht : t = [] := by
          apply List.length_eq_zero_iff.mp
          simp at small
          omega
        subst t
        have last := need c (by simp [E])
        have no := no_triangle large a b c d pos
        have sym (x y) : f x y = f y x := by simp [f, Nat.dist_comm]
        change f a b = d → f a c = d → f b c ≠ d at no
        simp only [List.mem_cons, List.not_mem_nil, or_false] at first last
        obtain ⟨y, hy, z, hz, yz, ya, za, fy, fz⟩ := first
        have first' : f a b = d ∧ f a c = d := by
          rcases hy.resolve_left ya with rfl | rfl <;>
            rcases hz.resolve_left za with rfl | rfl
          · exact (yz rfl).elim
          · exact ⟨fy, fz⟩
          · exact ⟨fz, fy⟩
          · exact (yz rfl).elim
        obtain ⟨u, hu, v, hv, uv, uc, vc, fu, fv⟩ := last
        apply no first'.1 first'.2
        rw [sym b c]
        have hb : u = b ∨ v = b := by
          rcases hu with h | h
          · exact Or.inr ((hv.resolve_left (fun h' => uv (h.trans h'.symm))).resolve_right vc)
          · exact Or.inl (h.resolve_right uc)
        rcases hb with rfl | rfl
        · exact fu
        · exact fv

theorem short_component {n : ℕ} (F : Multiset (List (Fin n)))
    (full : F.bind (fun l => (l : Multiset (Fin n))) = univ.val)
    (many : n < 4 * F.card)
    (reg : ∃ a T, F = a ::ₘ T ∧ a ≠ [] ∧ ∀ l ∈ T, 2 ≤ l.length) :
    ∃ a T, F = a ::ₘ T ∧ a ≠ [] ∧ a.length ≤ 3 ∧ ∀ l ∈ T, 2 ≤ l.length := by
  obtain ⟨a, T, rfl, ne, long⟩ := reg
  by_cases h : a.length ≤ 3
  · exact ⟨a, T, rfl, ne, h, long⟩
  have short : ∃ b ∈ T, b.length ≤ 3 := by
    by_contra! bad
    have bound (R : Multiset (List (Fin n))) (hr : R ≤ T) :
        4 * R.card ≤ (R.bind fun l => (l : Multiset (Fin n))).card := by
      induction R using Multiset.induction_on with
      | empty => simp
      | cons l R ih =>
        have := bad l (Multiset.mem_of_le hr (Multiset.mem_cons_self l R))
        have hr' := ih ((Multiset.le_cons_self _ _).trans hr)
        rw [Multiset.cons_bind, Multiset.card_add, Multiset.coe_card, Multiset.card_cons]
        omega
    have total := congrArg Multiset.card full
    rw [Multiset.cons_bind, Multiset.card_add, Multiset.coe_card, Finset.card_val,
      Finset.card_univ, Fintype.card_fin] at total
    rw [Multiset.card_cons] at many
    have := bound T le_rfl
    omega
  obtain ⟨b, hb, sb⟩ := short
  have lb := long b hb
  obtain ⟨R, e⟩ := Multiset.exists_cons_of_mem hb
  refine ⟨b, a ::ₘ R, by rw [e, Multiset.cons_swap], by rintro rfl; simp at lb, sb, ?_⟩
  intro u hu
  rcases Multiset.mem_cons.mp hu with rfl | h'
  · omega
  · exact long u (by rw [e]; exact Multiset.mem_cons_of_mem h')

/-- Decompose a walk at any specified label, with both pieces oriented
towards the cut. -/
theorem split_edge {V A : Type*} (g : V → V → A) (l : List V) (c : A)
    (mem : c ∈ (l.zipWith g l.tail : Multiset A)) :
    ∃ u v us vs, l = (u :: us).reverse ++ v :: vs ∧ g u v = c := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    cases l with
    | nil => simp at mem
    | cons b t =>
      change c ∈ g a b ::ₘ ((b :: t).zipWith g t : Multiset A) at mem
      rcases Multiset.mem_cons.mp mem with h | h
      · exact ⟨a, b, [], t, rfl, h.symm⟩
      obtain ⟨u, v, us, vs, ep, ec⟩ := ih h
      exact ⟨u, v, us ++ [a], vs, by simp [ep], ec⟩

theorem map_profile {V A B : Type*} (f : V → V → A) (g : V → V → B) (q : B → A)
    (h : ∀ a b, q (g a b) = f a b) (F : Multiset (List V)) :
    (F.bind fun l => (l.zipWith g l.tail : Multiset B)).map q =
      F.bind fun l => (l.zipWith f l.tail : Multiset A) := by
  have walk (l : List V) :
      (l.zipWith g l.tail).map q = l.zipWith f l.tail := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      cases l with
      | nil => rfl
      | cons v t =>
        simp only [List.tail_cons, List.zipWith_cons_cons, List.map_cons, h] at ih ⊢
        rw [ih]
  induction F using Multiset.induction_on with
  | empty => simp
  | cons l F ih =>
    rw [Multiset.cons_bind, Multiset.cons_bind, Multiset.map_add, ih, Multiset.map_coe, walk]

/-- If the target z is not already an end, one of its incident edges
has length different from the incoming length. Mark all edges touching z. -/
theorem marked_edge {n : ℕ} [NeZero n] (l : List (Fin n)) (nd : l.Nodup)
    (x z : Fin n) (out : x ∉ l) (hz : z ∈ l) :
  let f (x y : Fin n) := min (Nat.dist x.val y.val) (n - Nat.dist x.val y.val)
  let g (u v : Fin n) := (f u v, decide (u = z ∨ v = z))
  z ∈ ({l.headD 0, l.reverse.headD 0} : Finset (Fin n)) ∨
    ∃ e : ℕ, 0 < e ∧ e ≤ n / 2 ∧ f x z ≠ e ∧ (e, true) ∈
      (l.zipWith g l.tail : Multiset (ℕ × Bool)) := by
  intro f g
  have sym (a b) : f a b = f b a := by simp [f, Nat.dist_comm]
  have sg (a b) : g a b = g b a := by simp only [g, sym a b, or_comm]
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem hz
  obtain ⟨A, eP⟩ : ∃ A : List (Fin n), P = A.reverse :=
    ⟨P.reverse, (List.reverse_reverse P).symm⟩
  rw [eP] at nd out ⊢
  cases A with
  | nil => left; simp
  | cons u us =>
    cases Q with
    | nil => left; simp
    | cons v vs =>
      right
      have no : (((u :: us : List (Fin n)) : Multiset (Fin n)) +
          ((z :: v :: vs : List (Fin n)) : Multiset (Fin n))).Nodup := by
        change (((u :: us).reverse ++ z :: v :: vs : List (Fin n)) : Multiset (Fin n)).Nodup at nd
        simpa only [← Multiset.coe_add, Multiset.coe_reverse] using nd
      have dis : u ∉ z :: v :: vs :=
        Multiset.disjoint_left.mp (Multiset.nodup_add.mp no).2.2 (by simp)
      have zu : z ≠ u := by intro h; exact dis (by simp [h])
      have uv : u ≠ v := by intro h; exact dis (by simp [h])
      have zv : z ≠ v := by
        have h : (z :: v :: vs).Nodup := (Multiset.nodup_add.mp no).2.1
        exact fun e => (List.nodup_cons.mp h).1 (by simp [e])
      have xu : x ≠ u := by intro h; exact out (by simp [h])
      have xv : x ≠ v := by intro h; exact out (by simp [h])
      let M (w : List (Fin n)) : Multiset (ℕ × Bool) := w.zipWith g w.tail
      have parts : M ((u :: us).reverse ++ z :: v :: vs) =
          g u z ::ₘ (M (u :: us) + M (z :: v :: vs)) :=
        ChordForests.splice_labels g sg u z us (v :: vs)
      change ∃ e, 0 < e ∧ e ≤ n / 2 ∧ f x z ≠ e ∧
        (e, true) ∈ M ((u :: us).reverse ++ z :: v :: vs)
      rw [parts, sym x z]
      rcases limited_neighbors z x u v xu xv uv with hu | hv
      · have legal := legal_edge z u zu
        exact ⟨f z u, legal.1, legal.2, Ne.symm hu,
          Multiset.mem_cons.mpr (Or.inl (by simp [g, sym u z]))⟩
      · have legal := legal_edge z v zv
        refine ⟨f z v, legal.1, legal.2, Ne.symm hv, Multiset.mem_cons_of_mem
          (Multiset.mem_add.mpr (Or.inr ?_))⟩
        rw [show M (z :: v :: vs) = g z v ::ₘ M (v :: vs) from rfl]
        exact Multiset.mem_cons.mpr (Or.inl (by simp [g]))

theorem orient_marked {A : Type*} (g : Fin p → Fin p → A) (sg : ∀ x y, g x y = g y x)
    (F : Multiset (List (Fin p))) (q : ℕ) (hq : 1 ≤ q)
    (long : ∀ l ∈ F, q ≤ l.length) (d e : ℕ) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let E (l : List (Fin p)) : Finset (Fin p) := {l.headD 0, l.reverse.headD 0}
  (∃ l k R, F = l ::ₘ k ::ₘ R ∧ ∃ x ∈ E l, ∃ y ∈ E k, f x y = d ∨ f x y = e) →
  let labels (l : List (Fin p)) : Multiset A := l.zipWith g l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  ∃ u v : Fin p, ∃ us vs : List (Fin p), ∃ R : Multiset (List (Fin p)),
    (∀ w ∈ R, q ≤ w.length) ∧ R.card + 2 = F.card ∧
    vertices (u :: us) + (vertices (v :: vs) + R.bind vertices) = F.bind vertices ∧
    labels (u :: us) + (labels (v :: vs) + R.bind labels) = F.bind labels ∧
    (f u v = d ∨ f u v = e) := by
  intro f E joinable labels vertices
  obtain ⟨l, k, R, eq, x, hx, y, hy, hit⟩ := joinable
  subst F
  have hl := long l (by simp)
  have hk := long k (by simp)
  obtain ⟨xs, _, vx, px⟩ := orient 0 g sg l (by rintro rfl; simp at hl; omega) x hx
  obtain ⟨ys, _, vy, py⟩ := orient 0 g sg k (by rintro rfl; simp at hk; omega) y hy
  refine ⟨x, y, xs, ys, R, fun w h => long _ (by simp [h]), by simp, ?_, ?_, hit⟩
  · simp only [Multiset.cons_bind, vertices, vx, vy]
  · change labels (x :: xs) = labels l at px
    change labels (y :: ys) = labels k at py
    simp only [Multiset.cons_bind, px, py]

/-- Join two paths by either d or e. In the latter case the mark survives.
Cut the marked edge, restoring the exact original profile while exposing z. -/
theorem restore_mark (T : Multiset (List (Fin p)))
    (q : ℕ) (hq : 1 ≤ q) (upper : q ≤ 2) (long : ∀ l ∈ T, q ≤ l.length)
    (d e : ℕ) (z : Fin p) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let E (l : List (Fin p)) : Finset (Fin p) := {l.headD 0, l.reverse.headD 0}
  (∃ l k R, T = l ::ₘ k ::ₘ R ∧ ∃ x ∈ E l, ∃ y ∈ E k, f x y = d ∨ f x y = e) →
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  let g (u v : Fin p) := (f u v, decide (u = z ∨ v = z))
  let marks (l : List (Fin p)) : Multiset (ℕ × Bool) := l.zipWith g l.tail
  (e, true) ∈ T.bind marks →
    (∃ u v : Fin p, ∃ us vs : List (Fin p), ∃ R : Multiset (List (Fin p)),
      (∀ w ∈ R, q ≤ w.length) ∧ R.card + 2 = T.card ∧
      vertices (u :: us) + (vertices (v :: vs) + R.bind vertices) = T.bind vertices ∧
      labels (u :: us) + (labels (v :: vs) + R.bind labels) = T.bind labels ∧ f u v = d) ∨
    (∃ ys s, ∃ R : Multiset (List (Fin p)), s ≠ [] ∧ (∀ w ∈ R, q ≤ w.length) ∧
      R.card + 2 = T.card ∧
      vertices (z :: ys) + (vertices s + R.bind vertices) = T.bind vertices ∧
      labels (z :: ys) + (labels s + R.bind labels) = T.bind labels) := by
  intro f E joinable labels vertices g marks mark
  have sym (x y : Fin p) : f x y = f y x := by simp [f, Nat.dist_comm]
  have sg (u v) : g u v = g v u := by simp only [g, sym u v, or_comm]
  have proj (U : Multiset (List (Fin p))) :
      (U.bind marks).map Prod.fst = U.bind labels :=
    map_profile f g Prod.fst (fun _ _ => rfl) U
  obtain ⟨u, v, us, vs, R, hR, sr, vr, pr, choice⟩ :=
    orient_marked g sg T q hq long d e joinable
  change vertices (u :: us) + (vertices (v :: vs) + R.bind vertices) = T.bind vertices at vr
  change marks (u :: us) + (marks (v :: vs) + R.bind marks) = T.bind marks at pr
  change f u v = d ∨ f u v = e at choice
  rcases choice with win | moved
  · left
    refine ⟨u, v, us, vs, R, hR, sr, vr, ?_, win⟩
    have eq : ((u :: us) ::ₘ (v :: vs) ::ₘ R).bind marks = T.bind marks := by
      rw [Multiset.cons_bind, Multiset.cons_bind, pr]
    have h := congrArg (Multiset.map Prod.fst) eq
    rwa [proj, proj, Multiset.cons_bind, Multiset.cons_bind] at h
  right
  let j := (u :: us).reverse ++ v :: vs
  let W := j ::ₘ R
  have jv : vertices j = vertices (u :: us) + vertices (v :: vs) := by
    simp only [vertices, j, ← Multiset.coe_add, Multiset.coe_reverse]
  have jp : marks j = g u v ::ₘ (marks (u :: us) + marks (v :: vs)) :=
    ChordForests.splice_labels g sg u v us vs
  have wv : W.bind vertices = T.bind vertices := by
    unfold W
    rw [Multiset.cons_bind, jv, add_assoc, vr]
  have wp : W.bind marks = g u v ::ₘ T.bind marks := by
    unfold W
    rw [Multiset.cons_bind, jp, Multiset.cons_add, add_assoc, pr]
  have wl : W.bind labels = e ::ₘ T.bind labels := by
    rw [← proj, wp, Multiset.map_cons, proj, ← moved]
  have old : (e, true) ∈ W.bind marks := by rw [wp]; exact Multiset.mem_cons_of_mem mark
  obtain ⟨l, hl, hm⟩ := Multiset.mem_bind.mp old
  obtain ⟨L, eq⟩ := Multiset.exists_cons_of_mem hl
  have count : L.card + 2 = T.card := by
    have h := congrArg Multiset.card eq
    simp only [W, Multiset.card_cons] at h
    omega
  have rest (a) (ha : a ∈ L) : q ≤ a.length := by
    have h : a ∈ W := by rw [eq]; exact Multiset.mem_cons_of_mem ha
    rcases Multiset.mem_cons.mp h with rfl | h'
    · simp [j]
      omega
    · exact hR _ h'
  obtain ⟨a, b, as', bs, hl', heq⟩ := split_edge g l (e, true) hm
  have dist : f a b = e := congrArg Prod.fst heq
  have which : a = z ∨ b = z := of_decide_eq_true (congrArg Prod.snd heq)
  have lv : vertices l = vertices (a :: as') + vertices (b :: bs) := by
    simp only [hl', vertices, ← Multiset.coe_add, Multiset.coe_reverse]
  have lp : labels l = e ::ₘ (labels (a :: as') + labels (b :: bs)) := by
    rw [hl', ← dist]
    exact ChordForests.splice_labels f sym a b as' bs
  rw [eq, Multiset.cons_bind, lv] at wv
  rw [eq, Multiset.cons_bind, lp, Multiset.cons_add, Multiset.cons_inj_right] at wl
  rcases which with rfl | rfl
  · exact ⟨as', b :: bs, L, by simp, rest, count, by rwa [← add_assoc], by rwa [← add_assoc]⟩
  · refine ⟨bs, a :: as', L, by simp, rest, count, ?_, ?_⟩
    · rw [← add_assoc, add_comm (vertices _), wv]
    · rw [← add_assoc, add_comm (labels _), wl]

/-- A cut and a compensating join. Use the exceptional path (if any) first,
so that after the next splice there can still be at most one singleton. -/
theorem quarter_expose (large : 3 < p) (F : Multiset (List (Fin p)))
    (full : F.bind (fun l => (l : Multiset (Fin p))) = univ.val)
    (reg : ∃ a T, F = a ::ₘ T ∧ a ≠ [] ∧ ∀ l ∈ T, 2 ≤ l.length)
    (many : p + 4 < 4 * F.card) (d : ℕ) (pos : 0 < d) (hd : 2 * d < p) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  ∃ x y : Fin p, ∃ xs ys : List (Fin p), ∃ R : Multiset (List (Fin p)),
    ((∀ w ∈ R, 2 ≤ w.length) ∨ (∃ a T, R = a ::ₘ T ∧ a ≠ [] ∧ ∀ l ∈ T, 2 ≤ l.length)) ∧
    R.card + 2 = F.card ∧ vertices (x :: xs) + (vertices (y :: ys) + R.bind vertices) =
      univ.val ∧ labels (x :: xs) + (labels (y :: ys) + R.bind labels) = F.bind labels ∧
    f x y = d := by
  intro f labels vertices
  have sym (x y : Fin p) : f x y = f y x := by simp [f, Nat.dist_comm]
  obtain ⟨a, T, eq, ne, small, long⟩ := short_component F full (by omega) reg
  obtain ⟨x, hx, z, out, hit⟩ := escape large a ne small d pos hd
  change f x z = d at hit
  have mem : z ∈ F.bind vertices := by rw [full]; exact mem_univ z
  rw [eq, Multiset.cons_bind] at mem
  obtain ⟨b, hb, hz⟩ := Multiset.mem_bind.mp ((Multiset.mem_add.mp mem).resolve_left out)
  obtain ⟨U, hT⟩ := Multiset.exists_cons_of_mem hb
  obtain ⟨xs, _, vx, px⟩ := orient 0 f sym a ne x hx
  change vertices (x :: xs) = vertices a at vx
  change labels (x :: xs) = labels a at px
  have cv : vertices a + T.bind vertices = univ.val := by
    change F.bind vertices = univ.val at full
    rwa [eq, Multiset.cons_bind] at full
  have cp : labels a + T.bind labels = F.bind labels := by rw [eq, Multiset.cons_bind]
  have hnd : (vertices a + T.bind vertices).Nodup := cv.symm ▸ univ.nodup
  rw [Multiset.nodup_add] at hnd
  have nb : b.Nodup := by
    have h := hnd.2.1
    rw [hT, Multiset.cons_bind, Multiset.nodup_add] at h
    exact h.1
  have xb : x ∉ b := by
    have ha : x ∈ vertices a := by rw [← vx]; simp [vertices]
    exact fun h => Multiset.disjoint_left.mp hnd.2.2 ha (Multiset.mem_bind.mpr ⟨b, hb, h⟩)
  have sc : F.card = T.card + 1 := by rw [eq, Multiset.card_cons]
  rcases marked_edge b nb x z xb hz with direct | ⟨e, ep, es, diff, mark⟩
  · obtain ⟨ys, _, vy, py⟩ := orient 0 f sym b
      (by rintro rfl; simpa using long [] hb) z direct
    change vertices (z :: ys) = vertices b at vy
    change labels (z :: ys) = labels b at py
    have hU (l) (hl : l ∈ U) := long l (by rw [hT]; exact Multiset.mem_cons_of_mem hl)
    refine ⟨x, z, xs, ys, U, Or.inl hU, ?_, ?_, ?_, hit⟩
    · rw [sc, hT, Multiset.card_cons]
    · rw [← cv, hT, Multiset.cons_bind, vx, vy]
    · rw [← cp, hT, Multiset.cons_bind, px, py]
  · change f x z ≠ e at diff
    obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have opt := two_choices T long hnd.2.1 (by omega) d e ⟨pos, hd⟩ ⟨ep, by omega⟩
      (hit ▸ diff)
    have result := restore_mark T 2 (by decide) le_rfl long d e z opt
      (Multiset.mem_bind.mpr ⟨b, hb, mark⟩)
    rcases result with ⟨u, v, us, vs, R, hR, sr, vr, pr, win⟩ |
      ⟨ys, s, R, ns, hR, sr, vr, pr⟩
    · change vertices (u :: us) + (vertices (v :: vs) + R.bind vertices) = T.bind vertices at vr
      change labels (u :: us) + (labels (v :: vs) + R.bind labels) = T.bind labels at pr
      refine ⟨u, v, us, vs, a ::ₘ R, Or.inr ⟨a, R, rfl, ne, hR⟩, ?_, ?_, ?_, win⟩
      · rw [Multiset.card_cons]
        omega
      · rw [← cv, ← vr, Multiset.cons_bind]
        ac_rfl
      · rw [← cp, ← pr, Multiset.cons_bind]
        ac_rfl
    · change vertices (z :: ys) + (vertices s + R.bind vertices) = T.bind vertices at vr
      change labels (z :: ys) + (labels s + R.bind labels) = T.bind labels at pr
      refine ⟨x, z, xs, ys, s ::ₘ R, Or.inr ⟨s, R, rfl, ns, hR⟩, ?_, ?_, ?_, hit⟩
      · rw [Multiset.card_cons]
        omega
      · rw [vx, Multiset.cons_bind, vr, cv]
      · rw [px, Multiset.cons_bind, pr, cp]

theorem quarter_step (large : 3 < p) (F : Multiset (List (Fin p)))
    (full : F.bind (fun l => (l : Multiset (Fin p))) = univ.val)
    (reg : ∃ a T, F = a ::ₘ T ∧ a ≠ [] ∧ ∀ l ∈ T, 2 ≤ l.length)
    (many : p + 4 < 4 * F.card) (d : ℕ) (pos : 0 < d) (hd : 2 * d < p) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  ∃ G : Multiset (List (Fin p)),
    (∃ a T, G = a ::ₘ T ∧ a ≠ [] ∧ ∀ l ∈ T, 2 ≤ l.length) ∧
    G.card + 1 = F.card ∧ G.bind vertices = univ.val ∧
    G.bind labels = d ::ₘ F.bind labels := by
  intro f labels vertices
  obtain ⟨x, y, xs, ys, R, hR, sr, cv, cp, hit⟩ :=
    quarter_expose large F full reg many d pos hd
  change f x y = d at hit
  change vertices (x :: xs) + (vertices (y :: ys) + R.bind vertices) = univ.val at cv
  change labels (x :: xs) + (labels (y :: ys) + R.bind labels) = F.bind labels at cp
  let j := (x :: xs).reverse ++ y :: ys
  have sym (u v) : f u v = f v u := by simp [f, Nat.dist_comm]
  have jv : vertices j = vertices (x :: xs) + vertices (y :: ys) := by
    simp only [vertices, j, ← Multiset.coe_add, Multiset.coe_reverse]
  have jp : labels j = d ::ₘ (labels (x :: xs) + labels (y :: ys)) := by
    rw [← hit]
    exact ChordForests.splice_labels f sym x y xs ys
  refine ⟨j ::ₘ R, ?_, ?_, ?_, ?_⟩
  · rcases hR with long | ⟨a, T, rfl, ne, long⟩
    · exact ⟨j, R, rfl, by simp [j], long⟩
    · refine ⟨a, j ::ₘ T, Multiset.cons_swap _ _ _, ne, ?_⟩
      intro w hw
      rcases Multiset.mem_cons.mp hw with rfl | h
      · simp [j]
        omega
      · exact long _ h
  · rwa [Multiset.card_cons]
  · rw [Multiset.cons_bind, jv, add_assoc, cv]
  · rw [Multiset.cons_bind, jp, Multiset.cons_add, add_assoc, cp]

/-- Every prescribed list between (p+1)/2 and floor(3p/4) edges is
realizable by a spanning linear forest with at most one isolated vertex. -/
theorem quarter_profile (hp : 3 < p) (L : List ℕ) (start : p / 2 < L.length)
    (room : 4 * L.length ≤ 3 * p) (legal : ∀ d ∈ L, 0 < d ∧ d ≤ p / 2) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  ∃ F : Multiset (List (Fin p)),
    (∃ a T, F = a ::ₘ T ∧ a ≠ [] ∧ ∀ l ∈ T, 2 ≤ l.length) ∧
    F.card + L.length = p ∧ F.bind vertices = univ.val ∧
    F.bind labels = (L : Multiset ℕ) := by
  intro f labels vertices
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  induction L with
  | nil => simp at start
  | cons d L ih =>
    have h := legal d (by simp)
    have tail (a) (ha : a ∈ L) := legal a (by simp [ha])
    simp only [List.length_cons] at start room
    by_cases small : L.length = p / 2
    · obtain ⟨F, long, size, all, prof⟩ := cover_start (p := p) L (by omega) tail d h.1 h.2
      refine ⟨F, ?_, by simp only [List.length_cons]; omega, all, prof⟩
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < F.card by omega)
      obtain ⟨T, eq⟩ := Multiset.exists_cons_of_mem ha
      exact ⟨a, T, eq, by rintro rfl; simpa using long [] ha,
        fun u hu => long u (by rw [eq]; exact Multiset.mem_cons_of_mem hu)⟩
    · obtain ⟨F, reg, size, all, prof⟩ := ih (by omega) (by omega) tail
      obtain ⟨G, reg', size', all', prof'⟩ :=
        quarter_step hp F all reg (by omega) d h.1 (by omega)
      change G.bind labels = d ::ₘ F.bind labels at prof'
      rw [prof] at prof'
      exact ⟨G, reg', by simp only [List.length_cons]; omega, all', prof'⟩

/-- On an odd prime polygon, any list of at most floor(3p/4) valid
undirected lengths occurs on a spanning forest of paths. -/
theorem three_quarters (hp : 3 ≤ p) (L : List ℕ) (room : 4 * L.length ≤ 3 * p)
    (legal : ∀ d ∈ L, 0 < d ∧ d ≤ p / 2) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  ∃ F : Multiset (List (Fin p)), [] ∉ F ∧ F.card + L.length = p ∧
    F.bind vertices = univ.val ∧ F.bind labels = (L : Multiset ℕ) := by
  intro f labels vertices
  by_cases small : L.length ≤ (p + 1) / 2
  · exact ChordForests.half_profile p hp L small legal
  obtain ⟨F, ⟨a, T, eq, ne, long⟩, size, full, prof⟩ :=
    quarter_profile (p := p) (by omega) L (by omega) room legal
  refine ⟨F, ?_, size, full, prof⟩
  rw [eq, Multiset.mem_cons]
  exact not_or.mpr ⟨Ne.symm ne, fun h => by simpa using long [] h⟩

end PolygonPairs

namespace OMA.R_oeis_a030077_R1_H2_R1_H2_R1

open Finset PolygonPairs

theorem inventory {n : ℕ} (F : Multiset (List (Fin n))) (nn : [] ∉ F)
    (full : F.bind (fun l => (l : Multiset (Fin n))) = univ.val) :
  let f (x y : Fin n) := min (Nat.dist x.val y.val) (n - Nat.dist x.val y.val)
  let labels (l : List (Fin n)) : Multiset ℕ := l.zipWith f l.tail
  F.card + (F.bind labels).card = n ∧ ∀ d ∈ F.bind labels, 0 < d ∧ d ≤ n / 2 := by
  intro f labels
  let vertices (l : List (Fin n)) : Multiset (Fin n) := l
  have walk (l : List (Fin n)) (nd : l.Nodup) : ∀ d ∈ labels l, 0 < d ∧ d ≤ n / 2 := by
    induction l with
    | nil => simp [labels]
    | cons x l ih =>
      cases l with
      | nil => simp [labels]
      | cons y ys =>
        rw [show labels (x :: y :: ys) = f x y ::ₘ labels (y :: ys) from rfl]
        have ⟨hx, nt⟩ := List.nodup_cons.mp nd
        intro d mem
        rcases Multiset.mem_cons.mp mem with rfl | h
        · exact legal_edge x y (fun e => hx (by simp [e]))
        · exact ih nt d h
  constructor
  · have size (T : Multiset (List (Fin n))) (ne : [] ∉ T) :
        T.card + (T.bind labels).card = (T.bind vertices).card := by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons l T ih =>
        simp only [Multiset.mem_cons, not_or] at ne
        have h := ih ne.2
        have len : (labels l).card + 1 = (vertices l).card := by
          cases l with
          | nil => exact (ne.1 rfl).elim
          | cons a as' => simp [labels, vertices]
        rw [Multiset.card_cons, Multiset.cons_bind, Multiset.cons_bind,
          Multiset.card_add, Multiset.card_add]
        omega
    rw [size F nn, full, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  · intro d hd
    obtain ⟨l, hl, h⟩ := Multiset.mem_bind.mp hd
    obtain ⟨T, eq⟩ := Multiset.exists_cons_of_mem hl
    have nod : (F.bind vertices).Nodup := by rw [full]; exact univ.nodup
    rw [eq, Multiset.cons_bind, Multiset.nodup_add] at nod
    exact walk l nod.1 d h

/-- Escape from long paths. Suppose every one-edge deletion is realizable
and none of these forests ever has a path on at most three vertices.
Find some deletion and arrangement in which the missing distance leads
from a head to a vertex of a different path. That vertex may be internal. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p →
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  ∀ M : Multiset ℕ, 3 * p < 4 * M.card → M.card + 2 ≤ p →
    (∀ d ∈ M, 0 < d ∧ d ≤ p / 2) →
    (∀ d ∈ M, ∃ F : Multiset (List (Fin p)), [] ∉ F ∧ F.bind vertices = univ.val ∧
      F.bind labels = M.erase d) →
    (∀ d ∈ M, ∀ F : Multiset (List (Fin p)), [] ∉ F → F.bind vertices = univ.val →
      F.bind labels = M.erase d → ∀ l ∈ F, 4 ≤ l.length) →
    ∃ x z : Fin p, ∃ xs : List (Fin p), ∃ T : Multiset (List (Fin p)),
      z ∉ x :: xs ∧ [] ∉ T ∧ vertices (x :: xs) + T.bind vertices = univ.val ∧
      M = f x z ::ₘ (labels (x :: xs) + T.bind labels)

/-- Repair an internal landing. The desired chord xz reaches an internal
site of a path in T with an incident edge of a different length e.
Only the case where neither length joins two paths of T remains. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ hp : 3 < p,
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  let o : Fin p := ⟨0, by omega⟩
  let E (l : List (Fin p)) : Finset (Fin p) := {l.headD o, l.reverse.headD o}
  ∀ x z : Fin p, ∀ xs : List (Fin p), ∀ T : Multiset (List (Fin p)),
    z ∉ x :: xs → [] ∉ T → vertices (x :: xs) + T.bind vertices = univ.val →
    2 ≤ T.card → 4 * T.card < p →
    ∀ e : ℕ, 0 < e → e ≤ p / 2 → f x z ≠ e →
    (∃ b ∈ T, z ∈ b ∧ z ∉ E b ∧ ∃ u v us vs,
      b = (u :: us).reverse ++ v :: vs ∧ (u = z ∨ v = z) ∧ f u v = e) →
    (¬ ∃ l k R, T = l ::ₘ k ::ₘ R ∧ ∃ u ∈ E l, ∃ v ∈ E k,
      f u v = f x z ∨ f u v = e) →
    ∃ G : Multiset (List (Fin p)), [] ∉ G ∧ G.bind vertices = univ.val ∧
      G.bind labels = f x z ::ₘ (labels (x :: xs) + T.bind labels)

theorem contact (external : H1) {p : ℕ} [Fact p.Prime] (hp : 3 < p) (M : Multiset ℕ)
    (big : 3 * p < 4 * M.card) (room : M.card + 2 ≤ p)
    (legal : ∀ d ∈ M, 0 < d ∧ d ≤ p / 2) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  (∀ d ∈ M, ∃ F : Multiset (List (Fin p)), [] ∉ F ∧ F.bind vertices = univ.val ∧
    F.bind labels = M.erase d) →
    ∃ x z : Fin p, ∃ xs : List (Fin p), ∃ T : Multiset (List (Fin p)),
      z ∉ x :: xs ∧ [] ∉ T ∧ vertices (x :: xs) + T.bind vertices = univ.val ∧
      M = f x z ::ₘ (labels (x :: xs) + T.bind labels) := by
  intro f labels vertices sub
  by_cases all : ∀ d ∈ M, ∀ F : Multiset (List (Fin p)), [] ∉ F →
      F.bind vertices = univ.val → F.bind labels = M.erase d → ∀ l ∈ F, 4 ≤ l.length
  · exact external p Fact.out hp M big room legal sub all
  push Not at all
  obtain ⟨d, hd, F, nn, full, prof, l, hl, small⟩ := all
  obtain ⟨T, eq⟩ := Multiset.exists_cons_of_mem hl
  have ne : l ≠ [] := fun h => nn (h ▸ hl)
  have ds := legal d hd
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨x, hx, z, hz, hit⟩ := escape hp l ne (by omega) d ds.1 (by omega)
  have sym (u v) : f u v = f v u := by simp [f, Nat.dist_comm]
  obtain ⟨xs, _, vx, px⟩ := orient 0 f sym l ne x hx
  change f x z = d at hit
  change vertices (x :: xs) = vertices l at vx
  change labels (x :: xs) = labels l at px
  rw [eq, Multiset.cons_bind] at full prof
  refine ⟨x, z, xs, T, ?_, ?_, ?_, ?_⟩
  · change z ∉ vertices (x :: xs)
    rw [vx]
    exact hz
  · exact fun h => nn (by rw [eq]; exact Multiset.mem_cons_of_mem h)
  · rwa [vx]
  · rw [hit, px, prof, Multiset.cons_erase hd]

theorem splice_realize {p : ℕ} (x y : Fin p) (xs ys : List (Fin p))
    (R : Multiset (List (Fin p))) (nn : [] ∉ R) (M : Multiset ℕ) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  vertices (x :: xs) + (vertices (y :: ys) + R.bind vertices) = univ.val →
  M = f x y ::ₘ (labels (x :: xs) + (labels (y :: ys) + R.bind labels)) →
  ∃ G : Multiset (List (Fin p)), [] ∉ G ∧ G.bind vertices = univ.val ∧ G.bind labels = M := by
  intro f labels vertices full prof
  have sym (u v) : f u v = f v u := by simp [f, Nat.dist_comm]
  let j := (x :: xs).reverse ++ y :: ys
  have jv : vertices j = vertices (x :: xs) + vertices (y :: ys) := by
    simp only [vertices, j, ← Multiset.coe_add, Multiset.coe_reverse]
  have jp : labels j = f x y ::ₘ (labels (x :: xs) + labels (y :: ys)) :=
    ChordForests.splice_labels f sym x y xs ys
  refine ⟨j ::ₘ R, by simp [j, nn], ?_, ?_⟩
  · rw [Multiset.cons_bind, jv, add_assoc, full]
  · rw [Multiset.cons_bind, jp, Multiset.cons_add, add_assoc, prof]

theorem repair (internal : H2) {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (x z : Fin p) (xs : List (Fin p)) (T : Multiset (List (Fin p)))
    (out : z ∉ x :: xs) (nn : [] ∉ T) (low : 2 ≤ T.card) (high : 4 * T.card < p) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  vertices (x :: xs) + T.bind vertices = univ.val →
  ∃ G : Multiset (List (Fin p)), [] ∉ G ∧ G.bind vertices = univ.val ∧
    G.bind labels = f x z ::ₘ (labels (x :: xs) + T.bind labels) := by
  intro f labels vertices full
  have sym (u v) : f u v = f v u := by simp [f, Nat.dist_comm]
  let E (l : List (Fin p)) : Finset (Fin p) := {l.headD 0, l.reverse.headD 0}
  have mem : z ∈ vertices (x :: xs) + T.bind vertices := by rw [full]; exact mem_univ z
  obtain ⟨b, hb, hz⟩ := Multiset.mem_bind.mp ((Multiset.mem_add.mp mem).resolve_left out)
  obtain ⟨U, eq⟩ := Multiset.exists_cons_of_mem hb
  have hnd : (vertices (x :: xs) + T.bind vertices).Nodup := full.symm ▸ univ.nodup
  rw [Multiset.nodup_add] at hnd
  have nb : b.Nodup := by
    have h := hnd.2.1
    rw [eq, Multiset.cons_bind, Multiset.nodup_add] at h
    exact h.1
  have xb : x ∉ b := by
    have ha : x ∈ vertices (x :: xs) := by simp [vertices]
    exact fun h => Multiset.disjoint_left.mp hnd.2.2 ha (Multiset.mem_bind.mpr ⟨b, hb, h⟩)
  by_cases easy : z ∈ E b
  · obtain ⟨ys, _, vy, py⟩ := orient 0 f sym b (fun h => nn (h ▸ hb)) z easy
    change vertices (z :: ys) = vertices b at vy
    change labels (z :: ys) = labels b at py
    have nu : [] ∉ U := fun h => nn (by rw [eq]; exact Multiset.mem_cons_of_mem h)
    refine splice_realize x z xs ys U nu _ ?_ ?_
    · change vertices (x :: xs) + (vertices (z :: ys) + U.bind vertices) = univ.val
      rw [vy, ← Multiset.cons_bind, ← eq, full]
    · change _ = f x z ::ₘ (labels (x :: xs) + (labels (z :: ys) + U.bind labels))
      rw [eq, Multiset.cons_bind, py]
  obtain ⟨e, pos, short, diff, mark⟩ := (marked_edge b nb x z xb hz).resolve_left easy
  change f x z ≠ e at diff
  by_cases opt : ∃ l k R, T = l ::ₘ k ::ₘ R ∧ ∃ u ∈ E l, ∃ v ∈ E k,
      f u v = f x z ∨ f u v = e
  · have long (l) (h : l ∈ T) : 1 ≤ l.length :=
      List.length_pos_iff.mpr fun q => nn (q ▸ h)
    have result := restore_mark T 1 le_rfl (by decide) long (f x z) e z opt
      (Multiset.mem_bind.mpr ⟨b, hb, mark⟩)
    rcases result with ⟨u, v, us, vs, R, hR, _, vr, pr, win⟩ |
      ⟨ys, s, R, ns, hR, _, vr, pr⟩
    · change vertices (u :: us) + (vertices (v :: vs) + R.bind vertices) = T.bind vertices at vr
      change labels (u :: us) + (labels (v :: vs) + R.bind labels) = T.bind labels at pr
      change f u v = f x z at win
      have nr : [] ∉ R := by intro h; simpa using hR [] h
      refine splice_realize u v us vs ((x :: xs) ::ₘ R) (by simp [nr]) _ ?_ ?_
      · change vertices (u :: us) + (vertices (v :: vs) +
          ((x :: xs) ::ₘ R).bind vertices) = univ.val
        rw [← full, ← vr, Multiset.cons_bind]
        ac_rfl
      · change _ = f u v ::ₘ (labels (u :: us) +
          (labels (v :: vs) + ((x :: xs) ::ₘ R).bind labels))
        rw [← pr, win, Multiset.cons_bind]
        congr 1
        ac_rfl
    · change vertices (z :: ys) + (vertices s + R.bind vertices) = T.bind vertices at vr
      change labels (z :: ys) + (labels s + R.bind labels) = T.bind labels at pr
      have nr : [] ∉ R := by intro h; simpa using hR [] h
      refine splice_realize x z xs ys (s ::ₘ R) (by simp [nr, Ne.symm ns]) _ ?_ ?_
      · change vertices (x :: xs) + (vertices (z :: ys) + (s ::ₘ R).bind vertices) = univ.val
        rw [Multiset.cons_bind, vr, full]
      · change _ = f x z ::ₘ (labels (x :: xs) + (labels (z :: ys) + (s ::ₘ R).bind labels))
        rw [Multiset.cons_bind, pr]
  · let g (u v : Fin p) := (f u v, decide (u = z ∨ v = z))
    obtain ⟨u, v, us, vs, ep, ec⟩ := split_edge g b (e, true) mark
    have dist : f u v = e := congrArg Prod.fst ec
    have which : u = z ∨ v = z := of_decide_eq_true (congrArg Prod.snd ec)
    exact internal p Fact.out hp x z xs T out nn full low high e pos short diff
      ⟨b, hb, hz, easy, u, v, us, vs, ep, which, dist⟩ opt

/-- Work down to a minimal offending profile. Every single deletion is
realizable, so we are free to choose the most favorable missing chord. -/
theorem profiles (external : H1) (internal : H2) {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (M : Multiset ℕ) (room : M.card + 2 ≤ p) (legal : ∀ d ∈ M, 0 < d ∧ d ≤ p / 2) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  ∃ G : Multiset (List (Fin p)), [] ∉ G ∧ G.bind vertices = univ.val ∧
    G.bind labels = M := by
  intro f labels vertices
  induction M using Multiset.strongInductionOn with
  | ih M ih =>
    by_cases small : 4 * M.card ≤ 3 * p
    · obtain ⟨G, nn, _, full, profile⟩ := three_quarters hp M.toList
        (by simpa using small) (fun d h => legal d (by simpa using h))
      exact ⟨G, nn, full, by simpa only [Multiset.coe_toList] using profile⟩
    have large : 3 < p := by omega
    have sub (d) (hd : d ∈ M) : ∃ F : Multiset (List (Fin p)),
        [] ∉ F ∧ F.bind vertices = univ.val ∧ F.bind labels = M.erase d := by
      have lt := Multiset.erase_lt.mpr hd
      exact ih _ lt (by have := Multiset.card_lt_card lt; omega)
        (fun u h => legal u (Multiset.mem_of_le lt.le h))
    obtain ⟨x, z, xs, T, out, nn, full, prof⟩ :=
      contact external large M (by omega) room legal sub
    change vertices (x :: xs) + T.bind vertices = univ.val at full
    change M = f x z ::ₘ (labels (x :: xs) + T.bind labels) at prof
    have count : M.card + T.card = p := by
      have hf : ((x :: xs) ::ₘ T).bind vertices = univ.val := by rw [Multiset.cons_bind, full]
      have h : ((x :: xs) ::ₘ T).card + (((x :: xs) ::ₘ T).bind labels).card = p :=
        (inventory _ (by simp [nn]) hf).1
      rw [Multiset.card_cons, Multiset.cons_bind] at h
      rw [prof, Multiset.card_cons]
      omega
    rw [prof]
    exact repair internal large x z xs T out nn (by omega) (by omega) full

/-- Recover the requested two heads by cutting an occurrence of d, even
when the input already had other occurrences of exactly this distance. -/
theorem expose_added {p : ℕ} (F : Multiset (List (Fin p))) (d : ℕ)
    (G : Multiset (List (Fin p))) (nn : [] ∉ G) (sz : G.card + 1 = F.card) :
  let f (x y : Fin p) := min (Nat.dist x.val y.val) (p - Nat.dist x.val y.val)
  let labels (l : List (Fin p)) : Multiset ℕ := l.zipWith f l.tail
  let vertices (l : List (Fin p)) : Multiset (Fin p) := l
  G.bind vertices = univ.val → G.bind labels = d ::ₘ F.bind labels →
  ∃ x y : Fin p, ∃ xs ys : List (Fin p), ∃ R : Multiset (List (Fin p)),
    let T := (x :: xs) ::ₘ (y :: ys) ::ₘ R
    [] ∉ T ∧ T.card = F.card ∧ T.bind vertices = univ.val ∧
      T.bind labels = F.bind labels ∧ f x y = d := by
  intro f labels vertices full prof
  have sym (x y) : f x y = f y x := by simp [f, Nat.dist_comm]
  have mem : d ∈ G.bind labels := by rw [prof]; simp
  obtain ⟨l, hl, hd⟩ := Multiset.mem_bind.mp mem
  obtain ⟨R, eq⟩ := Multiset.exists_cons_of_mem hl
  obtain ⟨x, y, xs, ys, e, hit⟩ := split_edge f l d hd
  have v : vertices l = vertices (x :: xs) + vertices (y :: ys) := by
    simp only [e, vertices, ← Multiset.coe_add, Multiset.coe_reverse]
  have h : labels l = d ::ₘ (labels (x :: xs) + labels (y :: ys)) := by
    rw [e, ← hit]
    exact ChordForests.splice_labels f sym x y xs ys
  rw [eq, Multiset.cons_bind, v, add_assoc] at full
  rw [eq, Multiset.cons_bind, h, Multiset.cons_add, Multiset.cons_inj_right, add_assoc] at prof
  have nr : [] ∉ R := fun w => nn (by rw [eq]; exact Multiset.mem_cons_of_mem w)
  refine ⟨x, y, xs, ys, R, by simp [nr], ?_, ?_, ?_, hit⟩
  · simp only [eq, Multiset.card_cons] at sz ⊢
    exact sz
  · rwa [Multiset.cons_bind, Multiset.cons_bind]
  · rwa [Multiset.cons_bind, Multiset.cons_bind]

theorem main : H1 → H2 → OMA.R_oeis_a030077_R1_H2_R1.H2 := by
  intro external internal p prime hp f labels vertices F nn full many _ d pos short _
  let _ : Fact p.Prime := ⟨prime⟩
  obtain ⟨size, legal⟩ := inventory F nn full
  change F.card + (F.bind labels).card = p at size
  have room : (d ::ₘ F.bind labels).card + 2 ≤ p := by rw [Multiset.card_cons]; omega
  have allowed (e) (he : e ∈ d ::ₘ F.bind labels) : 0 < e ∧ e ≤ p / 2 := by
    rcases Multiset.mem_cons.mp he with rfl | h
    · exact ⟨pos, short⟩
    · exact legal e h
  obtain ⟨G, ng, cover, prof⟩ := profiles external internal hp _ room allowed
  change G.bind labels = d ::ₘ F.bind labels at prof
  have sg : G.card + (G.bind labels).card = p := (inventory G ng cover).1
  rw [prof, Multiset.card_cons] at sg
  exact expose_added F d G ng (by omega) cover prof

end OMA.R_oeis_a030077_R1_H2_R1_H2_R1
