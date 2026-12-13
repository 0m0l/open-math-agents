import OMAStatements.S_mo_107202
import Mathlib

/-!
# Minimum spanning trees in a random graph on arbitrary plane points

Proves `OMA.S_mo_107202.main`:
1. Given `a > 0`, fix `k = Nat.ceil (3 * a) + 4` and `N = max (2 * k + 10) (k * k + 10)`.
2. For `n ≥ N`, place the first `k` vertices in `[2n², 2n² + k)` and the remaining `n - k`
   vertices in `[k, n)` along the x-axis (`p i 1 = 0`).
3. The path graph `0 - 1 - ... - (n - 1)` is a spanning tree `B` of total weight `≤ n + 2n² ≤ 3n²`.
4. Whenever `G` has no edges inside `{0, ..., k - 1}` and is connected, every spanning tree
   `T ≤ G` has at least one edge from each `u < k` into `{k, ..., n - 1}`, giving
   `weight p T ≥ k * n² > a * 3n² ≥ a * weight p B`.
5. Using the equivalence `SimpleGraph (Fin n) ≃ (InnerA → Bool) × (Free → Bool)`, at most
   half of the `2^|Free|` graphs with no edges in `{0, ..., k - 1}` are disconnected (bounded
   via isolated vertices and proper edge cuts `2 ≤ |S| ≤ n - 2`), yielding the uniform constant
   `C = 2 ^ (k * k + 1)`.
-/

open OMA.S_mo_107202

namespace OMA.P_mo_107202

open scoped BigOperators

private def coord (k n : ℕ) (i : Fin n) : ℝ :=
  if i.1 < k then 2 * (n : ℝ) ^ 2 + (i.1 : ℝ) else (i.1 : ℝ)

private noncomputable def pts (k n : ℕ) (i : Fin n) : Plane :=
  WithLp.toLp 2 ![coord k n i, 0]

private lemma pts_snd_zero (k n : ℕ) (i : Fin n) : pts k n i 1 = 0 := by
  simp [pts]

private lemma coord_injective {k n : ℕ} (hn : 1 ≤ n) : Function.Injective (coord k n) := by
  intro i j hij
  unfold coord at hij
  by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
  · simp only [hi, hj, ↓reduceIte] at hij
    have hnat : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hnat)
  · exfalso
    simp only [hi, hj, ↓reduceIte] at hij
    have h1 : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
    have h2 : (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      nlinarith
    have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    linarith
  · exfalso
    simp only [hi, hj, ↓reduceIte] at hij
    have h1 : (i.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
    have h2 : (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      nlinarith
    have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    linarith
  · simp only [hi, hj, ↓reduceIte] at hij
    exact Fin.ext (Nat.cast_injective hij)

private lemma pts_injective {k n : ℕ} (hn : 1 ≤ n) : Function.Injective (pts k n) := by
  intro i j hij
  apply coord_injective hn
  have h0 := congr_arg (fun v : Plane => v 0) hij
  simpa [pts] using h0

private lemma dist_pts {k n : ℕ} (i j : Fin n) :
    dist (pts k n i) (pts k n j) = |coord k n i - coord k n j| := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, sq_abs]
  exact Real.sqrt_sq_eq_abs _

private lemma dist_cross_ge {k n : ℕ} (hn : 1 ≤ n) {i j : Fin n}
    (hi : i.1 < k) (hj : k ≤ j.1) :
    (n : ℝ) ^ 2 ≤ dist (pts k n i) (pts k n j) := by
  rw [dist_pts]
  unfold coord
  simp only [hi, show ¬ j.1 < k by omega, ↓reduceIte]
  have hjn : (j.1 : ℝ) ≤ (n : ℝ) := (Nat.cast_lt.mpr j.2).le
  have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hpos : (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 + (i.1 : ℝ) - (j.1 : ℝ) := by nlinarith
  exact hpos.trans (le_abs_self _)

private abbrev pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

private lemma pathGraph_adj {n : ℕ} {i j : Fin n} :
    (pathGraph n).Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 :=
  Iff.rfl

private lemma pathGraph_reachable_zero {n : ℕ} :
    ∀ m : ℕ, ∀ hm : m < n, (pathGraph n).Reachable ⟨0, by omega⟩ ⟨m, hm⟩ := by
  intro m
  induction m with
  | zero =>
    intro hm
    exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    intro hm
    have hm' : m < n := by omega
    have hstep : (pathGraph n).Adj ⟨m, hm'⟩ ⟨m + 1, hm⟩ := Or.inl rfl
    exact (ih hm').trans hstep.reachable

private lemma pathGraph_connected {n : ℕ} (hn : 0 < n) : (pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v => ?_⟩
  have hu : (pathGraph n).Reachable ⟨0, hn⟩ u := pathGraph_reachable_zero u.1 u.2
  have hv : (pathGraph n).Reachable ⟨0, hn⟩ v := pathGraph_reachable_zero v.1 v.2
  exact hu.symm.trans hv

private lemma pathGraph_isAcyclic (n : ℕ) : (pathGraph n).IsAcyclic := by
  intro v p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hne_fs : p.support.toFinset.Nonempty :=
    ⟨v, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image p.support.toFinset Fin.val hne_fs
  rw [List.mem_toFinset] at hm_mem
  have hadj_two : ∃ a b : Fin n, a ≠ b ∧ (pathGraph n).Adj m a ∧ (pathGraph n).Adj m b ∧
      a ∈ p.support ∧ b ∈ p.support := by
    have hnodup : p.support.tail.Nodup := hp.support_nodup
    have hlen_supp : p.support.length = p.length + 1 := p.length_support
    have hlen_tail : p.support.tail.length = p.length := by
      rw [List.length_tail, hlen_supp]; omega
    have htail_eq : ∀ j : ℕ, ∀ hj : j < p.support.tail.length,
        p.support.tail[j]'hj = p.getVert (j + 1) := by
      intro j hj
      rw [List.getElem_tail]
      exact (p.getVert_eq_support_getElem (by omega)).symm
    by_cases hmv : m = v
    · subst hmv
      let a := p.getVert 1
      let b := p.getVert (p.length - 1)
      have ha_mem : a ∈ p.support := SimpleGraph.Walk.getVert_mem_support p 1
      have hb_mem : b ∈ p.support := SimpleGraph.Walk.getVert_mem_support p (p.length - 1)
      have hadj_a : (pathGraph n).Adj m a := by
        have h := p.adj_getVert_succ (by omega : 0 < p.length)
        rw [p.getVert_zero] at h
        exact h
      have hadj_b : (pathGraph n).Adj m b := by
        have h := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
        have hlast : p.getVert (p.length - 1 + 1) = m := by
          rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length]
        rw [hlast] at h
        exact h.symm
      have hab : a ≠ b := by
        intro hab_eq
        have ha_tail : p.support.tail[0]'(by omega) = a :=
          htail_eq 0 (by omega)
        have hb_tail : p.support.tail[p.length - 2]'(by omega) = b := by
          rw [htail_eq (p.length - 2) (by omega), show p.length - 2 + 1 = p.length - 1 by omega]
        have hinj : (0 : ℕ) = p.length - 2 :=
          hnodup.getElem_inj_iff.mp (ha_tail.trans (hab_eq.trans hb_tail.symm))
        omega
      exact ⟨a, b, hab, hadj_a, hadj_b, ha_mem, hb_mem⟩
    · obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hm_mem
      have hi_le : i ≤ p.length := by omega
      have hmi : p.getVert i = m := (p.getVert_eq_support_getElem hi_le).trans hi_eq
      have hi_pos : 0 < i := by
        by_contra hi0
        have hi0' : i = 0 := by omega
        subst hi0'
        rw [p.getVert_zero] at hmi
        exact hmv hmi.symm
      have hi_lt_len : i < p.length := by
        by_contra hil
        have hil' : i = p.length := by omega
        subst hil'
        rw [p.getVert_length] at hmi
        exact hmv hmi.symm
      let a := p.getVert (i - 1)
      let b := p.getVert (i + 1)
      have ha_mem : a ∈ p.support := SimpleGraph.Walk.getVert_mem_support p (i - 1)
      have hb_mem : b ∈ p.support := SimpleGraph.Walk.getVert_mem_support p (i + 1)
      have hadj_a : (pathGraph n).Adj m a := by
        have h := p.adj_getVert_succ (by omega : i - 1 < p.length)
        have hidx : i - 1 + 1 = i := by omega
        rw [hidx, hmi] at h
        exact h.symm
      have hadj_b : (pathGraph n).Adj m b := by
        have h := p.adj_getVert_succ hi_lt_len
        rw [hmi] at h
        exact h
      have hab : a ≠ b := by
        intro hab_eq
        by_cases hi1 : i = 1
        · have ha_v : a = v := by
            dsimp [a]
            rw [hi1, Nat.sub_self, p.getVert_zero]
          have ha_last : p.support.tail[p.length - 1]'(by omega) = a := by
            rw [htail_eq (p.length - 1) (by omega),
              show p.length - 1 + 1 = p.length by omega, p.getVert_length, ha_v]
          have hb_tail : p.support.tail[1]'(by omega) = b := by
            rw [htail_eq 1 (by omega)]
            dsimp [b]
            rw [hi1]
          have hinj : p.length - 1 = 1 :=
            hnodup.getElem_inj_iff.mp (ha_last.trans (hab_eq.trans hb_tail.symm))
          omega
        · have ha_tail : p.support.tail[i - 2]'(by omega) = a := by
            rw [htail_eq (i - 2) (by omega)]
            dsimp [a]
            rw [show i - 2 + 1 = i - 1 by omega]
          have hb_tail : p.support.tail[i]'(by omega) = b :=
            htail_eq i (by omega)
          have hinj : i - 2 = i :=
            hnodup.getElem_inj_iff.mp (ha_tail.trans (hab_eq.trans hb_tail.symm))
          omega
      exact ⟨a, b, hab, hadj_a, hadj_b, ha_mem, hb_mem⟩
  rcases hadj_two with ⟨a, b, hab, hadj_a, hadj_b, ha_mem, hb_mem⟩
  have ha_le : a.1 ≤ m.1 := hm_max a (List.mem_toFinset.mpr ha_mem)
  have hb_le : b.1 ≤ m.1 := hm_max b (List.mem_toFinset.mpr hb_mem)
  rw [pathGraph_adj] at hadj_a hadj_b
  rcases hadj_a with ha1 | ha1
  · omega
  · rcases hadj_b with hb1 | hb1
    · omega
    · exact hab (Fin.ext (by omega))

private lemma pathGraph_isTree {n : ℕ} (hn : 0 < n) : (pathGraph n).IsTree :=
  ⟨pathGraph_connected hn, pathGraph_isAcyclic n⟩

open Classical in
private lemma weight_pathGraph_le {k n : ℕ} (hn : 1 ≤ n) :
    weight (pts k n) (pathGraph n) ≤ 3 * (n : ℝ) ^ 2 := by
  have hcongr : weight (pts k n) (pathGraph n) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ (pathGraph n).Adj i j then dist (pts k n i) (pts k n j) else 0 := by
    unfold weight
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  rw [hcongr]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, if i < j ∧ (pathGraph n).Adj i j then dist (pts k n i) (pts k n j) else 0) ≤
        if i.1 + 1 = k then 2 * (n : ℝ) ^ 2 else 1 := by
    intro i
    by_cases hi_last : i.1 + 1 < n
    · let j0 : Fin n := ⟨i.1 + 1, hi_last⟩
      have hsingle : (∑ j : Fin n,
            if i < j ∧ (pathGraph n).Adj i j then dist (pts k n i) (pts k n j) else 0) =
          dist (pts k n i) (pts k n j0) := by
        rw [Finset.sum_eq_single j0]
        · have hlt : i < j0 := Fin.mk_lt_mk.mpr (by omega)
          have hadj : (pathGraph n).Adj i j0 := pathGraph_adj.mpr (Or.inl rfl)
          rw [if_pos ⟨hlt, hadj⟩]
        · intro j _ hj_ne
          have hnot : ¬ (i < j ∧ (pathGraph n).Adj i j) := by
            rintro ⟨hlt, hadj⟩
            rw [pathGraph_adj] at hadj
            rcases hadj with h1 | h1
            · exact hj_ne (Fin.ext h1.symm)
            · have : i.1 < j.1 := hlt
              omega
          simp only [hnot, ↓reduceIte]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ j0))
      rw [hsingle, dist_pts]
      by_cases hik : i.1 + 1 = k
      · simp only [hik, ↓reduceIte]
        have hi_lt : i.1 < k := by omega
        have hj_ge : ¬ j0.1 < k := by dsimp [j0]; omega
        unfold coord
        simp only [hi_lt, hj_ge, ↓reduceIte]
        change |2 * (n : ℝ) ^ 2 + (i.1 : ℝ) - ((i.1 + 1 : ℕ) : ℝ)| ≤ _
        push_cast
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        rw [abs_of_nonneg (by nlinarith)]
        linarith
      · simp only [hik, ↓reduceIte]
        by_cases hi_lt : i.1 < k
        · have hj_lt : j0.1 < k := by dsimp [j0]; omega
          unfold coord
          simp only [hi_lt, hj_lt, ↓reduceIte]
          change |2 * (n : ℝ) ^ 2 + (i.1 : ℝ) - (2 * (n : ℝ) ^ 2 + ((i.1 + 1 : ℕ) : ℝ))| ≤ 1
          push_cast
          norm_num
        · have hj_ge : ¬ j0.1 < k := by dsimp [j0]; omega
          unfold coord
          simp only [hi_lt, hj_ge, ↓reduceIte]
          change |(i.1 : ℝ) - ((i.1 + 1 : ℕ) : ℝ)| ≤ 1
          push_cast
          norm_num
    · have hzero : (∑ j : Fin n,
          if i < j ∧ (pathGraph n).Adj i j then dist (pts k n i) (pts k n j) else 0) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j _
        have hnot : ¬ (i < j ∧ (pathGraph n).Adj i j) := by
          rintro ⟨hlt, hadj⟩
          rw [pathGraph_adj] at hadj
          have : i.1 < j.1 := hlt
          have := j.2
          rcases hadj with h1 | h1 <;> omega
        simp only [hnot, ↓reduceIte]
      rw [hzero]
      split_ifs <;> positivity
  have hsum_le : (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ (pathGraph n).Adj i j then dist (pts k n i) (pts k n j) else 0) ≤
      ∑ i : Fin n, if i.1 + 1 = k then 2 * (n : ℝ) ^ 2 else 1 :=
    Finset.sum_le_sum (fun i _ => hrow i)
  have hbound : (∑ i : Fin n, if i.1 + 1 = k then 2 * (n : ℝ) ^ 2 else (1 : ℝ)) ≤
      (n : ℝ) + 2 * (n : ℝ) ^ 2 := by
    have hpt : ∀ i : Fin n,
        (if i.1 + 1 = k then 2 * (n : ℝ) ^ 2 else (1 : ℝ)) ≤
          1 + (if i.1 + 1 = k then 2 * (n : ℝ) ^ 2 else 0) := by
      intro i
      split_ifs <;> linarith
    have hs1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hs1
    have hs2 : (∑ i : Fin n, if i.1 + 1 = k then 2 * (n : ℝ) ^ 2 else (0 : ℝ)) ≤
        2 * (n : ℝ) ^ 2 := by
      rw [← Finset.sum_filter]
      have hcard : (Finset.univ.filter (fun i : Fin n => i.1 + 1 = k)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy
        exact Fin.ext (by omega)
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcardR : ((Finset.univ.filter (fun i : Fin n => i.1 + 1 = k)).card : ℝ) ≤ 1 :=
        by exact_mod_cast hcard
      nlinarith
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hle_tot := hsum_le.trans hbound
  nlinarith

open Classical in
private lemma weight_tree_ge {k n : ℕ} (hk : k < n) {G T : SimpleGraph (Fin n)}
    (hno : ∀ u v : Fin n, u.1 < k → v.1 < k → ¬ G.Adj u v)
    (hTG : T ≤ G) (hT : T.IsTree) :
    (k : ℝ) * (n : ℝ) ^ 2 ≤ weight (pts k n) T := by
  have hn1 : 1 ≤ n := by omega
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < k)
  have hA_card : A.card = k := by
    have hbij : A = Finset.image (fun j : Fin k => ⟨j.1, by omega⟩) Finset.univ := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      constructor
      · intro hi
        exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨j, hj⟩
        rw [← hj]
        exact j.2
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by simpa using h)),
      Finset.card_fin]
  have hcongr : weight (pts k n) T =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ T.Adj i j then dist (pts k n i) (pts k n j) else 0 := by
    unfold weight
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  rw [hcongr]
  refine le_trans ?_
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun i : Fin n => i.1 < k) Finset.univ) ?_)
  · have hrow : ∀ i ∈ A, (n : ℝ) ^ 2 ≤
        ∑ j : Fin n, if i < j ∧ T.Adj i j then dist (pts k n i) (pts k n j) else 0 := by
      intro i hiA
      rw [Finset.mem_filter] at hiA
      have hik : i.1 < k := hiA.2
      let v0 : Fin n := ⟨k, hk⟩
      have hreach : T.Reachable i v0 := hT.connected i v0
      obtain ⟨w⟩ := hreach
      have hw_ne : i ≠ v0 := Fin.ne_of_val_ne (by dsimp [v0]; omega)
      have hw_len : 0 < w.length :=
        Nat.pos_of_ne_zero (fun h0 => hw_ne (SimpleGraph.Walk.eq_of_length_eq_zero h0))
      let j0 := w.getVert 1
      have hadj : T.Adj i j0 := by
        have h := w.adj_getVert_succ hw_len
        simpa [j0] using h
      have hj0_ge : k ≤ j0.1 := by
        by_contra hj0_lt
        have hj0_lt' : j0.1 < k := by omega
        exact hno i j0 hik hj0_lt' (hTG hadj)
      have hlt : i < j0 := Fin.mk_lt_mk.mpr (by omega)
      have hterm : (n : ℝ) ^ 2 ≤
          if i < j0 ∧ T.Adj i j0 then dist (pts k n i) (pts k n j0) else 0 := by
        rw [if_pos ⟨hlt, hadj⟩]
        exact dist_cross_ge hn1 hik hj0_ge
      have hsingle : (if i < j0 ∧ T.Adj i j0 then dist (pts k n i) (pts k n j0) else 0) ≤
          ∑ j : Fin n, if i < j ∧ T.Adj i j then dist (pts k n i) (pts k n j) else 0 := by
        exact Finset.single_le_sum
          (f := fun j : Fin n => if i < j ∧ T.Adj i j then dist (pts k n i) (pts k n j) else 0)
          (fun j _ => by split_ifs; exacts [dist_nonneg, le_rfl]) (Finset.mem_univ j0)
      exact hterm.trans hsingle
    have h := Finset.sum_le_sum hrow
    rw [Finset.sum_const, hA_card, nsmul_eq_mul] at h
    exact h
  · intro i _ _
    refine Finset.sum_nonneg ?_
    intro j _
    split_ifs
    · exact dist_nonneg
    · exact le_rfl

private abbrev Pairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private def isInner (k : ℕ) {n : ℕ} (p : Pairs n) : Prop := p.1.1.1 < k ∧ p.1.2.1 < k

private instance instDecidableIsInner (k n : ℕ) : DecidablePred (isInner k (n := n)) :=
  fun p => inferInstanceAs (Decidable (p.1.1.1 < k ∧ p.1.2.1 < k))

open Classical in
private noncomputable def graphEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ (Pairs n → Bool) where
  toFun G p := decide (G.Adj p.1.1 p.1.2)
  invFun f :=
    { Adj := fun i j =>
        if hij : i < j then f ⟨(i, j), hij⟩ = true
        else if hji : j < i then f ⟨(j, i), hji⟩ = true
        else false
      symm := ⟨fun i j h => by
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp only [hij, ↓reduceDIte] at h
          simp only [show ¬ j < i by exact not_lt.mpr hij.le, hij, ↓reduceDIte, h]
        · simp at h
        · simp only [show ¬ i < j by exact not_lt.mpr hji.le, hji, ↓reduceDIte] at h
          simp only [hji, ↓reduceDIte, h]⟩
      loopless := ⟨fun i h => by simp at h⟩ }
  left_inv G := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp
    · simp only [show ¬ i < j by exact not_lt.mpr hji.le, hji, ↓reduceDIte, decide_eq_true_eq]
      exact G.adj_comm j i
  right_inv f := by
    ext p
    have h : p.1.1 < p.1.2 := p.2
    by_cases hfp : f p
    · simp [h, hfp]
    · simp [h, hfp]

open Classical in
private noncomputable def noInnerEquiv (k n : ℕ) :
    {G : SimpleGraph (Fin n) // ∀ i j : Fin n, i.1 < k → j.1 < k → ¬ G.Adj i j} ≃
      ({p : Pairs n // ¬ isInner k p} → Bool) where
  toFun G p := decide (G.1.Adj p.1.1.1 p.1.1.2)
  invFun f :=
    ⟨{ Adj := fun i j =>
        if hij : i < j then
          if hfree : ¬ (i.1 < k ∧ j.1 < k) then f ⟨⟨(i, j), hij⟩, hfree⟩ = true else false
        else if hji : j < i then
          if hfree : ¬ (j.1 < k ∧ i.1 < k) then f ⟨⟨(j, i), hji⟩, hfree⟩ = true else false
        else false
       symm := ⟨fun i j h => by
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp only [hij, ↓reduceDIte] at h
          simp only [show ¬ j < i by exact not_lt.mpr hij.le, hij, ↓reduceDIte, h]
        · simp at h
        · simp only [show ¬ i < j by exact not_lt.mpr hji.le, hji, ↓reduceDIte] at h
          simp only [hji, ↓reduceDIte, h]⟩
       loopless := ⟨fun i h => by simp at h⟩ },
     by
      intro i j hi hj hadj
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hi, hj] at hadj
      · simp at hadj
      · simp [show ¬ i < j by exact not_lt.mpr hji.le, hji, hi, hj] at hadj⟩
  left_inv G := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · by_cases hfree : ¬ (i.1 < k ∧ j.1 < k)
      · simp [hij, hfree]
      · simp only [not_not] at hfree
        simp [hij, hfree, G.2 i j hfree.1 hfree.2]
    · simp
    · by_cases hfree : ¬ (j.1 < k ∧ i.1 < k)
      · simp only [show ¬ i < j by exact not_lt.mpr hji.le, hji, ↓reduceDIte, hfree,
          decide_eq_true_eq]
        exact G.1.adj_comm j i
      · simp only [not_not] at hfree
        simp [show ¬ i < j by exact not_lt.mpr hji.le, hji, hfree]
        intro hG
        exact G.2 j i hfree.1 hfree.2 hG.symm
  right_inv f := by
    ext p
    have hp : p.1.1.1 < p.1.1.2 := p.1.2
    have hfree : ¬ (p.1.1.1.1 < k ∧ p.1.1.2.1 < k) := p.2
    by_cases hfp : f p
    · simp [hp, hfree, hfp]
    · simp [hp, hfree, hfp]

private lemma card_inner_le (k n : ℕ) :
    Fintype.card {p : Pairs n // isInner k p} ≤ k * k := by
  let emb : {p : Pairs n // isInner k p} → Fin k × Fin k :=
    fun p => (⟨p.1.1.1.1, p.2.1⟩, ⟨p.1.1.2.1, p.2.2⟩)
  have hinj : Function.Injective emb := by
    intro a b hab
    have h1 := congr_arg (fun z : Fin k × Fin k => z.1.1) hab
    have h2 := congr_arg (fun z : Fin k × Fin k => z.2.1) hab
    exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
  calc
    Fintype.card {p : Pairs n // isInner k p} ≤ Fintype.card (Fin k × Fin k) :=
      Fintype.card_le_of_injective emb hinj
    _ = k * k := by simp

private lemma card_graphs_le_noInner (k n : ℕ) :
    Nat.card (SimpleGraph (Fin n)) ≤
      2 ^ (k * k) *
        Nat.card {G : SimpleGraph (Fin n) // ∀ i j : Fin n, i.1 < k → j.1 < k → ¬ G.Adj i j} := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (graphEquiv n), Fintype.card_congr (noInnerEquiv k n)]
  simp only [Fintype.card_fun, Fintype.card_bool]
  have hsum' : Fintype.card (Pairs n) =
      Fintype.card {p : Pairs n // isInner k p} +
        Fintype.card {p : Pairs n // ¬ isInner k p} := by
    have h := Fintype.card_congr (Equiv.sumCompl (isInner k (n := n))).symm
    simpa [Fintype.card_sum] using h
  rw [hsum', pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (card_inner_le k n))

open Classical in
private noncomputable def restrictFalseSet {α : Type*} [Fintype α] (E : Finset α) :
    Finset (α → Bool) :=
  Finset.univ.filter (fun f => ∀ p ∈ E, f p = false)

open Classical in
private lemma mem_restrictFalseSet {α : Type*} [Fintype α] {E : Finset α} {f : α → Bool} :
    f ∈ restrictFalseSet E ↔ ∀ p ∈ E, f p = false := by
  dsimp [restrictFalseSet]
  simp

open Classical in
private lemma card_restrictFalseSet {α : Type*} [Fintype α] (E : Finset α) :
    (restrictFalseSet E).card = 2 ^ (Fintype.card α - E.card) := by
  let equiv : restrictFalseSet E ≃ ({p : α // p ∉ E} → Bool) :=
    { toFun := fun f p => f.1 p.1
      invFun := fun g =>
        ⟨fun p => if hp : p ∈ E then false else g ⟨p, hp⟩,
         mem_restrictFalseSet.mpr (fun p hp => by simp [hp])⟩
      left_inv := fun f => by
        ext p
        have hf : ∀ q ∈ E, f.1 q = false := mem_restrictFalseSet.mp f.2
        by_cases hp : p ∈ E
        · simp [hp, hf p hp]
        · simp [hp]
      right_inv := fun g => by
        ext p
        simp [p.2] }
  rw [← Fintype.card_coe, Fintype.card_congr equiv]
  simp [Fintype.card_bool, Fintype.card_subtype_compl]

private lemma two_pow_bound_singleton (k : ℕ) :
    ∀ m : ℕ, k + 10 ≤ m → 4 * (m + k) ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have hpow : k + 1 ≤ 2 ^ k := @Nat.lt_two_pow_self k
    have hk_bound : 4 * ((k + 10) + k) ≤ 1024 * (k + 1) := by omega
    have h2pow : 2 ^ (k + 10) = 1024 * 2 ^ k := by
      rw [pow_add]
      norm_num
      ring
    nlinarith
  | succ m hm ih =>
    have hm10 : 10 ≤ m := by omega
    have h1024 : 4 ≤ 2 ^ m := by
      calc
        4 ≤ 2 ^ 10 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm10
    rw [pow_succ]
    omega

private lemma two_pow_bound_cut (k n : ℕ) (hn : k * k + 10 ≤ n) :
    4 * 2 ^ n ≤ 2 ^ (2 * (n - 2) - k * k) := by
  have h1 : 4 * 2 ^ n = 2 ^ (n + 2) := by
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]
    ring_nf
  rw [h1]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma card_isolated_edge_lower {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (v : Fin n) :
    n - k ≤ (Finset.univ.filter (fun p : {p : Pairs n // ¬ isInner k p} =>
      p.1.1.1 = v ∨ p.1.1.2 = v)).card := by
  classical
  let E := Finset.univ.filter (fun p : {p : Pairs n // ¬ isInner k p} =>
    p.1.1.1 = v ∨ p.1.1.2 = v)
  let W : Finset (Fin n) :=
    if v.1 < k then Finset.univ.filter (fun w : Fin n => k ≤ w.1)
    else Finset.univ.filter (fun w : Fin n => w ≠ v)
  have hW_card : n - k ≤ W.card := by
    by_cases hv : v.1 < k
    · dsimp [W]
      simp only [hv, ↓reduceIte]
      have hsub : (Finset.univ : Finset (Fin n)).card -
          (Finset.univ.filter (fun w : Fin n => w.1 < k)).card ≤
          (Finset.univ.filter (fun w : Fin n => k ≤ w.1)).card := by
        have hcomp : Finset.univ.filter (fun w : Fin n => k ≤ w.1) =
            (Finset.univ.filter (fun w : Fin n => w.1 < k))ᶜ := by
          ext w
          simp [not_lt]
        rw [hcomp, Finset.card_compl, Finset.card_univ, Fintype.card_fin]
      have hk_card : (Finset.univ.filter (fun w : Fin n => w.1 < k)).card = k := by
        have hbij : Finset.univ.filter (fun w : Fin n => w.1 < k) =
            Finset.image (fun j : Fin k => ⟨j.1, by omega⟩) Finset.univ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
          constructor
          · intro hw; exact ⟨⟨w.1, hw⟩, rfl⟩
          · rintro ⟨j, hj⟩; rw [← hj]; exact j.2
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by simpa using h)),
          Finset.card_fin]
      rw [Finset.card_fin, hk_card] at hsub
      exact hsub
    · dsimp [W]
      simp only [hv, ↓reduceIte]
      have hcard : (Finset.univ.filter (fun w : Fin n => w ≠ v)).card = n - 1 := by
        have hcomp : Finset.univ.filter (fun w : Fin n => w ≠ v) = ({v} : Finset (Fin n))ᶜ := by
          ext w; simp
        rw [hcomp, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      rw [hcard]
      omega
  have hw_ne : ∀ w ∈ W, w ≠ v := by
    intro w hw
    dsimp [W] at hw
    by_cases hv : v.1 < k <;> simp only [hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and] at hw
    · exact Fin.ne_of_val_ne (by omega)
    · exact hw
  have hw_free : ∀ w ∈ W, ¬ (v.1 < k ∧ w.1 < k) := by
    intro w hw
    dsimp [W] at hw
    by_cases hv : v.1 < k <;> simp only [hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and] at hw <;> omega
  let φ : {w : Fin n // w ∈ W} → {p : {p : Pairs n // ¬ isInner k p} // p ∈ E} := fun ⟨w, hw⟩ =>
    if hvw : v < w then
      ⟨⟨⟨(v, w), hvw⟩, hw_free w hw⟩, by simp [E]⟩
    else
      have hwv : w < v := lt_of_le_of_ne (not_lt.mp hvw) (hw_ne w hw)
      ⟨⟨⟨(w, v), hwv⟩, fun h => hw_free w hw ⟨h.2, h.1⟩⟩, by simp [E]⟩
  have hinj : Function.Injective φ := by
    rintro ⟨w1, hw1⟩ ⟨w2, hw2⟩ hφ
    have hpair : (φ ⟨w1, hw1⟩).1.1.1 = (φ ⟨w2, hw2⟩).1.1.1 := by
      exact congr_arg (fun z => z.1.1.1) hφ
    dsimp [φ] at hpair
    by_cases h1 : v < w1 <;> by_cases h2 : v < w2
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at hpair
      exact Subtype.ext hpair.2
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at hpair
      exact False.elim (hw_ne w2 hw2 hpair.1.symm)
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at hpair
      exact False.elim (hw_ne w1 hw1 hpair.1)
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at hpair
      exact Subtype.ext hpair.1
  have hle := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_coe, Fintype.card_coe] at hle
  exact hW_card.trans hle

private def orderedPair {n : ℕ} (x y : Fin n) (h : x ≠ y) : Pairs n :=
  if hxy : x < y then ⟨(x, y), hxy⟩
  else ⟨(y, x), lt_of_le_of_ne (not_lt.mp hxy) h.symm⟩

private lemma card_cut_edge_lower {k n : ℕ} (S : Finset (Fin n))
    (hS2 : 2 ≤ S.card) (hSn2 : S.card ≤ n - 2) :
    2 * (n - 2) - k * k ≤
      (Finset.univ.filter (fun p : {p : Pairs n // ¬ isInner k p} =>
        (p.1.1.1 ∈ S ∧ p.1.1.2 ∉ S) ∨ (p.1.1.1 ∉ S ∧ p.1.1.2 ∈ S))).card := by
  classical
  let E := Finset.univ.filter (fun p : {p : Pairs n // ¬ isInner k p} =>
    (p.1.1.1 ∈ S ∧ p.1.1.2 ∉ S) ∨ (p.1.1.1 ∉ S ∧ p.1.1.2 ∈ S))
  let Dom := {z : Fin n × Fin n // z.1 ∈ S ∧ z.2 ∈ Sᶜ}
  let φ : Dom → {p : Pairs n // isInner k p} ⊕ {p : {p : Pairs n // ¬ isInner k p} // p ∈ E} :=
    fun ⟨(x, y), hx, hy⟩ =>
      have hxy_ne : x ≠ y := fun h => (Finset.mem_compl.mp hy) (h ▸ hx)
      let p : Pairs n := orderedPair x y hxy_ne
      if hk : isInner k p then Sum.inl ⟨p, hk⟩
      else
        have hpE : ⟨p, hk⟩ ∈ E := by
          dsimp [E]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hy' : y ∉ S := Finset.mem_compl.mp hy
          dsimp [p, orderedPair]
          by_cases hxy : x < y
          · simp [hxy, hx, hy']
          · simp [hxy, hx, hy']
        Sum.inr ⟨⟨p, hk⟩, hpE⟩
  have hinj : Function.Injective φ := by
    rintro ⟨⟨x1, y1⟩, hx1, hy1⟩ ⟨⟨x2, y2⟩, hx2, hy2⟩ hφ
    have hxy1_ne : x1 ≠ y1 := fun h => (Finset.mem_compl.mp hy1) (h ▸ hx1)
    have hxy2_ne : x2 ≠ y2 := fun h => (Finset.mem_compl.mp hy2) (h ▸ hx2)
    have hp_eq : (orderedPair x1 y1 hxy1_ne).1 = (orderedPair x2 y2 hxy2_ne).1 := by
      dsimp [φ] at hφ
      by_cases hk1 : isInner k (orderedPair x1 y1 hxy1_ne) <;>
        by_cases hk2 : isInner k (orderedPair x2 y2 hxy2_ne)
      · simp only [hk1, hk2, ↓reduceDIte, Sum.inl.injEq, Subtype.ext_iff] at hφ
        exact hφ
      · simp only [hk1, hk2, ↓reduceDIte] at hφ
        cases hφ
      · simp only [hk1, hk2, ↓reduceDIte] at hφ
        cases hφ
      · simp only [hk1, hk2, ↓reduceDIte, Sum.inr.injEq, Subtype.ext_iff] at hφ
        exact hφ
    have hy1' : y1 ∉ S := Finset.mem_compl.mp hy1
    have hy2' : y2 ∉ S := Finset.mem_compl.mp hy2
    dsimp [orderedPair] at hp_eq
    by_cases h1 : x1 < y1 <;> by_cases h2 : x2 < y2
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at hp_eq
      exact Subtype.ext (Prod.ext hp_eq.1 hp_eq.2)
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at hp_eq
      exact False.elim (hy2' (hp_eq.1 ▸ hx1))
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at hp_eq
      exact False.elim (hy1' (hp_eq.1.symm ▸ hx2))
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at hp_eq
      exact Subtype.ext (Prod.ext hp_eq.2 hp_eq.1)
  have hle := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_sum, Fintype.card_coe] at hle
  have hDom_card : Fintype.card Dom = S.card * (n - S.card) := by
    have hprod : Fintype.card Dom = (S ×ˢ Sᶜ).card := by
      let eqv : Dom ≃ {z : Fin n × Fin n // z ∈ S ×ˢ Sᶜ} :=
        Equiv.subtypeEquivRight (fun z => by simp [Finset.mem_product])
      rw [Fintype.card_congr eqv, Fintype.card_coe]
    rw [hprod, Finset.card_product, Finset.card_compl, Fintype.card_fin]
  have hmul_le : 2 * (n - 2) ≤ S.card * (n - S.card) := by
    have hSn : S.card ≤ n := by
      have := Finset.card_le_univ S
      rwa [Fintype.card_fin] at this
    have hn2 : 2 ≤ n := by omega
    zify [hn2, hSn] at hS2 hSn2 ⊢
    nlinarith
  have hinner := card_inner_le k n
  change 2 * (n - 2) - k * k ≤ E.card
  omega

open Classical in
private noncomputable def E_v (k n : ℕ) (v : Fin n) :
    Finset {p : Pairs n // ¬ isInner k p} :=
  Finset.univ.filter (fun p => p.1.1.1 = v ∨ p.1.1.2 = v)

open Classical in
private lemma mem_E_v {k n : ℕ} {v : Fin n} {p : {p : Pairs n // ¬ isInner k p}} :
    p ∈ E_v k n v ↔ p.1.1.1 = v ∨ p.1.1.2 = v := by
  dsimp [E_v]
  simp

open Classical in
private noncomputable def E_S (k n : ℕ) (S : Finset (Fin n)) :
    Finset {p : Pairs n // ¬ isInner k p} :=
  Finset.univ.filter (fun p =>
    (p.1.1.1 ∈ S ∧ p.1.1.2 ∉ S) ∨ (p.1.1.1 ∉ S ∧ p.1.1.2 ∈ S))

open Classical in
private lemma mem_E_S {k n : ℕ} {S : Finset (Fin n)} {p : {p : Pairs n // ¬ isInner k p}} :
    p ∈ E_S k n S ↔ (p.1.1.1 ∈ S ∧ p.1.1.2 ∉ S) ∨ (p.1.1.1 ∉ S ∧ p.1.1.2 ∈ S) := by
  dsimp [E_S]
  simp

open Classical in
private noncomputable def BadSet (k n : ℕ) :
    Finset ({p : Pairs n // ¬ isInner k p} → Bool) :=
  Finset.univ.filter (fun f => ¬ ((noInnerEquiv k n).symm f).1.Connected)

open Classical in
private lemma mem_BadSet {k n : ℕ} {f : {p : Pairs n // ¬ isInner k p} → Bool} :
    f ∈ BadSet k n ↔ ¬ ((noInnerEquiv k n).symm f).1.Connected := by
  dsimp [BadSet]
  simp

open Classical in
private lemma badSet_card_le {k n : ℕ} (hk1 : 1 ≤ k) (hn : max (2 * k + 10) (k * k + 10) ≤ n) :
    2 * (BadSet k n).card ≤
      2 ^ Fintype.card {p : Pairs n // ¬ isInner k p} := by
  have hk_le : k ≤ n := by omega
  have hn0 : 0 < n := by omega
  let Free := {p : Pairs n // ¬ isInner k p}
  let F := Fintype.card Free
  let cuts : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card ∧ S.card ≤ n - 2)
  have hBad_sub : BadSet k n ⊆
      (Finset.univ.biUnion (fun v : Fin n => restrictFalseSet (E_v k n v))) ∪
      (cuts.biUnion (fun S : Finset (Fin n) => restrictFalseSet (E_S k n S))) := by
    intro f hf
    rw [mem_BadSet] at hf
    have hdis := hf
    let G := ((noInnerEquiv k n).symm f).1
    let v0 : Fin n := ⟨0, hn0⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => G.Reachable v0 v)
    have hv0_mem : v0 ∈ S := by
      simp [S]
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v0, hv0_mem⟩
    have hS_lt : S.card < n := by
      by_contra hge
      have hcard_eq : S.card = (Finset.univ : Finset (Fin n)).card := by
        have hle := Finset.card_le_univ S
        rw [Fintype.card_fin] at hle
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard_eq)
      apply hdis
      have : Nonempty (Fin n) := ⟨v0⟩
      refine ⟨fun u w => ?_⟩
      have hu : G.Reachable v0 u := (Finset.mem_filter.mp (hS_univ ▸ Finset.mem_univ u)).2
      have hw : G.Reachable v0 w := (Finset.mem_filter.mp (hS_univ ▸ Finset.mem_univ w)).2
      exact hu.symm.trans hw
    have hcut_edge : ∀ x ∈ S, ∀ y ∉ S, ¬ G.Adj x y := by
      intro x hx y hy hadj
      rw [Finset.mem_filter] at hx hy
      apply hy
      exact ⟨Finset.mem_univ _, hx.2.trans hadj.reachable⟩
    have hadj_false : ∀ p : Free, ¬ G.Adj p.1.1.1 p.1.1.2 → f p = false := by
      intro p hnot
      have hp_lt : p.1.1.1 < p.1.1.2 := p.1.2
      have hp_free : ¬ (p.1.1.1.1 < k ∧ p.1.1.2.1 < k) := p.2
      change ¬ ((noInnerEquiv k n).symm f).1.Adj p.1.1.1 p.1.1.2 at hnot
      dsimp [noInnerEquiv] at hnot
      simp only [hp_lt, hp_free, ↓reduceDIte] at hnot
      cases hfp : f p
      · rfl
      · exact False.elim (hnot hfp)
    rcases Nat.lt_or_ge S.card 2 with hS1 | hS2
    · have hS_eq1 : S.card = 1 := by omega
      have hS_sing : S = {v0} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hv0_mem, fun x hx => ?_⟩
        rw [Finset.card_eq_one] at hS_eq1
        rcases hS_eq1 with ⟨z, hz⟩
        rw [hz, Finset.mem_singleton] at hv0_mem hx
        rw [hx, hv0_mem]
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v0, Finset.mem_univ _, ?_⟩)
      rw [mem_restrictFalseSet]
      intro p hp
      apply hadj_false p
      rw [mem_E_v] at hp
      have hne : p.1.1.1 ≠ p.1.1.2 := ne_of_lt p.1.2
      rcases hp with h1 | h2
      · rw [h1]
        have hy_not : p.1.1.2 ∉ S := by
          rw [hS_sing, Finset.mem_singleton, ← h1]
          exact hne.symm
        exact hcut_edge v0 hv0_mem p.1.1.2 hy_not
      · rw [h2]
        have hx_not : p.1.1.1 ∉ S := by
          rw [hS_sing, Finset.mem_singleton, ← h2]
          exact hne
        exact fun hadj => hcut_edge v0 hv0_mem p.1.1.1 hx_not hadj.symm
    · rcases Nat.lt_or_ge (n - 2) S.card with hSn1 | hSn2
      · have hS_eq_n1 : S.card = n - 1 := by omega
        have hSc_eq1 : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hS_eq_n1]; omega
        obtain ⟨v1, hv1_eq⟩ := Finset.card_eq_one.mp hSc_eq1
        have hv1_not : v1 ∉ S := by
          rw [← Finset.mem_compl, hv1_eq, Finset.mem_singleton]
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v1, Finset.mem_univ _, ?_⟩)
        rw [mem_restrictFalseSet]
        intro p hp
        apply hadj_false p
        rw [mem_E_v] at hp
        have hne : p.1.1.1 ≠ p.1.1.2 := ne_of_lt p.1.2
        rcases hp with h1 | h2
        · rw [h1]
          have hy_in : p.1.1.2 ∈ S := by
            by_contra hy_not
            have : p.1.1.2 ∈ Sᶜ := Finset.mem_compl.mpr hy_not
            rw [hv1_eq, Finset.mem_singleton] at this
            exact hne (h1.trans this.symm)
          exact fun hadj => hcut_edge p.1.1.2 hy_in v1 hv1_not hadj.symm
        · rw [h2]
          have hx_in : p.1.1.1 ∈ S := by
            by_contra hx_not
            have : p.1.1.1 ∈ Sᶜ := Finset.mem_compl.mpr hx_not
            rw [hv1_eq, Finset.mem_singleton] at this
            exact hne (this.trans h2.symm)
          exact hcut_edge p.1.1.1 hx_in v1 hv1_not
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩)
        · simp [cuts, hS2, hSn2]
        · rw [mem_restrictFalseSet]
          intro p hp
          apply hadj_false p
          rw [mem_E_S] at hp
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hcut_edge p.1.1.1 h1 p.1.1.2 h2
          · exact fun hadj => hcut_edge p.1.1.2 h2 p.1.1.1 h1 hadj.symm
  have hBad_le : (BadSet k n).card ≤
      (∑ v : Fin n, 2 ^ (F - (E_v k n v).card)) + (∑ S ∈ cuts, 2 ^ (F - (E_S k n S).card)) := by
    have hcard_un := Finset.card_le_card hBad_sub
    have hle1 := Finset.card_union_le
      (Finset.univ.biUnion (fun v : Fin n => restrictFalseSet (E_v k n v)))
      (cuts.biUnion (fun S : Finset (Fin n) => restrictFalseSet (E_S k n S)))
    have hbi1 : (Finset.univ.biUnion (fun v : Fin n => restrictFalseSet (E_v k n v))).card ≤
        ∑ v : Fin n, (restrictFalseSet (E_v k n v)).card :=
      Finset.card_biUnion_le
    have hbi2 : (cuts.biUnion (fun S : Finset (Fin n) => restrictFalseSet (E_S k n S))).card ≤
        ∑ S ∈ cuts, (restrictFalseSet (E_S k n S)).card :=
      Finset.card_biUnion_le
    have hs1 : (∑ v : Fin n, (restrictFalseSet (E_v k n v)).card) =
        ∑ v : Fin n, 2 ^ (F - (E_v k n v).card) :=
      Finset.sum_congr rfl (fun v _ => card_restrictFalseSet (E_v k n v))
    have hs2 : (∑ S ∈ cuts, (restrictFalseSet (E_S k n S)).card) =
        ∑ S ∈ cuts, 2 ^ (F - (E_S k n S).card) :=
      Finset.sum_congr rfl (fun S _ => card_restrictFalseSet (E_S k n S))
    calc
      (BadSet k n).card ≤
          ((Finset.univ.biUnion (fun v : Fin n => restrictFalseSet (E_v k n v))) ∪
            (cuts.biUnion (fun S : Finset (Fin n) => restrictFalseSet (E_S k n S)))).card :=
        hcard_un
      _ ≤ (Finset.univ.biUnion (fun v : Fin n => restrictFalseSet (E_v k n v))).card +
          (cuts.biUnion (fun S : Finset (Fin n) => restrictFalseSet (E_S k n S))).card :=
        hle1
      _ ≤ (∑ v : Fin n, (restrictFalseSet (E_v k n v)).card) +
          (∑ S ∈ cuts, (restrictFalseSet (E_S k n S)).card) :=
        Nat.add_le_add hbi1 hbi2
      _ = (∑ v : Fin n, 2 ^ (F - (E_v k n v).card)) + (∑ S ∈ cuts, 2 ^ (F - (E_S k n S).card)) := by
        rw [hs1, hs2]
  have hsum_v : 4 * (∑ v : Fin n, 2 ^ (F - (E_v k n v).card)) ≤ 2 ^ F := by
    have hterm : ∀ v : Fin n, 4 * n * 2 ^ (F - (E_v k n v).card) ≤ 2 ^ F := by
      intro v
      have hEv_le : (E_v k n v).card ≤ F := Finset.card_le_univ (E_v k n v)
      have hEv_ge : n - k ≤ (E_v k n v).card := by
        simpa [E_v] using card_isolated_edge_lower hk1 hk_le v
      have hpow_le : 4 * n ≤ 2 ^ (E_v k n v).card := by
        have h1 : 4 * n ≤ 2 ^ (n - k) := by
          have := two_pow_bound_singleton k (n - k) (by omega)
          rwa [Nat.sub_add_cancel hk_le] at this
        exact h1.trans (Nat.pow_le_pow_right (by norm_num) hEv_ge)
      calc
        4 * n * 2 ^ (F - (E_v k n v).card) ≤ 2 ^ (E_v k n v).card * 2 ^ (F - (E_v k n v).card) :=
          Nat.mul_le_mul_right _ hpow_le
        _ = 2 ^ F := by rw [← pow_add, Nat.add_sub_of_le hEv_le]
    have hmul_sum : n * (4 * ∑ v : Fin n, 2 ^ (F - (E_v k n v).card)) ≤ n * 2 ^ F := by
      calc
        n * (4 * ∑ v : Fin n, 2 ^ (F - (E_v k n v).card))
            = ∑ _v : Fin n, 4 * n * 2 ^ (F - (E_v k n _v).card) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
        _ ≤ ∑ _v : Fin n, 2 ^ F := Finset.sum_le_sum (fun v _ => hterm v)
        _ = n * 2 ^ F := by simp
    exact Nat.le_of_mul_le_mul_left hmul_sum hn0
  have hsum_S : 4 * (∑ S ∈ cuts, 2 ^ (F - (E_S k n S).card)) ≤ 2 ^ F := by
    have hterm : ∀ S ∈ cuts, 4 * 2 ^ n * 2 ^ (F - (E_S k n S).card) ≤ 2 ^ F := by
      intro S hS
      rw [Finset.mem_filter] at hS
      have hES_le : (E_S k n S).card ≤ F := Finset.card_le_univ (E_S k n S)
      have hES_ge : 2 * (n - 2) - k * k ≤ (E_S k n S).card := by
        simpa [E_S] using card_cut_edge_lower S hS.2.1 hS.2.2
      have hpow_le : 4 * 2 ^ n ≤ 2 ^ (E_S k n S).card :=
        (two_pow_bound_cut k n (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hES_ge)
      calc
        4 * 2 ^ n * 2 ^ (F - (E_S k n S).card) ≤ 2 ^ (E_S k n S).card * 2 ^ (F - (E_S k n S).card) :=
          Nat.mul_le_mul_right _ hpow_le
        _ = 2 ^ F := by rw [← pow_add, Nat.add_sub_of_le hES_le]
    have hcuts_card : cuts.card ≤ 2 ^ n := by
      calc
        cuts.card ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ cuts
        _ = 2 ^ n := by simp [Finset.card_univ]
    have hmul_sum : 2 ^ n * (4 * ∑ S ∈ cuts, 2 ^ (F - (E_S k n S).card)) ≤ 2 ^ n * 2 ^ F := by
      calc
        2 ^ n * (4 * ∑ S ∈ cuts, 2 ^ (F - (E_S k n S).card))
            = ∑ S ∈ cuts, 4 * 2 ^ n * 2 ^ (F - (E_S k n S).card) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
        _ ≤ ∑ _S ∈ cuts, 2 ^ F := Finset.sum_le_sum (fun S hS => hterm S hS)
        _ = cuts.card * 2 ^ F := by simp
        _ ≤ 2 ^ n * 2 ^ F := Nat.mul_le_mul_right _ hcuts_card
    exact Nat.le_of_mul_le_mul_left hmul_sum (pow_pos (by norm_num) n)
  change 2 * (BadSet k n).card ≤ 2 ^ F
  omega

open Classical in
private lemma card_noInner_connected_ge {k n : ℕ} (hk1 : 1 ≤ k)
    (hn : max (2 * k + 10) (k * k + 10) ≤ n) :
    Nat.card {G : SimpleGraph (Fin n) // ∀ i j : Fin n, i.1 < k → j.1 < k → ¬ G.Adj i j} ≤
      2 * Nat.card {G : SimpleGraph (Fin n) //
        (∀ i j : Fin n, i.1 < k → j.1 < k → ¬ G.Adj i j) ∧ G.Connected} := by
  let Free := {p : Pairs n // ¬ isInner k p}
  let F := Fintype.card Free
  let GoodSet : Finset (Free → Bool) :=
    Finset.univ.filter (fun f => ((noInnerEquiv k n).symm f).1.Connected)
  have hNoInner_eq : Nat.card {G : SimpleGraph (Fin n) //
        ∀ i j : Fin n, i.1 < k → j.1 < k → ¬ G.Adj i j} = 2 ^ F := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (noInnerEquiv k n),
      Fintype.card_fun, Fintype.card_bool]
  have hcomp : GoodSet = (BadSet k n)ᶜ := by
    ext f
    simp [GoodSet, BadSet]
  have hBad : 2 * (BadSet k n).card ≤ 2 ^ F := badSet_card_le hk1 hn
  have hBad_le : (BadSet k n).card ≤ 2 ^ F := by
    have := Finset.card_le_univ (BadSet k n)
    rwa [Fintype.card_fun, Fintype.card_bool] at this
  have hGood_ge : 2 ^ F ≤ 2 * GoodSet.card := by
    rw [hcomp, Finset.card_compl, Fintype.card_fun, Fintype.card_bool]
    change 2 ^ F ≤ 2 * (2 ^ F - (BadSet k n).card)
    omega
  have hGood_le : GoodSet.card ≤ Nat.card {G : SimpleGraph (Fin n) //
        (∀ i j : Fin n, i.1 < k → j.1 < k → ¬ G.Adj i j) ∧ G.Connected} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    let emb : GoodSet → {G : SimpleGraph (Fin n) //
        (∀ i j : Fin n, i.1 < k → j.1 < k → ¬ G.Adj i j) ∧ G.Connected} :=
      fun ⟨f, hf⟩ =>
        ⟨((noInnerEquiv k n).symm f).1, ((noInnerEquiv k n).symm f).2,
          (Finset.mem_filter.mp hf).2⟩
    have hinj : Function.Injective emb := by
      rintro ⟨f1, hf1⟩ ⟨f2, hf2⟩ hemb
      have hval : (emb ⟨f1, hf1⟩).1 = (emb ⟨f2, hf2⟩).1 := congr_arg Subtype.val hemb
      change ((noInnerEquiv k n).symm f1).1 = ((noInnerEquiv k n).symm f2).1 at hval
      exact Subtype.ext ((noInnerEquiv k n).symm.injective (Subtype.ext hval))
    exact Fintype.card_le_of_injective emb hinj
  rw [hNoInner_eq]
  omega

end OMA.P_mo_107202

open OMA.S_mo_107202 OMA.P_mo_107202

theorem OMA.solution : type_of% @OMA.S_mo_107202.main := by
  intro a ha
  let k : ℕ := Nat.ceil (3 * a) + 4
  let C : ℕ := 2 ^ (k * k + 1)
  let N : ℕ := max (2 * k + 10) (k * k + 10)
  refine ⟨C, N, pow_pos (by norm_num) _, ?_⟩
  intro n hn
  have hk_lt : k < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  refine ⟨pts k n, pts_injective hn1, pts_snd_zero k n, ?_⟩
  have hsub :
      Nat.card {G : SimpleGraph (Fin n) //
          (∀ i j : Fin n, i.1 < k → j.1 < k → ¬ G.Adj i j) ∧ G.Connected} ≤
        Nat.card {G : SimpleGraph (Fin n) // expensive a (pts k n) G} := by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let f : {G : SimpleGraph (Fin n) //
        (∀ i j : Fin n, i.1 < k → j.1 < k → ¬ G.Adj i j) ∧ G.Connected} →
        {G : SimpleGraph (Fin n) // expensive a (pts k n) G} :=
      fun G => ⟨G.1, G.2.2, pathGraph n, pathGraph_isTree hn0, fun T hTG hT => by
        have hk_real : 3 * a < (k : ℝ) := by
          have hc : 3 * a ≤ (Nat.ceil (3 * a) : ℝ) := Nat.le_ceil (3 * a)
          have hk_cast : (k : ℝ) = (Nat.ceil (3 * a) : ℝ) + 4 := by
            dsimp [k]; push_cast; ring
          linarith
        have hB := weight_pathGraph_le (k := k) (n := n) hn1
        have hT_ge := weight_tree_ge hk_lt G.2.1 hTG hT
        have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        have h1 : a * weight (pts k n) (pathGraph n) ≤ 3 * a * (n : ℝ) ^ 2 := by nlinarith
        have h2 : 3 * a * (n : ℝ) ^ 2 < (k : ℝ) * (n : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right hk_real hn_pos
        linarith⟩
    exact Fintype.card_le_of_injective f (fun x y h => by
      have hval : ((f x).1 : SimpleGraph (Fin n)) = (f y).1 := congr_arg Subtype.val h
      exact Subtype.ext hval)
  have hk1 : 1 ≤ k := by omega
  have h1 := card_graphs_le_noInner k n
  have h2 := card_noInner_connected_ge (k := k) (n := n) hk1 hn
  calc
    Nat.card (SimpleGraph (Fin n))
        ≤ 2 ^ (k * k) *
          Nat.card {G : SimpleGraph (Fin n) // ∀ i j : Fin n, i.1 < k → j.1 < k → ¬ G.Adj i j} := h1
    _ ≤ 2 ^ (k * k) * (2 * Nat.card {G : SimpleGraph (Fin n) //
          (∀ i j : Fin n, i.1 < k → j.1 < k → ¬ G.Adj i j) ∧ G.Connected}) :=
        Nat.mul_le_mul_left _ h2
    _ = C * Nat.card {G : SimpleGraph (Fin n) //
          (∀ i j : Fin n, i.1 < k → j.1 < k → ¬ G.Adj i j) ∧ G.Connected} := by
        dsimp [C]
        rw [pow_succ']
        ring
    _ ≤ C * Nat.card {G : SimpleGraph (Fin n) // expensive a (pts k n) G} :=
        Nat.mul_le_mul_left _ hsub
