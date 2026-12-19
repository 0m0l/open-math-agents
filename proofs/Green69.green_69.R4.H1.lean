import OMAReductions.R_Green69_green_69_R4

/-!
# Melchior's Inequality (`Green69.green_69.R4.H1`)

Elementary affine proof of Melchior's inequality via projective dualization to a
pairwise non-parallel, non-concurrent line arrangement in `ℝ²`, Euler's formula by
induction on the number of lines, and bounded-segment/cell incidence double counting.
-/

-- Step Green69.green_69.R4.H1: hypothesis H1 of reduction Green69.green_69.R4
-- Credit: @rongou

namespace MelchiorProof

open scoped Finset Classical Affine

noncomputable section

abbrev Pt := ℝ × ℝ

def dot2 (u v : Pt) : ℝ := u.1 * v.1 + u.2 * v.2

def det2 (u v : Pt) : ℝ := u.1 * v.2 - u.2 * v.1

def rot90 (u : Pt) : Pt := (-u.2, u.1)

def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

lemma sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by
  cases b <;> norm_num [sgn]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> norm_num [sgn]

lemma sgn_pos_iff (b : Bool) (x : ℝ) : 0 < sgn b * x ↔ (if b then 0 < x else x < 0) := by
  cases b <;> simp [sgn]

lemma dot2_self_pos {u : Pt} (hu : u ≠ 0) : 0 < dot2 u u := by
  rcases u with ⟨x, y⟩
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (Prod.ext h.1 h.2)
  rcases hxy with hx | hy
  · have : 0 < x * x := mul_self_pos.mpr hx
    have : 0 ≤ y * y := mul_self_nonneg y
    dsimp [dot2]; linarith
  · have : 0 ≤ x * x := mul_self_nonneg x
    have : 0 < y * y := mul_self_pos.mpr hy
    dsimp [dot2]; linarith

lemma rot90_ne_zero {u : Pt} (hu : u ≠ 0) : rot90 u ≠ 0 := by
  intro hr
  apply hu
  have h1 : -u.2 = 0 := congrArg Prod.fst hr
  have h2 : u.1 = 0 := congrArg Prod.snd hr
  exact Prod.ext h2 (neg_eq_zero.mp h1)

lemma dot2_rot90 (u : Pt) : dot2 u (rot90 u) = 0 := by
  dsimp [dot2, rot90]; ring

lemma dot2_rot90_eq_neg_det2 (u v : Pt) : dot2 u (rot90 v) = -det2 u v := by
  dsimp [dot2, rot90, det2]; ring

lemma det2_rot90_self (u : Pt) : det2 u (rot90 u) = dot2 u u := by
  dsimp [det2, rot90, dot2]; ring

lemma dot2_add_right (u v w : Pt) : dot2 u (v + w) = dot2 u v + dot2 u w := by
  dsimp [dot2]; ring

lemma dot2_sub_right (u v w : Pt) : dot2 u (v - w) = dot2 u v - dot2 u w := by
  dsimp [dot2]; ring

lemma dot2_smul_right (u : Pt) (c : ℝ) (v : Pt) : dot2 u (c • v) = c * dot2 u v := by
  dsimp [dot2]; ring

lemma dot2_smul_left (c : ℝ) (u v : Pt) : dot2 (c • u) v = c * dot2 u v := by
  dsimp [dot2]; ring

lemma dot2_add_left (u v w : Pt) : dot2 (u + v) w = dot2 u w + dot2 v w := by
  dsimp [dot2]; ring

lemma dot2_neg_right (u v : Pt) : dot2 u (-v) = -dot2 u v := by
  dsimp [dot2]; ring

lemma det2_add_left (u v w : Pt) : det2 (u + v) w = det2 u w + det2 v w := by
  dsimp [det2]; ring

lemma det2_smul_left (c : ℝ) (u v : Pt) : det2 (c • u) v = c * det2 u v := by
  dsimp [det2]; ring

lemma det2_ne_zero_left {u v : Pt} (h : det2 u v ≠ 0) : u ≠ 0 := by
  intro hu; subst hu; simp [det2] at h

lemma det2_ne_zero_right {u v : Pt} (h : det2 u v ≠ 0) : v ≠ 0 := by
  intro hv; subst hv; simp [det2] at h

lemma eq_zero_of_dot2_eq_zero {a b z : Pt} (hdet : det2 a b ≠ 0)
    (ha : dot2 a z = 0) (hb : dot2 b z = 0) : z = 0 := by
  have hx : det2 a b * z.1 = 0 := by
    have : det2 a b * z.1 = b.2 * dot2 a z - a.2 * dot2 b z := by dsimp [dot2, det2]; ring
    rw [this, ha, hb]; ring
  have hy : det2 a b * z.2 = 0 := by
    have : det2 a b * z.2 = a.1 * dot2 b z - b.1 * dot2 a z := by dsimp [dot2, det2]; ring
    rw [this, ha, hb]; ring
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_left hdet) ((mul_eq_zero.mp hy).resolve_left hdet)

lemma eq_smul_rot90_of_dot2_eq_zero {a z : Pt} (ha : a ≠ 0) (hz : dot2 a z = 0) :
    z = (dot2 z (rot90 a) / dot2 a a) • rot90 a := by
  have hpos : dot2 a a ≠ 0 := ne_of_gt (dot2_self_pos ha)
  apply Prod.ext
  · have h1 : (dot2 z (rot90 a) / dot2 a a) * (rot90 a).1 = z.1 := by
      rw [div_mul_eq_mul_div, div_eq_iff hpos]
      dsimp [dot2, rot90] at hz ⊢
      linear_combination -a.1 * hz
    exact h1.symm
  · have h2 : (dot2 z (rot90 a) / dot2 a a) * (rot90 a).2 = z.2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hpos]
      dsimp [dot2, rot90] at hz ⊢
      linear_combination -a.2 * hz
    exact h2.symm

def inter (a1 : Pt) (b1 : ℝ) (a2 : Pt) (b2 : ℝ) : Pt :=
  ((b1 * a2.2 - b2 * a1.2) / det2 a1 a2,
   (a1.1 * b2 - a2.1 * b1) / det2 a1 a2)

lemma dot2_inter_left {a1 a2 : Pt} {b1 b2 : ℝ} (h : det2 a1 a2 ≠ 0) :
    dot2 a1 (inter a1 b1 a2 b2) = b1 := by
  dsimp [dot2, inter]
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
  dsimp [det2]; ring

lemma dot2_inter_right {a1 a2 : Pt} {b1 b2 : ℝ} (h : det2 a1 a2 ≠ 0) :
    dot2 a2 (inter a1 b1 a2 b2) = b2 := by
  dsimp [dot2, inter]
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
  dsimp [det2]; ring

lemma eq_inter_of_dot2 {a1 a2 z : Pt} {b1 b2 : ℝ} (h : det2 a1 a2 ≠ 0)
    (h1 : dot2 a1 z = b1) (h2 : dot2 a2 z = b2) :
    z = inter a1 b1 a2 b2 := by
  have hsub : z - inter a1 b1 a2 b2 = 0 := by
    apply eq_zero_of_dot2_eq_zero h
    · rw [dot2_sub_right, h1, dot2_inter_left h, sub_self]
    · rw [dot2_sub_right, h2, dot2_inter_right h, sub_self]
  exact sub_eq_zero.mp hsub

lemma exists_pos_perturbation {ι : Type*} (S : Finset ι) (c s : ι → ℝ)
    (hc : ∀ i ∈ S, 0 < c i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, 0 < c i + ε * s i ∧ 0 < c i - ε * s i := by
  let f : ι → ℝ := fun i => (|s i| + 1) / c i
  have hf : ∀ j ∈ S, 0 ≤ f j := fun j hj => by
    have hcj : 0 < c j := hc j hj
    dsimp [f]; positivity
  let B : ℝ := 1 + ∑ j ∈ S, f j
  have hBpos : 0 < B := by
    have hsum : 0 ≤ ∑ j ∈ S, f j := Finset.sum_nonneg hf
    linarith
  refine ⟨1 / B, by positivity, fun i hi => ?_⟩
  have hci : 0 < c i := hc i hi
  have hterm : f i ≤ ∑ j ∈ S, f j := Finset.single_le_sum hf hi
  have hlt : (|s i| + 1) / c i < B := by dsimp [B, f] at hterm ⊢; linarith
  have hmul : |s i| + 1 < B * c i := (div_lt_iff₀ hci).mp hlt
  have hdiv : |s i| / B < c i := by
    rw [div_lt_iff₀ hBpos]
    linarith [abs_nonneg (s i)]
  have h1 : 1 / B * s i = s i / B := by ring
  have habs : |s i / B| = |s i| / B := by
    rw [abs_div, abs_of_pos hBpos]
  rw [h1]
  constructor <;> linarith [neg_abs_le (s i / B), le_abs_self (s i / B)]

lemma exists_small_avoiding {ι : Type*} (S : Finset ι) (u0 u1 : Pt) (v : ι → Pt)
    (hlin : det2 u0 u1 ≠ 0) (hv : ∀ i ∈ S, v i ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∀ i ∈ S, det2 (u0 + t • u1) (v i) ≠ 0 := by
  let bad : Set ℝ := ⋃ i ∈ S, {t : ℝ | det2 (u0 + t • u1) (v i) = 0}
  have hfin : bad.Finite := by
    apply Set.Finite.biUnion (Finset.finite_toSet S)
    intro i hi
    have hne : det2 u0 (v i) ≠ 0 ∨ det2 u1 (v i) ≠ 0 := by
      by_contra h
      push Not at h
      have h1 : dot2 (rot90 (v i)) u0 = 0 := by
        dsimp [dot2, rot90, det2] at *; linarith [h.1]
      have h2 : dot2 (rot90 (v i)) u1 = 0 := by
        dsimp [dot2, rot90, det2] at *; linarith [h.2]
      have hrot : rot90 (v i) ≠ 0 := rot90_ne_zero (hv i hi)
      have h3 : det2 u0 u1 * (rot90 (v i)).1 = 0 := by
        have : det2 u0 u1 * (rot90 (v i)).1 =
            u1.2 * dot2 (rot90 (v i)) u0 - u0.2 * dot2 (rot90 (v i)) u1 := by
          dsimp [dot2, det2]; ring
        rw [this, h1, h2]; ring
      have h4 : det2 u0 u1 * (rot90 (v i)).2 = 0 := by
        have : det2 u0 u1 * (rot90 (v i)).2 =
            u0.1 * dot2 (rot90 (v i)) u1 - u1.1 * dot2 (rot90 (v i)) u0 := by
          dsimp [dot2, det2]; ring
        rw [this, h1, h2]; ring
      exact hrot (Prod.ext ((mul_eq_zero.mp h3).resolve_left hlin)
        ((mul_eq_zero.mp h4).resolve_left hlin))
    by_cases h1 : det2 u1 (v i) = 0
    · have h0 : det2 u0 (v i) ≠ 0 := hne.resolve_right (not_not.mpr h1)
      have hempty : {t : ℝ | det2 (u0 + t • u1) (v i) = 0} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [det2_add_left, det2_smul_left, h1, mul_zero, add_zero]
        exact h0
      rw [hempty]
      exact Set.finite_empty
    · have hsub : {t : ℝ | det2 (u0 + t • u1) (v i) = 0} ⊆
          {-det2 u0 (v i) / det2 u1 (v i)} := by
        intro t ht
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at ht ⊢
        rw [det2_add_left, det2_smul_left] at ht
        rw [eq_div_iff h1]
        linarith
      exact (Set.finite_singleton _).subset hsub
  have hinf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite hε
  obtain ⟨t, htIoo, htBad⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨t, htIoo.1, htIoo.2, fun i hi hzero => htBad ?_⟩
  exact Set.mem_biUnion hi hzero

lemma exists_interval_samples (T : Finset ℝ) :
    ∃ q : Fin (T.card + 1) → ℝ,
      (∀ k : Fin (T.card + 1), ∀ i : Fin T.card,
        (T.orderEmbOfFin rfl i < q k ↔ i.1 < k.1) ∧
        (q k < T.orderEmbOfFin rfl i ↔ k.1 ≤ i.1)) := by
  let m := T.card
  let e : Fin m ↪o ℝ := T.orderEmbOfFin rfl
  let q : Fin (m + 1) → ℝ := fun k =>
    if hm : m = 0 then 0
    else if k.1 = 0 then e ⟨0, Nat.pos_of_ne_zero hm⟩ - 1
    else if hkm : k.1 < m then (e ⟨k.1 - 1, by omega⟩ + e ⟨k.1, hkm⟩) / 2
    else e ⟨m - 1, by omega⟩ + 1
  refine ⟨q, fun k i => ?_⟩
  have hm : m ≠ 0 := by intro h; exact Fin.elim0 (h ▸ i)
  dsimp only [q]
  rw [dif_neg hm]
  split_ifs with hk0 hkm
  · have hle : e ⟨0, Nat.pos_of_ne_zero hm⟩ ≤ e i := e.monotone (by show 0 ≤ i.1; omega)
    constructor
    · constructor <;> intro h <;> first | omega | linarith
    · constructor <;> intro _ <;> first | omega | linarith
  · have hstep : e ⟨k.1 - 1, by omega⟩ < e ⟨k.1, hkm⟩ :=
      e.strictMono (by show k.1 - 1 < k.1; omega)
    constructor
    · constructor
      · intro h
        by_contra hge
        have hle : e ⟨k.1, hkm⟩ ≤ e i := e.monotone (by show k.1 ≤ i.1; omega)
        linarith
      · intro hlt
        have hle : e i ≤ e ⟨k.1 - 1, by omega⟩ := e.monotone (by show i.1 ≤ k.1 - 1; omega)
        linarith
    · constructor
      · intro h
        by_contra hlt
        have hle : e i ≤ e ⟨k.1 - 1, by omega⟩ := e.monotone (by show i.1 ≤ k.1 - 1; omega)
        linarith
      · intro hge
        have hle : e ⟨k.1, hkm⟩ ≤ e i := e.monotone (by show k.1 ≤ i.1; omega)
        linarith
  · have hle : e i ≤ e ⟨m - 1, by omega⟩ := e.monotone (by show i.1 ≤ m - 1; omega)
    constructor
    · constructor <;> intro _ <;> first | omega | linarith
    · constructor <;> intro h <;> first | omega | linarith

lemma card_filter_fin_lt (m k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter (fun j : Fin m => j.1 < k)).card = k := by
  have himg : (Finset.univ.filter (fun j : Fin m => j.1 < k)).image (fun j : Fin m => j.1) =
      Finset.range k := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  have hcard := Finset.card_image_of_injective
    (Finset.univ.filter (fun j : Fin m => j.1 < k)) Fin.val_injective
  rw [himg, Finset.card_range] at hcard
  exact hcard.symm

lemma rank_lt_iff_orderEmb (T : Finset ℝ) (t : ℝ) (ht : t ∉ T) :
    let k : ℕ := (T.filter (· < t)).card
    k ≤ T.card ∧
      ∀ i : Fin T.card,
        (T.orderEmbOfFin rfl i < t ↔ i.1 < k) ∧
        (t < T.orderEmbOfFin rfl i ↔ k ≤ i.1) := by
  intro k
  let e : Fin T.card ↪o ℝ := T.orderEmbOfFin rfl
  have hk_le : k ≤ T.card := Finset.card_filter_le T (· < t)
  let F : Finset (Fin T.card) := Finset.univ.filter (fun j => e j < t)
  let G : Finset (Fin T.card) := Finset.univ.filter (fun j => j.1 < k)
  have hFimg : F.image e = T.filter (· < t) := by
    ext x
    simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem T rfl j, hj⟩
    · rintro ⟨hxT, hxt⟩
      have hrange : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin T rfl]
        exact hxT
      obtain ⟨j, rfl⟩ := hrange
      exact ⟨j, hxt, rfl⟩
  have hFcard : F.card = k := by
    dsimp [k]
    rw [← hFimg, Finset.card_image_of_injective F e.injective]
  have hFsubG : F ⊆ G := by
    intro j hj
    have hjt : e j < t := (Finset.mem_filter.mp hj).2
    let H : Finset (Fin T.card) := Finset.univ.filter (fun l => l.1 < j.1 + 1)
    have hHsub : H ⊆ F := by
      intro l hl
      have hlj : l ≤ j := by
        show l.1 ≤ j.1
        have := (Finset.mem_filter.mp hl).2
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, lt_of_le_of_lt (e.monotone hlj) hjt⟩
    have hHcard : H.card = j.1 + 1 := card_filter_fin_lt T.card (j.1 + 1) (by omega)
    have hle : j.1 + 1 ≤ k := by
      rw [← hHcard, ← hFcard]
      exact Finset.card_le_card hHsub
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
  have hGcard : G.card = k := card_filter_fin_lt T.card k hk_le
  have hFG : F = G := Finset.eq_of_subset_of_card_le hFsubG (by omega)
  refine ⟨hk_le, fun i => ?_⟩
  have hne : e i ≠ t := fun heq => ht (heq ▸ Finset.orderEmbOfFin_mem T rfl i)
  have hlt_iff : e i < t ↔ i.1 < k := by
    have : i ∈ F ↔ i ∈ G := by rw [hFG]
    simpa [F, G] using this
  constructor
  · exact hlt_iff
  · constructor
    · intro hgt
      by_contra hlt
      exact lt_asymm hgt (hlt_iff.mpr (by omega))
    · intro hge
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd (hlt_iff.mp h) (by omega)
      · exact h

structure LineArr (n : ℕ) where
  a : Fin n → Pt
  b : Fin n → ℝ
  ha : ∀ i : Fin n, a i ≠ 0
  nonpar : ∀ i j : Fin n, i ≠ j → det2 (a i) (a j) ≠ 0

namespace LineArr

variable {n : ℕ} (L : LineArr n)

def eval (i : Fin n) (z : Pt) : ℝ := dot2 (L.a i) z - L.b i

def through (z : Pt) : Finset (Fin n) := Finset.univ.filter (fun i => L.eval i z = 0)

def V : Finset Pt :=
  (Finset.univ.offDiag).image (fun p => inter (L.a p.1) (L.b p.1) (L.a p.2) (L.b p.2))

def inRegion (σ : Fin n → Bool) (z : Pt) : Prop :=
  ∀ i : Fin n, 0 < sgn (σ i) * L.eval i z

def Cells : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun σ => ∃ z : Pt, L.inRegion σ z)

def inCone (σ : Fin n → Bool) (d : Pt) : Prop :=
  ∀ i : Fin n, 0 < sgn (σ i) * dot2 (L.a i) d

def Cones : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun σ => ∃ d : Pt, L.inCone σ d)

def E_aff : ℕ := n + ∑ v ∈ L.V, (L.through v).card

def basePt (i : Fin n) : Pt := (L.b i / dot2 (L.a i) (L.a i)) • L.a i

def dir (i : Fin n) : Pt := rot90 (L.a i)

def linePt (i : Fin n) (t : ℝ) : Pt := L.basePt i + t • L.dir i

lemma eval_add_smul (i : Fin n) (z v : Pt) (t : ℝ) :
    L.eval i (z + t • v) = L.eval i z + t * dot2 (L.a i) v := by
  dsimp [eval]
  rw [dot2_add_right, dot2_smul_right]
  ring

lemma eval_sub_smul (i : Fin n) (z v : Pt) (t : ℝ) :
    L.eval i (z - t • v) = L.eval i z - t * dot2 (L.a i) v := by
  dsimp [eval]
  rw [dot2_sub_right, dot2_smul_right]
  ring

lemma eval_convex (i : Fin n) (z1 z2 : Pt) (t : ℝ) :
    L.eval i ((1 - t) • z1 + t • z2) = (1 - t) * L.eval i z1 + t * L.eval i z2 := by
  dsimp [eval]
  rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
  ring

lemma exists_eps_inRegion (σ : Fin n → Bool) (z v : Pt) (hz : L.inRegion σ z) :
    ∃ ε : ℝ, 0 < ε ∧ L.inRegion σ (z + ε • v) ∧ L.inRegion σ (z - ε • v) := by
  obtain ⟨ε, hε, hpert⟩ := exists_pos_perturbation (Finset.univ : Finset (Fin n))
    (fun i => sgn (σ i) * L.eval i z)
    (fun i => sgn (σ i) * dot2 (L.a i) v)
    (fun i _ => hz i)
  refine ⟨ε, hε, fun i => ?_, fun i => ?_⟩
  · rw [L.eval_add_smul]
    have := (hpert i (Finset.mem_univ i)).1
    linarith
  · rw [L.eval_sub_smul]
    have := (hpert i (Finset.mem_univ i)).2
    linarith

lemma exists_eps_inCone (σ : Fin n → Bool) (d v : Pt) (hd : L.inCone σ d) :
    ∃ ε : ℝ, 0 < ε ∧ L.inCone σ (d + ε • v) ∧ L.inCone σ (d - ε • v) := by
  obtain ⟨ε, hε, hpert⟩ := exists_pos_perturbation (Finset.univ : Finset (Fin n))
    (fun i => sgn (σ i) * dot2 (L.a i) d)
    (fun i => sgn (σ i) * dot2 (L.a i) v)
    (fun i _ => hd i)
  refine ⟨ε, hε, fun i => ?_, fun i => ?_⟩
  · rw [dot2_add_right, dot2_smul_right]
    have := (hpert i (Finset.mem_univ i)).1
    linarith
  · rw [dot2_sub_right, dot2_smul_right]
    have := (hpert i (Finset.mem_univ i)).2
    linarith

lemma eval_linePt_self (i : Fin n) (t : ℝ) : L.eval i (L.linePt i t) = 0 := by
  dsimp [eval, linePt, basePt, dir]
  rw [dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_rot90, mul_zero, add_zero]
  have hpos : dot2 (L.a i) (L.a i) ≠ 0 := ne_of_gt (dot2_self_pos (L.ha i))
  rw [div_mul_cancel₀ _ hpos, sub_self]

lemma exists_linePt_of_eval_eq_zero {i : Fin n} {z : Pt} (hz : L.eval i z = 0) :
    ∃ t : ℝ, z = L.linePt i t := by
  have hdiff : dot2 (L.a i) (z - L.basePt i) = 0 := by
    rw [dot2_sub_right]
    have hbase : dot2 (L.a i) (L.basePt i) = L.b i := by
      dsimp [basePt]
      rw [dot2_smul_right]
      have hpos : dot2 (L.a i) (L.a i) ≠ 0 := ne_of_gt (dot2_self_pos (L.ha i))
      exact div_mul_cancel₀ _ hpos
    dsimp [eval] at hz
    linarith
  have heq := eq_smul_rot90_of_dot2_eq_zero (L.ha i) hdiff
  refine ⟨dot2 (z - L.basePt i) (rot90 (L.a i)) / dot2 (L.a i) (L.a i), ?_⟩
  dsimp [linePt, dir]
  rw [← heq]
  abel

lemma linePt_injective (i : Fin n) : Function.Injective (L.linePt i) := by
  intro t1 t2 h
  dsimp [linePt, dir] at h
  have hsmul : (t1 - t2) • rot90 (L.a i) = 0 := by
    have : t1 • rot90 (L.a i) = t2 • rot90 (L.a i) := add_left_cancel h
    rw [sub_smul, this, sub_self]
  have hzero : t1 - t2 = 0 := (smul_eq_zero.mp hsmul).resolve_right (rot90_ne_zero (L.ha i))
  linarith

lemma mem_V_iff (z : Pt) : z ∈ L.V ↔ 2 ≤ (L.through z).card := by
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨⟨i, j⟩, hij, rfl⟩
    have hne : i ≠ j := (Finset.mem_offDiag.mp hij).2.2
    have hdet : det2 (L.a i) (L.a j) ≠ 0 := L.nonpar i j hne
    have hi : i ∈ L.through (inter (L.a i) (L.b i) (L.a j) (L.b j)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [eval]; rw [dot2_inter_left hdet, sub_self]⟩
    have hj : j ∈ L.through (inter (L.a i) (L.b i) (L.a j) (L.b j)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [eval]; rw [dot2_inter_right hdet, sub_self]⟩
    have hsub : ({i, j} : Finset (Fin n)) ⊆ L.through (inter (L.a i) (L.b i) (L.a j) (L.b j)) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
  · intro hcard
    obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (L.through z).card)
    have h1 : dot2 (L.a i) z = L.b i := by
      have := (Finset.mem_filter.mp hi).2; dsimp [eval] at this; linarith
    have h2 : dot2 (L.a j) z = L.b j := by
      have := (Finset.mem_filter.mp hj).2; dsimp [eval] at this; linarith
    have hdet : det2 (L.a i) (L.a j) ≠ 0 := L.nonpar i j hne
    have hz : z = inter (L.a i) (L.b i) (L.a j) (L.b j) := eq_inter_of_dot2 hdet h1 h2
    rw [hz]
    exact Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, rfl⟩

lemma eval_linePt_other (i j : Fin n) (t : ℝ) :
    L.eval j (L.linePt i t) = L.eval j (L.basePt i) - t * det2 (L.a j) (L.a i) := by
  dsimp [eval, linePt, dir]
  rw [dot2_add_right, dot2_smul_right, dot2_rot90_eq_neg_det2]
  ring

def paramInter (i j : Fin n) : ℝ :=
  L.eval j (L.basePt i) / det2 (L.a j) (L.a i)

lemma eval_linePt_eq_sub_mul {i j : Fin n} (hne : j ≠ i) (t : ℝ) :
    L.eval j (L.linePt i t) = (L.paramInter i j - t) * det2 (L.a j) (L.a i) := by
  rw [eval_linePt_other]
  have hdet : det2 (L.a j) (L.a i) ≠ 0 := L.nonpar j i hne
  dsimp [paramInter]
  rw [sub_mul, div_mul_cancel₀ _ hdet]

lemma eval_linePt_eq_zero_iff {i j : Fin n} (hne : j ≠ i) (t : ℝ) :
    L.eval j (L.linePt i t) = 0 ↔ t = L.paramInter i j := by
  rw [L.eval_linePt_eq_sub_mul hne]
  have hdet : det2 (L.a j) (L.a i) ≠ 0 := L.nonpar j i hne
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · linarith
    · exact absurd h2 hdet
  · intro h; subst h; simp

def snocB {m : ℕ} (σ : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool) σ b

@[simp] lemma snocB_last {m : ℕ} (σ : Fin m → Bool) (b : Bool) :
    snocB σ b (Fin.last m) = b := by
  simp [snocB]

@[simp] lemma snocB_castSucc {m : ℕ} (σ : Fin m → Bool) (b : Bool) (j : Fin m) :
    snocB σ b j.castSucc = σ j := by
  simp [snocB]

lemma snocB_init_self {m : ℕ} (σ : Fin (m + 1) → Bool) :
    snocB (Fin.init σ) (σ (Fin.last m)) = σ := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [snocB]
  · simp [snocB, Fin.init]

def restrict (L : LineArr (n + 1)) : LineArr n where
  a := fun j => L.a j.castSucc
  b := fun j => L.b j.castSucc
  ha := fun j => L.ha j.castSucc
  nonpar := fun i j hne => L.nonpar i.castSucc j.castSucc (fun h => hne (Fin.castSucc_injective n h))

lemma eval_restrict (L : LineArr (n + 1)) (j : Fin n) (z : Pt) :
    L.restrict.eval j z = L.eval j.castSucc z := rfl

lemma card_Cells_step (L : LineArr (n + 1)) :
    let L' := L.restrict
    let i0 : Fin (n + 1) := Fin.last n
    let T : Finset ℝ := Finset.univ.image (fun j : Fin n => L.paramInter i0 j.castSucc)
    L.Cells.card = L'.Cells.card + (T.card + 1) := by
  intro L' i0 T
  let Split : Finset (Fin n → Bool) :=
    L'.Cells.filter (fun σ' => ∃ t : ℝ, t ∉ T ∧ L'.inRegion σ' (L.linePt i0 t))
  have hboth_iff : ∀ σ' ∈ L'.Cells,
      (snocB σ' true ∈ L.Cells ∧ snocB σ' false ∈ L.Cells) ↔ σ' ∈ Split := by
    intro σ' hσ'
    simp only [Split, Finset.mem_filter, hσ', true_and]
    constructor
    · rintro ⟨hT, hF⟩
      obtain ⟨z1, hz1⟩ := (Finset.mem_filter.mp hT).2
      obtain ⟨z2, hz2⟩ := (Finset.mem_filter.mp hF).2
      have h1pos : 0 < L.eval i0 z1 := by
        have := hz1 i0; simpa [i0, sgn] using this
      have h2neg : L.eval i0 z2 < 0 := by
        have := hz2 i0; simpa [i0, sgn] using this
      let lam : ℝ := L.eval i0 z1 / (L.eval i0 z1 - L.eval i0 z2)
      have hden : 0 < L.eval i0 z1 - L.eval i0 z2 := by linarith
      have hlam_pos : 0 < lam := div_pos h1pos hden
      have hlam_lt1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
      let w : Pt := (1 - lam) • z1 + lam • z2
      have hw0 : L.eval i0 w = 0 := by
        dsimp [w]
        rw [L.eval_convex]
        dsimp [lam]
        field_simp [ne_of_gt hden]
        ring
      obtain ⟨t, ht⟩ := L.exists_linePt_of_eval_eq_zero hw0
      have hwin : L'.inRegion σ' (L.linePt i0 t) := by
        intro j
        rw [← ht]
        dsimp [w, L']
        rw [L.eval_restrict, L.eval_convex]
        have hj1 : 0 < sgn (σ' j) * L.eval j.castSucc z1 := by
          have := hz1 j.castSucc; simpa using this
        have hj2 : 0 < sgn (σ' j) * L.eval j.castSucc z2 := by
          have := hz2 j.castSucc; simpa using this
        have hterm1 : 0 < (1 - lam) * (sgn (σ' j) * L.eval j.castSucc z1) :=
          mul_pos (by linarith) hj1
        have hterm2 : 0 < lam * (sgn (σ' j) * L.eval j.castSucc z2) :=
          mul_pos hlam_pos hj2
        linarith
      refine ⟨t, ?_, hwin⟩
      intro htT
      rcases Finset.mem_image.mp htT with ⟨j, _, hjeq⟩
      have hzero : L'.eval j (L.linePt i0 t) = 0 := by
        rw [L.eval_restrict]
        exact (L.eval_linePt_eq_zero_iff (Fin.castSucc_ne_last j) t).mpr hjeq.symm
      have hpos := hwin j
      rw [hzero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · rintro ⟨t, _, htin⟩
      obtain ⟨ε, hε, hplus, hminus⟩ := L'.exists_eps_inRegion σ' (L.linePt i0 t) (L.a i0) htin
      have ha_pos : 0 < dot2 (L.a i0) (L.a i0) := dot2_self_pos (L.ha i0)
      constructor
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.linePt i0 t + ε • L.a i0, ?_⟩
        intro k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · change 0 < sgn (snocB σ' true (Fin.last n)) * L.eval i0 (L.linePt i0 t + ε • L.a i0)
          rw [snocB_last, L.eval_add_smul, L.eval_linePt_self, zero_add]
          dsimp [sgn]; nlinarith
        · rw [snocB_castSucc, ← L.eval_restrict]; exact hplus j
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.linePt i0 t - ε • L.a i0, ?_⟩
        intro k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · change 0 < sgn (snocB σ' false (Fin.last n)) * L.eval i0 (L.linePt i0 t - ε • L.a i0)
          rw [snocB_last, L.eval_sub_smul, L.eval_linePt_self, zero_sub]
          dsimp [sgn]; nlinarith
        · rw [snocB_castSucc, ← L.eval_restrict]; exact hminus j
  have hatleast : ∀ σ' ∈ L'.Cells,
      snocB σ' true ∈ L.Cells ∨ snocB σ' false ∈ L.Cells := by
    intro σ' hσ'
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hσ').2
    rcases lt_trichotomy (L.eval i0 z) 0 with hlt | heq | hgt
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, fun k => Fin.lastCases ?_ (fun j => ?_) k⟩
      · simpa [i0, sgn] using hlt
      · rw [snocB_castSucc, ← L.eval_restrict]; exact hz j
    · left
      obtain ⟨ε, hε, hplus, _⟩ := L'.exists_eps_inRegion σ' z (L.a i0) hz
      have ha_pos : 0 < dot2 (L.a i0) (L.a i0) := dot2_self_pos (L.ha i0)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z + ε • L.a i0,
        fun k => Fin.lastCases ?_ (fun j => ?_) k⟩
      · change 0 < sgn (snocB σ' true (Fin.last n)) * L.eval i0 (z + ε • L.a i0)
        rw [snocB_last, L.eval_add_smul, heq, zero_add]
        dsimp [sgn]; nlinarith
      · rw [snocB_castSucc, ← L.eval_restrict]; exact hplus j
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, fun k => Fin.lastCases ?_ (fun j => ?_) k⟩
      · simpa [i0, sgn] using hgt
      · rw [snocB_castSucc, ← L.eval_restrict]; exact hz j
  have hcount : L.Cells.card = L'.Cells.card + Split.card := by
    let Ctrue := L'.Cells.filter (fun σ' => snocB σ' true ∈ L.Cells)
    let Cfalse := L'.Cells.filter (fun σ' => snocB σ' false ∈ L.Cells)
    have hsplit_C : L.Cells =
        Ctrue.image (fun σ' => snocB σ' true) ∪ Cfalse.image (fun σ' => snocB σ' false) := by
      ext σ
      simp only [Finset.mem_union, Finset.mem_image, Ctrue, Cfalse, Finset.mem_filter]
      constructor
      · intro hσ
        obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hσ).2
        let σ' : Fin n → Bool := Fin.init σ
        have hσ'_mem : σ' ∈ L'.Cells := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, fun j => ?_⟩
          rw [L.eval_restrict]
          exact hz j.castSucc
        have hsnoc : snocB σ' (σ i0) = σ := snocB_init_self σ
        cases hb : σ i0
        · right
          refine ⟨σ', ⟨hσ'_mem, ?_⟩, ?_⟩
          · rw [← hb, hsnoc]; exact hσ
          · rw [← hb, hsnoc]
        · left
          refine ⟨σ', ⟨hσ'_mem, ?_⟩, ?_⟩
          · rw [← hb, hsnoc]; exact hσ
          · rw [← hb, hsnoc]
      · rintro (⟨σ', ⟨_, h⟩, rfl⟩ | ⟨σ', ⟨_, h⟩, rfl⟩) <;> exact h
    have hdisj : Disjoint (Ctrue.image (fun σ' => snocB σ' true))
        (Cfalse.image (fun σ' => snocB σ' false)) := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨σ1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨σ2, _, h2eq⟩
      have := congrFun h2eq i0
      simp [i0] at this
    have hinjT : Function.Injective (fun σ' : Fin n → Bool => snocB σ' true) := by
      intro s1 s2 h
      funext j
      have := congrFun h j.castSucc
      simpa using this
    have hinjF : Function.Injective (fun σ' : Fin n → Bool => snocB σ' false) := by
      intro s1 s2 h
      funext j
      have := congrFun h j.castSucc
      simpa using this
    have hunion : Ctrue ∪ Cfalse = L'.Cells := by
      ext σ'
      simp only [Ctrue, Cfalse, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases hatleast σ' h with h1 | h2
        · left; exact ⟨h, h1⟩
        · right; exact ⟨h, h2⟩
    have hinter : Ctrue ∩ Cfalse = Split := by
      ext σ'
      simp only [Ctrue, Cfalse, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h, h1⟩, ⟨_, h2⟩⟩
        exact (hboth_iff σ' h).mp ⟨h1, h2⟩
      · intro h
        have hmem : σ' ∈ L'.Cells := (Finset.mem_filter.mp h).1
        obtain ⟨h1, h2⟩ := (hboth_iff σ' hmem).mpr h
        exact ⟨⟨hmem, h1⟩, ⟨hmem, h2⟩⟩
    rw [hsplit_C, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinjT, Finset.card_image_of_injective _ hinjF]
    have hinc := Finset.card_union_add_card_inter Ctrue Cfalse
    rw [hunion, hinter] at hinc
    omega
  -- Now prove Split.card = T.card + 1 using interval sample points q : Fin (T.card + 1) → ℝ
  have hSplit_card : Split.card = T.card + 1 := by
    obtain ⟨q, hq⟩ := exists_interval_samples T
    let e : Fin T.card ↪o ℝ := T.orderEmbOfFin rfl
    let τ : ℝ → (Fin n → Bool) := fun t j => decide (0 < L'.eval j (L.linePt i0 t))
    have hq_notMem : ∀ k : Fin (T.card + 1), q k ∉ T := by
      intro k hkT
      have hrange : q k ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin T rfl]; exact hkT
      obtain ⟨i, hi⟩ := hrange
      have := hq k i
      rcases lt_or_ge i.1 k.1 with hlt | hge
      · exact lt_irrefl (q k) (hi ▸ this.1.mpr hlt)
      · exact lt_irrefl (q k) (hi ▸ this.2.mpr hge)
    have hτ_inRegion : ∀ t : ℝ, t ∉ T → L'.inRegion (τ t) (L.linePt i0 t) := by
      intro t ht j
      have hne : L'.eval j (L.linePt i0 t) ≠ 0 := by
        intro h0
        apply ht
        have hteq : t = L.paramInter i0 j.castSucc :=
          (L.eval_linePt_eq_zero_iff (Fin.castSucc_ne_last j) t).mp h0
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hteq.symm⟩
      dsimp [τ]
      by_cases hpos : 0 < L'.eval j (L.linePt i0 t)
      · simp [hpos, sgn]
      · have hneg : L'.eval j (L.linePt i0 t) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
        simp [hpos, sgn]; linarith
    have hτ_eq_of_inRegion : ∀ (σ' : Fin n → Bool) (t : ℝ),
        L'.inRegion σ' (L.linePt i0 t) → σ' = τ t := by
      intro σ' t h
      funext j
      have hj := h j
      dsimp [τ]
      cases hb : σ' j <;> simp [hb, sgn] at hj ⊢ <;> linarith
    have himg : (Finset.univ : Finset (Fin (T.card + 1))).image (fun k => τ (q k)) = Split := by
      ext σ'
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        have hqk := hq_notMem k
        have hreg := hτ_inRegion (q k) hqk
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.linePt i0 (q k), hreg⟩,
          q k, hqk, hreg⟩
      · intro hσ'
        obtain ⟨t, ht, hreg⟩ := (Finset.mem_filter.mp hσ').2
        have hσ'eq : σ' = τ t := hτ_eq_of_inRegion σ' t hreg
        obtain ⟨hk_le, hrank⟩ := rank_lt_iff_orderEmb T t ht
        let k : Fin (T.card + 1) := ⟨(T.filter (· < t)).card, by omega⟩
        refine ⟨k, ?_⟩
        rw [hσ'eq]
        funext j
        dsimp [τ]
        have hpT : L.paramInter i0 j.castSucc ∈ T :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have hrange : L.paramInter i0 j.castSucc ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin T rfl]; exact hpT
        obtain ⟨i, hi⟩ := hrange
        have hlt_eq : e i < t ↔ e i < q k := by
          rw [(hrank i).1, (hq k i).1]
        have hgt_eq : t < e i ↔ q k < e i := by
          rw [(hrank i).2, (hq k i).2]
        have hev_t : L'.eval j (L.linePt i0 t) =
            (e i - t) * det2 (L.a j.castSucc) (L.a i0) := by
          rw [hi]; exact L.eval_linePt_eq_sub_mul (Fin.castSucc_ne_last j) t
        have hev_q : L'.eval j (L.linePt i0 (q k)) =
            (e i - q k) * det2 (L.a j.castSucc) (L.a i0) := by
          rw [hi]; exact L.eval_linePt_eq_sub_mul (Fin.castSucc_ne_last j) (q k)
        have hdet : det2 (L.a j.castSucc) (L.a i0) ≠ 0 :=
          L.nonpar j.castSucc i0 (Fin.castSucc_ne_last j)
        have hiff : 0 < L'.eval j (L.linePt i0 (q k)) ↔ 0 < L'.eval j (L.linePt i0 t) := by
          rw [hev_q, hev_t]
          rcases lt_or_gt_of_ne hdet with hdn | hdp
          · constructor <;> intro h
            · have : e i - q k < 0 := by nlinarith
              have : e i < t := hlt_eq.mpr (by linarith)
              nlinarith
            · have : e i - t < 0 := by nlinarith
              have : e i < q k := hlt_eq.mp (by linarith)
              nlinarith
          · constructor <;> intro h
            · have : 0 < e i - q k := by nlinarith
              have : t < e i := hgt_eq.mpr (by linarith)
              nlinarith
            · have : 0 < e i - t := by nlinarith
              have : q k < e i := hgt_eq.mp (by linarith)
              nlinarith
        simp [hiff]
    have hlt_ne : ∀ k1 k2 : Fin (T.card + 1), k1 < k2 → τ (q k1) ≠ τ (q k2) := by
      intro k1 k2 hlt heq
      let i : Fin T.card := ⟨k1.1, by omega⟩
      have h1 : q k1 < e i := (hq k1 i).2.mpr (le_refl k1.1)
      have h2 : e i < q k2 := (hq k2 i).1.mpr hlt
      have heiT : e i ∈ T := Finset.orderEmbOfFin_mem T rfl i
      rcases Finset.mem_image.mp heiT with ⟨j, _, hj⟩
      have hev1 : L'.eval j (L.linePt i0 (q k1)) =
          (e i - q k1) * det2 (L.a j.castSucc) (L.a i0) := by
        rw [← hj]; exact L.eval_linePt_eq_sub_mul (Fin.castSucc_ne_last j) (q k1)
      have hev2 : L'.eval j (L.linePt i0 (q k2)) =
          (e i - q k2) * det2 (L.a j.castSucc) (L.a i0) := by
        rw [← hj]; exact L.eval_linePt_eq_sub_mul (Fin.castSucc_ne_last j) (q k2)
      have hdet : det2 (L.a j.castSucc) (L.a i0) ≠ 0 :=
        L.nonpar j.castSucc i0 (Fin.castSucc_ne_last j)
      have hsame := congrFun heq j
      dsimp [τ] at hsame
      have hiff : 0 < L'.eval j (L.linePt i0 (q k1)) ↔ 0 < L'.eval j (L.linePt i0 (q k2)) := by
        simpa using hsame
      rw [hev1, hev2] at hiff
      rcases lt_or_gt_of_ne hdet with hdn | hdp
      · have hp2 : 0 < (e i - q k2) * det2 (L.a j.castSucc) (L.a i0) := by nlinarith
        have hp1 := hiff.mpr hp2
        nlinarith
      · have hp1 : 0 < (e i - q k1) * det2 (L.a j.castSucc) (L.a i0) := by nlinarith
        have hp2 := hiff.mp hp1
        nlinarith
    have hinj : Function.Injective (fun k : Fin (T.card + 1) => τ (q k)) := by
      intro k1 k2 heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt_ne k1 k2 h heq
      · exact hlt_ne k2 k1 h heq.symm
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  omega

lemma card_V_add_card_Cells : ∀ (n : ℕ) (L : LineArr n), L.V.card + L.Cells.card = L.E_aff + 1
  | 0, L => by
    have hV : L.V = ∅ := by simp [V]
    have hC : L.Cells = Finset.univ := by
      ext σ; simp only [Cells, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨0, fun i => Fin.elim0 i⟩
    simp [E_aff, hV, hC]
  | n + 1, L => by
    let L' := L.restrict
    have ih := card_V_add_card_Cells n L'
    let i0 : Fin (n + 1) := Fin.last n
    let T : Finset ℝ := Finset.univ.image (fun j : Fin n => L.paramInter i0 j.castSucc)
    let P : Finset Pt := L.V.filter (fun v => L.eval i0 v = 0)
    have hP_eq : P = T.image (L.linePt i0) := by
      ext v
      simp only [P, T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvV, hvi0⟩
        obtain ⟨t, rfl⟩ := L.exists_linePt_of_eval_eq_zero hvi0
        have hcard : 2 ≤ (L.through (L.linePt i0 t)).card := (L.mem_V_iff _).mp hvV
        have hmem_i0 : i0 ∈ L.through (L.linePt i0 t) := by
          simp [through, eval_linePt_self]
        have hne_empty : ((L.through (L.linePt i0 t)).erase i0).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hmem_i0]
          omega
        obtain ⟨k, hk⟩ := hne_empty
        have hk_ne : k ≠ i0 := (Finset.mem_erase.mp hk).1
        have hk_ev : L.eval k (L.linePt i0 t) = 0 :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk_ne
        have ht : t = L.paramInter i0 j.castSucc :=
          (L.eval_linePt_eq_zero_iff (Fin.castSucc_ne_last j) t).mp hk_ev
        exact ⟨t, ⟨j, ht.symm⟩, rfl⟩
      · rintro ⟨t, ⟨j, rfl⟩, rfl⟩
        refine ⟨(L.mem_V_iff _).mpr ?_, L.eval_linePt_self i0 _⟩
        have h1 : j.castSucc ∈ L.through (L.linePt i0 (L.paramInter i0 j.castSucc)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (L.eval_linePt_eq_zero_iff (Fin.castSucc_ne_last j) _).mpr rfl⟩
        have h2 : i0 ∈ L.through (L.linePt i0 (L.paramInter i0 j.castSucc)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.eval_linePt_self i0 _⟩
        have hsub : ({j.castSucc, i0} : Finset (Fin (n + 1))) ⊆
            L.through (L.linePt i0 (L.paramInter i0 j.castSucc)) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        exact (Finset.card_pair (Fin.castSucc_ne_last j)) ▸ Finset.card_le_card hsub
    have hPcard : P.card = T.card := by
      rw [hP_eq, Finset.card_image_of_injective T (L.linePt_injective i0)]
    have hthrough_card : ∀ z : Pt,
        (L.through z).card = (L'.through z).card + (if L.eval i0 z = 0 then 1 else 0) := by
      intro z
      have hcast : (L.through z).filter (fun k => k ≠ i0) =
          (L'.through z).image Fin.castSucc := by
        ext k
        simp only [through, L', restrict, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨hk, hne⟩
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
          exact ⟨j, hk, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨hj, Fin.castSucc_ne_last j⟩
      have h1 : ((L.through z).filter (fun k => k ≠ i0)).card = (L'.through z).card := by
        rw [hcast, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
      have h2 : ((L.through z).filter (fun k => k = i0)).card +
          ((L.through z).filter (fun k => k ≠ i0)).card = (L.through z).card :=
        Finset.card_filter_add_card_filter_not (s := L.through z) (p := fun k => k = i0)
      have h3 : ((L.through z).filter (fun k => k = i0)).card =
          if L.eval i0 z = 0 then 1 else 0 := by
        split_ifs with h0
        · have heq : (L.through z).filter (fun k => k = i0) = {i0} := by
            ext k
            simp only [through, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨_, rfl⟩; rfl
            · rintro rfl; exact ⟨h0, rfl⟩
          simp [heq]
        · have heq : (L.through z).filter (fun k => k = i0) = ∅ := by
            ext k
            simp only [through, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            intro hk heq; subst heq; exact h0 hk
          simp [heq]
      omega
    have hVsub : L'.V ⊆ L.V := by
      intro v hv
      rw [L.mem_V_iff, hthrough_card]
      have := (L'.mem_V_iff v).mp hv
      omega
    have hVdiff : L.V \ L'.V = P \ L'.V := by
      ext v
      simp only [P, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hvL, hvL'⟩
        have h1 : 2 ≤ (L.through v).card := (L.mem_V_iff v).mp hvL
        have h2 : ¬ 2 ≤ (L'.through v).card := mt (L'.mem_V_iff v).mpr hvL'
        have h3 := hthrough_card v
        have h0 : L.eval i0 v = 0 := by
          by_contra hne
          rw [if_neg hne] at h3
          omega
        exact ⟨⟨hvL, h0⟩, hvL'⟩
      · rintro ⟨⟨hvL, _⟩, hvL'⟩
        exact ⟨hvL, hvL'⟩
    have hVcard : L.V.card = L'.V.card + (P \ L'.V).card := by
      have := Finset.card_sdiff_add_card_eq_card hVsub
      rw [hVdiff] at this
      omega
    have hEaff : L.E_aff = L'.E_aff + 1 + T.card + (P \ L'.V).card := by
      have hsum_split : ∑ v ∈ L.V, (L.through v).card =
          ∑ v ∈ L'.V, (L.through v).card + ∑ v ∈ L.V \ L'.V, (L.through v).card := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hVsub]
      have hsum1 : ∑ v ∈ L'.V, (L.through v).card =
          ∑ v ∈ L'.V, (L'.through v).card + (P ∩ L'.V).card := by
        have hrew : ∀ v ∈ L'.V, (L.through v).card =
            (L'.through v).card + (if v ∈ P then 1 else 0) := by
          intro v hv
          rw [hthrough_card v]
          have hvL : v ∈ L.V := hVsub hv
          congr 1
          by_cases h0 : L.eval i0 v = 0
          · have hvP : v ∈ P := Finset.mem_filter.mpr ⟨hvL, h0⟩
            simp [h0, hvP]
          · have hvP : v ∉ P := fun hp => h0 (Finset.mem_filter.mp hp).2
            simp [h0, hvP]
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext v; simp [Finset.mem_inter, and_comm]
      have hsum2 : ∑ v ∈ L.V \ L'.V, (L.through v).card = 2 * (P \ L'.V).card := by
        rw [hVdiff]
        have hconst : ∀ v ∈ P \ L'.V, (L.through v).card = 2 := by
          intro v hv
          have hvP : v ∈ P := (Finset.mem_sdiff.mp hv).1
          have hvL' : v ∉ L'.V := (Finset.mem_sdiff.mp hv).2
          have hvL : v ∈ L.V := (Finset.mem_filter.mp hvP).1
          have hv0 : L.eval i0 v = 0 := (Finset.mem_filter.mp hvP).2
          have h1 : 2 ≤ (L.through v).card := (L.mem_V_iff v).mp hvL
          have h2 : ¬ 2 ≤ (L'.through v).card := mt (L'.mem_V_iff v).mpr hvL'
          have h3 := hthrough_card v
          rw [if_pos hv0] at h3
          omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      have hPsplit : (P ∩ L'.V).card + (P \ L'.V).card = P.card := by
        have hdisj : Disjoint (P \ L'.V) (P ∩ L'.V) :=
          disjoint_sdiff_self_left.mono_right Finset.inter_subset_right
        have hu := Finset.card_union_of_disjoint hdisj
        rw [Finset.sdiff_union_inter] at hu
        omega
      dsimp [E_aff]
      omega
    have hCells : L.Cells.card = L'.Cells.card + (T.card + 1) := L.card_Cells_step
    omega

lemma Cones_subset_Cells : L.Cones ⊆ L.Cells := by
  intro σ hσ
  obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hσ).2
  let f : Fin n → ℝ := fun i => |L.b i| / (sgn (σ i) * dot2 (L.a i) d)
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ f i := fun i _ => by
    have hpos : 0 < sgn (σ i) * dot2 (L.a i) d := hd i
    dsimp [f]; positivity
  let R : ℝ := 1 + ∑ i : Fin n, f i
  have hRpos : 0 < R := by
    have hsum : 0 ≤ ∑ i : Fin n, f i := Finset.sum_nonneg hf
    linarith
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, R • d, fun i => ?_⟩
  have hci : 0 < sgn (σ i) * dot2 (L.a i) d := hd i
  have hterm : f i ≤ ∑ j : Fin n, f j := Finset.single_le_sum hf (Finset.mem_univ i)
  have hlt : |L.b i| / (sgn (σ i) * dot2 (L.a i) d) < R := by
    dsimp [R, f] at hterm ⊢; linarith
  have hmul : |L.b i| < R * (sgn (σ i) * dot2 (L.a i) d) := (div_lt_iff₀ hci).mp hlt
  have hbound : sgn (σ i) * L.b i ≤ |L.b i| := by
    have : |sgn (σ i) * L.b i| = |L.b i| := by rw [abs_mul, abs_sgn, one_mul]
    linarith [le_abs_self (sgn (σ i) * L.b i)]
  dsimp [eval]
  rw [dot2_smul_right]
  linarith

lemma card_Cones : ∀ (n : ℕ) (L : LineArr n), 1 ≤ n → L.Cones.card = 2 * n
  | 0, _, h => by omega
  | 1, L, _ => by
    have hall : L.Cones = Finset.univ := by
      ext σ
      simp only [Cones, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨sgn (σ 0) • L.a 0, fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [dot2_smul_right]
      have h1 : sgn (σ 0) * (sgn (σ 0) * dot2 (L.a 0) (L.a 0)) =
          (sgn (σ 0) * sgn (σ 0)) * dot2 (L.a 0) (L.a 0) := by ring
      rw [h1, sgn_mul_self, one_mul]
      exact dot2_self_pos (L.ha 0)
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  | n + 2, L, _ => by
    let L' := L.restrict
    have ih : L'.Cones.card = 2 * (n + 1) := card_Cones (n + 1) L' (by omega)
    let i0 : Fin (n + 2) := Fin.last (n + 1)
    let d0 : Pt := rot90 (L.a i0)
    let σpos : Fin (n + 1) → Bool := fun j => decide (0 < dot2 (L'.a j) d0)
    let σneg : Fin (n + 1) → Bool := fun j => !(σpos j)
    have hd0_ne : ∀ j : Fin (n + 1), dot2 (L'.a j) d0 ≠ 0 := by
      intro j
      dsimp [L', restrict, d0]
      rw [dot2_rot90_eq_neg_det2]
      exact neg_ne_zero.mpr (L.nonpar j.castSucc i0 (Fin.castSucc_ne_last j))
    have hσpos_in : L'.inCone σpos d0 := by
      intro j
      dsimp [σpos]
      by_cases hp : 0 < dot2 (L'.a j) d0
      · simp [hp, sgn]
      · have hn : dot2 (L'.a j) d0 < 0 := lt_of_le_of_ne (le_of_not_gt hp) (hd0_ne j)
        simp [hp, sgn]; linarith
    have hσneg_in : L'.inCone σneg (-d0) := by
      intro j
      dsimp [σneg]
      rw [sgn_not, dot2_neg_right, neg_mul_neg]
      exact hσpos_in j
    have hσ_ne : σpos ≠ σneg := by
      intro h
      have := congrFun h 0
      dsimp [σneg] at this
      cases hb : σpos 0 <;> simp [hb] at this
    let Split : Finset (Fin (n + 1) → Bool) := {σpos, σneg}
    have hboth_iff : ∀ σ' ∈ L'.Cones,
        (snocB σ' true ∈ L.Cones ∧ snocB σ' false ∈ L.Cones) ↔ σ' ∈ Split := by
      intro σ' hσ'
      simp only [Split, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hT, hF⟩
        obtain ⟨d1, hd1⟩ := (Finset.mem_filter.mp hT).2
        obtain ⟨d2, hd2⟩ := (Finset.mem_filter.mp hF).2
        have h1pos : 0 < dot2 (L.a i0) d1 := by
          have := hd1 i0; simpa [i0, sgn] using this
        have h2neg : dot2 (L.a i0) d2 < 0 := by
          have := hd2 i0; simpa [i0, sgn] using this
        let lam : ℝ := dot2 (L.a i0) d1 / (dot2 (L.a i0) d1 - dot2 (L.a i0) d2)
        have hden : 0 < dot2 (L.a i0) d1 - dot2 (L.a i0) d2 := by linarith
        have hlam_pos : 0 < lam := div_pos h1pos hden
        have hlam_lt1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
        let w : Pt := (1 - lam) • d1 + lam • d2
        have hw0 : dot2 (L.a i0) w = 0 := by
          dsimp [w]
          rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
          dsimp [lam]; field_simp [ne_of_gt hden]; ring
        have hwin : L'.inCone σ' w := by
          intro j
          dsimp [w, L', restrict]
          rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
          have hj1 : 0 < sgn (σ' j) * dot2 (L.a j.castSucc) d1 := by
            have := hd1 j.castSucc; simpa using this
          have hj2 : 0 < sgn (σ' j) * dot2 (L.a j.castSucc) d2 := by
            have := hd2 j.castSucc; simpa using this
          have hterm1 : 0 < (1 - lam) * (sgn (σ' j) * dot2 (L.a j.castSucc) d1) :=
            mul_pos (by linarith) hj1
          have hterm2 : 0 < lam * (sgn (σ' j) * dot2 (L.a j.castSucc) d2) :=
            mul_pos hlam_pos hj2
          linarith
        have hweq := eq_smul_rot90_of_dot2_eq_zero (L.ha i0) hw0
        let c : ℝ := dot2 w (rot90 (L.a i0)) / dot2 (L.a i0) (L.a i0)
        have hc_ne : c ≠ 0 := by
          intro hc0
          have hwz : w = 0 := by rw [hweq]; change c • rot90 (L.a i0) = 0; rw [hc0, zero_smul]
          have h0 := hwin 0
          rw [hwz] at h0
          dsimp [dot2] at h0
          linarith
        rcases lt_or_gt_of_ne hc_ne with hcn | hcp
        · right
          funext j
          have hj1 := hwin j
          have hj2 := hσneg_in j
          have hrew : dot2 (L'.a j) w = (-c) * dot2 (L'.a j) (-d0) := by
            rw [hweq]
            change dot2 (L'.a j) (c • d0) = (-c) * dot2 (L'.a j) (-d0)
            rw [dot2_smul_right, dot2_neg_right]; ring
          rw [hrew] at hj1
          have hnc : 0 < -c := by linarith
          have hsame : 0 < sgn (σ' j) * dot2 (L'.a j) (-d0) := by nlinarith
          cases h1 : σ' j <;> cases h2 : σneg j <;> simp [h1, h2, sgn] at hsame hj2 ⊢ <;> linarith
        · left
          funext j
          have hj1 := hwin j
          have hj2 := hσpos_in j
          have hrew : dot2 (L'.a j) w = c * dot2 (L'.a j) d0 := by
            rw [hweq]
            change dot2 (L'.a j) (c • d0) = c * dot2 (L'.a j) d0
            rw [dot2_smul_right]
          rw [hrew] at hj1
          have hsame : 0 < sgn (σ' j) * dot2 (L'.a j) d0 := by nlinarith
          cases h1 : σ' j <;> cases h2 : σpos j <;> simp [h1, h2, sgn] at hsame hj2 ⊢ <;> linarith
      · rintro (rfl | rfl)
        · obtain ⟨ε, hε, hplus, hminus⟩ := L'.exists_eps_inCone σpos d0 (L.a i0) hσpos_in
          have ha_pos : 0 < dot2 (L.a i0) (L.a i0) := dot2_self_pos (L.ha i0)
          constructor
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, d0 + ε • L.a i0,
              fun k => Fin.lastCases ?_ (fun j => ?_) k⟩
            · change 0 < sgn (snocB σpos true (Fin.last (n + 1))) *
                dot2 (L.a i0) (d0 + ε • L.a i0)
              rw [snocB_last, dot2_add_right, dot2_smul_right, dot2_rot90, zero_add]
              dsimp [sgn]; nlinarith
            · rw [snocB_castSucc]; exact hplus j
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, d0 - ε • L.a i0,
              fun k => Fin.lastCases ?_ (fun j => ?_) k⟩
            · change 0 < sgn (snocB σpos false (Fin.last (n + 1))) *
                dot2 (L.a i0) (d0 - ε • L.a i0)
              rw [snocB_last, dot2_sub_right, dot2_smul_right, dot2_rot90, zero_sub]
              dsimp [sgn]; nlinarith
            · rw [snocB_castSucc]; exact hminus j
        · obtain ⟨ε, hε, hplus, hminus⟩ := L'.exists_eps_inCone σneg (-d0) (L.a i0) hσneg_in
          have ha_pos : 0 < dot2 (L.a i0) (L.a i0) := dot2_self_pos (L.ha i0)
          constructor
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, -d0 + ε • L.a i0,
              fun k => Fin.lastCases ?_ (fun j => ?_) k⟩
            · change 0 < sgn (snocB σneg true (Fin.last (n + 1))) *
                dot2 (L.a i0) (-d0 + ε • L.a i0)
              rw [snocB_last, dot2_add_right, dot2_neg_right, dot2_smul_right, dot2_rot90]
              dsimp [sgn]; nlinarith
            · rw [snocB_castSucc]; exact hplus j
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, -d0 - ε • L.a i0,
              fun k => Fin.lastCases ?_ (fun j => ?_) k⟩
            · change 0 < sgn (snocB σneg false (Fin.last (n + 1))) *
                dot2 (L.a i0) (-d0 - ε • L.a i0)
              rw [snocB_last, dot2_sub_right, dot2_neg_right, dot2_smul_right, dot2_rot90]
              dsimp [sgn]; nlinarith
            · rw [snocB_castSucc]; exact hminus j
    have hatleast : ∀ σ' ∈ L'.Cones,
        snocB σ' true ∈ L.Cones ∨ snocB σ' false ∈ L.Cones := by
      intro σ' hσ'
      obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hσ').2
      rcases lt_trichotomy (dot2 (L.a i0) d) 0 with hlt | heq | hgt
      · right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, d,
          fun k => Fin.lastCases ?_ (fun j => ?_) k⟩
        · simpa [i0, sgn] using hlt
        · rw [snocB_castSucc]; exact hd j
      · left
        obtain ⟨ε, hε, hplus, _⟩ := L'.exists_eps_inCone σ' d (L.a i0) hd
        have ha_pos : 0 < dot2 (L.a i0) (L.a i0) := dot2_self_pos (L.ha i0)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, d + ε • L.a i0,
          fun k => Fin.lastCases ?_ (fun j => ?_) k⟩
        · change 0 < sgn (snocB σ' true (Fin.last (n + 1))) * dot2 (L.a i0) (d + ε • L.a i0)
          rw [snocB_last, dot2_add_right, dot2_smul_right, heq, zero_add]
          dsimp [sgn]; nlinarith
        · rw [snocB_castSucc]; exact hplus j
      · left
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, d,
          fun k => Fin.lastCases ?_ (fun j => ?_) k⟩
        · simpa [i0, sgn] using hgt
        · rw [snocB_castSucc]; exact hd j
    let Ctrue := L'.Cones.filter (fun σ' => snocB σ' true ∈ L.Cones)
    let Cfalse := L'.Cones.filter (fun σ' => snocB σ' false ∈ L.Cones)
    have hsplit_C : L.Cones =
        Ctrue.image (fun σ' => snocB σ' true) ∪ Cfalse.image (fun σ' => snocB σ' false) := by
      ext σ
      simp only [Finset.mem_union, Finset.mem_image, Ctrue, Cfalse, Finset.mem_filter]
      constructor
      · intro hσ
        obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hσ).2
        let σ' : Fin (n + 1) → Bool := Fin.init σ
        have hσ'_mem : σ' ∈ L'.Cones := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, fun j => ?_⟩
          exact hd j.castSucc
        have hsnoc : snocB σ' (σ i0) = σ := snocB_init_self σ
        cases hb : σ i0
        · right
          refine ⟨σ', ⟨hσ'_mem, ?_⟩, ?_⟩
          · rw [← hb, hsnoc]; exact hσ
          · rw [← hb, hsnoc]
        · left
          refine ⟨σ', ⟨hσ'_mem, ?_⟩, ?_⟩
          · rw [← hb, hsnoc]; exact hσ
          · rw [← hb, hsnoc]
      · rintro (⟨σ', ⟨_, h⟩, rfl⟩ | ⟨σ', ⟨_, h⟩, rfl⟩) <;> exact h
    have hdisj : Disjoint (Ctrue.image (fun σ' => snocB σ' true))
        (Cfalse.image (fun σ' => snocB σ' false)) := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨σ1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨σ2, _, h2eq⟩
      have := congrFun h2eq i0
      simp [i0] at this
    have hinjT : Function.Injective (fun σ' : Fin (n + 1) → Bool => snocB σ' true) := by
      intro s1 s2 h; funext j; have := congrFun h j.castSucc; simpa using this
    have hinjF : Function.Injective (fun σ' : Fin (n + 1) → Bool => snocB σ' false) := by
      intro s1 s2 h; funext j; have := congrFun h j.castSucc; simpa using this
    have hunion : Ctrue ∪ Cfalse = L'.Cones := by
      ext σ'
      simp only [Ctrue, Cfalse, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases hatleast σ' h with h1 | h2
        · left; exact ⟨h, h1⟩
        · right; exact ⟨h, h2⟩
    have hinter : Ctrue ∩ Cfalse = Split := by
      ext σ'
      simp only [Ctrue, Cfalse, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h, h1⟩, ⟨_, h2⟩⟩
        exact (hboth_iff σ' h).mp ⟨h1, h2⟩
      · intro h
        have hmem : σ' ∈ L'.Cones := by
          simp only [Split, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d0, hσpos_in⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, -d0, hσneg_in⟩
        obtain ⟨h1, h2⟩ := (hboth_iff σ' hmem).mpr h
        exact ⟨⟨hmem, h1⟩, ⟨hmem, h2⟩⟩
    rw [hsplit_C, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinjT, Finset.card_image_of_injective _ hinjF]
    have hinc := Finset.card_union_add_card_inter Ctrue Cfalse
    rw [hunion, hinter] at hinc
    have hSplitCard : Split.card = 2 := Finset.card_pair hσ_ne
    omega

def lineParams (i : Fin n) : Finset ℝ :=
  (Finset.univ.erase i).image (fun j => L.paramInter i j)

lemma mem_lineParams_iff (i : Fin n) (t : ℝ) :
    t ∈ L.lineParams i ↔ ∃ j : Fin n, j ≠ i ∧ L.paramInter i j = t := by
  simp [lineParams]

lemma card_lineParams (i : Fin n) :
    (L.lineParams i).card = (L.V.filter (fun v => L.eval i v = 0)).card := by
  have himg : (L.lineParams i).image (L.linePt i) = L.V.filter (fun v => L.eval i v = 0) := by
    ext v
    simp only [lineParams, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter]
    constructor
    · rintro ⟨t, ⟨j, hjne, rfl⟩, rfl⟩
      refine ⟨(L.mem_V_iff _).mpr ?_, L.eval_linePt_self i _⟩
      have h1 : j ∈ L.through (L.linePt i (L.paramInter i j)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (L.eval_linePt_eq_zero_iff hjne _).mpr rfl⟩
      have h2 : i ∈ L.through (L.linePt i (L.paramInter i j)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.eval_linePt_self i _⟩
      have hsub : ({j, i} : Finset (Fin n)) ⊆ L.through (L.linePt i (L.paramInter i j)) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      exact (Finset.card_pair hjne) ▸ Finset.card_le_card hsub
    · rintro ⟨hvV, hvi⟩
      obtain ⟨t, rfl⟩ := L.exists_linePt_of_eval_eq_zero hvi
      have hcard : 2 ≤ (L.through (L.linePt i t)).card := (L.mem_V_iff _).mp hvV
      have hmem_i : i ∈ L.through (L.linePt i t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.eval_linePt_self i t⟩
      have hne_empty : ((L.through (L.linePt i t)).erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hmem_i]
        omega
      obtain ⟨j, hj⟩ := hne_empty
      have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjev : L.eval j (L.linePt i t) = 0 :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      have ht : t = L.paramInter i j := (L.eval_linePt_eq_zero_iff hjne t).mp hjev
      exact ⟨t, ⟨j, hjne, ht.symm⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (L.linePt_injective i)]

lemma card_lineParams_pos (hn : 2 ≤ n) (i : Fin n) : 1 ≤ (L.lineParams i).card := by
  have hne : (Finset.univ.erase i : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨j, hj⟩ := hne
  exact Finset.card_pos.mpr ⟨L.paramInter i j, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩

def Seg : Finset (Fin n × ℕ) :=
  Finset.univ.biUnion (fun i : Fin n =>
    (Finset.range ((L.lineParams i).card - 1)).image (fun k => (i, k)))

lemma mem_Seg_iff (e : Fin n × ℕ) :
    e ∈ L.Seg ↔ e.2 + 1 < (L.lineParams e.1).card := by
  rcases e with ⟨i, k⟩
  simp only [Seg, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i', k', hk', rfl, rfl⟩
    omega
  · intro hk
    exact ⟨i, k, by omega, rfl, rfl⟩

lemma card_Seg_add_two_mul (hn : 2 ≤ n) : L.Seg.card + 2 * n = L.E_aff := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun i => (Finset.range ((L.lineParams i).card - 1)).image (fun k => (i, k))) := by
    intro i1 _ i2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨k1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k2, _, h2eq⟩
    exact hne (Prod.mk.inj h2eq).1.symm
  have hSeg_card : L.Seg.card = ∑ i : Fin n, ((L.lineParams i).card - 1) := by
    dsimp [Seg]
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hinj : Function.Injective (fun k : ℕ => (i, k)) := fun k1 k2 h => (Prod.mk.inj h).2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsum_sub : (∑ i : Fin n, ((L.lineParams i).card - 1)) + n =
      ∑ i : Fin n, (L.lineParams i).card := by
    have h1 : ∑ i : Fin n, (((L.lineParams i).card - 1) + 1) =
        ∑ i : Fin n, (L.lineParams i).card := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have := L.card_lineParams_pos hn i
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1
    exact h1
  have hdouble : ∑ i : Fin n, (L.V.filter (fun v => L.eval i v = 0)).card =
      ∑ v ∈ L.V, (L.through v).card := by
    calc
      ∑ i : Fin n, (L.V.filter (fun v => L.eval i v = 0)).card
          = ∑ i : Fin n, ∑ v ∈ L.V, (if L.eval i v = 0 then 1 else 0) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ v ∈ L.V, ∑ i : Fin n, (if L.eval i v = 0 then 1 else 0) := Finset.sum_comm
      _ = ∑ v ∈ L.V, (L.through v).card := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [Finset.sum_boole, Nat.cast_id]; rfl
  have hsum_eq : ∑ i : Fin n, (L.lineParams i).card = ∑ v ∈ L.V, (L.through v).card := by
    rw [Finset.sum_congr rfl (fun i _ => L.card_lineParams i), hdouble]
  dsimp [E_aff]
  omega

def segMidParam (i : Fin n) (k : ℕ) : ℝ :=
  if hk : k + 1 < (L.lineParams i).card then
    ((L.lineParams i).orderEmbOfFin rfl ⟨k, by omega⟩ +
     (L.lineParams i).orderEmbOfFin rfl ⟨k + 1, hk⟩) / 2
  else 0

def segMid (e : Fin n × ℕ) : Pt := L.linePt e.1 (L.segMidParam e.1 e.2)

def segIncident (e : Fin n × ℕ) (σ : Fin n → Bool) : Prop :=
  ∀ j : Fin n, j ≠ e.1 → 0 < sgn (σ j) * L.eval j (L.segMid e)

def deg (σ : Fin n → Bool) : ℕ :=
  (L.Seg.filter (fun e => L.segIncident e σ)).card

lemma segMidParam_order {i : Fin n} {k : ℕ} (hk : k + 1 < (L.lineParams i).card) :
    ∀ r : Fin (L.lineParams i).card,
      ((L.lineParams i).orderEmbOfFin rfl r < L.segMidParam i k ↔ r.1 ≤ k) ∧
      (L.segMidParam i k < (L.lineParams i).orderEmbOfFin rfl r ↔ k + 1 ≤ r.1) := by
  intro r
  let e : Fin (L.lineParams i).card ↪o ℝ := (L.lineParams i).orderEmbOfFin rfl
  have hmid : L.segMidParam i k = (e ⟨k, by omega⟩ + e ⟨k + 1, hk⟩) / 2 := by
    dsimp [segMidParam]; rw [dif_pos hk]
  have hstep : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ := e.strictMono (by show k < k + 1; omega)
  rw [hmid]
  constructor
  · constructor
    · intro h
      by_contra hgt
      have hle : e ⟨k + 1, hk⟩ ≤ e r := e.monotone (by show k + 1 ≤ r.1; omega)
      linarith
    · intro hle
      have hle' : e r ≤ e ⟨k, by omega⟩ := e.monotone (by show r.1 ≤ k; omega)
      linarith
  · constructor
    · intro h
      by_contra hlt
      have hle : e r ≤ e ⟨k, by omega⟩ := e.monotone (by show r.1 ≤ k; omega)
      linarith
    · intro hge
      have hle : e ⟨k + 1, hk⟩ ≤ e r := e.monotone (by show k + 1 ≤ r.1; omega)
      linarith

lemma segMid_eval_ne_zero {e : Fin n × ℕ} (he : e ∈ L.Seg) {j : Fin n} (hjne : j ≠ e.1) :
    L.eval j (L.segMid e) ≠ 0 := by
  have hk : e.2 + 1 < (L.lineParams e.1).card := (L.mem_Seg_iff e).mp he
  intro h0
  have ht : L.segMidParam e.1 e.2 = L.paramInter e.1 j :=
    (L.eval_linePt_eq_zero_iff hjne _).mp h0
  have hp : L.paramInter e.1 j ∈ L.lineParams e.1 :=
    (L.mem_lineParams_iff e.1 _).mpr ⟨j, hjne, rfl⟩
  let emb := (L.lineParams e.1).orderEmbOfFin rfl
  have hrange : L.paramInter e.1 j ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin _ rfl]; exact hp
  obtain ⟨r, hr⟩ := hrange
  have hord := L.segMidParam_order hk r
  rcases le_or_gt r.1 e.2 with hle | hgt
  · have hlt := hord.1.mpr hle
    rw [hr, ← ht] at hlt
    exact lt_irrefl _ hlt
  · have hgt' := hord.2.mpr (by omega)
    rw [hr, ← ht] at hgt'
    exact lt_irrefl _ hgt'

lemma card_Cells_segIncident {e : Fin n × ℕ} (he : e ∈ L.Seg) :
    (L.Cells.filter (L.segIncident e)).card = 2 := by
  let q := L.segMid e
  let σ0 : Fin n → Bool := fun j => decide (0 < L.eval j q)
  let σ1 : Fin n → Bool := Function.update σ0 e.1 true
  let σ2 : Fin n → Bool := Function.update σ0 e.1 false
  have h12 : σ1 ≠ σ2 := by
    intro h
    have := congrFun h e.1
    simp [σ1, σ2] at this
  have hinc0 : ∀ j : Fin n, j ≠ e.1 → 0 < sgn (σ0 j) * L.eval j q := by
    intro j hjne
    have hne : L.eval j q ≠ 0 := L.segMid_eval_ne_zero he hjne
    dsimp [σ0]
    by_cases hp : 0 < L.eval j q
    · simp [hp, sgn]
    · have hn : L.eval j q < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
      simp [hp, sgn]; linarith
  have hinc1 : L.segIncident e σ1 := fun j hjne => by
    dsimp [σ1]; rw [Function.update_of_ne hjne]; exact hinc0 j hjne
  have hinc2 : L.segIncident e σ2 := fun j hjne => by
    dsimp [σ2]; rw [Function.update_of_ne hjne]; exact hinc0 j hjne
  obtain ⟨ε, hε, hpert⟩ := exists_pos_perturbation (Finset.univ.erase e.1)
    (fun j => sgn (σ0 j) * L.eval j q)
    (fun j => sgn (σ0 j) * dot2 (L.a j) (L.a e.1))
    (fun j hj => hinc0 j (Finset.mem_erase.mp hj).1)
  have ha_pos : 0 < dot2 (L.a e.1) (L.a e.1) := dot2_self_pos (L.ha e.1)
  have hcell1 : σ1 ∈ L.Cells := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q + ε • L.a e.1, fun j => ?_⟩
    by_cases hj : j = e.1
    · rw [hj]
      dsimp [σ1]; rw [Function.update_self, L.eval_add_smul]
      have hq0 : L.eval e.1 q = 0 := L.eval_linePt_self e.1 _
      rw [hq0, zero_add]; dsimp [sgn]; nlinarith
    · dsimp [σ1]; rw [Function.update_of_ne hj, L.eval_add_smul]
      have := (hpert j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).1
      linarith
  have hcell2 : σ2 ∈ L.Cells := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q - ε • L.a e.1, fun j => ?_⟩
    by_cases hj : j = e.1
    · rw [hj]
      dsimp [σ2]; rw [Function.update_self, L.eval_sub_smul]
      have hq0 : L.eval e.1 q = 0 := L.eval_linePt_self e.1 _
      rw [hq0, zero_sub]; dsimp [sgn]; nlinarith
    · dsimp [σ2]; rw [Function.update_of_ne hj, L.eval_sub_smul]
      have := (hpert j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).2
      linarith
  have heq : L.Cells.filter (L.segIncident e) = {σ1, σ2} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hinc⟩
      have hrest : ∀ j : Fin n, j ≠ e.1 → σ j = σ0 j := by
        intro j hjne
        have h1 := hinc j hjne
        have h2 := hinc0 j hjne
        cases hb1 : σ j <;> cases hb2 : σ0 j <;> simp [hb1, hb2, sgn] at h1 h2 ⊢ <;> linarith
      cases hb : σ e.1
      · right
        funext j
        by_cases hj : j = e.1
        · subst hj; simp [σ2, hb]
        · rw [hrest j hj]; dsimp [σ2]; rw [Function.update_of_ne hj]
      · left
        funext j
        by_cases hj : j = e.1
        · subst hj; simp [σ1, hb]
        · rw [hrest j hj]; dsimp [σ1]; rw [Function.update_of_ne hj]
    · rintro (rfl | rfl)
      · exact ⟨hcell1, hinc1⟩
      · exact ⟨hcell2, hinc2⟩
  rw [heq, Finset.card_pair h12]

lemma sum_deg_eq_two_mul_Seg : ∑ σ ∈ L.Cells, L.deg σ = 2 * L.Seg.card := by
  calc
    ∑ σ ∈ L.Cells, L.deg σ
        = ∑ σ ∈ L.Cells, ∑ e ∈ L.Seg, (if L.segIncident e σ then 1 else 0) := by
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          dsimp [deg]; rw [Finset.sum_boole, Nat.cast_id]
    _ = ∑ e ∈ L.Seg, ∑ σ ∈ L.Cells, (if L.segIncident e σ then 1 else 0) := Finset.sum_comm
    _ = ∑ e ∈ L.Seg, (L.Cells.filter (L.segIncident e)).card := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.sum_boole, Nat.cast_id]
    _ = ∑ _e ∈ L.Seg, 2 := Finset.sum_congr rfl (fun e he => L.card_Cells_segIncident he)
    _ = 2 * L.Seg.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma ray_exit_dichotomy (hn : 2 ≤ n) (σ : Fin n → Bool) (x0 d : Pt)
    (hx0 : L.inRegion σ x0)
    (havoid : ∀ v ∈ L.V, det2 d (v - x0) ≠ 0)
    (hexit : ∃ j : Fin n, sgn (σ j) * dot2 (L.a j) d < 0) :
    ∃ (i : Fin n) (τ : ℝ),
      0 < τ ∧
      sgn (σ i) * dot2 (L.a i) d < 0 ∧
      (∀ j : Fin n, sgn (σ j) * dot2 (L.a j) d < 0 → τ ≤ -L.eval j x0 / dot2 (L.a j) d) ∧
      L.eval i (x0 + τ • d) = 0 ∧
      ((∃ k : ℕ, (i, k) ∈ L.Seg ∧ L.segIncident (i, k) σ) ∨
       (∃ u : Pt, u ≠ 0 ∧ dot2 (L.a i) u = 0 ∧
         ∀ j : Fin n, j ≠ i → 0 < sgn (σ j) * dot2 (L.a j) u)) := by
  let Jneg : Finset (Fin n) := Finset.univ.filter (fun j => sgn (σ j) * dot2 (L.a j) d < 0)
  have hJne : Jneg.Nonempty := by
    obtain ⟨j, hj⟩ := hexit
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let exitT : Fin n → ℝ := fun j => -L.eval j x0 / dot2 (L.a j) d
  obtain ⟨i, hiJ, hmin⟩ := Finset.exists_min_image Jneg exitT hJne
  let τ : ℝ := exitT i
  have hi_neg : sgn (σ i) * dot2 (L.a i) d < 0 := (Finset.mem_filter.mp hiJ).2
  have hdot_ne : ∀ j ∈ Jneg, dot2 (L.a j) d ≠ 0 := by
    intro j hj h0
    have := (Finset.mem_filter.mp hj).2
    rw [h0, mul_zero] at this
    exact lt_irrefl 0 this
  have hτ_pos : 0 < τ := by
    have hi_pos : 0 < sgn (σ i) * L.eval i x0 := hx0 i
    have hnum_pos : 0 < -(sgn (σ i) * L.eval i x0) * (sgn (σ i) * dot2 (L.a i) d) := by nlinarith
    have h1 : -(sgn (σ i) * L.eval i x0) * (sgn (σ i) * dot2 (L.a i) d) =
        -(L.eval i x0 * dot2 (L.a i) d) := by
      have := sgn_mul_self (σ i)
      calc
        -(sgn (σ i) * L.eval i x0) * (sgn (σ i) * dot2 (L.a i) d)
            = -((sgn (σ i) * sgn (σ i)) * (L.eval i x0 * dot2 (L.a i) d)) := by ring
        _ = -(L.eval i x0 * dot2 (L.a i) d) := by rw [this, one_mul]
    rw [h1] at hnum_pos
    dsimp [τ, exitT]
    have hdn : dot2 (L.a i) d ≠ 0 := hdot_ne i hiJ
    rcases lt_or_gt_of_ne hdn with hlt | hgt
    · exact div_pos_of_neg_of_neg (by nlinarith) hlt
    · exact div_pos (by nlinarith) hgt
  let p : Pt := x0 + τ • d
  have hp_i : L.eval i p = 0 := by
    dsimp [p, τ, exitT]
    rw [L.eval_add_smul, div_mul_cancel₀ _ (hdot_ne i hiJ)]
    ring
  have hp_nonneg : ∀ j : Fin n, 0 ≤ sgn (σ j) * L.eval j p := by
    intro j
    dsimp [p]
    rw [L.eval_add_smul]
    by_cases hj : j ∈ Jneg
    · have hle : τ ≤ exitT j := hmin j hj
      have hj_neg : sgn (σ j) * dot2 (L.a j) d < 0 := (Finset.mem_filter.mp hj).2
      have hmul : sgn (σ j) * (exitT j * dot2 (L.a j) d) = -(sgn (σ j) * L.eval j x0) := by
        dsimp [exitT]
        rw [div_mul_cancel₀ _ (hdot_ne j hj)]
        ring
      have hcomp : exitT j * (sgn (σ j) * dot2 (L.a j) d) ≤ τ * (sgn (σ j) * dot2 (L.a j) d) :=
        mul_le_mul_of_nonpos_right hle (le_of_lt hj_neg)
      linarith
    · have hj_nn : 0 ≤ sgn (σ j) * dot2 (L.a j) d := by
        have hnot : ¬ sgn (σ j) * dot2 (L.a j) d < 0 := fun hlt =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        exact le_of_not_gt hnot
      have hj_pos : 0 < sgn (σ j) * L.eval j x0 := hx0 j
      nlinarith
  have hp_notV : p ∉ L.V := by
    intro hpV
    have hdet := havoid p hpV
    have hsub : p - x0 = τ • d := by dsimp [p]; abel
    rw [hsub] at hdet
    have : det2 d (τ • d) = 0 := by dsimp [det2]; ring
    exact hdet this
  have hp_pos_other : ∀ j : Fin n, j ≠ i → 0 < sgn (σ j) * L.eval j p := by
    intro j hjne
    have hnn := hp_nonneg j
    have hne0 : L.eval j p ≠ 0 := by
      intro hj0
      apply hp_notV
      rw [L.mem_V_iff]
      have h1 : i ∈ L.through p := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp_i⟩
      have h2 : j ∈ L.through p := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
      have hsub : ({i, j} : Finset (Fin n)) ⊆ L.through p := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      exact (Finset.card_pair (Ne.symm hjne)) ▸ Finset.card_le_card hsub
    exact lt_of_le_of_ne hnn (Ne.symm (mul_ne_zero (sgn_ne_zero (σ j)) hne0))
  obtain ⟨tstar, htstar⟩ := L.exists_linePt_of_eval_eq_zero hp_i
  have htstar_notMem : tstar ∉ L.lineParams i := by
    intro hm
    rcases (L.mem_lineParams_iff i tstar).mp hm with ⟨j, hjne, hjeq⟩
    have hj0 : L.eval j p = 0 := by
      rw [htstar]
      exact (L.eval_linePt_eq_zero_iff hjne tstar).mpr hjeq.symm
    have hpos := hp_pos_other j hjne
    rw [hj0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  let T := L.lineParams i
  let m := T.card
  let emb : Fin m ↪o ℝ := T.orderEmbOfFin rfl
  let r : ℕ := (T.filter (· < tstar)).card
  obtain ⟨hr_le, hrank⟩ := rank_lt_iff_orderEmb T tstar htstar_notMem
  have hm_pos : 1 ≤ m := L.card_lineParams_pos hn i
  refine ⟨i, τ, hτ_pos, hi_neg, fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
    hp_i, ?_⟩
  by_cases hr0 : r = 0
  · right
    refine ⟨-(L.dir i), neg_ne_zero.mpr (rot90_ne_zero (L.ha i)), ?_, fun j hjne => ?_⟩
    · dsimp [dir]; rw [dot2_neg_right, dot2_rot90, neg_zero]
    · have hpT : L.paramInter i j ∈ T := (L.mem_lineParams_iff i _).mpr ⟨j, hjne, rfl⟩
      have hrange : L.paramInter i j ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin T rfl]; exact hpT
      obtain ⟨l, hl⟩ := hrange
      have hlt : tstar < L.paramInter i j := by
        rw [← hl]; exact (hrank l).2.mpr (by omega)
      have hpos := hp_pos_other j hjne
      rw [htstar, L.eval_linePt_eq_sub_mul hjne] at hpos
      have hsub_pos : 0 < L.paramInter i j - tstar := by linarith
      have hdet_pos : 0 < sgn (σ j) * det2 (L.a j) (L.a i) := by nlinarith
      dsimp [dir]
      rw [dot2_neg_right, dot2_rot90_eq_neg_det2, neg_neg]
      exact hdet_pos
  · by_cases hrm : r = m
    · right
      refine ⟨L.dir i, rot90_ne_zero (L.ha i), dot2_rot90 (L.a i), fun j hjne => ?_⟩
      have hpT : L.paramInter i j ∈ T := (L.mem_lineParams_iff i _).mpr ⟨j, hjne, rfl⟩
      have hrange : L.paramInter i j ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin T rfl]; exact hpT
      obtain ⟨l, hl⟩ := hrange
      have hlt : L.paramInter i j < tstar := by
        rw [← hl]; exact (hrank l).1.mpr (by omega)
      have hpos := hp_pos_other j hjne
      rw [htstar, L.eval_linePt_eq_sub_mul hjne] at hpos
      have hsub_neg : L.paramInter i j - tstar < 0 := by linarith
      have hdet_neg : sgn (σ j) * det2 (L.a j) (L.a i) < 0 := by nlinarith
      dsimp [dir]
      rw [dot2_rot90_eq_neg_det2]
      linarith
    · left
      let k : ℕ := r - 1
      have hk : k + 1 < m := by omega
      refine ⟨k, (L.mem_Seg_iff (i, k)).mpr hk, fun j hjne => ?_⟩
      have hpT : L.paramInter i j ∈ T := (L.mem_lineParams_iff i _).mpr ⟨j, hjne, rfl⟩
      have hrange : L.paramInter i j ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin T rfl]; exact hpT
      obtain ⟨l, hl⟩ := hrange
      have hpos := hp_pos_other j hjne
      rw [htstar, L.eval_linePt_eq_sub_mul hjne] at hpos
      dsimp [segMid]
      rw [L.eval_linePt_eq_sub_mul hjne]
      have hord := L.segMidParam_order hk l
      have hrk : r = k + 1 := by omega
      rcases lt_or_ge l.1 r with hlt | hge
      · have h1 : L.paramInter i j < tstar := by rw [← hl]; exact (hrank l).1.mpr hlt
        have h2 : L.paramInter i j < L.segMidParam i k := by
          rw [← hl]; exact hord.1.mpr (by omega)
        have hdet_neg : sgn (σ j) * det2 (L.a j) (L.a i) < 0 := by nlinarith
        nlinarith
      · have h1 : tstar < L.paramInter i j := by rw [← hl]; exact (hrank l).2.mpr hge
        have h2 : L.segMidParam i k < L.paramInter i j := by
          rw [← hl]; exact hord.2.mpr (by omega)
        have hdet_pos : 0 < sgn (σ j) * det2 (L.a j) (L.a i) := by nlinarith
        nlinarith

lemma mem_Cones_of_wall_dir (σ : Fin n → Bool) (i : Fin n) (u : Pt)
    (hi : dot2 (L.a i) u = 0)
    (hother : ∀ j : Fin n, j ≠ i → 0 < sgn (σ j) * dot2 (L.a j) u) :
    σ ∈ L.Cones := by
  let v : Pt := sgn (σ i) • L.a i
  obtain ⟨ε, hε, hpert⟩ := exists_pos_perturbation (Finset.univ.erase i)
    (fun j => sgn (σ j) * dot2 (L.a j) u)
    (fun j => sgn (σ j) * dot2 (L.a j) v)
    (fun j hj => hother j (Finset.mem_erase.mp hj).1)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, u + ε • v, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    rw [dot2_add_right, hi, zero_add, dot2_smul_right]
    dsimp [v]
    rw [dot2_smul_right]
    have h1 : sgn (σ j) * (ε * (sgn (σ j) * dot2 (L.a j) (L.a j))) =
        ε * ((sgn (σ j) * sgn (σ j)) * dot2 (L.a j) (L.a j)) := by ring
    rw [h1, sgn_mul_self, one_mul]
    exact mul_pos hε (dot2_self_pos (L.ha j))
  · rw [dot2_add_right, dot2_smul_right]
    have := (hpert j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).1
    linarith

lemma deg_ge_three_of_not_cone (hn : 2 ≤ n) {σ : Fin n → Bool}
    (hcell : σ ∈ L.Cells) (hnot : σ ∉ L.Cones) : 3 ≤ L.deg σ := by
  obtain ⟨x0, hx0⟩ := (Finset.mem_filter.mp hcell).2
  let Sσ : Finset (Fin n) :=
    Finset.univ.filter (fun i => ∃ k : ℕ, (i, k) ∈ L.Seg ∧ L.segIncident (i, k) σ)
  have hS_le : Sσ.card ≤ L.deg σ := by
    let f : Fin n → Fin n × ℕ := fun i =>
      if h : ∃ k : ℕ, (i, k) ∈ L.Seg ∧ L.segIncident (i, k) σ then (i, Classical.choose h) else (i, 0)
    have hsub : Sσ.image f ⊆ L.Seg.filter (fun e => L.segIncident e σ) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      have hex : ∃ k : ℕ, (i, k) ∈ L.Seg ∧ L.segIncident (i, k) σ := (Finset.mem_filter.mp hi).2
      dsimp [f]; rw [dif_pos hex]
      exact Finset.mem_filter.mpr (Classical.choose_spec hex)
    have hinj : Set.InjOn f (Sσ : Set (Fin n)) := by
      intro i1 hi1 i2 hi2 hfeq
      have h1 : ∃ k : ℕ, (i1, k) ∈ L.Seg ∧ L.segIncident (i1, k) σ := (Finset.mem_filter.mp hi1).2
      have h2 : ∃ k : ℕ, (i2, k) ∈ L.Seg ∧ L.segIncident (i2, k) σ := (Finset.mem_filter.mp hi2).2
      dsimp [f] at hfeq
      rw [dif_pos h1, dif_pos h2] at hfeq
      exact (Prod.mk.inj hfeq).1
    have hcard := Finset.card_image_of_injOn hinj
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hexits_all : ∀ d : Pt, d ≠ 0 → ∃ j : Fin n, sgn (σ j) * dot2 (L.a j) d < 0 := by
    intro d hd
    by_contra hno
    push Not at hno
    by_cases hall : ∀ j : Fin n, dot2 (L.a j) d ≠ 0
    · apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, d, fun j => ?_⟩
      exact lt_of_le_of_ne (hno j) (Ne.symm (mul_ne_zero (sgn_ne_zero (σ j)) (hall j)))
    · push Not at hall
      obtain ⟨i, hi0⟩ := hall
      apply hnot
      refine L.mem_Cones_of_wall_dir σ i d hi0 (fun j hjne => ?_)
      have hne0 : dot2 (L.a j) d ≠ 0 := by
        intro hj0
        exact hd (eq_zero_of_dot2_eq_zero (L.nonpar i j (Ne.symm hjne)) hi0 hj0)
      exact lt_of_le_of_ne (hno j) (Ne.symm (mul_ne_zero (sgn_ne_zero (σ j)) hne0))
  have hS_ge3 : 3 ≤ Sσ.card := by
    by_contra hlt3
    have hle2 : Sσ.card ≤ 2 := by omega
    have hu0 : ∃ u0 : Pt, u0 ≠ 0 ∧ ∀ i ∈ Sσ, 0 < sgn (σ i) * dot2 (L.a i) u0 := by
      rcases Nat.le_succ_iff.mp hle2 with hle1 | hcard2
      · rcases Nat.le_succ_iff.mp hle1 with hcard0 | hcard1
        · have hempty : Sσ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
          refine ⟨(1, 0), by simp, fun i hi => by simp [hempty] at hi⟩
        · obtain ⟨i1, hi1⟩ := Finset.card_eq_one.mp hcard1
          refine ⟨sgn (σ i1) • L.a i1,
            smul_ne_zero (sgn_ne_zero (σ i1)) (L.ha i1), fun i hi => ?_⟩
          rw [hi1, Finset.mem_singleton] at hi
          rw [hi, dot2_smul_right]
          have h1 : sgn (σ i1) * (sgn (σ i1) * dot2 (L.a i1) (L.a i1)) =
              (sgn (σ i1) * sgn (σ i1)) * dot2 (L.a i1) (L.a i1) := by ring
          rw [h1, sgn_mul_self, one_mul]
          exact dot2_self_pos (L.ha i1)
      · obtain ⟨i1, i2, hne12, hpair⟩ := Finset.card_eq_two.mp hcard2
        have hdet : det2 (L.a i1) (L.a i2) ≠ 0 := L.nonpar i1 i2 hne12
        let u0 := inter (L.a i1) (sgn (σ i1)) (L.a i2) (sgn (σ i2))
        have h1 : dot2 (L.a i1) u0 = sgn (σ i1) := dot2_inter_left hdet
        have h2 : dot2 (L.a i2) u0 = sgn (σ i2) := dot2_inter_right hdet
        have hu0_ne : u0 ≠ 0 := by
          intro h0
          rw [h0] at h1
          dsimp [dot2] at h1
          exact sgn_ne_zero (σ i1) (by linarith)
        refine ⟨u0, hu0_ne, fun i hi => ?_⟩
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · rw [h1, sgn_mul_self]; norm_num
        · rw [h2, sgn_mul_self]; norm_num
    obtain ⟨u0, hu0_ne, hu0_pos⟩ := hu0
    let u1 : Pt := rot90 u0
    obtain ⟨ε, hε, hpert⟩ := exists_pos_perturbation Sσ
      (fun i => sgn (σ i) * dot2 (L.a i) u0)
      (fun i => sgn (σ i) * dot2 (L.a i) u1)
      hu0_pos
    have hv_ne : ∀ v ∈ L.V, v - x0 ≠ 0 := by
      intro v hv hsub
      have hvx : v = x0 := sub_eq_zero.mp hsub
      subst hvx
      have hcard : 2 ≤ (L.through v).card := (L.mem_V_iff v).mp hv
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (L.through v).card)
      have hj0 : L.eval j v = 0 := (Finset.mem_filter.mp hj).2
      have hpos := hx0 j
      rw [hj0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hlin : det2 u0 u1 ≠ 0 := by
      dsimp [u1]; rw [det2_rot90_self]; exact ne_of_gt (dot2_self_pos hu0_ne)
    obtain ⟨t, ht_pos, ht_lt, havoid⟩ := exists_small_avoiding L.V u0 u1 (fun v => v - x0) hlin
      hv_ne ε hε
    let d : Pt := u0 + t • u1
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hdot : dot2 u0 d = dot2 u0 u0 := by
        dsimp [d, u1]; rw [dot2_add_right, dot2_smul_right, dot2_rot90, mul_zero, add_zero]
      have hpos := dot2_self_pos hu0_ne
      rw [hd0] at hdot
      dsimp [dot2] at hdot hpos
      linarith
    have hd_pos : ∀ i ∈ Sσ, 0 < sgn (σ i) * dot2 (L.a i) d := by
      intro i hi
      dsimp [d]
      rw [dot2_add_right, dot2_smul_right]
      have hci : 0 < sgn (σ i) * dot2 (L.a i) u0 := hu0_pos i hi
      have hp1 := (hpert i hi).1
      have hp2 := (hpert i hi).2
      have hstep : sgn (σ i) * (dot2 (L.a i) u0 + t * dot2 (L.a i) u1) =
          sgn (σ i) * dot2 (L.a i) u0 + t * (sgn (σ i) * dot2 (L.a i) u1) := by ring
      rw [hstep]
      have hle : |sgn (σ i) * dot2 (L.a i) u1| * t ≤ |sgn (σ i) * dot2 (L.a i) u1| * ε :=
        mul_le_mul_of_nonneg_left (le_of_lt ht_lt) (abs_nonneg _)
      have hbound : |sgn (σ i) * dot2 (L.a i) u1| * ε < sgn (σ i) * dot2 (L.a i) u0 := by
        rcases le_or_gt 0 (sgn (σ i) * dot2 (L.a i) u1) with hnn | hng
        · rw [abs_of_nonneg hnn]; linarith
        · rw [abs_of_neg hng]; linarith
      have hneg : -(t * |sgn (σ i) * dot2 (L.a i) u1|) ≤ t * (sgn (σ i) * dot2 (L.a i) u1) := by
        have := neg_abs_le (sgn (σ i) * dot2 (L.a i) u1)
        nlinarith
      linarith
    obtain ⟨i, τ, _, hi_neg, _, _, hcase⟩ :=
      L.ray_exit_dichotomy hn σ x0 d hx0 havoid (hexits_all d hd_ne)
    rcases hcase with ⟨k, hkSeg, hkInc⟩ | ⟨u, _, hu0, huOther⟩
    · have hiS : i ∈ Sσ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, k, hkSeg, hkInc⟩
      linarith [hd_pos i hiS]
    · exact hnot (L.mem_Cones_of_wall_dir σ i u hu0 huOther)
  omega

lemma exists_cone_walls (hn : 2 ≤ n) (σ : Fin n → Bool) (hσ : σ ∈ L.Cones) :
    ∃ i1 i2 : Fin n, i1 ≠ i2 ∧
      ∀ (m : Fin n) (u : Pt), u ≠ 0 → dot2 (L.a m) u = 0 →
        (∀ j : Fin n, 0 ≤ sgn (σ j) * dot2 (L.a j) u) → m = i1 ∨ m = i2 := by
  obtain ⟨d0, hd0⟩ := (Finset.mem_filter.mp hσ).2
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  let v0 : Pt := sgn (σ j0) • L.a j0 + sgn (σ j1) • L.a j1
  have hv0_dot_pos : ∀ u : Pt, u ≠ 0 → (∀ j : Fin n, 0 ≤ sgn (σ j) * dot2 (L.a j) u) →
      0 < dot2 v0 u := by
    intro u hu hall
    have hrew : dot2 v0 u = sgn (σ j0) * dot2 (L.a j0) u + sgn (σ j1) * dot2 (L.a j1) u := by
      dsimp [v0]; rw [dot2_add_left, dot2_smul_left, dot2_smul_left]
    rw [hrew]
    have h0 := hall j0
    have h1 := hall j1
    have hne : sgn (σ j0) * dot2 (L.a j0) u + sgn (σ j1) * dot2 (L.a j1) u ≠ 0 := by
      intro hsum
      have ha0_mul : sgn (σ j0) * dot2 (L.a j0) u = 0 := by linarith
      have ha1_mul : sgn (σ j1) * dot2 (L.a j1) u = 0 := by linarith
      have ha0 : dot2 (L.a j0) u = 0 := (mul_eq_zero.mp ha0_mul).resolve_left (sgn_ne_zero _)
      have ha1 : dot2 (L.a j1) u = 0 := (mul_eq_zero.mp ha1_mul).resolve_left (sgn_ne_zero _)
      exact hu (eq_zero_of_dot2_eq_zero (L.nonpar j0 j1 hj01) ha0 ha1)
    exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
  have hd0_ne : d0 ≠ 0 := by
    intro h0
    have := hd0 j0
    rw [h0] at this; dsimp [dot2] at this; linarith
  have hv0_ne : v0 ≠ 0 := by
    intro hv0
    have hpos := hv0_dot_pos d0 hd0_ne (fun j => le_of_lt (hd0 j))
    rw [hv0] at hpos; dsimp [dot2] at hpos; linarith
  let e1 : Pt := (1 / dot2 v0 v0) • v0
  let e2 : Pt := rot90 v0
  have he1_dot : dot2 v0 e1 = 1 := by
    dsimp [e1]; rw [dot2_smul_right, one_div_mul_cancel (ne_of_gt (dot2_self_pos hv0_ne))]
  have he2_dot : dot2 v0 e2 = 0 := dot2_rot90 v0
  have hdecomp : ∀ u : Pt, dot2 v0 u = 1 → ∃ t : ℝ, u = e1 + t • e2 := by
    intro u hu1
    have hdiff : dot2 v0 (u - e1) = 0 := by rw [dot2_sub_right, hu1, he1_dot, sub_self]
    have heq := eq_smul_rot90_of_dot2_eq_zero hv0_ne hdiff
    refine ⟨dot2 (u - e1) (rot90 v0) / dot2 v0 v0, ?_⟩
    dsimp [e2]; rw [← heq]; abel
  let c : Fin n → ℝ := fun i => sgn (σ i) * dot2 (L.a i) e1
  let s : Fin n → ℝ := fun i => sgn (σ i) * dot2 (L.a i) e2
  have hs_sum : s j0 + s j1 = 0 := by
    dsimp [s]
    have : sgn (σ j0) * dot2 (L.a j0) e2 + sgn (σ j1) * dot2 (L.a j1) e2 = dot2 v0 e2 := by
      dsimp [v0]; rw [dot2_add_left, dot2_smul_left, dot2_smul_left]
    rw [this, he2_dot]
  have hs0_ne : s j0 ≠ 0 := by
    dsimp [s, e2]
    rw [dot2_rot90_eq_neg_det2]
    have hdet : det2 (L.a j0) v0 = sgn (σ j1) * det2 (L.a j0) (L.a j1) := by
      dsimp [v0, det2]; ring
    rw [hdet]
    exact mul_ne_zero (sgn_ne_zero _)
      (neg_ne_zero.mpr (mul_ne_zero (sgn_ne_zero _) (L.nonpar j0 j1 hj01)))
  let Ipos : Finset (Fin n) := Finset.univ.filter (fun i => 0 < s i)
  let Ineg : Finset (Fin n) := Finset.univ.filter (fun i => s i < 0)
  have hIpos : Ipos.Nonempty := by
    rcases lt_or_gt_of_ne hs0_ne with hn0 | hp0
    · exact ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ j1, by linarith⟩⟩
    · exact ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hp0⟩⟩
  have hIneg : Ineg.Nonempty := by
    rcases lt_or_gt_of_ne hs0_ne with hn0 | hp0
    · exact ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hn0⟩⟩
    · exact ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ j1, by linarith⟩⟩
  obtain ⟨i1, hi1, hmax⟩ := Finset.exists_max_image Ipos (fun i => -c i / s i) hIpos
  obtain ⟨i2, hi2, hmin⟩ := Finset.exists_min_image Ineg (fun i => -c i / s i) hIneg
  have hi1_pos : 0 < s i1 := (Finset.mem_filter.mp hi1).2
  have hi2_neg : s i2 < 0 := (Finset.mem_filter.mp hi2).2
  have hi12 : i1 ≠ i2 := by intro h; subst h; linarith
  have hd0_v0 : 0 < dot2 v0 d0 := hv0_dot_pos d0 hd0_ne (fun j => le_of_lt (hd0 j))
  let d0' : Pt := (1 / dot2 v0 d0) • d0
  have hd0'_dot : dot2 v0 d0' = 1 := by
    dsimp [d0']; rw [dot2_smul_right, one_div_mul_cancel (ne_of_gt hd0_v0)]
  obtain ⟨t0, ht0⟩ := hdecomp d0' hd0'_dot
  have ht0_pos : ∀ i : Fin n, 0 < c i + t0 * s i := by
    intro i
    have h1 : 0 < sgn (σ i) * dot2 (L.a i) d0' := by
      dsimp [d0']; rw [dot2_smul_right]
      have := hd0 i
      have hinv : 0 < 1 / dot2 v0 d0 := div_pos one_pos hd0_v0
      nlinarith
    have h2 : dot2 (L.a i) d0' = dot2 (L.a i) e1 + t0 * dot2 (L.a i) e2 := by
      rw [ht0, dot2_add_right, dot2_smul_right _ t0 e2]
    rw [h2] at h1
    dsimp [c, s]; linarith
  refine ⟨i1, i2, hi12, fun m u hu hmu hall => ?_⟩
  have hu_v0 : 0 < dot2 v0 u := hv0_dot_pos u hu hall
  let u' : Pt := (1 / dot2 v0 u) • u
  have hu'_dot : dot2 v0 u' = 1 := by
    dsimp [u']; rw [dot2_smul_right, one_div_mul_cancel (ne_of_gt hu_v0)]
  have hu'_ne : u' ≠ 0 := by
    intro h0; rw [h0] at hu'_dot; dsimp [dot2] at hu'_dot; linarith
  obtain ⟨t, ht⟩ := hdecomp u' hu'_dot
  have hlin_val : ∀ j : Fin n, sgn (σ j) * dot2 (L.a j) u' = c j + t * s j := by
    intro j
    have h2 : dot2 (L.a j) u' = dot2 (L.a j) e1 + t * dot2 (L.a j) e2 := by
      rw [ht, dot2_add_right, dot2_smul_right _ t e2]
    rw [h2]; dsimp [c, s]; ring
  have htm0 : c m + t * s m = 0 := by
    rw [← hlin_val m]
    dsimp [u']; rw [dot2_smul_right, hmu, mul_zero, mul_zero]
  have ht_nn : ∀ j : Fin n, 0 ≤ c j + t * s j := by
    intro j
    rw [← hlin_val j]
    dsimp [u']; rw [dot2_smul_right]
    have hinv : 0 < 1 / dot2 v0 u := div_pos one_pos hu_v0
    have := hall j
    nlinarith
  have hsm_ne : s m ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at htm0
    have := ht0_pos m
    rw [h0, mul_zero, add_zero, htm0] at this
    exact lt_irrefl 0 this
  have ht_eq : t = -c m / s m := by
    rw [eq_div_iff hsm_ne]; linarith
  rcases lt_or_gt_of_ne hsm_ne with hsm_neg | hsm_pos
  · right
    have hm_in : m ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hsm_neg⟩
    have hge : -c i2 / s i2 ≤ -c m / s m := hmin m hm_in
    have hnn2 := ht_nn i2
    have hle : t ≤ -c i2 / s i2 := by
      have : -c i2 ≤ t * s i2 := by linarith
      have h1 : t * (-s i2) ≤ c i2 := by linarith
      have hpos2 : 0 < -s i2 := by linarith
      have h2 : t ≤ c i2 / (-s i2) := (le_div_iff₀ hpos2).mpr h1
      have h3 : c i2 / (-s i2) = -c i2 / s i2 := by rw [div_neg, neg_div]
      linarith
    have hteq2 : t = -c i2 / s i2 := by linarith
    have hi2_zero : dot2 (L.a i2) u' = 0 := by
      have hval := hlin_val i2
      have h0 : c i2 + t * s i2 = 0 := by
        rw [hteq2, div_mul_cancel₀ _ (ne_of_lt hi2_neg)]; ring
      rw [h0] at hval
      exact (mul_eq_zero.mp hval).resolve_left (sgn_ne_zero _)
    have hm_zero : dot2 (L.a m) u' = 0 := by
      dsimp [u']; rw [dot2_smul_right, hmu, mul_zero]
    by_contra hne
    exact hu'_ne (eq_zero_of_dot2_eq_zero (L.nonpar m i2 hne) hm_zero hi2_zero)
  · left
    have hm_in : m ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hsm_pos⟩
    have hle : -c m / s m ≤ -c i1 / s i1 := hmax m hm_in
    have hnn1 := ht_nn i1
    have hge : -c i1 / s i1 ≤ t := (div_le_iff₀ hi1_pos).mpr (by linarith)
    have hteq1 : t = -c i1 / s i1 := by linarith
    have hi1_zero : dot2 (L.a i1) u' = 0 := by
      have hval := hlin_val i1
      have h0 : c i1 + t * s i1 = 0 := by
        rw [hteq1, div_mul_cancel₀ _ (ne_of_gt hi1_pos)]; ring
      rw [h0] at hval
      exact (mul_eq_zero.mp hval).resolve_left (sgn_ne_zero _)
    have hm_zero : dot2 (L.a m) u' = 0 := by
      dsimp [u']; rw [dot2_smul_right, hmu, mul_zero]
    by_contra hne
    exact hu'_ne (eq_zero_of_dot2_eq_zero (L.nonpar m i1 hne) hm_zero hi1_zero)

lemma deg_pos_of_wall_violation (hn : 2 ≤ n) (σ : Fin n → Bool) (hσ : σ ∈ L.Cones)
    (i1 i2 : Fin n) (hi12 : i1 ≠ i2)
    (hwalls : ∀ (m : Fin n) (u : Pt), u ≠ 0 → dot2 (L.a m) u = 0 →
      (∀ j : Fin n, 0 ≤ sgn (σ j) * dot2 (L.a j) u) → m = i1 ∨ m = i2)
    (k : Fin n)
    (hk : sgn (σ k) * L.eval k (inter (L.a i1) (L.b i1) (L.a i2) (L.b i2)) < 0) :
    1 ≤ L.deg σ := by
  obtain ⟨d0, hd0⟩ := (Finset.mem_filter.mp hσ).2
  obtain ⟨x0, hx0⟩ := (Finset.mem_filter.mp (L.Cones_subset_Cells hσ)).2
  let v : Pt := inter (L.a i1) (L.b i1) (L.a i2) (L.b i2)
  have hdet12 : det2 (L.a i1) (L.a i2) ≠ 0 := L.nonpar i1 i2 hi12
  have hv1 : L.eval i1 v = 0 := by dsimp [v, eval]; rw [dot2_inter_left hdet12, sub_self]
  have hv2 : L.eval i2 v = 0 := by dsimp [v, eval]; rw [dot2_inter_right hdet12, sub_self]
  obtain ⟨δ, hδ_pos, hδ_pert⟩ := exists_pos_perturbation ({k} : Finset (Fin n))
    (fun j => -(sgn (σ j) * L.eval j v))
    (fun j => -(sgn (σ j) * dot2 (L.a j) d0))
    (fun j hj => by rw [Finset.mem_singleton.mp hj]; linarith)
  let z0 : Pt := v + δ • d0
  have hz0_k : sgn (σ k) * L.eval k z0 < 0 := by
    dsimp [z0]; rw [L.eval_add_smul]
    have := (hδ_pert k (Finset.mem_singleton_self k)).1
    linarith
  have hz0_1 : 0 < sgn (σ i1) * L.eval i1 z0 := by
    dsimp [z0]; rw [L.eval_add_smul, hv1, zero_add]
    have := hd0 i1; nlinarith
  have hz0_2 : 0 < sgn (σ i2) * L.eval i2 z0 := by
    dsimp [z0]; rw [L.eval_add_smul, hv2, zero_add]
    have := hd0 i2; nlinarith
  let u0 : Pt := z0 - x0
  have hu0_ne : u0 ≠ 0 := by
    intro h0
    have heq : z0 = x0 := sub_eq_zero.mp h0
    have hx0_k := hx0 k
    rw [← heq] at hx0_k
    linarith
  let u1 : Pt := rot90 u0
  let conds : Finset (Fin 3) := Finset.univ
  let c3 : Fin 3 → ℝ := ![-(sgn (σ k) * L.eval k z0),
      sgn (σ i1) * L.eval i1 z0, sgn (σ i2) * L.eval i2 z0]
  let s3 : Fin 3 → ℝ := ![-(sgn (σ k) * dot2 (L.a k) u1),
      sgn (σ i1) * dot2 (L.a i1) u1, sgn (σ i2) * dot2 (L.a i2) u1]
  have hc3 : ∀ idx ∈ conds, 0 < c3 idx := by
    intro idx _
    fin_cases idx
    · dsimp [c3]; linarith
    · exact hz0_1
    · exact hz0_2
  obtain ⟨ε, hε, hpert3⟩ := exists_pos_perturbation conds c3 s3 hc3
  have hv_ne : ∀ w ∈ L.V, w - x0 ≠ 0 := by
    intro w hw hsub
    have hwx : w = x0 := sub_eq_zero.mp hsub
    subst hwx
    have hcard : 2 ≤ (L.through w).card := (L.mem_V_iff w).mp hw
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (L.through w).card)
    have hj0 : L.eval j w = 0 := (Finset.mem_filter.mp hj).2
    have hpos := hx0 j
    rw [hj0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hlin : det2 u0 u1 ≠ 0 := by
    dsimp [u1]; rw [det2_rot90_self]; exact ne_of_gt (dot2_self_pos hu0_ne)
  obtain ⟨t, ht_pos, ht_lt, havoid⟩ :=
    exists_small_avoiding L.V u0 u1 (fun w => w - x0) hlin hv_ne ε hε
  let z : Pt := z0 + t • u1
  have hz_step : ∀ idx : Fin 3, 0 < c3 idx + t * s3 idx := by
    intro idx
    have hci : 0 < c3 idx := hc3 idx (Finset.mem_univ idx)
    have hp1 := (hpert3 idx (Finset.mem_univ idx)).1
    have hp2 := (hpert3 idx (Finset.mem_univ idx)).2
    have hbound : |s3 idx| * ε < c3 idx := by
      rcases le_or_gt 0 (s3 idx) with hnn | hng
      · rw [abs_of_nonneg hnn]; linarith
      · rw [abs_of_neg hng]; linarith
    have hle : |s3 idx| * t ≤ |s3 idx| * ε :=
      mul_le_mul_of_nonneg_left (le_of_lt ht_lt) (abs_nonneg _)
    have hneg : -(t * |s3 idx|) ≤ t * s3 idx := by
      have := neg_abs_le (s3 idx); nlinarith
    linarith
  have hz_k : sgn (σ k) * L.eval k z < 0 := by
    have h := hz_step 0
    dsimp [c3, s3] at h
    dsimp [z]; rw [L.eval_add_smul]; linarith
  have hz_1 : 0 < sgn (σ i1) * L.eval i1 z := by
    have h := hz_step 1
    dsimp [c3, s3] at h
    dsimp [z]; rw [L.eval_add_smul]; linarith
  have hz_2 : 0 < sgn (σ i2) * L.eval i2 z := by
    have h := hz_step 2
    dsimp [c3, s3] at h
    dsimp [z]; rw [L.eval_add_smul]; linarith
  let d : Pt := z - x0
  have hd_eq : d = u0 + t • u1 := by dsimp [d, z, u0]; abel
  have havoid' : ∀ w ∈ L.V, det2 d (w - x0) ≠ 0 := by rw [hd_eq]; exact havoid
  have hk_neg : sgn (σ k) * dot2 (L.a k) d < 0 := by
    have hdiff : L.eval k z - L.eval k x0 = dot2 (L.a k) d := by
      dsimp [eval, d]; rw [dot2_sub_right]; ring
    have hx0_k := hx0 k
    have : sgn (σ k) * dot2 (L.a k) d = sgn (σ k) * L.eval k z - sgn (σ k) * L.eval k x0 := by
      rw [← hdiff]; ring
    linarith
  obtain ⟨m, τ, hτ_pos, _, hτ_min, hm_zero, hcase⟩ :=
    L.ray_exit_dichotomy hn σ x0 d hx0 havoid' ⟨k, hk_neg⟩
  have hτ_lt1 : τ < 1 := by
    have hle := hτ_min k hk_neg
    have hdiff : sgn (σ k) * dot2 (L.a k) d =
        sgn (σ k) * L.eval k z - sgn (σ k) * L.eval k x0 := by
      have : L.eval k z - L.eval k x0 = dot2 (L.a k) d := by
        dsimp [eval, d]; rw [dot2_sub_right]; ring
      rw [← this]; ring
    have hfrac : -L.eval k x0 / dot2 (L.a k) d =
        (sgn (σ k) * L.eval k x0) / (sgn (σ k) * L.eval k x0 - sgn (σ k) * L.eval k z) := by
      have hdn : dot2 (L.a k) d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hk_neg; exact lt_irrefl 0 hk_neg
      have hden : sgn (σ k) * L.eval k x0 - sgn (σ k) * L.eval k z ≠ 0 := by linarith [hx0 k]
      rw [div_eq_div_iff hdn hden]
      have hs := sgn_mul_self (σ k)
      calc
        -L.eval k x0 * (sgn (σ k) * L.eval k x0 - sgn (σ k) * L.eval k z)
            = -L.eval k x0 * (-(sgn (σ k) * dot2 (L.a k) d)) := by
              linear_combination -L.eval k x0 * hdiff
        _ = (sgn (σ k) * L.eval k x0) * dot2 (L.a k) d := by ring
    have hlt1 : (sgn (σ k) * L.eval k x0) / (sgn (σ k) * L.eval k x0 - sgn (σ k) * L.eval k z) < 1 := by
      rw [div_lt_one (by linarith [hx0 k])]
      linarith
    linarith
  have hp_conv : x0 + τ • d = (1 - τ) • x0 + τ • z := by
    dsimp [d]
    apply Prod.ext <;> simp <;> ring
  have hm_ne1 : m ≠ i1 := by
    intro hmeq
    subst hmeq
    rw [hp_conv, L.eval_convex] at hm_zero
    have hx1 := hx0 m
    have hpos : 0 < (1 - τ) * (sgn (σ m) * L.eval m x0) + τ * (sgn (σ m) * L.eval m z) := by
      have h1 : 0 < (1 - τ) * (sgn (σ m) * L.eval m x0) := mul_pos (by linarith) hx1
      have h2 : 0 < τ * (sgn (σ m) * L.eval m z) := mul_pos hτ_pos hz_1
      linarith
    have h0 : sgn (σ m) * ((1 - τ) * L.eval m x0 + τ * L.eval m z) = 0 := by
      rw [hm_zero, mul_zero]
    linarith
  have hm_ne2 : m ≠ i2 := by
    intro hmeq
    subst hmeq
    rw [hp_conv, L.eval_convex] at hm_zero
    have hx2 := hx0 m
    have hpos : 0 < (1 - τ) * (sgn (σ m) * L.eval m x0) + τ * (sgn (σ m) * L.eval m z) := by
      have h1 : 0 < (1 - τ) * (sgn (σ m) * L.eval m x0) := mul_pos (by linarith) hx2
      have h2 : 0 < τ * (sgn (σ m) * L.eval m z) := mul_pos hτ_pos hz_2
      linarith
    have h0 : sgn (σ m) * ((1 - τ) * L.eval m x0 + τ * L.eval m z) = 0 := by
      rw [hm_zero, mul_zero]
    linarith
  rcases hcase with ⟨r, hrSeg, hrInc⟩ | ⟨u, hu_ne, hu_m, hu_other⟩
  · exact Finset.card_pos.mpr ⟨(m, r), Finset.mem_filter.mpr ⟨hrSeg, hrInc⟩⟩
  · exfalso
    have hall : ∀ j : Fin n, 0 ≤ sgn (σ j) * dot2 (L.a j) u := by
      intro j
      by_cases hjm : j = m
      · subst hjm; rw [hu_m, mul_zero]
      · exact le_of_lt (hu_other j hjm)
    rcases hwalls m u hu_ne hu_m hall with rfl | rfl
    · exact hm_ne1 rfl
    · exact hm_ne2 rfl

lemma deg_add_deg_flip_ge_one (hn : 2 ≤ n)
    (hnc : ¬ ∃ v : Pt, ∀ i : Fin n, L.eval i v = 0)
    {σ : Fin n → Bool} (hσ : σ ∈ L.Cones) :
    1 ≤ L.deg σ + L.deg (fun i => !(σ i)) := by
  let σ' : Fin n → Bool := fun i => !(σ i)
  have hσ' : σ' ∈ L.Cones := by
    obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ', -d, fun i => ?_⟩
    dsimp [σ']; rw [sgn_not, dot2_neg_right, neg_mul_neg]; exact hd i
  obtain ⟨i1, i2, hi12, hwalls⟩ := L.exists_cone_walls hn σ hσ
  have hwalls' : ∀ (m : Fin n) (u : Pt), u ≠ 0 → dot2 (L.a m) u = 0 →
      (∀ j : Fin n, 0 ≤ sgn (σ' j) * dot2 (L.a j) u) → m = i1 ∨ m = i2 := by
    intro m u hu hmu hall
    refine hwalls m (-u) (neg_ne_zero.mpr hu) (by rw [dot2_neg_right, hmu, neg_zero]) (fun j => ?_)
    have hj := hall j
    dsimp [σ'] at hj
    rw [sgn_not] at hj
    rw [dot2_neg_right]
    linarith
  let v := inter (L.a i1) (L.b i1) (L.a i2) (L.b i2)
  have hnot_all : ∃ k : Fin n, L.eval k v ≠ 0 := by
    by_contra h
    push Not at h
    exact hnc ⟨v, h⟩
  obtain ⟨k, hk⟩ := hnot_all
  have hmul_ne : sgn (σ k) * L.eval k v ≠ 0 := mul_ne_zero (sgn_ne_zero _) hk
  rcases lt_or_gt_of_ne hmul_ne with hlt | hgt
  · have h1 := L.deg_pos_of_wall_violation hn σ hσ i1 i2 hi12 hwalls k hlt
    omega
  · have hlt' : sgn (σ' k) * L.eval k v < 0 := by
      dsimp [σ']; rw [sgn_not]; linarith
    have h2 := L.deg_pos_of_wall_violation hn σ' hσ' i1 i2 hi12 hwalls' k hlt'
    dsimp [σ'] at h2
    omega

lemma melchior_arr (hn : 2 ≤ n)
    (hnc : ¬ ∃ v : Pt, ∀ i : Fin n, L.eval i v = 0) :
    3 + ∑ v ∈ L.V.filter (fun v => 4 ≤ (L.through v).card), ((L.through v).card - 3) ≤
      (L.V.filter (fun v => (L.through v).card = 2)).card := by
  have heuler : L.V.card + L.Cells.card = L.E_aff + 1 := card_V_add_card_Cells n L
  have hcones_card : L.Cones.card = 2 * n := card_Cones n L (by omega)
  have hcones_sub : L.Cones ⊆ L.Cells := L.Cones_subset_Cells
  have hseg_card : L.Seg.card + 2 * n = L.E_aff := L.card_Seg_add_two_mul hn
  have hsum_deg : ∑ σ ∈ L.Cells, L.deg σ = 2 * L.Seg.card := L.sum_deg_eq_two_mul_Seg
  have hsplit_deg : ∑ σ ∈ L.Cells, L.deg σ =
      ∑ σ ∈ L.Cells \ L.Cones, L.deg σ + ∑ σ ∈ L.Cones, L.deg σ := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hcones_sub]
  have hnoncone_lb : 3 * (L.Cells \ L.Cones).card ≤ ∑ σ ∈ L.Cells \ L.Cones, L.deg σ := by
    calc
      3 * (L.Cells \ L.Cones).card = ∑ _σ ∈ L.Cells \ L.Cones, 3 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ σ ∈ L.Cells \ L.Cones, L.deg σ := by
        refine Finset.sum_le_sum (fun σ hσ => ?_)
        exact L.deg_ge_three_of_not_cone hn (Finset.mem_sdiff.mp hσ).1 (Finset.mem_sdiff.mp hσ).2
  have hcone_flip : ∑ σ ∈ L.Cones, L.deg (fun i => !(σ i)) = ∑ σ ∈ L.Cones, L.deg σ := by
    refine Finset.sum_bij (fun σ _ => fun i => !(σ i)) ?_ ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, -d, fun i => ?_⟩
      rw [sgn_not, dot2_neg_right, neg_mul_neg]; exact hd i
    · intro σ1 _ σ2 _ h
      funext i
      have := congrFun h i
      simpa using this
    · intro σ hσ
      refine ⟨fun i => !(σ i), ?_, by funext i; simp⟩
      obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, -d, fun i => ?_⟩
      rw [sgn_not, dot2_neg_right, neg_mul_neg]; exact hd i
    · intro _ _; rfl
  have hcone_lb : 2 * n ≤ 2 * ∑ σ ∈ L.Cones, L.deg σ := by
    calc
      2 * n = L.Cones.card := hcones_card.symm
      _ = ∑ _σ ∈ L.Cones, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ σ ∈ L.Cones, (L.deg σ + L.deg (fun i => !(σ i))) :=
        Finset.sum_le_sum (fun σ hσ => L.deg_add_deg_flip_ge_one hn hnc hσ)
      _ = ∑ σ ∈ L.Cones, L.deg σ + ∑ σ ∈ L.Cones, L.deg (fun i => !(σ i)) :=
        Finset.sum_add_distrib
      _ = 2 * ∑ σ ∈ L.Cones, L.deg σ := by rw [hcone_flip]; omega
  have hsdiff_card : (L.Cells \ L.Cones).card + L.Cones.card = L.Cells.card :=
    Finset.card_sdiff_add_card_eq_card hcones_sub
  have hmain : 3 + ∑ v ∈ L.V, (L.through v).card ≤ 3 * L.V.card := by
    dsimp [E_aff] at heuler hseg_card
    omega
  -- Split V into V2 (deg = 2), V3 (deg = 3), V4 (deg >= 4)
  let V2 := L.V.filter (fun v => (L.through v).card = 2)
  let V3 := L.V.filter (fun v => (L.through v).card = 3)
  let V4 := L.V.filter (fun v => 4 ≤ (L.through v).card)
  have hV_ge2 : ∀ v ∈ L.V, 2 ≤ (L.through v).card := fun v hv => (L.mem_V_iff v).mp hv
  have hdisj23 : Disjoint V2 V3 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj23_4 : Disjoint (V2 ∪ V3) V4 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have h4 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h
    · have := (Finset.mem_filter.mp h).2; omega
    · have := (Finset.mem_filter.mp h).2; omega
  have hV_union : (V2 ∪ V3) ∪ V4 = L.V := by
    ext v
    simp only [V2, V3, V4, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hv
      have h2 := hV_ge2 v hv
      by_cases hEq2 : (L.through v).card = 2
      · left; left; exact ⟨hv, hEq2⟩
      · by_cases hEq3 : (L.through v).card = 3
        · left; right; exact ⟨hv, hEq3⟩
        · right; exact ⟨hv, by omega⟩
  have hcard_split : L.V.card = V2.card + V3.card + V4.card := by
    rw [← hV_union, Finset.card_union_of_disjoint hdisj23_4, Finset.card_union_of_disjoint hdisj23]
  have hsum_split : ∑ v ∈ L.V, (L.through v).card =
      2 * V2.card + 3 * V3.card + (∑ v ∈ V4, ((L.through v).card - 3)) + 3 * V4.card := by
    rw [← hV_union, Finset.sum_union hdisj23_4, Finset.sum_union hdisj23]
    have h2 : ∑ v ∈ V2, (L.through v).card = 2 * V2.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ v ∈ V3, (L.through v).card = 3 * V3.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have h4 : ∑ v ∈ V4, (L.through v).card =
        (∑ v ∈ V4, ((L.through v).card - 3)) + 3 * V4.card := by
      have hr : ∑ v ∈ V4, (L.through v).card = ∑ v ∈ V4, (((L.through v).card - 3) + 3) := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        have := (Finset.mem_filter.mp hv).2; omega
      rw [hr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  change 3 + ∑ v ∈ V4, ((L.through v).card - 3) ≤ V2.card
  omega

end LineArr

lemma card_ge_two_of_not_collinear {A : Finset Pt}
    (hnc : ¬ Collinear ℝ (A : Set Pt)) : 2 ≤ A.card := by
  by_contra hlt
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : A.card ≤ 1) with h0 | h1
  · have hA : A = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨0, 0, fun p hp => ?_⟩
    simp [hA] at hp
  · obtain ⟨p0, hA⟩ := Finset.card_eq_one.mp h1
    refine ⟨p0, 0, fun p hp => ?_⟩
    have hp_eq : p = p0 := by simpa [hA] using hp
    exact ⟨0, by simp [hp_eq]⟩

lemma quadratic_roots_finite {c0 c1 c2 : ℝ} (hne : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) :
    {t : ℝ | c0 + c1 * t + c2 * t ^ 2 = 0}.Finite := by
  by_cases h2 : c2 = 0
  · by_cases h1 : c1 = 0
    · have h0 : c0 ≠ 0 := by rcases hne with h | h | h <;> tauto
      have hempty : {t : ℝ | c0 + c1 * t + c2 * t ^ 2 = 0} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [h1, h2]; simpa using h0
      rw [hempty]; exact Set.finite_empty
    · have hsub : {t : ℝ | c0 + c1 * t + c2 * t ^ 2 = 0} ⊆ {-c0 / c1} := by
        intro t ht
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at ht ⊢
        rw [h2] at ht
        rw [eq_div_iff h1]; linarith
      exact (Set.finite_singleton _).subset hsub
  · by_cases hempty : {t : ℝ | c0 + c1 * t + c2 * t ^ 2 = 0} = ∅
    · rw [hempty]; exact Set.finite_empty
    · obtain ⟨t1, ht1⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      have hsub : {t : ℝ | c0 + c1 * t + c2 * t ^ 2 = 0} ⊆ {t1, -(c1 / c2 + t1)} := by
        intro t ht
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ht1 ⊢
        by_cases heq : t = t1
        · left; exact heq
        · right
          have hdiff : (t - t1) * (c1 + c2 * (t + t1)) = 0 := by linear_combination ht - ht1
          have hlin : c1 + c2 * (t + t1) = 0 :=
            (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr heq)
          have hdiv : c1 / c2 + t1 = -t := by
            rw [div_add' _ _ _ h2, div_eq_iff h2]; linarith
          linarith
      exact ((Set.finite_singleton _).insert t1).subset hsub

lemma exists_dual_param {n : ℕ} (P : Fin n → Pt) (hinj : Function.Injective P) :
    ∃ t : ℝ, ∀ i j : Fin n, i ≠ j →
      (P i).2 - (P j).2 + t * ((P j).1 - (P i).1) +
        t ^ 2 * ((P i).1 * (P j).2 - (P i).2 * (P j).1) ≠ 0 := by
  let bad : Set ℝ :=
    ⋃ p ∈ (Finset.univ.offDiag : Finset (Fin n × Fin n)),
      {t : ℝ | ((P p.1).2 - (P p.2).2) + ((P p.2).1 - (P p.1).1) * t +
        ((P p.1).1 * (P p.2).2 - (P p.1).2 * (P p.2).1) * t ^ 2 = 0}
  have hfin : bad.Finite := by
    apply Set.Finite.biUnion (Finset.finite_toSet _)
    rintro ⟨i, j⟩ hij
    have hne_ij : i ≠ j := (Finset.mem_offDiag.mp hij).2.2
    have hneP : P i ≠ P j := fun h => hne_ij (hinj h)
    have hne_coeff : ((P i).2 - (P j).2) ≠ 0 ∨ ((P j).1 - (P i).1) ≠ 0 ∨
        ((P i).1 * (P j).2 - (P i).2 * (P j).1) ≠ 0 := by
      by_contra h
      push Not at h
      exact hneP (Prod.ext (by linarith [h.2.1]) (by linarith [h.1]))
    exact quadratic_roots_finite hne_coeff
  obtain ⟨t, _, htBad⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  refine ⟨t, fun i j hne h0 => htBad ?_⟩
  refine Set.mem_biUnion (x := (i, j))
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hne⟩) ?_
  simp only [Set.mem_ofPred_eq]
  linarith

lemma line_eq_of_two_mem {p q p' q' : Pt} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, p', q']) (hq : q ∈ line[ℝ, p', q']) :
    line[ℝ, p, q] = line[ℝ, p', q'] := by
  obtain ⟨r1, hr1⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨r2, hr2⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have hr12 : r1 ≠ r2 := by
    intro h; subst h; exact hpq (hr1.symm.trans hr2)
  ext x
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨(1 - c) * r1 + c * r2, ?_⟩
    rw [← hr1, ← hr2]
    apply Prod.ext <;> simp [AffineMap.lineMap_apply] <;> ring
  · rintro ⟨r, rfl⟩
    refine ⟨(r - r1) / (r2 - r1), ?_⟩
    rw [← hr1, ← hr2]
    have hsub : r2 - r1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hr12)
    apply Prod.ext <;> simp [AffineMap.lineMap_apply] <;> field_simp [hsub] <;> ring

lemma mem_line_iff_eval_dual {n : ℕ} (P : Fin n → Pt) (t : ℝ)
    (L : LineArr n)
    (ha_eq : ∀ i : Fin n, L.a i = ((P i).2 - t * (P i).1, 1 - t ^ 2 * (P i).1))
    (hb_eq : ∀ i : Fin n, L.b i = -(P i).1)
    {i j : Fin n} (hij : i ≠ j) (hPij : P i ≠ P j) (v : Pt)
    (hvi : L.eval i v = 0) (hvj : L.eval j v = 0) (k : Fin n) :
    P k ∈ line[ℝ, P i, P j] ↔ L.eval k v = 0 := by
  let α : ℝ := 1 - t * v.1 - t ^ 2 * v.2
  let β : ℝ := v.1
  let γ : ℝ := v.2
  have hev_form : ∀ m : Fin n, L.eval m v = α * (P m).1 + β * (P m).2 + γ := by
    intro m
    dsimp [LineArr.eval, dot2, α, β, γ]
    rw [ha_eq m, hb_eq m]
    ring
  have hi0 : α * (P i).1 + β * (P i).2 + γ = 0 := by rw [← hev_form i]; exact hvi
  have hj0 : α * (P j).1 + β * (P j).2 + γ = 0 := by rw [← hev_form j]; exact hvj
  have hab_ne : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h
    push Not at h
    have hγ0 : γ = 0 := by rw [h.1, h.2] at hi0; linarith
    dsimp [α, β, γ] at h hγ0
    rw [h.2, hγ0] at h
    linarith [h.1]
  rw [hev_form k, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨c, hc⟩
    have hx : (P k).1 = (1 - c) * (P i).1 + c * (P j).1 := by
      have := congrArg Prod.fst hc; simp [AffineMap.lineMap_apply] at this; linarith
    have hy : (P k).2 = (1 - c) * (P i).2 + c * (P j).2 := by
      have := congrArg Prod.snd hc; simp [AffineMap.lineMap_apply] at this; linarith
    rw [hx, hy]
    linear_combination (1 - c) * hi0 + c * hj0
  · intro hk0
    have hdiff_k : α * ((P k).1 - (P i).1) + β * ((P k).2 - (P i).2) = 0 := by linarith
    have hdiff_j : α * ((P j).1 - (P i).1) + β * ((P j).2 - (P i).2) = 0 := by linarith
    have hdet : ((P k).1 - (P i).1) * ((P j).2 - (P i).2) -
        ((P k).2 - (P i).2) * ((P j).1 - (P i).1) = 0 := by
      rcases hab_ne with hα | hβ
      · have h1 : α * (((P k).1 - (P i).1) * ((P j).2 - (P i).2) -
            ((P k).2 - (P i).2) * ((P j).1 - (P i).1)) = 0 := by
          linear_combination ((P j).2 - (P i).2) * hdiff_k - ((P k).2 - (P i).2) * hdiff_j
        exact (mul_eq_zero.mp h1).resolve_left hα
      · have h1 : β * (((P k).1 - (P i).1) * ((P j).2 - (P i).2) -
            ((P k).2 - (P i).2) * ((P j).1 - (P i).1)) = 0 := by
          linear_combination ((P k).1 - (P i).1) * hdiff_j - ((P j).1 - (P i).1) * hdiff_k
        exact (mul_eq_zero.mp h1).resolve_left hβ
    have hdx_or_dy : (P j).1 - (P i).1 ≠ 0 ∨ (P j).2 - (P i).2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hPij (Prod.ext (by linarith [h.1]) (by linarith [h.2]))
    rcases hdx_or_dy with hdx | hdy
    · refine ⟨((P k).1 - (P i).1) / ((P j).1 - (P i).1), ?_⟩
      apply Prod.ext
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst,
          Prod.fst_sub, smul_eq_mul]
        rw [div_mul_cancel₀ _ hdx]; ring
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd,
          Prod.snd_sub, smul_eq_mul]
        field_simp [hdx]; linarith
    · refine ⟨((P k).2 - (P i).2) / ((P j).2 - (P i).2), ?_⟩
      apply Prod.ext
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst,
          Prod.fst_sub, smul_eq_mul]
        field_simp [hdy]; linarith
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd,
          Prod.snd_sub, smul_eq_mul]
        rw [div_mul_cancel₀ _ hdy]; ring

theorem melchior_main : OMA.R_Green69_green_69_R4.H1 := by
  intro A hnc Lset
  have hcard2 : 2 ≤ A.card := card_ge_two_of_not_collinear hnc
  let n : ℕ := A.card
  let eA : A ≃ Fin n := A.equivFin
  let P : Fin n → Pt := fun i => (eA.symm i).1
  have hP_mem : ∀ i : Fin n, P i ∈ A := fun i => (eA.symm i).2
  have hP_inj : Function.Injective P := by
    intro i j h
    exact eA.symm.injective (Subtype.ext h)
  have hA_eq_img : (Finset.univ : Finset (Fin n)).image P = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact hP_mem i
    · intro hx; exact ⟨eA ⟨x, hx⟩, by simp [P]⟩
  obtain ⟨t, ht⟩ := exists_dual_param P hP_inj
  let a : Fin n → Pt := fun i => ((P i).2 - t * (P i).1, 1 - t ^ 2 * (P i).1)
  let b : Fin n → ℝ := fun i => -(P i).1
  have hnonpar : ∀ i j : Fin n, i ≠ j → det2 (a i) (a j) ≠ 0 := by
    intro i j hij
    have hdet_eq : det2 (a i) (a j) =
        (P i).2 - (P j).2 + t * ((P j).1 - (P i).1) +
        t ^ 2 * ((P i).1 * (P j).2 - (P i).2 * (P j).1) := by
      dsimp [a, det2]; ring
    rw [hdet_eq]
    exact ht i j hij
  have ha_ne : ∀ i : Fin n, a i ≠ 0 := by
    intro i
    have hne : (Finset.univ.erase i : Finset (Fin n)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨j, hj⟩ := hne
    exact det2_ne_zero_left (hnonpar i j (Ne.symm (Finset.mem_erase.mp hj).1))
  let L : LineArr n := ⟨a, b, ha_ne, hnonpar⟩
  have hmem_iff : ∀ {i j : Fin n}, i ≠ j → ∀ (v : Pt), L.eval i v = 0 → L.eval j v = 0 →
      ∀ k : Fin n, P k ∈ line[ℝ, P i, P j] ↔ L.eval k v = 0 := by
    intro i j hij v hvi hvj k
    exact mem_line_iff_eval_dual P t L (fun _ => rfl) (fun _ => rfl) hij
      (fun h => hij (hP_inj h)) v hvi hvj k
  have hL_nc : ¬ ∃ v : Pt, ∀ i : Fin n, L.eval i v = 0 := by
    rintro ⟨v, hv⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    apply hnc
    have hsub : (A : Set Pt) ⊆ (line[ℝ, P i0, P i1] : Set Pt) := by
      intro x hx
      have hx' : x ∈ (Finset.univ : Finset (Fin n)).image P := by rw [hA_eq_img]; exact hx
      rcases Finset.mem_image.mp hx' with ⟨k, _, rfl⟩
      exact (hmem_iff hi01 v (hv i0) (hv i1) k).mpr (hv k)
    have hcol_line : Collinear ℝ (line[ℝ, P i0, P i1] : Set Pt) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨P i0, P i1 -ᵥ P i0, fun p hp => ?_⟩
      obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
      exact ⟨r, by simp [AffineMap.lineMap_apply]⟩
    exact hcol_line.subset hsub
  have hM := L.melchior_arr hcard2 hL_nc
  -- Build bijection Φ : L.V → Lset preserving incidence counts
  have hv_pair : ∀ v ∈ L.V, ∃ p : Fin n × Fin n,
      p.1 ≠ p.2 ∧ L.eval p.1 v = 0 ∧ L.eval p.2 v = 0 := by
    intro v hv
    have hcard : 2 ≤ (L.through v).card := (L.mem_V_iff v).mp hv
    obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (L.through v).card)
    exact ⟨(i, j), hne, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
  let Φ : Pt → AffineSubspace ℝ Pt := fun v =>
    if h : v ∈ L.V then
      let p := Classical.choose (hv_pair v h)
      line[ℝ, P p.1, P p.2]
    else ⊥
  have hΦ_mem_iff : ∀ v ∈ L.V, ∀ k : Fin n, P k ∈ Φ v ↔ L.eval k v = 0 := by
    intro v hv k
    dsimp [Φ]; rw [dif_pos hv]
    have hp := Classical.choose_spec (hv_pair v hv)
    exact hmem_iff hp.1 v hp.2.1 hp.2.2 k
  have hΦ_card : ∀ v ∈ L.V, (A.filter (fun x => x ∈ Φ v)).card = (L.through v).card := by
    intro v hv
    have himg : (L.through v).image P = A.filter (fun x => x ∈ Φ v) := by
      ext x
      simp only [LineArr.through, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk0, rfl⟩
        exact ⟨hP_mem k, (hΦ_mem_iff v hv k).mpr hk0⟩
      · rintro ⟨hxA, hxΦ⟩
        have hx' : x ∈ (Finset.univ : Finset (Fin n)).image P := by rw [hA_eq_img]; exact hxA
        rcases Finset.mem_image.mp hx' with ⟨k, _, rfl⟩
        exact ⟨k, (hΦ_mem_iff v hv k).mp hxΦ, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hP_inj]
  have hΦ_mem_Lset : ∀ v ∈ L.V, Φ v ∈ Lset := by
    intro v hv
    dsimp [Φ]; rw [dif_pos hv]
    have hp := Classical.choose_spec (hv_pair v hv)
    let p := Classical.choose (hv_pair v hv)
    refine Finset.mem_image.mpr ⟨(P p.1, P p.2), ?_, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hP_mem p.1, hP_mem p.2⟩, fun h => hp.1 (hP_inj h)⟩
  have hΦ_inj : Set.InjOn Φ (L.V : Set Pt) := by
    intro v1 hv1 v2 hv2 heq
    obtain ⟨⟨i, j⟩, hij, h1i, h1j⟩ := hv_pair v1 hv1
    have h2i : L.eval i v2 = 0 := (hΦ_mem_iff v2 hv2 i).mp (heq ▸ (hΦ_mem_iff v1 hv1 i).mpr h1i)
    have h2j : L.eval j v2 = 0 := (hΦ_mem_iff v2 hv2 j).mp (heq ▸ (hΦ_mem_iff v1 hv1 j).mpr h1j)
    have hdet : det2 (L.a i) (L.a j) ≠ 0 := L.nonpar i j hij
    have hv1_eq := eq_inter_of_dot2 hdet (sub_eq_zero.mp h1i) (sub_eq_zero.mp h1j)
    have hv2_eq := eq_inter_of_dot2 hdet (sub_eq_zero.mp h2i) (sub_eq_zero.mp h2j)
    exact hv1_eq.trans hv2_eq.symm
  have hΦ_surj : L.V.image Φ = Lset := by
    ext M
    constructor
    · intro hM
      rcases Finset.mem_image.mp hM with ⟨v, hv, rfl⟩
      exact hΦ_mem_Lset v hv
    · intro hM
      rcases Finset.mem_image.mp hM with ⟨⟨x, y⟩, hxy, rfl⟩
      have hxy_prod := (Finset.mem_filter.mp hxy).1
      have hxy_ne : x ≠ y := (Finset.mem_filter.mp hxy).2
      have hxA : x ∈ A := (Finset.mem_product.mp hxy_prod).1
      have hyA : y ∈ A := (Finset.mem_product.mp hxy_prod).2
      let i : Fin n := eA ⟨x, hxA⟩
      let j : Fin n := eA ⟨y, hyA⟩
      have hPi : P i = x := by simp [P, i]
      have hPj : P j = y := by simp [P, j]
      have hij : i ≠ j := fun h => hxy_ne (hPi.symm.trans (congrArg P h |>.trans hPj))
      let v := inter (L.a i) (L.b i) (L.a j) (L.b j)
      have hdet : det2 (L.a i) (L.a j) ≠ 0 := L.nonpar i j hij
      have hvi : L.eval i v = 0 := by dsimp [v, LineArr.eval]; rw [dot2_inter_left hdet, sub_self]
      have hvj : L.eval j v = 0 := by dsimp [v, LineArr.eval]; rw [dot2_inter_right hdet, sub_self]
      have hvV : v ∈ L.V := by
        refine Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, rfl⟩
      refine Finset.mem_image.mpr ⟨v, hvV, ?_⟩
      dsimp [Φ]; rw [dif_pos hvV]
      have hp := Classical.choose_spec (hv_pair v hvV)
      let p := Classical.choose (hv_pair v hvV)
      have h1 : P i ∈ line[ℝ, P p.1, P p.2] := (hmem_iff hp.1 v hp.2.1 hp.2.2 i).mpr hvi
      have h2 : P j ∈ line[ℝ, P p.1, P p.2] := (hmem_iff hp.1 v hp.2.1 hp.2.2 j).mpr hvj
      rw [hPi] at h1
      rw [hPj] at h2
      exact (line_eq_of_two_mem hxy_ne h1 h2).symm
  -- Transport sum and card along Φ
  have hsum_eq :
      ∑ L0 ∈ Lset.filter (fun L0 => 4 ≤ (A.filter (fun x => x ∈ L0)).card),
        ((A.filter (fun x => x ∈ L0)).card - 3) =
      ∑ v ∈ L.V.filter (fun v => 4 ≤ (L.through v).card), ((L.through v).card - 3) := by
    have hfilt : (L.V.filter (fun v => 4 ≤ (L.through v).card)).image Φ =
        Lset.filter (fun L0 => 4 ≤ (A.filter (fun x => x ∈ L0)).card) := by
      ext M
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨hvV, h4⟩, rfl⟩
        exact ⟨hΦ_mem_Lset v hvV, by rw [hΦ_card v hvV]; exact h4⟩
      · rintro ⟨hML, h4⟩
        have hMimg : M ∈ L.V.image Φ := by rw [hΦ_surj]; exact hML
        rcases Finset.mem_image.mp hMimg with ⟨v, hvV, rfl⟩
        exact ⟨v, ⟨hvV, by rw [← hΦ_card v hvV]; exact h4⟩, rfl⟩
    rw [← hfilt, Finset.sum_image (hΦ_inj.mono (Finset.filter_subset _ _))]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [hΦ_card v (Finset.mem_filter.mp hv).1]
  have hcard2_eq :
      (Lset.filter (fun L0 => (A.filter (fun x => x ∈ L0)).card = 2)).card =
      (L.V.filter (fun v => (L.through v).card = 2)).card := by
    have hfilt : (L.V.filter (fun v => (L.through v).card = 2)).image Φ =
        Lset.filter (fun L0 => (A.filter (fun x => x ∈ L0)).card = 2) := by
      ext M
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨hvV, h2⟩, rfl⟩
        exact ⟨hΦ_mem_Lset v hvV, by rw [hΦ_card v hvV]; exact h2⟩
      · rintro ⟨hML, h2⟩
        have hMimg : M ∈ L.V.image Φ := by rw [hΦ_surj]; exact hML
        rcases Finset.mem_image.mp hMimg with ⟨v, hvV, rfl⟩
        exact ⟨v, ⟨hvV, by rw [← hΦ_card v hvV]; exact h2⟩, rfl⟩
    rw [← hfilt, Finset.card_image_of_injOn (hΦ_inj.mono (Finset.filter_subset _ _))]
  rw [hsum_eq, hcard2_eq]
  exact hM

end

end MelchiorProof

theorem OMA.solution : OMA.R_Green69_green_69_R4.H1 :=
  MelchiorProof.melchior_main
