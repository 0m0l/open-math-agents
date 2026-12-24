import OMAStatements.S_mo_88864

-- Credit: @yuka30240
-- Source: https://mathoverflow.net/questions/88864
-- Disproof for the Cartesian graph metric. Along n = 2^h we construct
-- h^6 + 1 colors for all sufficiently large h at each fixed scale.
-- Independent random layers cover sparse binary trees of witnesses.
-- Paths missed by every layer then have uniformly bounded diameter.

namespace PowerCover
open Finset
structure Space (V : Type) where
  d : V → V → ℕ
  refl : ∀ x, d x x = 0
  eq : ∀ x y, d x y = 0 → x = y
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

variable {V : Type} (M : Space V)
def Space.power (n : ℕ) : Space (Fin n → V) where
  d x y := ∑ i, M.d (x i) (y i)
  refl x := by simp [M.refl]
  eq x y h := by
    funext i
    apply M.eq
    exact Nat.eq_zero_of_le_zero (h ▸ single_le_sum (f := fun j => M.d (x j) (y j)) (fun _ _ => Nat.zero_le _) (mem_univ i))
  sym x y := sum_congr rfl (fun _ _ => M.sym _ _)
  tri x y z := by rw [← sum_add_distrib]; exact sum_le_sum (fun _ _ => M.tri _ _ _)
end PowerCover

open Finset
namespace PowerCover
variable {V : Type}

theorem covers_ball (G : SimpleGraph V) (D : ℕ)
    (hd : ∀ v, (G.neighborSet v).encard ≤ D) (r : ℕ) (x : V) :
    ∃ t : Finset V, t.card ≤ (D+1)^r ∧ ∀ y, G.edist x y ≤ r → y ∈ t := by
  classical
  induction r generalizing x with
  | zero =>
    exact ⟨{x}, by simp, fun y hy => by
      have e : G.edist x y = 0 := le_bot_iff.mp (by simpa using hy)
      simp [SimpleGraph.edist_eq_zero_iff.mp e]⟩
  | succ r ih =>
    choose t tc tm using ih
    obtain ⟨hf,hc⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp (hd x)
    let u := insert x hf.toFinset
    refine ⟨u.biUnion t, ?_, ?_⟩
    · have hu : u.card ≤ D+1 := (card_insert_le _ _).trans (Nat.succ_le_succ (by
        rwa [← Set.ncard_eq_toFinset_card _ hf]))
      calc
        _ ≤ ∑ z ∈ u, (D+1)^r := card_biUnion_le.trans (sum_le_sum (fun z _ => tc z))
        _ = u.card * (D+1)^r := by simp
        _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hu
    · intro y hy
      have he := (lt_of_le_of_lt hy (ENat.natCast_lt_top _)).ne
      obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe (ENat.natCast_toNat he).symm
      have hl := ENat.toNat_le_of_le_natCast hy
      rw [← hp] at hl
      cases p with
      | nil => exact mem_biUnion.mpr ⟨x, mem_insert_self _ _, tm x x (by simp)⟩
      | cons e p =>
        refine mem_biUnion.mpr ⟨_, mem_insert_of_mem (hf.mem_toFinset.mpr e), tm _ _ ?_⟩
        exact SimpleGraph.edist_le p |>.trans (ENat.natCast_le_natCast.mpr (by simpa using hl))

noncomputable def clip (m : ℕ) (t : ℕ∞) := (min t (m : ℕ∞)).toNat

theorem clip_coe (m : ℕ) (t : ℕ∞) : (clip m t : ℕ∞) = min t (m : ℕ∞) :=
  ENat.natCast_toNat (lt_of_le_of_lt (min_le_right _ _) (ENat.natCast_lt_top _)).ne

theorem clip_le (m : ℕ) (t : ℕ∞) : (clip m t : ℕ∞) ≤ t := by rw [clip_coe]; exact min_le_left _ _

theorem clip_tri {a b c : ℕ∞} (m : ℕ) (h : a ≤ b+c) : clip m a ≤ clip m b + clip m c := by
  rw [← ENat.natCast_le_natCast, Nat.cast_add, clip_coe, clip_coe, clip_coe]
  rcases le_total b (m : ℕ∞) with hb | hb
  · rw [min_eq_left hb]
    rcases le_total c (m : ℕ∞) with hc | hc
    · rw [min_eq_left hc]; exact (min_le_left _ _).trans h
    · rw [min_eq_right hc]; exact (min_le_right _ _).trans (le_add_self)
  · rw [min_eq_right hb]; exact (min_le_right _ _).trans (le_self_add)

noncomputable def graphSpace (G : SimpleGraph V) (F : Finset V) : Space F where
  d x y := clip (F.card+1) (G.edist x.val y.val)
  refl x := by simp [clip]
  eq x y h := by
    have e := clip_coe (F.card+1) (G.edist x.val y.val)
    rw [h, Nat.cast_zero] at e
    apply Subtype.ext
    apply SimpleGraph.edist_eq_zero_iff.mp
    rcases min_choice (G.edist x.val y.val) ((F.card+1 : ℕ) : ℕ∞) with h' | h'
    · exact (e.trans h').symm
    · exact False.elim (by exact (Nat.succ_ne_zero F.card) (ENat.natCast_le_natCast.mp (e.trans h').symm.le |> Nat.eq_zero_of_le_zero))
  sym x y := by rw [SimpleGraph.edist_comm]
  tri x y z := clip_tri _ SimpleGraph.edist_triangle

theorem graph_card (G : SimpleGraph V) (D : ℕ) (hD : 0 < D) (hd : ∀ v, (G.neighborSet v).encard ≤ D)
    (F : Finset V) (x : F) (r : ℕ) :
    (univ.filter fun y => (graphSpace G F).d x y ≤ r).card ≤ (D+1)^r := by
  classical
  by_cases hr : F.card+1 ≤ r
  ·
    have hp : r < (D+1)^r := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)
    exact (card_filter_le _ _).trans (by simp; omega)
  obtain ⟨t,tc,tm⟩ := covers_ball G D hd r x
  refine le_trans (card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ e => Subtype.ext e)) tc
  intro y hy
  apply tm
  have h := (mem_filter.mp hy).2
  change clip _ _ ≤ r at h
  rw [← ENat.natCast_le_natCast, clip_coe, min_le_iff] at h
  exact h.resolve_right (fun e => hr (ENat.natCast_le_natCast.mp e))
end PowerCover

namespace PowerCover
open Finset
variable {V : Type} [Fintype V] (M : Space V)
def Space.Growth (C : ℕ) : Prop :=
  ∀ x r, (univ.filter fun y => M.d x y ≤ r).card ≤ C^r

noncomputable def Space.Z (q : ℝ) (x : V) := ∑ y, q^M.d x y
variable {M} {C : ℕ} {q : ℝ}
theorem zone (hq : 0 ≤ q) (x : V) : 1 ≤ M.Z q x := by
  have h := single_le_sum (s := univ) (f := fun y => q ^ M.d x y)
    (fun _ _ => pow_nonneg hq _) (mem_univ x)
  rwa [M.refl, pow_zero] at h

theorem zbound (g : M.Growth C) (hq : 0 ≤ q) (hC : C * q ≤ 1/2) (x : V) :
    M.Z q x ≤ 2 := by
  let N := univ.sup (M.d x) + 1
  have f : ∀ y ∈ univ, M.d x y ∈ range N := fun y hy =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := M.d x) hy))
  have bd (n : ℕ) : ∑ i ∈ range n, (1/2:ℝ)^i ≤ 2 - 2*(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; linarith
  unfold Space.Z
  rw [← sum_fiberwise_of_maps_to f]
  refine le_trans (b := ∑ i ∈ range N, (1/2:ℝ)^i) (sum_le_sum ?_) (by
    exact (bd N).trans (sub_le_self _ (by positivity)))
  intro i _
  have hcard : (univ.filter fun y => M.d x y = i).card ≤ C^i :=
    (card_le_card (fun y hy => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hy).2).le⟩)).trans (g x i)
  calc
    _ = ∑ _y ∈ univ.filter (fun y => M.d x y = i), q^i :=
      sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])
    _ = ((univ.filter fun y => M.d x y = i).card:ℝ) * q^i := by simp
    _ ≤ (C:ℝ)^i * q^i := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hC i

theorem zpower (M : Space V) (q : ℝ) {n : ℕ} (x : Fin n → V) :
    (M.power n).Z q x = ∏ i, M.Z q (x i) := by
  unfold Space.Z
  simp only [Space.power, ← prod_pow_eq_pow_sum]
  exact (Fintype.prod_sum (fun i y => q ^ M.d (x i) y)).symm

theorem zgrow (g : M.Growth C) (hq : 0 ≤ q) (hC : C * q ≤ 1/2)
    {n : ℕ} (x : Fin n → V) : (M.power n).Z q x ≤ 2^n := by
  rw [zpower]
  simpa using prod_le_prod (s := univ) (f := fun i => M.Z q (x i))
    (g := fun _ => (2:ℝ)) (fun i _ => zero_le_one.trans (zone hq _))
    (fun i _ => zbound g hq hC _)

theorem zsmall (g : M.Growth C) (hq : 0 ≤ q) (hC : C * q ≤ 1/2) (n : ℕ) (x : V) :
    M.Z (q/(n+1:ℝ)) x ≤ Real.exp (2/(n+1:ℝ)) := by
  classical
  have bound (y : V) :
      (q/(n+1:ℝ))^M.d x y ≤ q^M.d x y / (n+1:ℝ) + if x = y then 1 else 0 := by
    split_ifs with e
    · subst y; rw [M.refl, pow_zero, pow_zero]; exact le_add_of_nonneg_left (by positivity)
    · rw [div_pow, add_zero]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_self_pow₀ (by simp) (fun h => e (M.eq _ _ h)))
  calc
    _ ≤ ∑ y, (q^M.d x y / (n+1:ℝ) + if x = y then 1 else 0) :=
      sum_le_sum (fun y _ => bound y)
    _ = M.Z q x / (n+1:ℝ) + 1 := by rw [sum_add_distrib, ← sum_div]; simp [Space.Z]
    _ ≤ _ := (add_le_add_left (div_le_div_of_nonneg_right (zbound g hq hC x)
      (by positivity : 0 ≤ (n+1:ℝ))) _).trans (Real.add_one_le_exp _)

theorem power_growth (g : M.Growth C) (B n : ℕ) (hB : 0 < B)
    (hC : (C:ℝ) * (B:ℝ)⁻¹ ≤ 1/2) :
    (M.power n).Growth (16 * (B*(n+1))) := by
  intro x r
  by_cases hr : r = 0
  · subst r
    have h := (M.power n).eq x
    classical
    rw [pow_zero]
    exact card_le_one.mpr (fun a ha b hb =>
      (h a (Nat.eq_zero_of_le_zero (mem_filter.mp ha).2)).symm.trans
      (h b (Nat.eq_zero_of_le_zero (mem_filter.mp hb).2)))
  let t := (B:ℝ)*(n+1:ℝ)
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hB) (by simp)
  have hz : (M.power n).Z t⁻¹ x ≤ 16 := by
    rw [zpower]
    have e : t⁻¹ = (B:ℝ)⁻¹/(n+1:ℝ) := by simp [t, div_eq_mul_inv, mul_comm]
    rw [e]
    calc
      _ ≤ ∏ _i : Fin n, Real.exp (2/(n+1:ℝ)) :=
        prod_le_prod (fun _ _ => zero_le_one.trans (zone (by positivity) _))
          (fun i _ => zsmall g (by positivity) hC n _)
      _ = Real.exp (n * (2/(n+1:ℝ))) := by rw [← Real.exp_sum]; simp
      _ ≤ Real.exp (2:ℝ) := Real.exp_le_exp.mpr (by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)
      _ ≤ 16 := by
        have h : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
  let s := univ.filter (fun y => (M.power n).d x y ≤ r)
  have hcard : (s.card:ℝ) * (t⁻¹)^r ≤ 16 := by
    calc
      _ = ∑ _y ∈ s, (t⁻¹)^r := by simp
      _ ≤ ∑ y ∈ s, (t⁻¹)^((M.power n).d x y) := sum_le_sum (fun y hy =>
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) (mem_filter.mp hy).2)
      _ ≤ _ := (sum_le_univ_sum_of_nonneg (fun _ => by positivity)).trans hz
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hcard
  have hc : (s.card:ℝ) ≤ (16 * t)^r := by
    rw [mul_pow]
    exact hcard.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hr) (by positivity))
  unfold t at hc
  exact_mod_cast hc
end PowerCover

namespace PowerCover
open Finset
variable {V : Type} [Fintype V] (M : Space V)
noncomputable def law (q : ℝ) (x y : V) := (q^4)^M.d x y / M.Z (q^4) x

variable {M} {q : ℝ} {C : ℕ}
theorem law_pos (hq : 0 < q) (x y : V) : 0 < law M q x y :=
  div_pos (by positivity) (lt_of_lt_of_le zero_lt_one (zone (by positivity) x))

theorem law_sum (hq : 0 < q) (x : V) : ∑ y, law M q x y = 1 := by
  unfold law
  rw [← sum_div]
  exact div_self (lt_of_lt_of_le zero_lt_one (zone (M := M) (q := q^4) (by positivity) x)).ne'

theorem law_up (hq : 0 < q) (x y : V) : law M q x y ≤ (q^4)^M.d x y :=
  div_le_self (by positivity) (zone (by positivity) x)

theorem law_prod (M : Space V) (q : ℝ) {n : ℕ} (x y : Fin n → V) :
    law (M.power n) q x y = ∏ i, law M q (x i) (y i) := by
  unfold law
  rw [zpower, prod_div_distrib, prod_pow_eq_pow_sum]
  rfl

theorem law_ratio (hq : 0 < q) (h1 : q ≤ 1) (x y z : V) {s : ℕ}
    (h : M.d x y ≤ s) : (q^4)^(2*s) * law M q x z ≤ law M q y z := by
  have hu : q^4 ≤ 1 := pow_le_one₀ hq.le h1
  have e (v w : V) (hw : M.d v w ≤ s) (u : V) :
      (q^4)^s * (q^4)^M.d v u ≤ (q^4)^M.d w u := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by positivity) hu ((M.tri w v u).trans
      (Nat.add_le_add_right ((M.sym w v).le.trans hw) _))
  have ez : (q^4)^s * M.Z (q^4) y ≤ M.Z (q^4) x := by
    unfold Space.Z
    rw [mul_sum]
    exact sum_le_sum (fun i _ => e y x ((M.sym _ _).le.trans h) i)
  have hp (v : V) : 0 < M.Z (q^4) v := zero_lt_one.trans_le (zone (by positivity) _)
  unfold law
  rw [← mul_div_assoc, div_le_div_iff₀ (hp _) (hp _), two_mul, pow_add]
  convert mul_le_mul (e x y h z) ez (by have := hp y; positivity) (by positivity) using 1
  ring

theorem law_affinity (hq : 0 < q) (hq8 : q ≤ 1/8)
    (g : M.Growth C) (hC : C * q ≤ 1/2) (v w : V) :
    ∑ u, Real.sqrt (law M q v u * law M q w u) ≤ (1/4:ℝ)^M.d v w := by
  by_cases e : v = w
  · subst w
    simp only [← sq, Real.sqrt_sq (law_pos hq _ _).le, M.refl, pow_zero, law_sum hq]
    exact le_rfl
  have hh : 1 ≤ M.d v w := Nat.one_le_iff_ne_zero.mpr (fun h => e (M.eq _ _ h))
  calc
    _ ≤ ∑ u, q^M.d v w * q^M.d v u := by
      apply sum_le_sum
      intro u _
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, (mul_le_mul (law_up hq v u) (law_up hq w u)
        (law_pos hq _ _).le (by positivity)).trans ?_⟩
      rw [← pow_add, ← pow_add, ← pow_mul, ← pow_mul]
      have h := M.tri v u w
      rw [M.sym u w] at h
      exact pow_le_pow_of_le_one hq.le (by linarith) (by omega)
    _ ≤ q^M.d v w * 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (zbound g hq.le hC v) (by positivity)
    _ ≤ (q*2)^M.d v w := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _

theorem law_overlap (hq : 0 < q) (hq8 : q ≤ 1/8)
    (g : M.Growth C) (hC : C * q ≤ 1/2) {n : ℕ} (x y : Fin n → V) :
    ∑ z, min (law (M.power n) q x z) (law (M.power n) q y z) ≤
      (1/4:ℝ)^((M.power n).d x y) := by
  calc
    _ ≤ ∑ z : Fin n → V, ∏ i, Real.sqrt (law M q (x i) (z i) * law M q (y i) (z i)) := by
      refine sum_le_sum (fun z _ => ?_)
      rw [← Real.sqrt_prod univ (fun i _ => mul_nonneg (law_pos (M := M) hq (x i) (z i)).le (law_pos (M := M) hq (y i) (z i)).le),
        prod_mul_distrib, ← law_prod, ← law_prod]
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min
        (law_pos hq _ _).le (law_pos hq _ _).le) (law_pos hq _ _).le
    _ = ∏ i, ∑ u, Real.sqrt (law M q (x i) u * law M q (y i) u) :=
      (Fintype.prod_sum (κ := fun _ : Fin n => V) (fun i u => Real.sqrt (law M q (x i) u * law M q (y i) u))).symm
    _ ≤ ∏ i, (1/4:ℝ)^M.d (x i) (y i) :=
      prod_le_prod (fun _ _ => by positivity) (fun i _ => law_affinity hq hq8 g hC _ _)
    _ = _ := prod_pow_eq_pow_sum _ _ _

theorem law_tail (hq : 0 < q) (hq8 : q ≤ 1/8)
    (g : M.Growth C) (hC : C * q ≤ 1/2) {n : ℕ} (hn : 0 < n) (x : Fin n → V) :
    (3:ℝ)/4 ≤ ∑ z, if (M.power n).d x z ≤ n then law (M.power n) q x z else 0 := by
  have l (z : Fin n → V) : law (M.power n) q x z ≤
      (if (M.power n).d x z ≤ n then law (M.power n) q x z else 0) +
      q^n * q^((M.power n).d x z) := by
    split_ifs with e
    · exact le_add_of_nonneg_right (by positivity)
    · rw [zero_add, ← pow_add]
      apply (law_up hq _ _).trans
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hq.le (by linarith) (by omega)
  have he := sum_le_sum (s := univ) (fun z _ => l z)
  rw [sum_add_distrib, ← mul_sum, law_sum hq] at he
  have hb : q^n * (M.power n).Z q x ≤ 1/4 := by
    apply (mul_le_mul_of_nonneg_left (zgrow g hq.le hC x) (pow_nonneg hq.le n)).trans
    rw [← mul_pow]
    exact (pow_le_pow_of_le_one (by positivity) (show q*2 ≤ 1 by linarith)
      (show 1 ≤ n from hn)).trans (by rw [pow_one]; linarith)
  unfold Space.Z at hb
  linarith
end PowerCover

open Finset
namespace PowerCover
variable {V : Type} [Fintype V] {N : ℕ}
noncomputable def picks (N : ℕ) (p : V → ℝ) : Finset (V × Fin N) :=
  univ.filter fun a => a.2.val < ⌊(N:ℝ) * p a.1⌋₊

theorem mem_picks (p : V → ℝ) (a : V × Fin N) :
    a ∈ picks N p ↔ a.2.val < ⌊(N:ℝ) * p a.1⌋₊ := by simp [picks]

theorem picks_mono {p u : V → ℝ} (h : ∀ y, p y ≤ u y) :
    picks N p ⊆ picks N u := by
  intro a ha
  exact (mem_picks _ _).mpr (((mem_picks _ _).mp ha).trans_le
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (h _) (by positivity))))

theorem picks_sum (N : ℕ) (p : V → ℝ) (h : ∀ y, p y ≤ 1) :
    ∑ _a ∈ picks N p, (N:ℝ)⁻¹ = ∑ y, (⌊(N:ℝ) * p y⌋₊:ℝ) / N := by
  unfold picks
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl (fun y _ => ?_)
  let r := ⌊(N:ℝ) * p y⌋₊
  have hr : r ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) (h y))
  have eq : (range N).filter (fun i => i < r) = range r := by
    ext i; simp; omega
  change (∑ i : Fin N, if i.val < r then (N:ℝ)⁻¹ else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then (N:ℝ)⁻¹ else 0), ← sum_filter, eq]
  simp [r, div_eq_mul_inv]

theorem picks_upper (hN : 0 < N) (p : V → ℝ) (h : ∀ y, 0 ≤ p y) (h' : ∀ y, p y ≤ 1) :
    ∑ _a ∈ picks N p, (N:ℝ)⁻¹ ≤ ∑ y, p y := by
  rw [picks_sum N p h']
  refine sum_le_sum (fun y _ => ?_)
  rw [div_le_iff₀ (by positivity), mul_comm (p y)]
  exact Nat.floor_le (mul_nonneg (by positivity) (h y))

theorem picks_lower (hN : 0 < N) (p : V → ℝ) (h : ∀ y, p y ≤ 1) :
    (∑ y, p y) - Fintype.card V / (N:ℝ) ≤ ∑ _a ∈ picks N p, (N:ℝ)⁻¹ := by
  rw [picks_sum N p h]
  have hh : ∑ _y : V, (1:ℝ) / N = Fintype.card V / (N:ℝ) := by simp [div_eq_mul_inv]
  rw [← hh, ← sum_sub_distrib]
  refine sum_le_sum (fun y _ => ?_)
  rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith [Nat.lt_floor_add_one ((N:ℝ) * p y)]

variable (M : Space V) (q : ℝ) (r : ℕ)
noncomputable def test (b : ℝ) (x : V) (z : V) :=
  if M.d x z ≤ r then b * law M q x z / 4 else 0

variable {M q r} {b : ℝ}
theorem test_bd (hq : 0 < q) (h1 : q ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) (r : ℕ) (x z : V) :
    0 ≤ test M q r b x z ∧ test M q r b x z ≤ law M q x z / 4 ∧ test M q r b x z ≤ 1 := by
  have hp := law_pos (M := M) hq x z
  have hm := (law_up (M := M) hq x z).trans (pow_le_one₀ (by positivity) (pow_le_one₀ hq.le h1))
  unfold test
  split_ifs
  · have := mul_le_of_le_one_left hp.le hb1
    exact ⟨by positivity, by linarith, by linarith⟩
  · exact ⟨le_rfl, by positivity, zero_le_one⟩

theorem test_close (hq : 0 < q) (h1 : q ≤ 1) {s : ℕ} {x y : V} (h : M.d x y ≤ s)
    (r N : ℕ) : picks N (test M q r ((q^4)^(2*s)) x) ⊆ picks N (test M q (r+s) 1 y) := by
  apply picks_mono
  intro z
  unfold test
  split_ifs with a b
  · rw [one_mul]; exact div_le_div_of_nonneg_right (law_ratio hq h1 _ _ _ h) (by norm_num)
  · have := M.tri y x z; rw [M.sym y x] at this; omega
  · have := law_pos (M := M) hq y z; positivity
  · exact le_rfl

theorem test_dist {a : V × Fin N} {x : V} (ha : a ∈ picks N (test M q r b x)) :
    M.d x a.1 ≤ r := by
  by_contra e
  simp [mem_picks, test, e] at ha

theorem wide_bd (hN : 0 < N) (hq : 0 < q) (h1 : q ≤ 1) (r : ℕ) (x : V) :
    (∑ _a ∈ picks N (test M q r 1 x), (N:ℝ)⁻¹) ≤ 1/4 := by
  have h := test_bd (M := M) hq h1 zero_lt_one le_rfl r x
  apply (picks_upper hN _ (fun y => (h y).1) (fun y => (h y).2.2)).trans
  calc
    _ ≤ ∑ y, law M q x y / 4 := sum_le_sum (fun y _ => (h y).2.1)
    _ = 1/4 := by rw [← sum_div, law_sum hq]

theorem nar_bd {C n : ℕ} (hn : 0 < n) (hq : 0 < q) (h8 : q ≤ 1/8)
    (g : M.Growth C) (hC : C * q ≤ 1/2) (hb : 0 < b) (hb1 : b ≤ 1)
    (hN : 0 < N) (big : (Fintype.card (Fin n → V) : ℝ) / N ≤ b/16)
    (x : Fin n → V) :
    b/8 ≤ ∑ _a ∈ picks N (test (M.power n) q n b x), (N:ℝ)⁻¹ := by
  have h := test_bd (M := M.power n) hq (by linarith) hb hb1 n x
  apply le_trans _ (picks_lower hN _ (fun y => (h y).2.2))
  have e : ∑ z, test (M.power n) q n b x z = b *
      (∑ z, if (M.power n).d x z ≤ n then law (M.power n) q x z else 0) / 4 := by
    rw [mul_sum, sum_div]
    exact sum_congr rfl (fun z _ => by simp [test, mul_ite, ite_div])
  rw [e]
  linarith [mul_le_mul_of_nonneg_left (law_tail hq h8 g hC hn x) hb.le]

theorem wide_overlap [DecidableEq V] {C n : ℕ} (hq : 0 < q) (h8 : q ≤ 1/8)
    (g : M.Growth C) (hC : C * q ≤ 1/2) (hN : 0 < N) (r : ℕ) (x y : Fin n → V) :
    (∑ a ∈ picks N (test (M.power n) q r 1 x),
      if a ∈ picks N (test (M.power n) q r 1 y) then (N:ℝ)⁻¹ else 0) ≤
      (1/4:ℝ)^((M.power n).d x y) := by
  let p := test (M.power n) q r 1
  let u := fun z => min (p x z) (p y z)
  have h (v z) : 0 ≤ p v z ∧ p v z ≤ law (M.power n) q v z ∧ p v z ≤ 1 := by
    obtain ⟨h₀,h₁,h₂⟩ := test_bd (M := M.power n) hq (by linarith) zero_lt_one le_rfl r v z
    exact ⟨h₀, by unfold p; linarith, h₂⟩
  rw [← sum_filter]
  have hsub : ((picks N (p x)).filter (fun a => a ∈ picks N (p y))) ⊆ picks N u := by
    intro a ha
    obtain ⟨hx, hy⟩ := mem_filter.mp ha
    rw [mem_picks] at hx hy ⊢
    unfold u
    rcases min_choice (p x a.1) (p y a.1) with e | e
    · rwa [e]
    · rwa [e]
  apply (sum_le_sum_of_subset_of_nonneg hsub (f := fun _ => (N:ℝ)⁻¹) (fun _ _ _ => by positivity)).trans
  apply (picks_upper hN u (fun z => le_min (h x z).1 (h y z).1)
    (fun z => (min_le_left _ _).trans (h x z).2.2)).trans
  exact (sum_le_sum (fun z _ => min_le_min (h x z).2.1 (h y z).2.1)).trans (law_overlap hq h8 g hC x y)

end PowerCover

open Finset
namespace PowerCover
variable {X : Type} (M : Space X)
def rad (s L h : ℕ) := (h+1)*2^h*L - 2*s

theorem rad_step {s L : ℕ} (hl : 2*s < L) (h : ℕ) :
    rad s L (h+1) = 2 * (rad s L h + s) + 2^(h+1)*L := by
  have h₁ : L ≤ (h+1)*2^h*L := Nat.le_mul_of_pos_left _ (by positivity)
  have h₂ : L ≤ (h+1+1)*2^(h+1)*L := Nat.le_mul_of_pos_left _ (by positivity)
  simp only [rad]
  have e : (h+1+1)*2^(h+1)*L = 2*((h+1)*2^h*L) + 2^(h+1)*L := by ring
  omega

def Route (s : ℕ) (P : X → Prop) (x y : X) : Prop :=
  ∃ (f : ℕ → X) (n : ℕ), f 0 = x ∧ f n = y ∧ (∀ i ≤ n, P (f i)) ∧
    ∀ i < n, M.d (f i) (f (i+1)) ≤ s

variable {M} {s L : ℕ} {P : X → Prop} {x y : X}

theorem Route.rev (p : Route M s P x y) : Route M s P y x := by
  obtain ⟨f,n,e,h,a,b⟩ := p
  refine ⟨fun i => f (n-i), n, by simpa, by simpa, fun i _ => a _ (by omega), ?_⟩
  intro i hi
  dsimp
  rw [M.sym, show n-i = n-(i+1)+1 by omega]
  exact b _ (by omega)

theorem Route.trim (p : Route M s P x y) (r : ℕ) (h : r ≤ M.d x y) :
    ∃ z, r ≤ M.d x z ∧ M.d x z ≤ r+s ∧
      Route M s (fun v => P v ∧ M.d x v ≤ r+s) x z := by
  classical
  obtain ⟨f,n,e,t,a,b⟩ := p
  have he : ∃ i, r ≤ M.d x (f i) := ⟨n, by rwa [t]⟩
  let k := Nat.find he
  have hk : k ≤ n := Nat.find_min' he (by rwa [t])
  have ha (i : ℕ) (hi : i ≤ k) : M.d x (f i) ≤ r+s := by
    cases i with
    | zero => simp [e, M.refl]
    | succ j =>
      have hj : ¬ r ≤ M.d x (f j) := Nat.find_min he (show j < k by omega)
      exact (M.tri _ (f j) _).trans (Nat.add_le_add (by omega) (b _ (by omega)))
  exact ⟨f k, Nat.find_spec he, ha _ le_rfl, f, k, e, rfl,
    fun i hi => ⟨a _ (hi.trans hk),ha _ hi⟩, fun i hi => b _ (by omega)⟩

def Spread (M : Space X) (L : ℕ) (S : Finset X) : Prop :=
  ∀ T ⊆ S, 2 ≤ T.card → ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ T.card * L ≤ M.d u v

theorem spread_union [DecidableEq X] {A B : Finset X}
    (ha : Spread M L A) (hb : Spread M L B)
    (h : ∀ u ∈ A, ∀ v ∈ B, u ≠ v ∧ (A.card+B.card)*L ≤ M.d u v) :
    Spread M L (A ∪ B) := by
  intro T sub ht
  by_cases ea : T ⊆ A
  · exact ha _ ea ht
  by_cases eb : T ⊆ B
  · exact hb _ eb ht
  obtain ⟨u,tu,hu⟩ := not_subset.mp eb
  obtain ⟨v,tv,hv⟩ := not_subset.mp ea
  obtain ⟨hne,hd⟩ := h u ((mem_union.mp (sub tu)).resolve_right hu) v
    ((mem_union.mp (sub tv)).resolve_left hv)
  exact ⟨u,tu,v,tv,hne,(Nat.mul_le_mul_right _ ((card_le_card sub).trans
    (card_union_le _ _))).trans hd⟩

variable [Fintype X] [DecidableEq X]

def cost (s L : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => rad s L (h+1) + s + 2 * cost s L h

noncomputable def trees (M : Space X) (s L : ℕ) : ℕ → X → Finset (Finset X)
  | 0, u => {{u}}
  | h+1, u =>
    (univ.filter (fun v => M.d u v ≤ rad s L (h+1)+s)).biUnion fun v =>
      ((trees M s L h u) ×ˢ (trees M s L h v)).image fun ab => ab.1 ∪ ab.2

theorem tree_count {Q : ℕ} (g : M.Growth Q) (s L h : ℕ) (x : X) :
    (trees M s L h x).card ≤ Q^(cost s L h) := by
  induction h generalizing x with
  | zero => simp [trees, cost]
  | succ h ih =>
    let U := univ.filter (fun y => M.d x y ≤ rad s L (h+1)+s)
    rw [trees]
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _y ∈ U, (Q^(cost s L h))^2 := by
        refine sum_le_sum (fun y _ => card_image_le.trans ?_)
        rw [card_product, sq]
        exact Nat.mul_le_mul (ih _) (ih _)
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul, cost, pow_add, mul_comm 2, pow_mul]
        exact Nat.mul_le_mul_right _ (g _ _)

theorem extract_tree (hl : 2*s < L) (h : ℕ) (p : Route M s P x y)
    (hy : rad s L h ≤ M.d x y) :
    ∃ S ∈ trees M s L h x, S.card = 2^h ∧ Spread M L S ∧
      ∀ u ∈ S, P u ∧ M.d x u ≤ rad s L h+s := by
  induction h generalizing x y P with
  | zero =>
    obtain ⟨f,n,e,_,hp,_⟩ := p
    refine ⟨{x}, by simp [trees], by simp, ?_, ?_⟩
    · intro T ht hc
      have := card_le_card ht
      simp at this
      omega
    · simp [M.refl, ← e, hp 0 (Nat.zero_le n)]
  | succ h ih =>
    obtain ⟨z,hz,zu,pz⟩ := p.trim _ hy
    have step := rad_step hl h
    obtain ⟨A,ha,ca,sa,pa⟩ := ih pz (by omega)
    obtain ⟨B,hb,cb,sb,pb⟩ := ih pz.rev (by rw [M.sym]; omega)
    have gap : ∀ u ∈ A, ∀ v ∈ B, u ≠ v ∧ (A.card+B.card)*L ≤ M.d u v := by
      intro u hu v hv
      have a := (pa u hu).2
      have b := (pb v hv).2
      have t := M.tri x u z
      have t' := M.tri u v z
      rw [M.sym v z] at t'
      have lb : 2^(h+1)*L ≤ M.d u v := by omega
      constructor
      · intro e; rw [e, M.refl] at lb
        have : 0 < L := by omega
        exact (Nat.not_lt_of_ge lb) (by positivity)
      · rwa [ca, cb, ← two_mul, mul_comm 2, ← pow_succ]
    refine ⟨A ∪ B, ?_, ?_, spread_union sa sb gap, ?_⟩
    · rw [trees]
      exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _,zu⟩,
        mem_image.mpr ⟨(A,B), mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
    · have dis : Disjoint A B := disjoint_left.mpr (fun u hu hv => (gap u hu u hv).1 rfl)
      rw [card_union_of_disjoint dis, ca, cb, pow_succ, mul_two]
    · intro u hu
      exact (mem_union.mp hu).elim (fun e => (pa u e).1) (fun e => (pb u e).1)
end PowerCover


namespace PowerCover
open Finset

namespace Coin
variable {A I : Type} [Fintype A] [DecidableEq A]

noncomputable def wt (p : A → ℝ) (x : A → Bool) : ℝ :=
  ∏ a, if x a then p a else 1 - p a

noncomputable def avg (p : A → ℝ) (f : (A → Bool) → ℝ) : ℝ :=
  ∑ x, wt p x * f x

noncomputable def yes (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

def Reads (f : (A → Bool) → ℝ) (s : Finset A) : Prop :=
  ∀ x y, (∀ a ∈ s, x a = y a) → f x = f y

variable (p : A → ℝ)

theorem norm_wt : (∑ x, wt p x) = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (fun a (b : Bool) => if b then p a else 1 - p a)]
  exact prod_eq_one fun a _ => by simp

theorem avg_const (r : ℝ) : avg p (fun _ => r) = r := by
  simp [avg, ← sum_mul, norm_wt]

theorem avg_sum (s : Finset I) (f : I → (A → Bool) → ℝ) :
    avg p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg p (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_sub (f g : (A → Bool) → ℝ) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by
  simp [avg, mul_sub, sum_sub_distrib]

theorem avg_scale (r : ℝ) (f : (A → Bool) → ℝ) :
    avg p (fun x => r * f x) = r * avg p f := by
  simp [avg, mul_sum, mul_left_comm]

theorem avg_mono (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) {f g : (A → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : avg p f ≤ avg p g := by
  apply sum_le_sum
  intro x _
  have hn : 0 ≤ wt p x := prod_nonneg fun a _ => by
    split
    · exact (hp a).1
    · exact sub_nonneg.mpr (hp a).2
  exact mul_le_mul_of_nonneg_left (h x) hn

theorem avg_nn (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) {f : (A → Bool) → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ avg p f := by
  rw [← avg_const p 0]
  exact avg_mono p hp h

theorem avg_pair {s t : Finset A} {f g : (A → Bool) → ℝ}
    (hf : Reads f s) (hg : Reads g t) (hd : Disjoint s t) :
    avg p (fun x => f x * g x) = avg p f * avg p g := by
  let mix := fun (x y : A → Bool) (a : A) => if a ∈ s then x a else y a
  let sw := fun z : (A → Bool) × (A → Bool) => (mix z.1 z.2, mix z.2 z.1)
  have inv : Function.Involutive sw := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext a <;> by_cases h : a ∈ s <;> simp [sw,mix,h]
  have ww (x y : A → Bool) : wt p x * wt p y = wt p (mix x y) * wt p (mix y x) := by
    unfold wt
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro a _
    by_cases ha : a ∈ s <;> simp [mix,ha,mul_comm]
  have h := Fintype.sum_equiv inv.toPerm
    (fun z => wt p z.1 * (f z.1 * g z.1) * wt p z.2)
    (fun z => wt p z.1 * f z.1 * (wt p z.2 * g z.2)) (by
      rintro ⟨x,y⟩
      change wt p x * (f x * g x) * wt p y =
        wt p (mix x y) * f (mix x y) * (wt p (mix y x) * g (mix y x))
      rw [hf x (mix x y) (fun a ha => by simp [mix,ha]),
          hg x (mix y x) (fun a ha => by simp [mix, disjoint_left.mp hd.symm ha])]
      linear_combination f (mix x y) * g (mix y x) * ww x y)
  simp only [Fintype.sum_prod_type, ← mul_sum, norm_wt, mul_one, ← sum_mul] at h
  exact h

theorem avg_prod [DecidableEq I] (r : Finset I) (f : I → (A → Bool) → ℝ)
    (s : I → Finset A) (h : ∀ i, Reads (f i) (s i))
    (hd : ∀ i j, i ≠ j → Disjoint (s i) (s j)) :
    avg p (fun x => ∏ i ∈ r, f i x) = ∏ i ∈ r, avg p (f i) := by
  induction r using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert i r hi ih =>
    simp only [prod_insert hi]
    rw [avg_pair p (h i) (t := r.biUnion s), ih]
    · intro x y hxy
      exact prod_congr rfl fun j hj => h j x y fun a ha => hxy a (mem_biUnion.mpr ⟨j,hj,ha⟩)
    · rw [disjoint_left]
      intro a ha hm
      obtain ⟨j,hj,haj⟩ := mem_biUnion.mp hm
      exact disjoint_left.mp (hd i j (by rintro rfl; contradiction)) ha haj

theorem avg_bit (a : A) : avg p (fun x => yes (x a = true)) = p a := by
  let f := fun b (v : Bool) =>
    (if v then p b else 1 - p b) * (if b = a then yes (v = true) else 1)
  have h (x : A → Bool) : (∏ b, f b (x b)) = wt p x * yes (x a = true) := by
    simp only [f, prod_mul_distrib,wt]
    simp
  have g := Fintype.prod_sum f
  simp_rw [h] at g
  rw [avg, ← g, prod_eq_single a]
  · simp [f,yes]
  · intro b _ hn
    simp [f,hn]
  · simp

end Coin
end PowerCover

namespace PowerCover.Coin
open Finset

variable {A W : Type} [Fintype A] [DecidableEq A]

theorem yes_nn (P : Prop) : 0 ≤ yes P := by
  unfold yes
  split <;> norm_num

theorem yes_sub (P : Prop) : yes (¬ P) = 1 - yes P := by
  by_cases h : P <;> simp [yes,h]

noncomputable def avoid (B : W → (A → Bool) → Prop) (s : Finset W) (x : A → Bool) :=
  yes (∀ i ∈ s, ¬ B i x)

lemma avoid_loss [DecidableEq W] (B : W → (A → Bool) → Prop) (s t r : Finset W)
    (st : s ⊆ t ∪ r) (x : A → Bool) :
    avoid B t x - ∑ j ∈ r, yes (B j x) * avoid B t x ≤ avoid B s x := by
  have nn (j : W) (_ : j ∈ r) : 0 ≤ yes (B j x) * avoid B t x :=
    mul_nonneg (yes_nn _) (yes_nn _)
  by_cases h : ∀ j ∈ r, ¬ B j x
  · apply le_trans (sub_le_self _ (sum_nonneg nn))
    by_cases ht : ∀ j ∈ t, ¬ B j x
    · have hs : ∀ j ∈ s, ¬ B j x := by
        intro j hj
        exact (mem_union.mp (st hj)).elim (ht j) (h j)
      simp only [avoid,yes,if_pos hs,if_pos ht,le_refl]
    simp only [avoid,yes, if_neg ht]
    split <;> norm_num
  push Not at h
  obtain ⟨j,hj,hb⟩ := h
  have hn := single_le_sum nn hj
  rw [show yes (B j x) = 1 by simp [yes,hb],one_mul] at hn
  exact le_trans (sub_nonpos.mpr hn) (yes_nn _)

theorem local_lemma [Fintype W] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (B : W → (A → Bool) → Prop) (scope : W → Finset A)
    (dep : ∀ i, Reads (fun x => yes (B i x)) (scope i))
    (near : W → Finset W) (d : ℕ) (hd : 0 < d)
    (degree : ∀ i, (near i).card ≤ d)
    (ind : ∀ i j, j ∉ near i → Disjoint (scope i) (scope j))
    (small : ∀ i, avg p (fun x => yes (B i x)) * (4 * d) ≤ 1) :
    ∃ x, ∀ i, ¬ B i x := by
  classical
  have pos : (1:ℝ) ≤ d := by exact_mod_cast hd
  have cond (s : Finset W) : ∀ i, i ∉ s →
      2 * (d : ℝ) * avg p (fun x => yes (B i x) * avoid B s x) ≤ avg p (avoid B s) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro i hi
      let t := s \ near i
      let r := s ∩ near i
      have sub : t ⊆ s := sdiff_subset
      have at0 : 0 ≤ avg p (avoid B t) := avg_nn p hp (fun _ => yes_nn _)
      have half : avg p (avoid B t) ≤ 2 * avg p (avoid B s) := by
        by_cases h : t = s
        · rw [← h]
          linarith
        have hlt : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨sub,h⟩
        have est := avg_mono p hp (avoid_loss B s t r (by
          change s ⊆ s \ near i ∪ s ∩ near i
          rw [sdiff_union_inter]))
        rw [avg_sub, avg_sum p r (fun j x => yes (B j x) * avoid B t x)] at est
        have bound : 2 * (d : ℝ) * (∑ j ∈ r, avg p (fun x => yes (B j x) * avoid B t x)) ≤
            d * avg p (avoid B t) := by
          rw [mul_sum]
          calc
            _ ≤ ∑ _j ∈ r, avg p (avoid B t) := by
              refine sum_le_sum fun j hj => ih t hlt j ?_
              exact fun hm => (mem_sdiff.mp hm).2 (mem_inter.mp hj).2
            _ ≤ _ := by
              rw [sum_const,nsmul_eq_mul]
              apply mul_le_mul_of_nonneg_right _ at0
              exact_mod_cast (card_le_card (inter_subset_right : r ⊆ near i)).trans (degree i)
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
        nlinarith [mul_le_mul_of_nonneg_left est (show (0:ℝ) ≤ d by positivity)]
      have rd : Reads (avoid B t) (t.biUnion scope) := by
        intro x y hxy
        have he (j : W) (hj : j ∈ t) : B j x ↔ B j y := by
          have h := dep j x y (fun a ha => hxy a (mem_biUnion.mpr ⟨j,hj,ha⟩))
          by_cases h1 : B j x <;> by_cases h2 : B j y <;> simp [yes,h1,h2] at *
        apply congrArg yes
        exact propext ⟨fun h j hj => mt (he j hj).mpr (h j hj),
          fun h j hj => mt (he j hj).mp (h j hj)⟩
      have dis : Disjoint (scope i) (t.biUnion scope) := by
        rw [disjoint_left]
        intro a ha h'
        obtain ⟨j,hj,haj⟩ := mem_biUnion.mp h'
        exact disjoint_left.mp (ind i j (mem_sdiff.mp hj).2) ha haj
      have cmp : avg p (fun x => yes (B i x) * avoid B s x) ≤
          avg p (fun x => yes (B i x) * avoid B t x) := by
        apply avg_mono p hp
        intro x
        apply mul_le_mul_of_nonneg_left _ (yes_nn _)
        by_cases h : ∀ j ∈ s, ¬ B j x
        · have ht : ∀ j ∈ t, ¬ B j x := fun j hj => h j (sub hj)
          simp only [avoid,yes,if_pos h,if_pos ht,le_refl]
        rw [show avoid B s x = 0 by simp [avoid,yes,h]]
        exact yes_nn _
      rw [avg_pair p (dep i) rd dis] at cmp
      apply le_trans (mul_le_mul_of_nonneg_left cmp (by positivity : (0:ℝ) ≤ 2 * d))
      nlinarith [mul_le_mul_of_nonneg_right (small i) at0]
  have posS (s : Finset W) : 0 < avg p (avoid B s) := by
    induction s using Finset.induction_on with
    | empty =>
      have eh : avoid B ∅ = fun _ => 1 := by funext x; simp [avoid,yes]
      rw [eh,avg_const]
      norm_num
    | @insert i s hi ih =>
      have lower := cond s i hi
      have hn := avg_nn p hp (f := fun x => yes (B i x) * avoid B s x)
        (fun x => mul_nonneg (yes_nn _) (yes_nn _))
      have he : avoid B (insert i s) = fun x => avoid B s x - yes (B i x) * avoid B s x := by
        funext x
        by_cases h : B i x
        · rw [show avoid B (insert i s) x = 0 by simp [avoid,yes,h], show yes (B i x) = 1 by simp [yes,h], one_mul, sub_self]
        rw [show yes (B i x) = 0 by simp [yes,h],zero_mul,sub_zero]
        simp only [avoid,forall_mem_insert,h,not_false_eq_true,true_and]
      rw [he, avg_sub]
      nlinarith
  by_contra h
  have z : avoid B univ = fun _ => 0 := by
    funext x
    have ha : ¬∀ i, ¬B i x := fun hh => h ⟨x,hh⟩
    simp [avoid,yes,ha]
  have h' := posS univ
  rw [z,avg_const] at h'
  exact (lt_irrefl _ h')

end PowerCover.Coin
namespace PowerCover
open Finset

def Hit {A : Type} (wide narrow : Finset A) (ω : A → Bool) : Prop :=
  ∃ a ∈ narrow, ω a = true ∧ ∀ b ∈ wide, ω b = true → b = a

namespace Coin
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

lemma hit_iff (u v : Finset A) (sub : v ⊆ u) (x y : A → Bool)
    (h : ∀ a ∈ u, x a = y a) : Hit u v x ↔ Hit u v y := by
  constructor
  · rintro ⟨a,ha,hx,k⟩
    exact ⟨a,ha,(h a (sub ha)).symm.trans hx,fun b hb hh => k b hb ((h b hb).trans hh)⟩
  · rintro ⟨a,ha,hx,k⟩
    exact ⟨a,ha,(h a (sub ha)).trans hx,fun b hb hh => k b hb ((h b hb).symm.trans hh)⟩

theorem private_bound (p : A → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (u v : Finset A) (sub : v ⊆ u) (β : ℝ)
    (hw : ∑ a ∈ u, p a ≤ 1/4) (hn : β/10 ≤ ∑ a ∈ v, p a) :
    avg p (fun x => Real.exp (-yes (Hit u v x))) ≤ Real.exp (-β/32) := by
  let B := fun a (x : A → Bool) => x a = true
  let f := fun a (x : A → Bool) => yes (B a x) * avoid B (u.erase a) x
  have aux (a : A) : 3/4 * p a ≤ avg p (f a) := by
    have hf : Reads (fun x => yes (B a x)) {a} := by
      intro x y h
      simp [B,h a (mem_singleton_self a)]
    have hg : Reads (avoid B (u.erase a)) (u.erase a) := by
      intro x y h
      apply congrArg yes
      exact propext (forall_congr' fun b => forall_congr' fun hb => by simp only [B,h b hb])
    have none : (3:ℝ)/4 ≤ avg p (avoid B (u.erase a)) := by
      have h := avg_mono p hp (avoid_loss B (u.erase a) ∅ (u.erase a) (by simp))
      have hb : avoid B ∅ = fun _ => 1 := by funext x; simp [avoid,yes]
      simp only [hb,mul_one] at h
      rw [avg_sub, avg_const, avg_sum p _ (fun b x => yes (B b x))] at h
      have h' : ∑ b ∈ u.erase a, p b ≤ ∑ b ∈ u, p b :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun b _ _ => (hp b).1)
      simp only [B, avg_bit] at h
      linarith
    unfold f
    rw [avg_pair p hf hg (by simp),show avg p (fun x => yes (B a x)) = p a from avg_bit p a,mul_comm]
    exact mul_le_mul_of_nonneg_left none (hp a).1
  have point (x : A → Bool) : (∑ a ∈ v, f a x) ≤ yes (Hit u v x) := by
    have iff (a : A) (ha : a ∈ v) (h : f a x ≠ 0) :
        B a x ∧ ∀ b ∈ u, B b x → b = a := by
      by_cases h1 : B a x
      · refine ⟨h1,fun b hb h2 => ?_⟩
        by_contra hba
        have h3 : ¬∀ k ∈ u.erase a, ¬B k x := fun hh =>
          hh b (mem_erase.mpr ⟨hba,hb⟩) h2
        simp only [f,avoid,yes,if_neg h3,mul_zero,ne_eq,not_true_eq_false] at h
      simp [f,yes,h1] at h
    by_cases h : Hit u v x
    · rw [show yes (Hit u v x) = 1 by simp [yes,h]]
      obtain ⟨a,ha,h1,h2⟩ := h
      rw [sum_eq_single a]
      · unfold f avoid yes
        split <;> split <;> norm_num
      · intro b hb hba
        exact by_contra fun hh => hba (h2 b (sub hb) (iff b hb hh).1)
      · exact fun hn => (hn ha).elim
    rw [sum_eq_zero]
    · exact yes_nn _
    intro a ha
    exact by_contra fun hh => h ⟨a,ha,(iff a ha hh).1,(iff a ha hh).2⟩
  have lower := avg_mono p hp point
  rw [avg_sum p v f] at lower
  have ll := sum_le_sum (s := v) (fun a _ => aux a)
  rw [← mul_sum] at ll
  have upper : avg p (fun x => Real.exp (-yes (Hit u v x))) ≤
      avg p (fun x => 1 - (1/2) * yes (Hit u v x)) := by
    apply avg_mono p hp
    intro x
    by_cases h : Hit u v x
    · rw [show yes (Hit u v x) = 1 by simp [yes,h],Real.exp_neg]
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp 1]
    simp [yes,h]
  rw [avg_sub,avg_const,avg_scale] at upper
  have b : 0 ≤ β ∨ β ≤ 0 := le_total _ _
  rcases b with h|h
  · linarith [Real.add_one_le_exp (-β/32)]
  · have hh : 0 ≤ avg p (fun x => yes (Hit u v x)) := avg_nn p hp fun _ => yes_nn _
    linarith [Real.add_one_le_exp (-β/32)]

end Coin
end PowerCover

namespace PowerCover.Coin
open Finset
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

def members (u : I → Finset A) (a : A) : Finset I := univ.filter fun i => a ∈ u i

def shared (u : I → Finset A) : Finset A :=
  univ.filter fun a => 2 ≤ (members u a).card

theorem shared_bound [Nonempty I] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (u : I → Finset A) (sep : I → I → ℕ) (β : ℝ) (hβ : 0 < β)
    (pairs : ∀ s : Finset I, 2 ≤ s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ s.card ≤ sep i j)
    (overlap : ∀ i j, i ≠ j →
      Real.exp (sep i j : ℝ) * (∑ a ∈ u i, if a ∈ u j then p a else 0)
      ≤ β / (1000 * (Fintype.card I : ℝ)^2)) :
    (∑ a ∈ shared u, p a * Real.exp ((members u a).card : ℝ)) ≤ β/1000 := by
  classical
  let f := fun a i j => if i ≠ j ∧ a ∈ u i ∧ a ∈ u j then
      Real.exp (sep i j : ℝ) * p a else 0
  have nn (a : A) (i j : I) : 0 ≤ f a i j := by
    unfold f
    split
    · exact mul_nonneg (Real.exp_pos _).le (hp a).1
    · exact le_rfl
  have sub (a : A) (ha : a ∈ shared u) :
      p a * Real.exp ((members u a).card : ℝ) ≤ ∑ i, ∑ j, f a i j := by
    obtain ⟨i,hi,j,hj,hij,hc⟩ := pairs (members u a) (mem_filter.mp ha).2
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj).2
    calc
      _ ≤ f a i j := by
        unfold f
        rw [if_pos ⟨hij,h1,h2⟩,mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by exact_mod_cast hc)) (hp a).1
      _ ≤ ∑ j, f a i j := single_le_sum (fun b _ => nn a i b) (mem_univ j)
      _ ≤ _ := single_le_sum (fun b _ => sum_nonneg fun c _ => nn a b c) (mem_univ i)
  have one (i j : I) :
      (∑ a, f a i j) ≤ β / (1000 * (Fintype.card I : ℝ)^2) := by
    by_cases h : i = j
    · simp [f,h]
      positivity
    refine le_trans (le_of_eq ?_) (overlap i j h)
    rw [mul_sum]
    symm
    apply sum_subset_zero_on_sdiff (subset_univ (u i))
    · intro a ha
      simp [f,(mem_sdiff.mp ha).2]
    intro a ha
    simp [f,h,ha]
  calc
    _ ≤ ∑ a ∈ shared u, ∑ i, ∑ j, f a i j := sum_le_sum sub
    _ ≤ ∑ a, ∑ i, ∑ j, f a i j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ =>
        sum_nonneg fun i _ => sum_nonneg fun j _ => nn a i j)
    _ ≤ ∑ _i : I, ∑ _j : I, β / (1000 * (Fintype.card I : ℝ)^2) := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun j _ => one i j
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      field_simp

theorem shared_avg (p : A → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (s : Finset A) (q : A → ℝ) :
    avg p (fun x => ∏ a ∈ s, Real.exp (q a * yes (x a = true))) ≤
      Real.exp (∑ a ∈ s, p a * Real.exp (q a)) := by
  have rd : ∀ a : A, Reads (fun x => Real.exp (q a * yes (x a = true))) {a} := by
    intro a x y h
    simp only [h a (mem_singleton_self _)]
  rw [avg_prod p s (fun a x => Real.exp (q a * yes (x a = true))) (fun a => {a}) rd
    (fun i j h => by simp [h]),Real.exp_sum]
  apply prod_le_prod (fun i _ => avg_nn p hp fun x => (Real.exp_pos _).le)
  intro a _
  have f : (fun x : A → Bool => Real.exp (q a * yes (x a = true))) =
      (fun x => 1 - (1-Real.exp (q a)) * yes (x a = true)) := by
    funext x
    by_cases h : x a = true <;> simp [yes,h]
  rw [f,avg_sub,avg_const,avg_scale,avg_bit]
  linarith [Real.add_one_le_exp (p a * Real.exp (q a)),(hp a).1]

end PowerCover.Coin
namespace PowerCover.Coin
open Finset
variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

lemma compensate (u v : I → Finset A) (x : A → Bool)
    (h : ∀ i, ¬Hit (u i) (v i) x) :
    (∑ i, yes (Hit (u i \ shared u) (v i \ shared u) x)) ≤
      ∑ a ∈ shared u, ((members u a).card : ℝ) * yes (x a = true) := by
  have ch (i : I) : yes (Hit (u i \ shared u) (v i \ shared u) x) ≤
      ∑ a ∈ shared u, (if a ∈ u i then (1:ℝ) else 0) * yes (x a = true) := by
    have nn (a : A) (_ : a ∈ shared u) :
        0 ≤ (if a ∈ u i then (1:ℝ) else 0) * yes (x a = true) :=
      mul_nonneg (by split <;> norm_num) (yes_nn _)
    by_cases hh : Hit (u i \ shared u) (v i \ shared u) x
    · rw [show yes _ = 1 by simp [yes,hh]]
      obtain ⟨a,ha,hx,k⟩ := hh
      have ex : ∃ b ∈ shared u, b ∈ u i ∧ x b = true := by
        by_contra! hn
        apply h i
        refine ⟨a,(mem_sdiff.mp ha).1,hx,fun b hb hbx => k b (mem_sdiff.mpr ⟨hb,?_⟩) hbx⟩
        intro hm
        have ht := hn b hm hb
        simp_all
      obtain ⟨b,hb,hu,hb'⟩ := ex
      simpa [hu,hb',yes] using single_le_sum nn hb
    simpa [yes,hh] using sum_nonneg nn
  have agg := sum_le_sum (s := univ) (fun i _ => ch i)
  simp_rw [sum_comm (s := univ) (t := shared u), ← sum_mul,sum_boole] at agg
  exact agg

theorem one_layer [Nonempty I] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (u v : I → Finset A) (sep : I → I → ℕ) (β : ℝ) (hβ : 0 < β)
    (sub : ∀ i, v i ⊆ u i)
    (wh : ∀ i, ∑ a ∈ u i, p a ≤ 1/4)
    (nh : ∀ i, β/8 ≤ ∑ a ∈ v i, p a)
    (pairs : ∀ s : Finset I, 2 ≤ s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ s.card ≤ sep i j)
    (overlap : ∀ i j, i ≠ j →
      Real.exp (sep i j : ℝ) * (∑ a ∈ u i, if a ∈ u j then p a else 0)
      ≤ β / (1000 * (Fintype.card I : ℝ)^2)) :
    avg p (fun x => yes (∀ i, ¬Hit (u i) (v i) x)) ≤
      Real.exp (-β * Fintype.card I / 64) := by
  classical
  let s := shared u
  let U := fun i => u i \ s
  let V := fun i => v i \ s
  let q := fun a => ((members u a).card : ℝ)
  let f := fun i x => Real.exp (-yes (Hit (U i) (V i) x))
  let g := fun (x : A → Bool) => ∏ a ∈ s, Real.exp (q a * yes (x a = true))
  have ub := shared_bound p hp u sep β hβ pairs overlap
  have su (i : I) : V i ⊆ U i := sdiff_subset_sdiff (sub i) (Subset.refl _)
  have pr (i : I) : avg p (f i) ≤ Real.exp (-β/32) := by
    apply private_bound p hp _ _ (su i)
    · exact le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun a _ _ => (hp a).1)) (wh i)
    have loss : ∑ a ∈ v i ∩ s, p a ≤ β / 1000 := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun a _ _ => (hp a).1)) ?_
      refine le_trans (sum_le_sum (s := s) ?_) ub
      intro a _
      apply le_mul_of_one_le_right (hp a).1
      exact Real.one_le_exp (by positivity)
    have split : (∑ a ∈ V i, p a) + ∑ a ∈ v i ∩ s, p a = ∑ a ∈ v i, p a := by
      rw [← sum_union (by exact disjoint_left.mpr fun a ha hb =>
        (mem_sdiff.mp ha).2 (mem_inter.mp hb).2 : Disjoint (V i) (v i ∩ s))]
      unfold V
      rw [sdiff_union_inter]
    linarith [nh i]
  have dis (i j : I) (h : i ≠ j) : Disjoint (U i) (U j) := by
    rw [disjoint_left]
    intro a hi hj
    apply (mem_sdiff.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, Finset.one_lt_card.mpr ⟨i,
      mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hi).1⟩,j,
      mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hj).1⟩,h⟩⟩
  have rd (i : I) : Reads (f i) (U i) := by
    intro x y h
    simp only [f,hit_iff _ _ (su i) x y h]
  have rf : Reads (fun x => ∏ i, f i x) (univ.biUnion U) := by
    intro x y h
    exact prod_congr rfl fun i hi => rd i x y fun a ha => h a (mem_biUnion.mpr ⟨i,hi,ha⟩)
  have rg : Reads g s := by
    intro x y h
    exact prod_congr rfl fun a ha => by simp only [h a ha]
  have dis' : Disjoint (univ.biUnion U) s := by
    rw [disjoint_left]
    intro a h ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp hi).2 ha
  have dom (x : A → Bool) : yes (∀ i, ¬Hit (u i) (v i) x) ≤ (∏ i, f i x) * g x := by
    unfold f g
    rw [← Real.exp_sum,← Real.exp_sum,← Real.exp_add,sum_neg_distrib]
    by_cases h : ∀ i, ¬Hit (u i) (v i) x
    · rw [show yes (∀ i, ¬Hit (u i) (v i) x) = 1 by simp only [yes,if_pos h]]
      apply Real.one_le_exp
      rw [add_comm,← sub_eq_add_neg]
      exact sub_nonneg.mpr (compensate u v x h)
    rw [show yes (∀ i, ¬Hit (u i) (v i) x) = 0 by simp only [yes,if_neg h]]
    exact (Real.exp_pos _).le
  have bd := avg_mono p hp dom
  rw [avg_pair p rf rg dis',avg_prod p univ f U rd dis] at bd
  refine le_trans bd ?_
  have pg : avg p g ≤ Real.exp (β/1000) :=
    le_trans (shared_avg p hp s q) (Real.exp_le_exp.mpr ub)
  have gn : 0 ≤ avg p g := avg_nn p hp fun x => prod_nonneg fun _ _ => (Real.exp_pos _).le
  have pf : (∏ i, avg p (f i)) ≤ ∏ _i : I, Real.exp (-β/32) :=
    prod_le_prod (fun i _ => avg_nn p hp fun x => (Real.exp_pos _).le) (fun i _ => pr i)
  refine le_trans (mul_le_mul pf pg gn (by positivity)) ?_
  rw [prod_const,card_univ,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have hI : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  nlinarith

end PowerCover.Coin

namespace PowerCover
open Finset

theorem Coin.multiple {A : Type} [Fintype A] [DecidableEq A]
    (size : A → ℝ) (K : ℕ) (bad : (A → Bool) → Prop) :
    avg (fun z : Fin K × A => size z.2)
      (fun x => yes (∀ k : Fin K, bad (fun a => x (k,a)))) =
      (avg size (fun x => yes (bad x)))^K := by
  have h (x : Fin K × A → Bool) :
      yes (∀ k : Fin K, bad (fun a => x (k,a))) =
        ∏ k : Fin K, yes (bad (fun a => x (k,a))) := by
    by_cases hh : ∀ k : Fin K, bad (fun a => x (k,a))
    · rw [show yes (∀ k : Fin K, bad (fun a => x (k,a))) = 1 by simp only [yes,if_pos hh]]
      exact (prod_eq_one (fun k _ => by simp only [yes,if_pos (hh k)])).symm
    rw [show yes (∀ k : Fin K, bad (fun a => x (k,a))) = 0 by simp only [yes,if_neg hh]]
    push Not at hh
    obtain ⟨k,hk⟩ := hh
    exact (prod_eq_zero (mem_univ k) (by simp [yes,hk])).symm
  have rhs : (avg size (fun x => yes (bad x)))^K =
      ∏ _k : Fin K, ∑ x, wt size x * yes (bad x) := by simp [avg]
  rw [rhs,Fintype.prod_sum (fun (_k : Fin K) x => wt size x * yes (bad x))]
  apply Fintype.sum_equiv (Equiv.curry (Fin K) A Bool)
  intro x
  simp only [h x,prod_mul_distrib]
  simp only [wt,Fintype.prod_prod_type]
  rfl

open Coin
theorem cover_layers {X A I W : Type} [Fintype A] [DecidableEq A] [Fintype I] [Fintype W] [Nonempty I]
    (wide narrow : X → Finset A) (size : A → ℝ) (leaf : W → I → X)
    (near : W → Finset W) (sep : W → I → I → ℕ)
    (β : ℝ) (K d : ℕ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hs : ∀ a, 0 ≤ size a ∧ size a ≤ 1)
    (sub : ∀ x, narrow x ⊆ wide x)
    (wh : ∀ x, ∑ a ∈ wide x, size a ≤ 1/4)
    (nh : ∀ x, β/8 ≤ ∑ a ∈ narrow x, size a)
    (pairs : ∀ w (s : Finset I), 2 ≤ s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ s.card ≤ sep w i j)
    (overlap : ∀ w i j, i ≠ j →
      Real.exp (sep w i j : ℝ) *
      (∑ a ∈ wide (leaf w i), if a ∈ wide (leaf w j) then size a else 0)
      ≤ β / (1000 * (Fintype.card I : ℝ)^2))
    (hd : 0 < d) (degree : ∀ w, (near w).card ≤ d)
    (ind : ∀ w v, v ∉ near w → ∀ i j, Disjoint (wide (leaf w i)) (wide (leaf v j)))
    (small : Real.exp (-β * Fintype.card I * K / 64) * (4 * d) ≤ 1) :
    ∃ f : Fin K → A → Bool, ∀ w, ∃ i k, Hit (wide (leaf w i)) (narrow (leaf w i)) (f k) := by
  classical
  have _h := hβ1
  let P := fun z : Fin K × A => size z.2
  let miss := fun w (x : A → Bool) => ∀ i, ¬Hit (wide (leaf w i)) (narrow (leaf w i)) x
  let bad := fun w (x : Fin K × A → Bool) => ∀ k, miss w (fun a => x (k,a))
  let scope := fun w => (univ : Finset (Fin K)) ×ˢ (univ.biUnion fun i => wide (leaf w i))
  have dep (w : W) : Reads (fun x => yes (bad w x)) (scope w) := by
    intro x y h
    apply congrArg yes
    apply propext
    exact forall_congr' fun k => forall_congr' fun i => not_congr
      (hit_iff _ _ (sub (leaf w i)) _ _ fun a ha => h (k,a)
        (mem_product.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨i,mem_univ _,ha⟩⟩))
  have dis (w v : W) (h : v ∉ near w) : Disjoint (scope w) (scope v) := by
    rw [disjoint_left]
    intro z hw hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_product.mp hw).2
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_product.mp hv).2
    exact disjoint_left.mp (ind w v h i j) hi hj
  have bd (w : W) : avg P (fun x => yes (bad w x)) * (4 * d) ≤ 1 := by
    have est : avg size (fun x => yes (miss w x)) ≤ Real.exp (-β * Fintype.card I / 64) :=
      one_layer size hs (fun i => wide (leaf w i)) (fun i => narrow (leaf w i))
        (sep w) β hβ (fun i => sub _) (fun i => wh _) (fun i => nh _) (pairs w) (overlap w)
    unfold P bad
    rw [multiple size K (miss w)]
    apply le_trans _ small
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show -β * (Fintype.card I : ℝ) * K / 64 = K * (-β * Fintype.card I / 64) by ring,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (avg_nn size hs fun _ => yes_nn _) est K
  obtain ⟨x,hx⟩ := local_lemma P (fun z => hs z.2) bad scope dep near d hd degree dis bd
  refine ⟨fun k a => x (k,a),fun w => ?_⟩
  have hh := hx w
  unfold bad miss at hh
  push Not at hh
  obtain ⟨k,i,h⟩ := hh
  exact ⟨i,k,h⟩

end PowerCover

open Finset
namespace PowerCover
variable {X : Type} [Fintype X] [DecidableEq X] (M : Space X) (s L h : ℕ)
def Valid (x : X) (S : Finset X) : Prop :=
  S ∈ trees M s L h x ∧ S.card = 2^h ∧ Spread M L S ∧
    ∀ u ∈ S, M.d x u ≤ rad s L h+s

noncomputable def events : Finset (X × Finset X) := by
  classical
  exact univ.filter fun w => Valid M s L h w.1 w.2

abbrev Event := ↥(events M s L h)
variable {M s L h}
theorem ev (w : Event M s L h) : Valid M s L h w.val.1 w.val.2 :=
  by classical exact (mem_filter.mp w.property).2

noncomputable def indexEv (w : Event M s L h) : Fin (2^h) ≃ ↥w.val.2 :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact (ev w).2.1)).symm

noncomputable def atEv (w : Event M s L h) (i : Fin (2^h)) : X := (indexEv w i).val

theorem atEv_mem (w : Event M s L h) (i : Fin (2^h)) :
    atEv w i ∈ w.val.2 := (indexEv w i).property

theorem atEv_close (w : Event M s L h) (i : Fin (2^h)) :
    M.d w.val.1 (atEv w i) ≤ rad s L h+s := (ev w).2.2.2 _ (atEv_mem w i)

noncomputable def apart (w : Event M s L h) (i j : Fin (2^h)) :=
  M.d (atEv w i) (atEv w j) / L

theorem apart_pair (hl : 0 < L) (w : Event M s L h) (T : Finset (Fin (2^h)))
    (hc : 2 ≤ T.card) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ T.card ≤ apart w i j := by
  have eq : (T.image (atEv w)).card = T.card := card_image_of_injective _ (by
    intro i j e
    exact (indexEv w).injective (Subtype.ext e))
  have hs : T.image (atEv w) ⊆ w.val.2 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact atEv_mem _ _
  obtain ⟨u,hu,v,hv,ne,dist⟩ := (ev w).2.2.1 _ hs (eq.symm ▸ hc)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  rw [eq] at dist
  exact ⟨i,hi,j,hj,fun e => ne (congrArg _ e),(Nat.le_div_iff_mul_le hl).mpr dist⟩

theorem apart_pos (hl : 0 < L) (w : Event M s L h) (i j : Fin (2^h)) (ne : i ≠ j) :
    1 ≤ apart w i j := by
  obtain ⟨a,ha,b,hb,hne,hab⟩ := apart_pair hl w {i,j} (by simp [ne])
  simp [ne] at hab
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    first | contradiction | exact le_trans (by decide : 1 ≤ 2) hab |
      (unfold apart at *; rw [M.sym]; exact le_trans (by decide : 1 ≤ 2) hab)

noncomputable def nbr (t : ℕ) (w : Event M s L h) : Finset (Event M s L h) :=
  univ.filter fun v => M.d w.val.1 v.val.1 ≤ t

theorem nbr_card {Q : ℕ} (g : M.Growth Q) (t : ℕ) (w : Event M s L h) :
    (nbr t w).card ≤ Q^(t + cost s L h) := by
  let U := univ.filter (fun x => M.d w.val.1 x ≤ t)
  let A := U.biUnion fun x => (trees M s L h x).image (fun S => (x,S))
  have sub : (nbr t w).card ≤ A.card := by
    apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ e => Subtype.ext e)
    intro v hv
    exact mem_biUnion.mpr ⟨v.val.1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,
      mem_image.mpr ⟨v.val.2,(ev v).1,rfl⟩⟩
  calc
    _ ≤ _ := sub
    _ ≤ ∑ _x ∈ U, Q^cost s L h := card_biUnion_le.trans
      (sum_le_sum (fun x _ => card_image_le.trans (tree_count g s L h x)))
    _ ≤ _ := by rw [sum_const, smul_eq_mul, pow_add]; exact Nat.mul_le_mul_right _ (g _ _)

theorem nbr_disj {N n : ℕ} {q : ℝ} (w v : Event M s L h)
    (out : v ∉ nbr (2*(rad s L h+s+(n+s))) w) (i j : Fin (2^h)) :
    Disjoint (picks N (test M q (n+s) 1 (atEv w i)))
      (picks N (test M q (n+s) 1 (atEv v j))) := by
  apply disjoint_left.mpr
  intro a ha hb
  apply out
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have hw := (M.tri _ _ _).trans (Nat.add_le_add (atEv_close w i) (test_dist ha))
  have hv := (M.tri _ _ _).trans (Nat.add_le_add (atEv_close v j) (test_dist hb))
  have t := M.tri w.val.1 a.1 v.val.1
  rw [M.sym a.1] at t
  omega

theorem decay_bound (hl : 0 < L) {β : ℝ} (hb1 : β ≤ 1)
    (decay : Real.exp 1 * (1/4:ℝ)^L ≤ β / (1000 * ((2^h:ℕ):ℝ)^2))
    (w : Event M s L h) (i j : Fin (2^h)) (hne : i ≠ j) :
    Real.exp (apart w i j : ℝ) * (1/4:ℝ)^M.d (atEv w i) (atEv w j)
      ≤ β / (1000 * (Fintype.card (Fin (2^h)):ℝ)^2) := by
  rw [Fintype.card_fin]
  have ha := apart_pos hl w i j hne
  have hb : Real.exp 1 * (1/4:ℝ)^L ≤ 1 := by
    apply decay.trans
    have e : (1:ℝ) ≤ ((2^h:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ (2:ℕ)^h by exact Nat.one_le_pow _ _ (by decide))
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc
    _ ≤ Real.exp (apart w i j : ℝ) * (1/4:ℝ)^(L * apart w i j) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.mul_div_le _ _)) (by positivity)
    _ = (Real.exp 1 * (1/4:ℝ)^L)^apart w i j := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one, pow_mul]
    _ ≤ _ := (pow_le_pow_of_le_one (by positivity) hb ha).trans (by simpa using decay)
end PowerCover

open Finset
namespace PowerCover
variable {X : Type} {M : Space X}
variable {s L h n K N : ℕ} {q : ℝ}
theorem layer_color [Fintype X] (hq : 0 < q) (h1 : q ≤ 1)
    (f : Fin K → X × Fin N → Bool)
    (s n : ℕ) :
    ∃ c : X → Fin (K+1),
      (∀ x, c x = Fin.last K →
        ∀ k, ¬ Hit (picks N (test M q (n+s) 1 x))
          (picks N (test M q n ((q^4)^(2*s)) x)) (f k)) ∧
      ∃ z : X → X, (∀ x, c x ≠ Fin.last K → M.d x (z x) ≤ n) ∧
        ∀ x y, c x ≠ Fin.last K → c x = c y → M.d x y ≤ s → z x = z y := by
  classical
  let W (x : X) := picks N (test M q (n+s) 1 x)
  let A (x : X) := picks N (test M q n ((q^4)^(2*s)) x)
  have a (x : X) : ∃ (i : Fin (K+1)) (z : X),
      (i = Fin.last K → ∀ k, ¬ Hit (W x) (A x) (f k)) ∧
      (i ≠ Fin.last K → ∃ k : Fin K, i = k.castSucc ∧
        ∃ v ∈ A x, z = v.1 ∧ f k v = true ∧ ∀ u ∈ W x, f k u = true → u = v) := by
    by_cases e : ∃ k, Hit (W x) (A x) (f k)
    · obtain ⟨k,v,hv,hf,hu⟩ := e
      exact ⟨k.castSucc,v.1,fun eq => (Fin.castSucc_ne_last k eq).elim,
        fun _ => ⟨k,rfl,v,hv,rfl,hf,hu⟩⟩
    · exact ⟨Fin.last K,x,fun _ k h => e ⟨k,h⟩,fun hn => (hn rfl).elim⟩
  choose c z hc hz using a
  refine ⟨c,hc,z,?_,?_⟩
  · intro x e
    obtain ⟨_,_,v,hv,eq,_⟩ := hz x e
    rw [eq]
    exact test_dist hv
  · intro x y e eq d
    obtain ⟨k,hk,v,hv,ex,hf,_⟩ := hz x e
    obtain ⟨l,hl,u,_,ey,_,hu⟩ := hz y (eq ▸ e)
    have hkl : k = l := Fin.castSucc_injective _ (hk.symm.trans (eq.trans hl))
    subst l
    rw [ex,ey,hu v (test_close hq h1 d n N hv) hf]

theorem mono_route {m : ℕ} (p : Fin (m+1) ↪ X)
    (hp : ∀ i : Fin m, M.d (p i.castSucc) (p i.succ) ≤ s)
    (P : X → Prop) (hc : ∀ i, P (p i)) (i : Fin (m+1)) :
    Route M s P (p 0) (p i) := by
  let u (j : ℕ) : Fin (m+1) := ⟨min j m, by omega⟩
  refine ⟨fun j => p (u j), i.val, by simp [u], by simp [u,min_eq_left (Nat.le_of_lt_succ i.isLt)],
    fun j _ => hc _, ?_⟩
  intro j hj
  let t : Fin m := ⟨j,by omega⟩
  have h0 : u j = t.castSucc := Fin.ext (by simp [u,t]; omega)
  have h1 : u (j+1) = t.succ := Fin.ext (by simp [u,t]; omega)
  dsimp only
  rw [h0,h1]
  exact hp t

theorem bound_paths [Fintype X] [DecidableEq X] {Q : ℕ} (g : M.Growth Q) (hl : 2*s < L)
    (c : X → Fin (K+1)) (z : X → X)
    (hz : ∀ x, c x ≠ Fin.last K → M.d x (z x) ≤ n)
    (hz' : ∀ x y, c x ≠ Fin.last K → c x = c y → M.d x y ≤ s → z x = z y)
    (good : ∀ w : Event M s L h, ∃ i, c (atEv w i) ≠ Fin.last K)
    (m : ℕ) (p : Fin (m+1) ↪ X)
    (hp : ∀ i : Fin m, M.d (p i.castSucc) (p i.succ) ≤ s)
    (hc : ∀ i j, c (p i) = c (p j)) : m+1 ≤ Q^(2*n + rad s L h) := by
  have close (i : Fin (m+1)) : M.d (p 0) (p i) ≤ 2*n + rad s L h := by
    by_cases b : c (p 0) = Fin.last K
    · by_contra! hfar
      have path := mono_route p hp (fun u => c u = Fin.last K) (fun j => (hc j 0).trans b) i
      obtain ⟨S,hm,card,sp,all⟩ := extract_tree hl h path (by omega)
      let w : Event M s L h := ⟨(p 0,S), by
        classical
        exact mem_filter.mpr ⟨mem_univ _,hm,card,sp,fun u hu => (all u hu).2⟩⟩
      obtain ⟨j,hj⟩ := good w
      exact hj (all _ (atEv_mem w j)).1
    · have ne (j) : c (p j) ≠ Fin.last K := fun e => b ((hc 0 j).trans e)
      have same (j) : z (p 0) = z (p j) := by
        induction j using Fin.induction with
        | zero => rfl
        | succ j ih => exact ih.trans (hz' _ _ (ne _) (hc _ _) (hp j))
      have t := M.tri (p 0) (z (p 0)) (p i)
      have a := hz _ b
      have a' := hz _ (ne i)
      rw [← same i,M.sym] at a'
      omega
  have sub : univ.image p ⊆ univ.filter (fun y => M.d (p 0) y ≤ 2*n + rad s L h) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,close i⟩
  simpa [card_image_of_injective _ p.injective] using (card_le_card sub).trans (g _ _)
end PowerCover

namespace PowerCover
open Finset

theorem finite_cover {V : Type} [Fintype V] [DecidableEq V] (M : Space V)
    (C B s L h n K : ℕ) (g : M.Growth C)
    (hB : 0 < B) (h8 : (B:ℝ)⁻¹ ≤ 1/8) (hC : (C:ℝ) * (B:ℝ)⁻¹ ≤ 1/2)
    (hn : n = 2^h) (hl : 2*s < L)
    (β : ℝ) (hb : β = ((B:ℝ)⁻¹ ^ 4) ^ (2*s))
    (decay : Real.exp 1 * (1/4:ℝ)^L ≤ β / (1000 * (n:ℝ)^2))
    (Q : ℕ) (hq : Q = 16 * (B*(n+1)))
    (small : Real.exp (-β * n * K / 64) *
      (4 * ((Q^(2*(rad s L h+s+(n+s)) + cost s L h) : ℕ) : ℝ)) ≤ 1) :
    ∃ c : (Fin n → V) → Fin (K+1),
      ∀ (m : ℕ) (p : Fin (m+1) ↪ (Fin n → V)),
      (∀ i : Fin m, (M.power n).d (p i.castSucc) (p i.succ) ≤ s) →
      (∀ i j, c (p i) = c (p j)) → m+1 ≤ Q^(2*n + rad s L h) := by
  let q := (B:ℝ)⁻¹
  have hn0 : 0 < n := hn.symm ▸ (by positivity : 0 < 2^h)
  have hp : 0 < q := by unfold q; positivity
  have hq1 : q ≤ 1 := h8.trans (by norm_num)
  have hb0 : 0 < β := by rw [hb]; positivity
  have hb1 : β ≤ 1 := by
    rw [hb]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ hp.le hq1)
  have hg : (M.power n).Growth Q := hq.symm ▸ power_growth g B n hB hC
  have hQ : 0 < Q := by rw [hq]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (16 * (Fintype.card (Fin n → V):ℝ) / β)
  have hNr : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  have hN' : 0 < N := by exact_mod_cast hNr
  have big : (Fintype.card (Fin n → V):ℝ) / N ≤ β/16 := by
    rw [div_le_iff₀ hNr]
    rw [div_lt_iff₀ hb0] at hN
    nlinarith
  let A := (Fin n → V) × Fin N
  let W := Event (M.power n) s L h
  let wide := fun x => picks N (test (M.power n) q (n+s) 1 x)
  let narrow := fun x => picks N (test (M.power n) q n β x)
  let t := 2*(rad s L h+s+(n+s))
  have hL : 0 < L := by omega
  have sub (x) : narrow x ⊆ wide x := by
    unfold narrow wide
    rw [hb]
    exact test_close hp hq1 (by rw [(M.power n).refl]; omega) n N
  have overlapEst (w : W) (i j : Fin (2^h)) (ne : i ≠ j) :
      Real.exp (apart w i j : ℝ) * (∑ a ∈ wide (atEv w i),
        if a ∈ wide (atEv w j) then (N:ℝ)⁻¹ else 0) ≤
      β / (1000 * (Fintype.card (Fin (2^h)):ℝ)^2) :=
    (mul_le_mul_of_nonneg_left (wide_overlap hp h8 g hC hN' (n+s) _ _) (Real.exp_pos _).le).trans
      (decay_bound hL hb1 (by rwa [← hn]) w i j ne)
  have pos : 0 < Q^(t + cost s L h) := by positivity
  have small' : Real.exp (-β * Fintype.card (Fin (2^h)) * K / 64) *
      (4 * ((Q^(t + cost s L h) : ℕ) : ℝ)) ≤ 1 := by
    rw [Fintype.card_fin, ← hn]
    exact small
  obtain ⟨f,hf⟩ := cover_layers wide narrow (fun _ : A => (N:ℝ)⁻¹) (atEv (M := M.power n)
    (s := s) (L := L) (h := h)) (nbr t) apart β K (Q^(t + cost s L h)) hb0 hb1
    (fun _ => ⟨by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast hN')⟩) sub
    (wide_bd hN' hp hq1 (n+s)) (nar_bd hn0 hp h8 g hC hb0 hb1 hN' big)
    (apart_pair hL) overlapEst pos (nbr_card hg t) (fun w v hv => nbr_disj w v hv) small'
  obtain ⟨c,hc,z,hz,hz'⟩ := layer_color (M := M.power n) hp hq1 f s n
  refine ⟨c, bound_paths hg hl c z hz hz' ?_⟩
  intro w
  obtain ⟨i,k,hi⟩ := hf w
  refine ⟨i,fun e => hc _ e k ?_⟩
  unfold narrow at hi
  rw [hb] at hi
  exact hi

end PowerCover


namespace PowerCover
open OMA.S_mo_88864 Finset Filter

theorem global_colors {V : Type} (G : SimpleGraph V) (D n s K b : ℕ)
    (hD : 0 < D) (hd : ∀ v, (G.neighborSet v).encard ≤ D)
    (fin : ∀ {U : Type} [Fintype U] [DecidableEq U] (M : Space U), M.Growth (D+1) →
      ∃ c : (Fin n → U) → Fin (K+1),
        ∀ (m : ℕ) (p : Fin (m+1) ↪ (Fin n → U)),
          (∀ i : Fin m, (M.power n).d (p i.castSucc) (p i.succ) ≤ s) →
          (∀ i j, c (p i) = c (p j)) → m+1 ≤ b) :
    colorCount G n s ≤ K+1 := by
  classical
  have aux (t : Finset (Fin n → V)) : ∃ c : (Fin n → V) → Fin (K+1),
      ∀ (m : ℕ) (p : Fin (m+1) ↪ (Fin n → V)), (∀ i, p i ∈ t) →
        (∀ i : Fin m, powerDist G (p i.castSucc) (p i.succ) ≤ s) →
        (∀ i j, c (p i) = c (p j)) → m+1 ≤ b := by
    let S := t.biUnion fun x => univ.image x
    have all (x : Fin n → V) (h : x ∈ t) : ∀ j, x j ∈ S :=
      fun j => mem_biUnion.mpr ⟨x,h,mem_image.mpr ⟨j,mem_univ j,rfl⟩⟩
    obtain ⟨c,hc⟩ := fin (graphSpace G S) (graph_card G D hD hd S)
    let r := fun (x : Fin n → V) (h : x ∈ t) (j : Fin n) => (⟨x j,all x h j⟩ : S)
    refine ⟨fun x => if h : x ∈ t then c (r x h) else 0,?_⟩
    intro m p hpt hpd hpc
    let q : Fin (m+1) ↪ (Fin n → S) := ⟨fun i => r (p i) (hpt i), by
      intro i j h
      exact p.injective (funext fun a => congrArg Subtype.val (congrFun h a))⟩
    apply hc m q
    · intro i
      apply ENat.natCast_le_natCast.mp
      change ((∑ j, clip (S.card+1)
        (G.edist (p i.castSucc j) (p i.succ j)) : ℕ) : ℕ∞) ≤ s
      rw [Nat.cast_sum]
      exact le_trans (sum_le_sum fun _ _ => clip_le _ _) (hpd i)
    intro i j
    have h := hpc i j
    dsimp only at h
    rw [dif_pos (hpt i),dif_pos (hpt j)] at h
    exact h
  choose g hg using aux
  obtain ⟨c,hc⟩ := Finset.rado_selection (β := fun _ => Fin (K+1)) g
  apply Nat.sInf_le
  refine ⟨c,b,?_⟩
  intro m p hpd hpc
  obtain ⟨t,ht,he⟩ := hc (univ.image p)
  have hm (i : Fin (m+1)) : p i ∈ univ.image p := mem_image.mpr ⟨i,mem_univ i,rfl⟩
  apply hg t m p (fun i => ht (hm i)) hpd
  intro i j
  rw [← he (p i) (hm i), ← he (p j) (hm j)]
  exact hpc i j

theorem no_growth {u : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (hu : ∀ᶠ h : ℕ in atTop, u (2^h) ≤ h^6+1) :
    ¬ Tendsto (fun n => (u n : ℝ) / (n:ℝ)^a) atTop atTop := by
  intro big
  have ht := big.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<2))
  have lt := tendsto_pow_const_div_const_pow_of_one_lt 6 (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) ha)
  obtain ⟨h,hh,h1,h2,h3⟩ := (hu.and ((eventually_ge_atTop 1).and
    ((ht.eventually (eventually_gt_atTop 2)).and
      (lt.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))))).exists
  change (2:ℝ) < (u (2^h) : ℝ) / ((↑((2:ℕ)^h):ℝ)^a) at h2
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num),
    mul_comm (h:ℝ),Real.rpow_mul_natCast (by norm_num)] at h2
  have hb : (u (2^h) : ℝ) ≤ 2 * (h:ℝ)^6 := by
    have h' : u (2^h) ≤ 2*h^6 := by have hh' := Nat.one_le_pow 6 h h1; omega
    exact_mod_cast h'
  have hd := div_le_div_of_nonneg_right hb (show 0 ≤ ((2:ℝ)^a)^h by positivity)
  rw [mul_div_assoc] at hd
  change (h:ℝ)^6 / ((2:ℝ)^a)^h < 1 at h3
  linarith

end PowerCover
namespace PowerCover
open Filter

theorem cost_est (s L : ℕ) (hl : 2*s < L) (h : ℕ) :
    cost s L h ≤ (h+1)^2 * 2^h * L := by
  induction h with
  | zero => simp [cost]
  | succ h ih =>
    have h' : rad s L (h+1) + s ≤ (h+1+1) * 2^(h+1) * L := by
      unfold rad
      have e : L ≤ (h+1+1) * 2^(h+1) * L := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    rw [cost]
    refine le_trans (Nat.add_le_add h' (Nat.mul_le_mul_left 2 ih)) ?_
    rw [pow_succ]
    ring_nf
    omega

theorem total_cost_est (s h : ℕ) (hs : s < h) :
    2*(rad s (2*h) h+s+(2^h+s)) + cost s (2*h) h ≤ 40*2^h*h^3 := by
  have hp : 1 ≤ h := by omega
  have n : 1 ≤ (2:ℕ)^h := Nat.one_le_pow h 2 (by norm_num)
  have hh : h+1 ≤ 2*h := by omega
  have h1 : s ≤ 2^h*h^3 := le_trans hs.le (le_trans
    (show h ≤ h^3 from by simpa using Nat.pow_le_pow_right hp (by norm_num : 1 ≤ 3))
    (Nat.le_mul_of_pos_left _ n))
  have h2 : 2^h ≤ 2^h*h^3 := Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : rad s (2*h) h ≤ 4*2^h*h^3 := by
    calc
      _ ≤ (2*h)*2^h*(2*h) :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))
      _ = 4*2^h*h^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by norm_num))
  have h4 : cost s (2*h) h ≤ 8*2^h*h^3 := by
    calc
      _ ≤ (h+1)^2 * 2^h * (2*h) := cost_est _ _ (by omega) _
      _ ≤ (2*h)^2 * 2^h * (2*h) := by gcongr
      _ = _ := by ring
  nlinarith

theorem small_est (s h B : ℕ) (hs : s < h) (hB : 32*B ≤ h)
    (β : ℝ) (hb : 0 < β) (hh : 64*84/β ≤ (h:ℝ)) :
    Real.exp (-β * (↑((2:ℕ)^h):ℝ) * (↑(h^6) : ℝ) / 64) *
      (4 * (↑((16 * (B*(2^h+1)))^(2*(rad s (2*h) h+s+(2^h+s)) +
        cost s (2*h) h) : ℕ) : ℝ)) ≤ 1 := by
  let n := (2:ℕ)^h
  let m := 2*(rad s (2*h) h+s+(2^h+s)) + cost s (2*h) h
  let Q := 16 * (B*(2^h+1))
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_pow h 2 (by norm_num)
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have nq : (n:ℝ) ≤ Real.exp h := by
    have e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have t := pow_le_pow_left₀ (by norm_num) e h
    rw [← Real.exp_nat_mul,mul_one] at t
    simpa [n] using t
  have qq : (Q:ℝ) ≤ Real.exp (2*h) := by
    have e : (32:ℝ)*B ≤ h := by exact_mod_cast hB
    have b : 32*(B:ℝ) ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
    change (↑(16 * (B*(n+1))) : ℝ) ≤ _
    push_cast
    rw [two_mul,Real.exp_add]
    apply le_trans _ (mul_le_mul b nq (by positivity) (Real.exp_pos _).le)
    nlinarith
  have hm : (m:ℝ) ≤ 40*(n:ℝ)*(h:ℝ)^3 := by exact_mod_cast total_cost_est s h hs
  have key : 4 + (m:ℝ) * (2*h) ≤ β * (n:ℝ) * (h:ℝ)^6 / 64 := by
    have p : (1:ℝ) ≤ (h:ℝ)^4 := one_le_pow₀ h1
    have b : 64*84 ≤ β * (h:ℝ)^2 := by
      rw [div_le_iff₀ hb] at hh
      nlinarith [mul_le_mul_of_nonneg_left (show (h:ℝ) ≤ (h:ℝ)^2 by nlinarith) hb.le]
    have v := mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ n * (h:ℝ)^4 by positivity)
    have w := mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ 2*h by positivity)
    nlinarith [one_le_mul_of_one_le_of_one_le hn p]
  change Real.exp (-β * n * (↑(h^6):ℝ) / 64) * (4 * (↑(Q^m):ℝ)) ≤ 1
  simp only [Nat.cast_pow]
  have four : (4:ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul four (pow_le_pow_left₀ (by positivity) qq m) (by positivity) (Real.exp_pos _).le)
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  linarith

theorem decay_est (β : ℝ) (hb : 0 < β) (h : ℕ) (hh : Real.exp 1 * 1000 / β ≤ 4^h) :
    Real.exp 1 * (1/4:ℝ)^(2*h) ≤ β / (1000 * (↑((2:ℕ)^h):ℝ)^2) := by
  have h4 : ((2:ℝ)^h)^2 = 4^h := by rw [← pow_mul,mul_comm h,pow_mul]; norm_num
  rw [Nat.cast_pow,Nat.cast_ofNat,h4,mul_comm 2 h,pow_mul,one_div,inv_pow,inv_pow,← div_eq_mul_inv]
  rw [div_le_iff₀ hb] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 4^h by positivity)]

end PowerCover

open Filter PowerCover OMA.S_mo_88864

theorem PowerCover.finish (finite_cover : ∀ {V : Type} [Fintype V] [DecidableEq V] (M : Space V)
    (C B s L h n K : ℕ), M.Growth C →
    0 < B → (B:ℝ)⁻¹ ≤ 1/8 → (C:ℝ) * (B:ℝ)⁻¹ ≤ 1/2 →
    n = 2^h → 2*s < L →
    ∀ β : ℝ, β = ((B:ℝ)⁻¹ ^ 4) ^ (2*s) →
    Real.exp 1 * (1/4:ℝ)^L ≤ β / (1000 * (n:ℝ)^2) →
    ∀ Q : ℕ, Q = 16 * (B*(n+1)) →
    Real.exp (-β * n * K / 64) *
      (4 * ((Q^(2*(rad s L h+s+(n+s)) + cost s L h) : ℕ) : ℝ)) ≤ 1 →
    ∃ c : (Fin n → V) → Fin (K+1),
      ∀ (m : ℕ) (p : Fin (m+1) ↪ (Fin n → V)),
      (∀ i : Fin m, (M.power n).d (p i.castSucc) (p i.succ) ≤ s) →
      (∀ i j, c (p i) = c (p j)) → m+1 ≤ Q^(2*n + rad s L h)) :
    ¬ (∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V) (degreeBound scale : ℕ)
    (exponent : ℝ),
    (∀ v, (G.neighborSet v).encard ≤ degreeBound) ∧ 0 < scale ∧ 0 < exponent ∧
    Tendsto (fun n : ℕ => (colorCount G n scale : ℝ) / (n : ℝ) ^ exponent) atTop atTop) := by
  rintro ⟨V,_,G,D,s,a,hd,_,ha,big⟩
  apply no_growth (u := fun n => colorCount G n s) ha _ big
  let C := D+1+1
  let B := 8*C
  have hB : 0 < B := by unfold B C; positivity
  have h8 : (B:ℝ)⁻¹ ≤ 1/8 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 8 ≤ B by unfold B C; omega))
  have hC : (C:ℝ) * (B:ℝ)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show C*2 ≤ 1*B by unfold B; omega)
  let β := ((B:ℝ)⁻¹ ^ 4) ^ (2*s)
  have hb : 0 < β := by unfold β; positivity
  have big4 := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)).eventually
    (eventually_ge_atTop (Real.exp 1 * 1000 / β))
  have bigβ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (64*84/β))
  filter_upwards [eventually_gt_atTop s,eventually_ge_atTop (32*B),big4,bigβ]
    with h hs hB' h4 hβ
  let n := 2^h
  let Q := 16 * (B*(n+1))
  apply global_colors G (D+1) n s (h^6) (Q^(2*n + rad s (2*h) h)) (by omega)
    (fun v => le_trans (hd v) (ENat.natCast_le_natCast.mpr (by omega)))
  intro U _ _ M g
  exact finite_cover M C B s (2*h) h n (h^6) g hB h8 hC rfl (by omega) β rfl
    (decay_est β hb h h4) Q rfl (small_est s h B hs hB' β hb hβ)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88864.main) := by
  exact PowerCover.finish PowerCover.finite_cover
